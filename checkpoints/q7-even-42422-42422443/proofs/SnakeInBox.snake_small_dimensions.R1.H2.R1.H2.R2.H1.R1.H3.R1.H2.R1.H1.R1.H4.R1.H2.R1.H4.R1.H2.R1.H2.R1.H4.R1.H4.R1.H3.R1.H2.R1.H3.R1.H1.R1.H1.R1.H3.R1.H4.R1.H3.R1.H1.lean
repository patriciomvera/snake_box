import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s31000 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162411) (lf 120959835799626) (lf 90117)) (node (lf 125355399856260) (lf 918841538581725238) (lf 125355399856260) (lf 125355399856260)) (node (lf 1630403) (lf 113254932676652) (lf 1630403) (lf 1630403)) (node (lf 16040943819) (lf 90169885884436) (lf 16040943819) (lf 16040943819))) (node (node (lf 900799099506311300) (lf 3490145) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1425552) (lf 1135039060579942512) (lf 1425552) (lf 1425552)) (node (lf 130306960629963) (lf 1004384089891045384) (lf 130306960629963) (lf 130306960629963)) (node (lf 8255332403) (lf 6789203550022498926628) (lf 8255332403) (lf 8255332403))) (node (node (lf 14161436819) (lf 13086556184) (lf 14161436819) (lf 14161436819)) (node (lf 9002857885867424759956) (lf 1080963973643681816) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136354006221000) (lf 122610043469874) (lf 136354006221000) (lf 136354006221000)) (node (lf 17249018101) (lf 8117414160427787976742) (lf 17249018101) (lf 17249018101))) (node (node (lf 10805813397) (lf 131952334995496) (lf 10805813397) (lf 10805813397)) (node (lf 138001394393267) (lf 837768490630152232) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990885) (lf 7748299118475156291592) (lf 1990885) (lf 1990885)) (node (lf 14093889000144529899582) (lf 7748515317645549535288) (lf 14093889000144529899582) (lf 14093889000144529899582)))) (node (node (node (lf 1335443) (lf 3424565) (lf 9003002015344788996178) (lf 1335443)) (node (lf 1035927981531652258) (lf 963872585778118714) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 47834058006599) (lf 9150395804158429397038) (lf 47834058006599) (lf 47834058006599)) (node (lf 110016824868412175078228012) (lf 972870987932844052) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 13758505099) (lf 3539313) (lf 13758505099) (lf 13758505099)) (node (lf 102816619585683) (lf 79169132527632) (lf 102816619585683) (lf 102816619585683)) (node (lf 8781650092016033906830) (lf 1004400583371014164) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867061) (lf 972880884611383332) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1237015) (lf 119857706909720) (lf 1237015) (lf 1237015)) (node (lf 135802102669463) (lf 1135019264605519896) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956933029675210) (lf 1004410481660166204) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599019) (lf 1098997067475222566) (lf 16980599019) (lf 16980599019))) (node (node (lf 516111) (lf 109962102112300) (lf 516111) (lf 516111)) (node (lf 35738222026781) (lf 102258876825640) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693637) (lf 91268592222216) (lf 7315693637) (lf 7315693637)) (node (lf 8658067577) (lf 9003002001051137835064) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11074183301) (lf 3522881) (lf 11074183301) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 119859854393408) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119310502125765) (lf 8043699249423435006004) (lf 119310502125765) (lf 119310502125765)) (node (lf 7584211051) (lf 972885281584218132) (lf 7584211051) (lf 7584211051))) (node (node (lf 9731956875) (lf 3359103) (lf 9731956875) (lf 9731956875)) (node (lf 64324987412501) (lf 2953117720) (lf 64324987412501) (lf 64324987412501)) (node (lf 5570600981) (lf 1098983322371915796) (lf 5570600981) (lf 5570600981)) (node (lf 1135041812513980596) (lf 14496858148) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10330428900450345598984) (lf 89620667170844) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35737953558553) (lf 900805692213264412) (lf 35737953558553) (lf 35737953558553)) (node (lf 1024093) (lf 1062957277017636932) (lf 1024093) (lf 1024093)) (node (lf 114852675792889672658419804) (lf 120957688315946) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 2214830105) (lf 878301994572759086) (lf 2214830105) (lf 2214830105)) (node (lf 68723570810909) (lf 1117005965339246632) (lf 68723570810909) (lf 68723570810909)) (node (lf 7449927719) (lf 101164197019656) (lf 7449927719) (lf 7449927719)) (node (lf 3260675) (lf 990910677894529084) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13356032135) (lf 3490127) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 1135019269370642508) (lf 1433647) (lf 1433647)) (node (lf 120410416455883) (lf 9298077849736501100602) (lf 120410416455883) (lf 120410416455883)) (node (lf 1657395039200723052) (lf 9003001981259928535060) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10805715081) (lf 878301992559493136) (lf 10805715081) (lf 10805715081)) (node (lf 103915996995733) (lf 112155286667288) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311441748119) (lf 860288695306485802) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577650871) (lf 7231889380094826070054) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698373275) (lf 98966985670696) (lf 14698373275) (lf 14698373275)) (node (lf 12416630964) (lf 98959536521256) (lf 12416630964) (lf 12416630964)) (node (lf 138553297830044) (lf 990907379560972370) (lf 138553297830044) (lf 138553297830044)) (node (lf 139104664527069) (lf 972885283597484082) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 417827) (lf 878304193998700596) (lf 417827) (lf 417827)) (node (lf 516151) (lf 963869282075574316) (lf 516151) (lf 516151)) (node (lf 16711983305) (lf 120955406614536) (lf 16711983305) (lf 16711983305)) (node (lf 3277083) (lf 990910678431400004) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1106053) (lf 3391789) (lf 120960372670546) (lf 1106053)) (node (lf 30239724216359) (lf 981891933365026870) (lf 30239724216359) (lf 30239724216359)) (node (lf 5167980613) (lf 136347495432236) (lf 5167980613) (lf 5167980613)) (node (lf 15772246187) (lf 8707601874500905631764) (lf 15772246187) (lf 15772246187))) (node (node (lf 1138699) (lf 3309923) (lf 1138699) (lf 1138699)) (node (lf 16107552912) (lf 79167790186512) (lf 16107552912) (lf 16107552912)) (node (lf 14832738501) (lf 860290892048072712) (lf 14832738501) (lf 14832738501)) (node (lf 16443662547) (lf 972875387053162532) (lf 16443662547) (lf 16443662547))) (node (node (lf 1946361877) (lf 100066497314840) (lf 1946361877) (lf 1946361877)) (node (lf 1499191) (lf 109955995140120) (lf 1499191) (lf 1499191)) (node (lf 67626072694859) (lf 1004406083345154104) (lf 67626072694859) (lf 67626072694859)) (node (lf 16712114361) (lf 7748515307749944885286) (lf 16712114361) (lf 16712114361))) (node (node (lf 14832378013) (lf 138551552344104) (lf 14832378013) (lf 14832378013)) (node (lf 102816351084699) (lf 927840484519739432) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990887) (lf 6272631650169745866760) (lf 1990887) (lf 1990887)) (node (lf 2105567) (lf 108863999754296) (lf 2105567) (lf 2105567)))) (node (node (node (lf 2483101701) (lf 3359035) (lf 2483101701) (lf 2483101701)) (node (lf 31338833174565) (lf 1080966176089964602) (lf 31338833174565) (lf 31338833174565)) (node (lf 118211393167559) (lf 819754092523339828) (lf 118211393167559) (lf 118211393167559)) (node (lf 139104127639757) (lf 6936804515414115024916) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13758603409) (lf 3375481) (lf 13758603409) (lf 13758603409)) (node (lf 8929043885775664726162) (lf 810727102059282448) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 133605361377491) (lf 882810540257738772) (lf 133605361377491) (lf 133605361377491)) (node (lf 112434676557187077582389300) (lf 7453367401470543560740) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 5838921751) (lf 138551552344088) (lf 5838921751) (lf 5838921751)) (node (lf 135801968320663) (lf 85764860084252) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956382669815962) (lf 1099000917242314812) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315707) (lf 7231952432688632627242) (lf 16846315707) (lf 16846315707))) (node (node (lf 1319055) (lf 113260637044780) (lf 1319055) (lf 1319055)) (node (lf 68723570860085) (lf 131948912050216) (lf 68723570860085) (lf 68723570860085)) (node (lf 6778560549) (lf 6936741458422261956616) (lf 6778560549) (lf 6778560549)) (node (lf 8658034801) (lf 8117450201319434911804) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1543577607) (lf 3227973) (lf 1543577607) (lf 1543577607)) (node (lf 837765199679471754) (lf 138549404860480) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13490512009) (lf 9150566944242804670516) (lf 13490512009) (lf 13490512009)) (node (lf 7449731119) (lf 111060607123476) (lf 7449731119) (lf 7449731119))) (node (node (lf 11745222795) (lf 89620667195420) (lf 11745222795) (lf 11745222795)) (node (lf 31339638464533) (lf 4295295000) (lf 31339638464533) (lf 31339638464533)) (node (lf 7852498965) (lf 1004403882979688484) (lf 7852498965) (lf 7852498965)) (node (lf 8121147495) (lf 972892979239469092) (lf 8121147495) (lf 8121147495))) (node (node (lf 6107144219) (lf 927848736091652124) (lf 6107144219) (lf 6107144219)) (node (lf 66524279136281) (lf 810733699129049116) (lf 66524279136281) (lf 66524279136281)) (node (lf 8389369885) (lf 14966931530) (lf 8389369885) (lf 8389369885)) (node (lf 139105067245805) (lf 8707854088174666743850) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 2214797329) (lf 900827139535339566) (lf 2214797329) (lf 2214797329)) (node (lf 95509714816837451367415836) (lf 1135043453861691432) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1892551) (lf 972880882732335112) (lf 1892551) (lf 1892551)) (node (lf 3178761) (lf 108864805060676) (lf 3178761) (lf 3178761)))) (node (node (node (lf 40133852209159) (lf 3424599) (lf 40133852209159) (lf 40133852209159)) (node (lf 11142328850567594852366) (lf 1080977173353726030) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8634058124478226456770) (lf 1135017065582231616) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 202318730371180) (lf 6936723459416915230756) (lf 202318730371180) (lf 202318730371180))) (node (node (lf 3422724115) (lf 900827137522073616) (lf 3422724115) (lf 3422724115)) (node (lf 103916265447589) (lf 918829986595848216) (lf 103916265447589) (lf 103916265447589)) (node (lf 118211661586583) (lf 909832139498405930) (lf 118211661586583) (lf 118211661586583)) (node (lf 70926621122617) (lf 6936777503711955402790) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 51131384569877) (lf 107214866432040) (lf 51131384569877) (lf 51131384569877)) (node (lf 16644513974) (lf 109955994976296) (lf 16644513974) (lf 16644513974)) (node (lf 23623368796) (lf 120960776134748) (lf 23623368796) (lf 23623368796)) (node (lf 9445872513900345131228) (lf 972888582132416562) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1466531) (lf 927840490224205876) (lf 1466531) (lf 1466531)) (node (lf 1564847) (lf 1135006070465789996) (lf 1564847) (lf 1564847)) (node (lf 131956832239816) (lf 8707809033486695284744) (lf 131956832239816) (lf 131956832239816)) (node (lf 3522845) (lf 9003002007648207601732) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597573) (lf 3457327) (lf 16376332404) (lf 1597573)) (node (lf 30239724199943) (lf 1135014320695902262) (lf 30239724199943) (lf 30239724199943)) (node (lf 125907840344261) (lf 1135017065582231596) (lf 125907840344261) (lf 125907840344261)) (node (lf 68727060930605) (lf 6789149498030877360148) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1171595) (lf 3309933) (lf 1171595) (lf 1171595)) (node (lf 63225610018867) (lf 1116971880478343184) (lf 63225610018867) (lf 63225610018867)) (node (lf 1695823) (lf 1004418174752014344) (lf 1695823) (lf 1695823)) (node (lf 16846315731) (lf 6936804524210208047140) (lf 16846315731) (lf 16846315731))) (node (node (lf 99516339626131) (lf 10939269144) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424633258023) (lf 138546787123224) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733439179) (lf 945860937456959544) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956054201) (lf 8707755006783841157158) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 121508719730837) (lf 107214463729708) (lf 121508719730837) (lf 121508719730837)) (node (lf 7010609527555859234970) (lf 1116991671687872552) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925315) (lf 90169080578056) (lf 1925315) (lf 1925315)) (node (lf 2056415) (lf 120958627840056) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4630814725) (lf 3178813) (lf 4630814725) (lf 4630814725)) (node (lf 1333096278779019300) (lf 1135014320964337722) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 8486466157489772093634) (lf 900818886352961588) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 139104127590605) (lf 972878684514353172) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112159850840196) (lf 3539321) (lf 112159850840196) (lf 112159850840196)) (node (lf 33538930286643) (lf 9298140877041540218896) (lf 33538930286643) (lf 33538930286643)) (node (lf 981902380672499858) (lf 12819005460) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 139104933028069) (lf 8117450188125295378468) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14429642887) (lf 85766403620892) (lf 14429642887) (lf 14429642887)) (node (lf 9076653869361651826838) (lf 918820090991149084) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369947) (lf 1004413780731969604) (lf 8389369947) (lf 8389369947)) (node (lf 9298289549712696230074) (lf 103365502009386) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1269903) (lf 131952334995500) (lf 1269903) (lf 1269903)) (node (lf 35738221977645) (lf 927851479636181032) (lf 35738221977645) (lf 35738221977645)) (node (lf 1876133) (lf 8117333079141820743688) (lf 1876133) (lf 1876133)) (node (lf 8657969217) (lf 972888582803505212) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 9597689991) (lf 3162439) (lf 9597689991) (lf 9597689991)) (node (lf 8633913991695749628042) (lf 1117002671837872200) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 972888033719779464) (lf 918834384642506806) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16175194287) (lf 129752305074196) (lf 16175194287) (lf 16175194287))) (node (node (lf 7600842263877932630150) (lf 119857706909763) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325524299813) (lf 131948911853592) (lf 64325524299813) (lf 64325524299813)) (node (lf 1531287651154952212) (lf 1004410480049553444) (lf 1531287651154952212) (lf 1531287651154952212)) (node (lf 16712130803) (lf 1062968270321975332) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537361555) (lf 1080971123422527516) (lf 10537361555) (lf 10537361555)) (node (lf 31339638497305) (lf 837755296893321244) (lf 31339638497305) (lf 31339638497305)) (node (lf 68725718491165) (lf 1769663) (lf 68725718491165) (lf 68725718491165)) (node (lf 139105067180221) (lf 972878686527619122) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 270353) (lf 963877534318641198) (lf 270353) (lf 270353)) (node (lf 139100905971869) (lf 900815587817930796) (lf 139100905971869) (lf 139100905971869)) (node (lf 16577781959) (lf 972885280778911752) (lf 16577781959) (lf 16577781959)) (node (lf 3326217) (lf 14497120324) (lf 3326217) (lf 3326217)))) (node (node (node (lf 40134926016521) (lf 3440987) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040452267) (lf 981902379597906006) (lf 16040452267) (lf 16040452267)) (node (lf 8634058124478159274122) (lf 1135026961187029056) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17248952557) (lf 972868789983297572) (lf 17248952557) (lf 17248952557))) (node (node (lf 10134659219) (lf 981891930814890000) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025317) (lf 918833285130780696) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571222) (lf 990896932791222314) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1693423836756623416) (lf 7231952430489609371686) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 10478164998020239958042) (lf 109964249595944) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 33539064422427) (lf 119852807585832) (lf 33539064422427) (lf 33539064422427)) (node (lf 23623368736) (lf 1062970471157170268) (lf 23623368736) (lf 23623368736)) (node (lf 9335178535360133824700) (lf 134152364916786) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 55528357437477) (lf 1116991674574110772) (lf 55528357437477) (lf 55528357437477)) (node (lf 11806492703664705601568) (lf 1116992771199516716) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925227) (lf 1098997065461956616) (lf 1925227) (lf 1925227)) (node (lf 3178789) (lf 14497136710) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597575) (lf 3227955) (lf 990910679370924114) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 918836589504331834) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412634141899923931268) (lf 1135019264605519916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 110016824881924623630630988) (lf 972868788909555732) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11476787339) (lf 3408241) (lf 11476787339) (lf 11476787339)) (node (lf 92487031319405306755432466) (lf 819734300642836496) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1071978770998051014) (lf 860277698713649172) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2007157) (lf 8117396144929766834212) (lf 2007157) (lf 2007157))) (node (node (lf 98966516703378) (lf 112163272884248) (lf 98966516703378) (lf 98966516703378)) (node (lf 101717107957911) (lf 927853678659469336) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407855819) (lf 990896933730746424) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615707) (lf 129753513033766) (lf 8389615707) (lf 8389615707))) (node (node (lf 270351) (lf 102259078152236) (lf 270351) (lf 270351)) (node (lf 9224227823600260169882) (lf 900819985864507432) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1597603) (lf 9002749773083725561864) (lf 1597603) (lf 1597603)) (node (lf 2023615) (lf 8707809059874974351416) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13221568645) (lf 3408193) (lf 13221568645) (lf 13221568645)) (node (lf 58827026571307) (lf 113260637044800) (lf 58827026571307) (lf 58827026571307)) (node (lf 8486466157489704943750) (lf 1135006070465888308) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1135039063399416012) (lf 972880883537641492) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 1171471) (lf 3391869) (lf 1171471) (lf 1171471)) (node (lf 33538661834773) (lf 85766202163224) (lf 33538661834773) (lf 33538661834773)) (node (lf 6241804357) (lf 118760074805268) (lf 6241804357) (lf 6241804357)) (node (lf 1135043461982863588) (lf 111061680865316) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 31337759285257) (lf 819744752848519196) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772813353) (lf 810733698323677212) (lf 31339772813353) (lf 31339772813353)) (node (lf 6241869853) (lf 1004418178778546244) (lf 6241869853) (lf 6241869853)) (node (lf 68727329366109) (lf 107763548586026) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1826967) (lf 138549404860460) (lf 1826967) (lf 1826967)) (node (lf 68723839311917) (lf 981896874993221672) (lf 68723839311917) (lf 68723839311917)) (node (lf 16443547845) (lf 972875385174114312) (lf 16443547845) (lf 16443547845)) (node (lf 17249018097) (lf 129754989428796) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11208351879) (lf 3359055) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723173) (lf 981896882039767116) (lf 59927477723173) (lf 59927477723173)) (node (lf 58829979639883) (lf 900822184887844922) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911023) (lf 9002956945263654748180) (lf 16040911023) (lf 16040911023))) (node (node (lf 1224996691971784712) (lf 107212047712272) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 103916265447603) (lf 100059182366744) (lf 103916265447603) (lf 103916265447603)) (node (lf 1540295949585793046) (lf 122610043355172) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 16577880279) (lf 9003074047650059616292) (lf 16577880279) (lf 16577880279))) (node (node (lf 12550627475) (lf 10939105320) (lf 12550627475) (lf 12550627475)) (node (lf 66524816023593) (lf 1116978477548437532) (lf 66524816023593) (lf 66524816023593)) (node (lf 139103053652125) (lf 15839518828) (lf 139103053652125) (lf 139103053652125)) (node (lf 141304224719037) (lf 103366038880306) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1335331) (lf 1116999921649516590) (lf 1335331) (lf 1335331)) (node (lf 138551150149788) (lf 98960341893164) (lf 138551150149788) (lf 138551150149788)) (node (lf 16175128777) (lf 108860778528776) (lf 16175128777) (lf 16175128777)) (node (lf 3522833) (lf 972892981386952772) (lf 3522833) (lf 3522833)))) (node (node (node (lf 79791760605864921497911300) (lf 3375457) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 131403384971431) (lf 1117012567442522202) (lf 131403384971431) (lf 131403384971431)) (node (lf 59929625469003) (lf 9150503904843137646664) (lf 59929625469003) (lf 59929625469003)) (node (lf 1990771) (lf 6936741473815424745508) (lf 1990771) (lf 1990771))) (node (node (lf 12013723795) (lf 1135014318145765392) (lf 12013723795) (lf 12013723795)) (node (lf 134702859460757) (lf 100059853537304) (lf 134702859460757) (lf 134702859460757)) (node (lf 136354006221000) (lf 1004406082942500914) (lf 136354006221000) (lf 136354006221000)) (node (lf 136905775554745) (lf 8117396146029278461990) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 121506572230805) (lf 117658683621416) (lf 121506572230805) (lf 121506572230805)) (node (lf 94905178124558541550665754) (lf 95661806960680) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942187) (lf 6272559592575707807752) (lf 942187) (lf 942187)) (node (lf 1056879) (lf 972880885953560632) (lf 1056879) (lf 1056879))) (node (node (lf 88255274414891845003001860) (lf 878304194132918326) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 581699) (lf 918836583665713196) (lf 581699) (lf 581699)) (node (lf 16040960235) (lf 6567779561946705330196) (lf 16040960235) (lf 16040960235)) (node (lf 3309861) (lf 990910678565617734) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 90119) (lf 3244331) (lf 129755928952906) (lf 90119)) (node (lf 1026919682161262724) (lf 927848737836482614) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1663171) (lf 117653516058668) (lf 1663171) (lf 1663171)) (node (lf 16040943787) (lf 7748371182666264117268) (lf 16040943787) (lf 16040943787))) (node (node (lf 109960357789828) (lf 3514795) (lf 109960357789828) (lf 109960357789828)) (node (lf 1966254) (lf 1135043458626453624) (lf 1966254) (lf 1966254)) (node (lf 14832738507) (lf 860277697908342792) (lf 14832738507) (lf 14832738507)) (node (lf 7718199347) (lf 6936777502612443775012) (lf 7718199347) (lf 7718199347))) (node (node (lf 7748434236364146507923) (lf 10939105304) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 1116992771199516696) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16644776136) (lf 990896933328093234) (lf 16644776136) (lf 16644776136)) (node (lf 141303956283609) (lf 8707709970787567370278) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 103914654638229) (lf 131954482479144) (lf 103914654638229) (lf 103914654638229)) (node (lf 103916399583387) (lf 98960341893160) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876163) (lf 972858892499451912) (lf 1876163) (lf 1876163)) (node (lf 2105595) (lf 8117450199120411656248) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1597587) (lf 3359031) (lf 1098999269853921372) (lf 1597587)) (node (lf 1035923583015338118) (lf 963877535123947578) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 56630687948871) (lf 8043600166933097791534) (lf 56630687948871) (lf 56630687948871)) (node (lf 110016824881924623227781164) (lf 6789203541226405904404) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 13758603403) (lf 3277173) (lf 13758603403) (lf 13758603403)) (node (lf 133603213631667) (lf 900799095143497744) (lf 133603213631667) (lf 133603213631667)) (node (lf 1728595) (lf 860288693830090772) (lf 1728595) (lf 1728595)) (node (lf 8121131109) (lf 8117414159328276348964) (lf 8121131109) (lf 8121131109))) (node (node (lf 3691192343) (lf 119859854393368) (lf 3691192343) (lf 3691192343)) (node (lf 100617327796375) (lf 1135026961187029016) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191345281055680184474) (lf 12819333180) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599003) (lf 9003074048749571244070) (lf 16980599003) (lf 16980599003))) (node (node (lf 10551816850932691550222) (lf 109964249595948) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 68723839311931) (lf 1135009369000722472) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315693605) (lf 972868788104249352) (lf 7315693605) (lf 7315693605)) (node (lf 8658067569) (lf 7453367414664683094076) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13221666949) (lf 3547567) (lf 13221666949) (lf 13221666949)) (node (lf 90068884532266470469812234) (lf 131952334995520) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13490512069) (lf 9150503893848021368884) (lf 13490512069) (lf 13490512069)) (node (lf 7584211047) (lf 8117450179329202356244) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731956871) (lf 3383707) (lf 9731956871) (lf 9731956871)) (node (lf 33538930286629) (lf 98959536488472) (lf 33538930286629) (lf 33538930286629)) (node (lf 7852417045) (lf 1099000914557960212) (lf 7852417045) (lf 7852417045)) (node (lf 1135043461982748852) (lf 120957285662756) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 10330428900450345582600) (lf 107212853215260) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 66524816023607) (lf 6715398554930970476572) (lf 66524816023607) (lf 66524816023607)) (node (lf 761885) (lf 1062972120760156228) (lf 761885) (lf 761885)) (node (lf 114852675792889672658288700) (lf 129753781469226) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 2214830097) (lf 837765199141748782) (lf 2214830097) (lf 2214830097)) (node (lf 68723570745373) (lf 1117012562409111592) (lf 68723570745373) (lf 68723570745373)) (node (lf 6912794663) (lf 972878683709046792) (lf 6912794663) (lf 6912794663)) (node (lf 3285391) (lf 1062968271932588092) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7305658333200028598407) (lf 3424597) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 25841409253391) (lf 963883583041880142) (lf 25841409253391) (lf 25841409253391)) (node (lf 129206509478091) (lf 918844280247222336) (lf 129206509478091) (lf 129206509478091)) (node (lf 202317723713644) (lf 6272640672762163413028) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 1187977) (lf 837759150552727568) (lf 1187977) (lf 1187977)) (node (lf 134702859460787) (lf 131948911886360) (lf 134702859460787) (lf 134702859460787)) (node (lf 135804250415303) (lf 860290894329774122) (lf 135804250415303) (lf 135804250415303)) (node (lf 9150697582724241866934) (lf 93469628776486) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8043618171440365453450) (lf 107214463729704) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 136351858475188) (lf 100059182366760) (lf 136351858475188) (lf 136351858475188)) (node (lf 1827035) (lf 1062964973599031378) (lf 1827035) (lf 1827035)) (node (lf 139104664527037) (lf 8707746006181656166450) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1351843) (lf 98966985769012) (lf 1351843) (lf 1351843)) (node (lf 516143) (lf 981883680853491756) (lf 516143) (lf 516143)) (node (lf 16712081609) (lf 129751499767816) (lf 16712081609) (lf 16712081609)) (node (lf 3375389) (lf 1062968272469459012) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138821) (lf 3457325) (lf 134154512400466) (lf 1138821)) (node (lf 25841275035655) (lf 1080971125167358006) (lf 25841275035655) (lf 25841275035655)) (node (lf 6778626117) (lf 138546787123244) (lf 6778626117) (lf 6778626117)) (node (lf 9224444023324234301610) (lf 9002749779680795328532) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2885804043) (lf 3342691) (lf 2885804043) (lf 2885804043)) (node (lf 1966224) (lf 810727101253746704) (lf 1966224) (lf 1966224)) (node (lf 15906480325) (lf 882810539452432392) (lf 15906480325) (lf 15906480325)) (node (lf 16443662515) (lf 8117369123332002562084) (lf 16443662515) (lf 16443662515))) (node (node (lf 3556974613) (lf 107214597963800) (lf 3556974613) (lf 3556974613)) (node (lf 31339772796967) (lf 112155286831128) (lf 31339772796967) (lf 31339772796967)) (node (lf 50033349713947) (lf 882810542673657912) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905641107641) (lf 972885282792177702) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 121508719763613) (lf 95668450738220) (lf 121508719763613) (lf 121508719763613)) (node (lf 138001260109995) (lf 963869282075574312) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892547) (lf 6567779555349635563528) (lf 1892547) (lf 1892547)) (node (lf 2105535) (lf 111063023042616) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4630585349) (lf 3391803) (lf 4630585349) (lf 4630585349)) (node (lf 22542605918217) (lf 1116994973108994106) (lf 22542605918217) (lf 22542605918217)) (node (lf 127007486189767) (lf 837768491032854580) (lf 127007486189767) (lf 127007486189767)) (node (lf 139104396091621) (lf 7231952420594004721684) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13758603397) (lf 3424633) (lf 13758603397) (lf 13758603397)) (node (lf 8929061900174174208146) (lf 7527082309176361648144) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 120410953375891) (lf 1004410478975811604) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104933028083) (lf 107763145932836) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12282159251) (lf 89620666974236) (lf 12282159251) (lf 12282159251)) (node (lf 7010591510958326464662) (lf 810733698323644444) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810525) (lf 891820491177246788) (lf 1810525) (lf 1810525)) (node (lf 16846250203) (lf 101166478721066) (lf 16846250203) (lf 16846250203))) (node (node (lf 1564833) (lf 117658683621420) (lf 1564833) (lf 1564833)) (node (lf 33539064438813) (lf 136347495432232) (lf 33539064438813) (lf 33539064438813)) (node (lf 1941733) (lf 7231889363602151653384) (lf 1941733) (lf 1941733)) (node (lf 1056889) (lf 9002893916859104002108) (lf 1056889) (lf 1056889)))) (node (node (node (lf 2617319431) (lf 3260741) (lf 2617319431) (lf 2617319431)) (node (lf 1053944579064422562) (lf 138551552344128) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14564270277) (lf 9150666023434607001652) (lf 14564270277) (lf 14564270277)) (node (lf 16175194347) (lf 115458653700116) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222791) (lf 100066497421366) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864357) (lf 109955994943512) (lf 64325255864357) (lf 64325255864357)) (node (lf 7852302357) (lf 860290893927120932) (lf 7852302357) (lf 7852302357)) (node (lf 8121147479) (lf 8117513238520078680100) (lf 8121147479) (lf 8121147479))) (node (node (lf 6107127827) (lf 963877533110681628) (lf 6107127827) (lf 6107127827)) (node (lf 35737953542185) (lf 8855247889082935050268) (lf 35737953542185) (lf 35737953542185)) (node (lf 8389369933) (lf 118760813355082) (lf 8389369933) (lf 8389369933)) (node (lf 139105067245789) (lf 6936804531906789441586) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 4362346521) (lf 918829992434565166) (lf 4362346521) (lf 4362346521)) (node (lf 103916399665309) (lf 819750793317302316) (lf 103916399665309) (lf 103916399665309)) (node (lf 1892519) (lf 8707709954294892953608) (lf 1892519) (lf 1892519)) (node (lf 3211529) (lf 9002902928456405270596) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13745036271621) (lf 3490135) (lf 13745036271621) (lf 13745036271621)) (node (lf 11142328850567594819598) (lf 1117005970372755534) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8043708269824413548682) (lf 1080976068271767616) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194349) (lf 7231871364596804927524) (lf 16175194349) (lf 16175194349))) (node (node (lf 3422740499) (lf 918841536031588368) (lf 3422740499) (lf 3422740499)) (node (lf 103916265447573) (lf 819754091852234776) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116066455) (lf 12819185706) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693423836756623476) (lf 97867675353126) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 10478020867438799962132) (lf 10939269160) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 16644513972) (lf 112155286667304) (lf 16644513972) (lf 16644513972)) (node (lf 23623073824) (lf 129756869156972) (lf 23623073824) (lf 23623073824)) (node (lf 9445872513900345131196) (lf 115460666966066) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1351717) (lf 927848737702264884) (lf 1351717) (lf 1351717)) (node (lf 11806208975238779568160) (lf 837769590141796396) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 136354878750920) (lf 9002956938666584981512) (lf 136354878750920) (lf 136354878750920)) (node (lf 3359007) (lf 9003074065242245660740) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138823) (lf 3506479) (lf 129757136912476) (lf 1138823)) (node (lf 56628540203047) (lf 102265520652346) (lf 56628540203047) (lf 56628540203047)) (node (lf 112713432342661) (lf 981896874993221676) (lf 112713432342661) (lf 112713432342661)) (node (lf 62129722466349) (lf 7231871355800711905300) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1269899) (lf 3342701) (lf 1269899) (lf 1269899)) (node (lf 92484965266054652776169490) (lf 1134986279256260624) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 61028197556295) (lf 122610043125768) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846315699) (lf 7231952429390097743908) (lf 16846315699) (lf 16846315699))) (node (node (lf 99516339626117) (lf 13086752792) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407855638) (lf 918844280247222296) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439131) (lf 1004418177973239864) (lf 121510733439131) (lf 121510733439131)) (node (lf 16711884985) (lf 111061815083046) (lf 16711884985) (lf 16711884985))) (node (node (lf 14832607389) (lf 100066497314860) (lf 14832607389) (lf 14832607389)) (node (lf 9224227824150620029098) (lf 1135006070465789992) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925283) (lf 972867688592605192) (lf 1925283) (lf 1925283)) (node (lf 2056383) (lf 129754720993336) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1122437) (lf 3277117) (lf 1122437) (lf 1122437)) (node (lf 1400875) (lf 109964249595968) (lf 1400875) (lf 1400875)) (node (lf 7896134315035445444742) (lf 918833285130879028) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9298240007368016167116) (lf 8117396136133673811988) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 112160656195722) (lf 3187075) (lf 112160656195722) (lf 112160656195722)) (node (lf 31339638579237) (lf 85764591550488) (lf 31339638579237) (lf 31339638579237)) (node (lf 1089988771729391762) (lf 14966489108) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 139104933028021) (lf 8707745998485074772004) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14429905047) (lf 107212853051420) (lf 14429905047) (lf 14429905047)) (node (lf 9076653868811560468630) (lf 1080949679992406044) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869853) (lf 13153894463) (lf 6241869853) (lf 6241869853)) (node (lf 2072701) (lf 972880885014036522) (lf 2072701) (lf 2072701))) (node (node (lf 1564827) (lf 131954482479148) (lf 1564827) (lf 1564827)) (node (lf 35738221977629) (lf 1080973869248479272) (lf 35738221977629) (lf 35738221977629)) (node (lf 16443613413) (lf 8707628889501600137224) (lf 16443613413) (lf 16443613413)) (node (lf 1056833) (lf 8117477222917199183932) (lf 1056833) (lf 1056833)))) (node (node (node (lf 10134560903) (lf 3424585) (lf 10134560903) (lf 10134560903)) (node (lf 33538124898341) (lf 927853684363739212) (lf 33538124898341) (lf 33538124898341)) (node (lf 1663051) (lf 1080963973643763766) (lf 1663051) (lf 1663051)) (node (lf 16040943823) (lf 134150351650836) (lf 16040943823) (lf 16040943823))) (node (node (lf 1187857) (lf 107212047581200) (lf 1187857) (lf 1187857)) (node (lf 64325524299797) (lf 136347495235608) (lf 64325524299797) (lf 64325524299797)) (node (lf 1761367) (lf 12819136548) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 1098997067341004836) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537361547) (lf 1116999920441557020) (lf 10537361547) (lf 10537361547)) (node (lf 66524279119913) (lf 7379535384781250838556) (lf 66524279119913) (lf 66524279119913)) (node (lf 139103053766861) (lf 1827032) (lf 139103053766861) (lf 139103053766861)) (node (lf 139105067049149) (lf 8117396152626348228658) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 532513) (lf 981880387217866798) (lf 532513) (lf 532513)) (node (lf 103916332548252) (lf 927837185984806956) (lf 103916332548252) (lf 103916332548252)) (node (lf 16577781927) (lf 8117450172732132589576) (lf 16577781927) (lf 16577781927)) (node (lf 3375377) (lf 120959433146436) (lf 3375377) (lf 3375377)))) (node (node (node (lf 40134926082057) (lf 3473755) (lf 40134926082057) (lf 40134926082057)) (node (lf 11745419407) (lf 1080981571400237142) (lf 11745419407) (lf 11745419407)) (node (lf 1679437) (lf 1117024657037197376) (lf 1679437) (lf 1679437)) (node (lf 1974509) (lf 8707610890496253411364) (lf 1974509) (lf 1974509))) (node (node (lf 10403094675) (lf 1080971122617221136) (lf 10403094675) (lf 10403094675)) (node (lf 134702591025301) (lf 1080962874132037656) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061472918) (lf 1062954526829281322) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1693423836756607032) (lf 101166210285606) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 10478164998020239958036) (lf 112161125400616) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 67624059232299) (lf 131948911886376) (lf 67624059232299) (lf 67624059232299)) (node (lf 876645) (lf 1098999268176199772) (lf 876645) (lf 876645)) (node (lf 9445872510601273245884) (lf 972892980178993202) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 55528894308389) (lf 1116999922052169780) (lf 55528894308389) (lf 55528894308389)) (node (lf 11806492703664705568800) (lf 1135007169977434156) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315742795) (lf 9003001974662858768392) (lf 7315742795) (lf 7315742795)) (node (lf 3195173) (lf 120959567364166) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204363) (lf 3277107) (lf 1062968273408983122) (lf 1204363)) (node (lf 100617059360903) (lf 918841538850160698) (lf 100617059360903) (lf 100617059360903)) (node (lf 1026930679425286276) (lf 1135020364117164076) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 110016824881924623630630956) (lf 8707610881700160389140) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11476885643) (lf 3457393) (lf 11476885643) (lf 11476885643)) (node (lf 102816619602099) (lf 79169132494864) (lf 102816619602099) (lf 102816619602099)) (node (lf 999912930287337614) (lf 1004392886789505044) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727597867123) (lf 8707691955289546227748) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 98966046916740) (lf 113262784528408) (lf 98966046916740) (lf 98966046916740)) (node (lf 135802102669491) (lf 981896874993221656) (lf 135802102669491) (lf 135802102669491)) (node (lf 120410684874907) (lf 1062954527768805432) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615675) (lf 134151559610406) (lf 8389615675) (lf 8389615675))) (node (node (lf 221207) (lf 10939269164) (lf 221207) (lf 221207)) (node (lf 1548349) (lf 918834384642424872) (lf 1548349) (lf 1548349)) (node (lf 8929278100447367282850) (lf 6272640657369000624136) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1958111) (lf 9002956965054864048184) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1220741) (lf 3440961) (lf 1220741) (lf 1220741)) (node (lf 32438747488267) (lf 113262784528448) (lf 32438747488267) (lf 32438747488267)) (node (lf 1646665) (lf 9150485879449511854132) (lf 1646665) (lf 1646665)) (node (lf 1135037413930598604) (lf 9002857866071852417044) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 3154255887) (lf 3416479) (lf 3154255887) (lf 3154255887)) (node (lf 64325524299827) (lf 918820090991050776) (lf 64325524299827) (lf 64325524299827)) (node (lf 7852499027) (lf 122610043224084) (lf 7852499027) (lf 7852499027)) (node (lf 9298276040563618513076) (lf 972888581192892452) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 31338296188937) (lf 878301993364799516) (lf 31338296188937) (lf 31338296188937)) (node (lf 31339772813337) (lf 819740897712635932) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725718605901) (lf 118760410701892) (lf 68725718605901) (lf 68725718605901)) (node (lf 68727329366077) (lf 972885283060613162) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1564815) (lf 138551552344108) (lf 1564815) (lf 1564815)) (node (lf 68723839311901) (lf 1080976068271767592) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443547813) (lf 8707664918298619166728) (lf 16443547813) (lf 16443547813)) (node (lf 3162371) (lf 134153036005436) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355835527) (lf 3408207) (lf 13355835527) (lf 13355835527)) (node (lf 1351112876580225060) (lf 1080976071694614604) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 50033081278475) (lf 918836583665762362) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040714415) (lf 990910675210174484) (lf 16040714415) (lf 16040714415))) (node (node (lf 149535729000456) (lf 89619861700624) (lf 149535729000456) (lf 149535729000456)) (node (lf 101716973740197) (lf 102258474057752) (lf 101716973740197) (lf 101716973740197)) (node (lf 12618104419007622332438) (lf 1098983323445657636) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16577880247) (lf 6567806593440074252326) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698111123) (lf 4496654376) (lf 14698111123) (lf 14698111123)) (node (lf 66524816023577) (lf 8043699236229295472668) (lf 66524816023577) (lf 66524816023577)) (node (lf 138553297944780) (lf 16376389748) (lf 138553297944780) (lf 138553297944780)) (node (lf 141304224653533) (lf 8117414167024857743410) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 303139) (lf 1135002774548742190) (lf 303139) (lf 303139)) (node (lf 1564735) (lf 900818886352863276) (lf 1564735) (lf 1564735)) (node (lf 16711999689) (lf 111059801817096) (lf 16711999689) (lf 16711999689)) (node (lf 3293461) (lf 8117513256112264724548) (lf 3293461) (lf 3293461)))) (node (node (node (lf 79791760605869319544422404) (lf 3408225) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 131403384971407) (lf 1135026965952036954) (lf 131403384971407) (lf 131403384971407)) (node (lf 59929625468997) (lf 9298140910026889052236) (lf 59929625468997) (lf 59929625468997)) (node (lf 7852679251) (lf 93469494558756) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161207443) (lf 89620666875928) (lf 14161207443) (lf 14161207443)) (node (lf 134702322458773) (lf 900819985864507416) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564376776) (lf 882810542271004722) (lf 14564376776) (lf 14564376776)) (node (lf 16712130777) (lf 8707691956389057855526) (lf 16712130777) (lf 16712130777))) (node (node (lf 12684861595) (lf 117660831105064) (lf 12684861595) (lf 12684861595)) (node (lf 94905178124558541550600218) (lf 900815587817930792) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106994141370981130044981282) (lf 6567707497755597504520) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1007735) (lf 8707709980683172020280) (lf 1007735) (lf 1007735))) (node (node (lf 88255274414894044026257412) (lf 100066497396790) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 614467) (lf 1135009369000722476) (lf 614467) (lf 614467)) (node (lf 16846266603) (lf 6789140490831622602772) (lf 16846266603) (lf 16846266603)) (node (lf 3326245) (lf 9003002008747719229510) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 155659) (lf 3309867) (lf 134153975529546) (lf 155659)) (node (lf 1026919682161262724) (lf 963877534855512118) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1728707) (lf 119852807749676) (lf 1728707) (lf 1728707)) (node (lf 16846250187) (lf 972867689397911572) (lf 16846250187) (lf 16846250187))) (node (node (lf 109960827576454) (lf 3539297) (lf 109960827576454) (lf 109960827576454)) (node (lf 16107552912) (lf 702640708586242064) (lf 16107552912) (lf 16107552912)) (node (lf 15906480331) (lf 860280996443275272) (lf 15906480331) (lf 15906480331)) (node (lf 16577896691) (lf 7231925407792333471780) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220629) (lf 13086588952) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 1135007169977434136) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1794139) (lf 1098983324385181746) (lf 1794139) (lf 1794139)) (node (lf 141303956283577) (lf 7305793449980110340134) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 121506840682645) (lf 136352529055784) (lf 121506840682645) (lf 121506840682645)) (node (lf 138001394393259) (lf 900818886352863272) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876131) (lf 8707529810309797806088) (lf 1876131) (lf 1876131)) (node (lf 2105591) (lf 8707746009480191049784) (lf 2105591) (lf 2105591)))) (node (node (node (lf 7158066364012550996100) (lf 3424567) (lf 1099008065946943596) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 981886984287633466) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217785703672605851654) (lf 927837185984954414) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139104396091627) (lf 7231925398996240449556) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10537279621) (lf 3309941) (lf 10537279621) (lf 10537279621)) (node (lf 6863008549520194945170) (lf 1134986279256424464) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6107619411) (lf 1004403881905946644) (lf 6107619411) (lf 6107619411)) (node (lf 8121131061) (lf 8707709969688055742500) (lf 8121131061) (lf 8121131061))) (node (node (lf 5838675991) (lf 136352529055768) (lf 5838675991) (lf 5838675991)) (node (lf 135801968418983) (lf 1117024657037197336) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675162) (lf 1004418178241675324) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980598971) (lf 97867943788586) (lf 16980598971) (lf 16980598971))) (node (node (lf 1319067) (lf 112161125400620) (lf 1319067) (lf 1319067)) (node (lf 33539064504365) (lf 109955995140136) (lf 33539064504365) (lf 33539064504365)) (node (lf 7852564549) (lf 8707610875103090622472) (lf 7852564549) (lf 7852564549)) (node (lf 1056893) (lf 107764756545596) (lf 1056893) (lf 1056893)))) (node (node (node (lf 13221798021) (lf 3178821) (lf 13221798021) (lf 13221798021)) (node (lf 102816082649227) (lf 131954482479168) (lf 102816082649227) (lf 102816082649227)) (node (lf 14564270279) (lf 9150512901047276126260) (lf 14564270279) (lf 14564270279)) (node (lf 7584211023) (lf 9002893894868871446548) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745239183) (lf 3506559) (lf 11745239183) (lf 11745239183)) (node (lf 33538930286613) (lf 100059182333976) (lf 33538930286613) (lf 33538930286613)) (node (lf 7852499013) (lf 1004400584444756004) (lf 7852499013) (lf 7852499013)) (node (lf 2023543) (lf 129753378816036) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 918841536836894748) (lf 1269787) (lf 1269787)) (node (lf 31339772715033) (lf 7600842270470639566876) (lf 31339772715033) (lf 31339772715033)) (node (lf 8389369933) (lf 1098986074036666436) (lf 8389369933) (lf 8389369933)) (node (lf 114852675792889672121417788) (lf 134151828045866) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 4362346525) (lf 95668450885678) (lf 4362346525) (lf 4362346525)) (node (lf 95507501207548606221221916) (lf 1117024657037197352) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1958119) (lf 8707691939896383438856) (lf 1958119) (lf 1958119)) (node (lf 3293443) (lf 1098997068951617596) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1122313) (lf 3359063) (lf 1122313) (lf 1122313)) (node (lf 61026049810471) (lf 981897979403911246) (lf 61026049810471) (lf 61026049810471)) (node (lf 129207314784459) (lf 1080973869248479296) (lf 129207314784459) (lf 129207314784459)) (node (lf 1657395039200723052) (lf 6567788577942053109796) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1319057) (lf 89619861864464) (lf 1319057) (lf 1319057)) (node (lf 134702322573477) (lf 136347495268376) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311441649815) (lf 882810541734133802) (lf 119311441649815) (lf 119311441649815)) (node (lf 2039929) (lf 972870989140803622) (lf 2039929) (lf 2039929))) (node (node (lf 1286173) (lf 107214597963816) (lf 1286173) (lf 1286173)) (node (lf 136351858475188) (lf 102258474057768) (lf 136351858475188) (lf 136351858475188)) (node (lf 1827031) (lf 1098993770618060882) (lf 1827031) (lf 1827031)) (node (lf 139104664395965) (lf 9002893911361545863218) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1368227) (lf 107214463828020) (lf 1368227) (lf 1368227)) (node (lf 1564859) (lf 1080962874132037676) (lf 1564859) (lf 1564859)) (node (lf 1117024664420122824) (lf 134149546344456) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3391773) (lf 1098997069488488516) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204357) (lf 3359023) (lf 14765719644) (lf 1204357)) (node (lf 56628003282983) (lf 1116999922186387510) (lf 56628003282983) (lf 56628003282983)) (node (lf 5167947781) (lf 927851479636181036) (lf 5167947781) (lf 5167947781)) (node (lf 1941613) (lf 6272640663966070390804) (lf 1941613) (lf 1941613))) (node (node (lf 2885902347) (lf 3178861) (lf 2885902347) (lf 2885902347)) (node (lf 1466419) (lf 79169132363792) (lf 1466419) (lf 1466419)) (node (lf 15906611405) (lf 1004410478170505224) (lf 15906611405) (lf 15906611405)) (node (lf 16577880275) (lf 8707664933691781955620) (lf 16577880275) (lf 16577880275))) (node (node (lf 3557007381) (lf 102265520603160) (lf 3557007381) (lf 3557007381)) (node (lf 65424767508531) (lf 131948912050200) (lf 65424767508531) (lf 65424767508531)) (node (lf 12765696388745191374874) (lf 1004410481391730744) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 17249018073) (lf 9002893904764476096550) (lf 17249018073) (lf 17249018073))) (node (node (lf 12684861589) (lf 95662008287276) (lf 12684861589) (lf 12684861589)) (node (lf 138001260109979) (lf 981883680853491752) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892515) (lf 6789140484234552836104) (lf 1892515) (lf 1892515)) (node (lf 2056439) (lf 115461069619256) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2483200005) (lf 3473723) (lf 2483200005) (lf 2483200005)) (node (lf 31338833174537) (lf 1116999922454822970) (lf 31338833174537) (lf 31338833174537)) (node (lf 113812943986823) (lf 9150422829054728552500) (lf 113812943986823) (lf 113812943986823)) (node (lf 132507057823949) (lf 101165002326036) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 85771571773572) (lf 3449251) (lf 85771571773572) (lf 85771571773572)) (node (lf 8929061901273685835922) (lf 9150395787665754980368) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 133605092909203) (lf 891817739512496148) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905641320629) (lf 7748515306650433257508) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14429642899) (lf 107212853018652) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361651925158) (lf 85766202261532) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761947) (lf 1004411581708681284) (lf 761947) (lf 761947)) (node (lf 16846250171) (lf 972878685990748202) (lf 16846250171) (lf 16846250171))) (node (node (lf 1826977) (lf 119857706909740) (lf 1826977) (lf 1826977)) (node (lf 68723570860077) (lf 138546787123240) (lf 68723570860077) (lf 68723570860077)) (node (lf 2007269) (lf 93467615510536) (lf 2007269) (lf 2007269)) (node (lf 8658034753) (lf 108864268189756) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4764803079) (lf 3293509) (lf 4764803079) (lf 4764803079)) (node (lf 1053937981793255562) (lf 963880284506996808) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 13490495625) (lf 9298276004821570879540) (lf 13490495625) (lf 13490495625)) (node (lf 16175194343) (lf 14496727060) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706439) (lf 102265520676922) (lf 13892706439) (lf 13892706439)) (node (lf 64325255864341) (lf 112155286634520) (lf 64325255864341) (lf 64325255864341)) (node (lf 1531287651155066948) (lf 1004406082002976804) (lf 1531287651155066948) (lf 1531287651155066948)) (node (lf 8121147447) (lf 9002956954059747770404) (lf 8121147447) (lf 8121147447))) (node (node (lf 6107389979) (lf 981874339434151964) (lf 6107389979) (lf 6107389979)) (node (lf 35737953542169) (lf 9150395794262824747036) (lf 35737953542169) (lf 35737953542169)) (node (lf 6241755165) (lf 1098989372571549770) (lf 6241755165) (lf 6241755165)) (node (lf 139105067245757) (lf 7231952437086679138354) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 270361) (lf 918841538044854318) (lf 270361) (lf 270361)) (node (lf 139100906021045) (lf 837765192095219756) (lf 139100906021045) (lf 139100906021045)) (node (lf 16040911047) (lf 107761266884616) (lf 16040911047) (lf 16040911047)) (node (lf 3227913) (lf 111063828348996) (lf 3227913) (lf 3227913)))) (node (node (node (lf 22541666230281) (lf 3359067) (lf 22541666230281) (lf 22541666230281)) (node (lf 11745452199) (lf 1135020366734786638) (lf 11745452199) (lf 11745452199)) (node (lf 8634004080183119200394) (lf 1117004865827602496) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194349) (lf 7305658340891777351716) (lf 16175194349) (lf 16175194349))) (node (node (lf 3422773267) (lf 927848735286345744) (lf 3422773267) (lf 3422773267)) (node (lf 134702859493557) (lf 98960341893144) (lf 134702859493557) (lf 134702859493557)) (node (lf 9076798002144061571270) (lf 945860936517435434) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13872528070710259515448) (lf 8707664934791293583398) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10478164982626875818004) (lf 13086752808) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1531963) (lf 113254932512808) (lf 1531963) (lf 1531963)) (node (lf 193522637176864) (lf 134154915668084) (lf 193522637176864) (lf 193522637176864)) (node (lf 9445872513900345000124) (lf 14496972850) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 29140078370853) (lf 1080962877555081268) (lf 29140078370853) (lf 29140078370853)) (node (lf 11806492703664705601592) (lf 100059853537324) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 136355549855944) (lf 990910674404868104) (lf 136355549855944) (lf 136355549855944)) (node (lf 3490079) (lf 111063962566726) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204359) (lf 3522863) (lf 134155183489116) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 107214866481210) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1026932878649893058) (lf 1080976068271767596) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 68726792429613) (lf 91269397528596) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1400971) (lf 3285391) (lf 1400971) (lf 1400971)) (node (lf 92487031319406406334308386) (lf 79167790317584) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1504262753983479822) (lf 1062954524547579912) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 16309182643) (lf 101166076067876) (lf 16309182643) (lf 16309182643))) (node (node (lf 810733704834072708) (lf 109964249595928) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 93696104730989123407757334) (lf 1117002666804314136) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139083) (lf 118760075100216) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445854497302812229816) (lf 115459861659686) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8117414157133615939732) (lf 107214597963820) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9224227824150620029082) (lf 837769590141796392) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990851) (lf 8117306057544056471560) (lf 1990851) (lf 1990851)) (node (lf 2023663) (lf 134152767569976) (lf 2023663) (lf 2023663)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 10000343173) (lf 10000343173)) (node (lf 32438747504683) (lf 112161125400640) (lf 32438747504683) (lf 32438747504683)) (node (lf 8486430125394151096454) (lf 1080962874132135988) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1135039063399416036) (lf 9002839851673342902292) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 112160656146564) (lf 3219847) (lf 112160656146564) (lf 112160656146564)) (node (lf 64325255864371) (lf 85764859985944) (lf 64325255864371) (lf 64325255864371)) (node (lf 1089990970752647314) (lf 945860935041040404) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136905641205941) (lf 9002893903664964468772) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 963870385950048390) (lf 783715955829489692) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1515577) (lf 1116978477548240924) (lf 1515577) (lf 1515577)) (node (lf 6241869901) (lf 14966882372) (lf 6241869901) (lf 6241869901)) (node (lf 68727732019261) (lf 8117414162626811232298) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1826971) (lf 136350381572140) (lf 1826971) (lf 1826971)) (node (lf 68723839311925) (lf 1117002666804314152) (lf 68723839311925) (lf 68723839311925)) (node (lf 15906676933) (lf 9002776794681489833992) (lf 15906676933) (lf 15906676933)) (node (lf 17249050873) (lf 14497054780) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11208302727) (lf 3457353) (lf 11208302727) (lf 11208302727)) (node (lf 59926403964965) (lf 927853686511222860) (lf 59926403964965) (lf 59926403964965)) (node (lf 50033081294923) (lf 1116992771199598646) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943791) (lf 972892978165727252) (lf 16040943791) (lf 16040943791))) (node (node (lf 149534722342920) (lf 878287698908119056) (lf 149534722342920) (lf 149534722342920)) (node (lf 64324987297813) (lf 138546786926616) (lf 64324987297813) (lf 64324987297813)) (node (lf 1540278906820018198) (lf 945860936114782244) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 16712130775) (lf 8707854084876131860516) (lf 16712130775) (lf 16712130775))) (node (node (lf 12550643867) (lf 1134996726765027356) (lf 12550643867) (lf 12550643867)) (node (lf 66524279119897) (lf 900805692213428252) (lf 66524279119897) (lf 66524279119897)) (node (lf 121510733389981) (lf 14967079004) (lf 121510733389981) (lf 121510733389981)) (node (lf 141304224719085) (lf 8707691962986127622194) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10805813393) (lf 981891932828155950) (lf 10805813393) (lf 10805813393)) (node (lf 138551150198964) (lf 819754091852234796) (lf 138551150198964) (lf 138551150198964)) (node (lf 15503777959) (lf 8707745983091911983112) (lf 15503777959) (lf 15503777959)) (node (lf 3457297) (lf 129755526299716) (lf 3457297) (lf 3457297)))) (node (node (node (lf 79790579942186610048679940) (lf 3490139) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16040452263) (lf 1135024766928781398) (lf 16040452263) (lf 16040452263)) (node (lf 51132458688581) (lf 1135039055815114816) (lf 51132458688581) (lf 51132458688581)) (node (lf 17248952557) (lf 9002758795676143108132) (lf 17248952557) (lf 17248952557))) (node (node (lf 12013707411) (lf 1116999919636250640) (lf 12013707411) (lf 12013707411)) (node (lf 103915996881045) (lf 1116991671687872536) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798001593970114710) (lf 1098983323848310826) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130805) (lf 7748461264554416341030) (lf 16712130805) (lf 16712130805))) (node (node (lf 10537361557) (lf 113260637044776) (lf 10537361557) (lf 10537361557)) (node (lf 32439015923739) (lf 136347495268392) (lf 32439015923739) (lf 32439015923739)) (node (lf 876647) (lf 1099008064269221996) (lf 876647) (lf 876647)) (node (lf 1056891) (lf 990910677223440434) (lf 1056891) (lf 1056891))) (node (node (lf 88255274414894044227608610) (lf 1135014320561684532) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1597507) (lf 102258876825644) (lf 1597507) (lf 1597507)) (node (lf 7315742763) (lf 9003074032256896827400) (lf 7315742763) (lf 7315742763)) (node (lf 3227941) (lf 129755660517446) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335435) (lf 3309875) (lf 1098997070428012626) (lf 1335435)) (node (lf 127005875364007) (lf 927843788759089210) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026932878448541828) (lf 1135043453861691436) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 110016382146554406048989228) (lf 9002758786880050085908) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13624500363) (lf 3482023) (lf 13624500363) (lf 13624500363)) (node (lf 100617462112403) (lf 1116971880478474256) (lf 100617462112403) (lf 100617462112403)) (node (lf 1071978770998050958) (lf 860280997248581652) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8121131123) (lf 9002839860469435924516) (lf 8121131123) (lf 8121131123))) (node (node (lf 810733704834072708) (lf 117658683621400) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107859607) (lf 1080976068271767576) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003407855771) (lf 1099000916973879352) (lf 138003407855771) (lf 138003407855771)) (node (lf 8255135803) (lf 9002956955159259398182) (lf 8255135803) (lf 8255135803))) (node (node (lf 221199) (lf 4496818220) (lf 221199) (lf 221199)) (node (lf 35738222026805) (lf 1116992771199516712) (lf 35738222026805) (lf 35738222026805)) (node (lf 1876069) (lf 6789149491433807593480) (lf 1876069) (lf 1876069)) (node (lf 1958079) (lf 1062968271664152632) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1351813) (lf 3473729) (lf 1351813) (lf 1351813)) (node (lf 58827831894059) (lf 117660831105088) (lf 58827831894059) (lf 58827831894059)) (node (lf 40136939708425) (lf 9298059832039456702516) (lf 40136939708425) (lf 40136939708425)) (node (lf 1135039063399366860) (lf 107762072190996) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 5301739535) (lf 3506557) (lf 5301739535) (lf 5301739535)) (node (lf 29140480991253) (lf 1080949679992307736) (lf 29140480991253) (lf 29140480991253)) (node (lf 6241804309) (lf 990896931314827284) (lf 6241804309) (lf 6241804309)) (node (lf 1135043461982863540) (lf 8117477209723059650596) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10330320810210796666888) (lf 837759151358033948) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 66524279136309) (lf 837755296490553372) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718605853) (lf 122610043617348) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329235005) (lf 108863060230186) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1826959) (lf 810743601377476654) (lf 1826959) (lf 1826959)) (node (lf 33538661785629) (lf 1117004865827602472) (lf 33538661785629) (lf 33538661785629)) (node (lf 15369543845) (lf 9002812823478508863496) (lf 15369543845) (lf 15369543845)) (node (lf 3187075) (lf 972892980850081852) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208417415) (lf 3440975) (lf 11208417415) (lf 11208417415)) (node (lf 1351139265865949226) (lf 1080976073842098252) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 99740291233316286277107722) (lf 1135009369000771642) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8855513644349823500462) (lf 1062968269248233492) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1187983) (lf 878297594512916496) (lf 1187983) (lf 1187983)) (node (lf 101716973740181) (lf 4295327768) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748167) (lf 1099000915631702052) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781975) (lf 6789167522324991524902) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550627467) (lf 13086588968) (lf 12550627467) (lf 12550627467)) (node (lf 66524279021593) (lf 9298140883638609985564) (lf 66524279021593) (lf 66524279021593)) (node (lf 121510666272924) (lf 118761350226002) (lf 121510666272924) (lf 121510666272924)) (node (lf 141304224653501) (lf 9002857882564526833714) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 319523) (lf 1135014320159031342) (lf 319523) (lf 319523)) (node (lf 532543) (lf 918833285130780716) (lf 532543) (lf 532543)) (node (lf 16712081637) (lf 115457848393736) (lf 16712081637) (lf 16712081637)) (node (lf 3424537) (lf 8707809066472044118084) (lf 3424537) (lf 3424537)))) (node (node (node (lf 79174032212100) (lf 3440993) (lf 79174032212100) (lf 79174032212100)) (node (lf 8781505959233624260750) (lf 1117024662070427760) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121509793849541) (lf 9298140911126400680014) (lf 121509793849541) (lf 121509793849541)) (node (lf 7852679219) (lf 972870989006585892) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013756563) (lf 107212852920344) (lf 12013756563) (lf 12013756563)) (node (lf 6936804533563976614036) (lf 918834384642424856) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16644776150) (lf 1004410480989077554) (lf 16644776150) (lf 16644776150)) (node (lf 16712130745) (lf 103365233573926) (lf 16712130745) (lf 16712130745))) (node (node (lf 14832345243) (lf 119857706909736) (lf 14832345243) (lf 14832345243)) (node (lf 103916399648939) (lf 918829986595848232) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892581) (lf 7231790284410349322248) (lf 1892581) (lf 1892581)) (node (lf 1007727) (lf 9002857885863061717048) (lf 1007727) (lf 1007727))) (node (node (lf 98967120789636) (lf 107214598045750) (lf 98967120789636) (lf 98967120789636)) (node (lf 680003) (lf 109955995140140) (lf 680003) (lf 680003)) (node (lf 15906726091) (lf 6936714443421567451156) (lf 15906726091) (lf 15906726091)) (node (lf 3162407) (lf 115462277578826) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375405) (lf 14497235026) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 981884785264377910) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 131948912050220) (lf 1613893) (lf 1613893)) (node (lf 16846250155) (lf 8117306064141126238228) (lf 16846250155) (lf 16846250155))) (node (node (lf 109960827576452) (lf 3162467) (lf 109960827576452) (lf 109960827576452)) (node (lf 16107552912) (lf 79167521751056) (lf 16107552912) (lf 16107552912)) (node (lf 130306960629957) (lf 860288693024784392) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846332147) (lf 97867541135396) (lf 16846332147) (lf 16846332147))) (node (node (lf 3556941843) (lf 107214463729688) (lf 3556941843) (lf 3556941843)) (node (lf 9002857885867424645268) (lf 918836583665713176) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 51133398278219) (lf 1099000916571226162) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712114393) (lf 107763280150566) (lf 16712114393) (lf 16712114393))) (node (node (lf 12684894365) (lf 138549404860456) (lf 12684894365) (lf 12684894365)) (node (lf 138001394393243) (lf 918833285130780712) (lf 138001394393243) (lf 138001394393243)) (node (lf 1925351) (lf 9002677715489687502856) (lf 1925351) (lf 1925351)) (node (lf 2105583) (lf 9002893914660080746552) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1409359877) (lf 3506487) (lf 9003074078436385194076) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 981891933633462330) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821732469624815622) (lf 6863008549512073887796) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132507057873101) (lf 97866467393556) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13758505093) (lf 3252619) (lf 13758505093) (lf 13758505093)) (node (lf 8929061901273753084066) (lf 6715425569931664982032) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 63228026183699) (lf 1004406080929234964) (lf 63228026183699) (lf 63228026183699)) (node (lf 8389566517) (lf 9002857874867945439268) (lf 8389566517) (lf 8389566517))) (node (node (lf 5838659603) (lf 138549404860440) (lf 5838659603) (lf 5838659603)) (node (lf 135801968418967) (lf 1135039055815114776) (lf 135801968418967) (lf 135801968418967)) (node (lf 9224371956933029609626) (lf 122610043551804) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315739) (lf 6936804527508742930474) (lf 16846315739) (lf 16846315739))) (node (node (lf 1319063) (lf 112163272884268) (lf 1319063) (lf 1319063)) (node (lf 33539064504349) (lf 112155286831144) (lf 33539064504349) (lf 33539064504349)) (node (lf 7852564517) (lf 6789167505832317108232) (lf 7852564517) (lf 7852564517)) (node (lf 8658067521) (lf 972885284268572732) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1105927) (lf 3195205) (lf 1105927) (lf 1105927)) (node (lf 129205167055019) (lf 136352529055808) (lf 129205167055019) (lf 129205167055019)) (node (lf 119310502125705) (lf 9150548929844295155764) (lf 119310502125705) (lf 119310502125705)) (node (lf 7584210991) (lf 8117459186528457113620) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892722831) (lf 3539327) (lf 13892722831) (lf 13892722831)) (node (lf 64325524332597) (lf 102258474024984) (lf 64325524332597) (lf 64325524332597)) (node (lf 6241689621) (lf 860288694903832612) (lf 6241689621) (lf 6241689621)) (node (lf 8121147507) (lf 134151425392676) (lf 8121147507) (lf 8121147507))) (node (node (lf 3959660571) (lf 927831143905607708) (lf 3959660571) (lf 3959660571)) (node (lf 66524279136297) (lf 6862999529118679597084) (lf 66524279136297) (lf 66524279136297)) (node (lf 6241755165) (lf 1099000917779185732) (lf 6241755165) (lf 6241755165)) (node (lf 114852675792886373586534460) (lf 1062968270724628522) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270365) (lf 107214061174830) (lf 270365) (lf 270365)) (node (lf 95509714830349899919687724) (lf 1135039055815114792) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 2023655) (lf 103363220307976) (lf 2023655) (lf 2023655)) (node (lf 3482023) (lf 8707854098070271393852) (lf 3482023) (lf 3482023)))) (node (node (node (lf 22541666164743) (lf 3408215) (lf 22541666164743) (lf 22541666164743)) (node (lf 11142328850567594852390) (lf 981897981551394894) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 129207314800843) (lf 1117002666804314176) (lf 129207314800843) (lf 129207314800843)) (node (lf 202318730371182) (lf 6789149506826970382372) (lf 202318730371182) (lf 202318730371182))) (node (node (lf 10805715081) (lf 107212047908880) (lf 10805715081) (lf 10805715081)) (node (lf 134702322573461) (lf 138546786959384) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804250415255) (lf 1004410480452206634) (lf 135804250415255) (lf 135804250415255)) (node (lf 66528440393785) (lf 9002776811174164250662) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 33537319477269) (lf 102265520603176) (lf 33537319477269) (lf 33537319477269)) (node (lf 136351858475188) (lf 4295327784) (lf 136351858475188) (lf 136351858475188)) (node (lf 1827023) (lf 1099000918718709842) (lf 1827023) (lf 1827023)) (node (lf 139104127525053) (lf 111062620389426) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1400995) (lf 900827139937992756) (lf 1400995) (lf 1400995)) (node (lf 1564855) (lf 1116991671687872556) (lf 1564855) (lf 1564855)) (node (lf 136355549855972) (lf 8117513223126915891208) (lf 136355549855972) (lf 136355549855972)) (node (lf 3490077) (lf 8707854102468317904964) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335429) (lf 3408175) (lf 15839461484) (lf 1335429)) (node (lf 56628540153895) (lf 1135007172595253302) (lf 56628540153895) (lf 56628540153895)) (node (lf 97926681079912863791333380) (lf 1117002666804314156) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68727060930637) (lf 6567788569145960087572) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5033517067) (lf 3244397) (lf 5033517067) (lf 5033517067)) (node (lf 32439284441139) (lf 918813493921251344) (lf 32439284441139) (lf 32439284441139)) (node (lf 1062970472097464516) (lf 945860934235734024) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16577880243) (lf 9002812838871671652388) (lf 16577880243) (lf 16577880243))) (node (node (lf 83417800140907063963435012) (lf 107214866432024) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 30239992635415) (lf 136347495432216) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765696388745191309338) (lf 909832140437930040) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 17249018041) (lf 108862791794726) (lf 17249018041) (lf 17249018041))) (node (node (lf 14832345237) (lf 98966985670700) (lf 14832345237) (lf 14832345237)) (node (lf 138001260044443) (lf 1080962874132037672) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990891) (lf 6936714436824497684488) (lf 1990891) (lf 1990891)) (node (lf 2056431) (lf 14497022008) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630683653) (lf 3506491) (lf 4630683653) (lf 4630683653)) (node (lf 31338833158153) (lf 1135009371618508858) (lf 31338833158153) (lf 31338833158153)) (node (lf 118210990497927) (lf 9297996781644673400884) (lf 118210990497927) (lf 118210990497927)) (node (lf 139104396091597) (lf 7748461254658811691028) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 918820095555354756) (lf 3506553) (lf 918820095555354756) (lf 918820095555354756)) (node (lf 1482805) (lf 1116971880478670864) (lf 1482805) (lf 1482805)) (node (lf 1089990970954113218) (lf 909832138022010900) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139104664576181) (lf 972885282657959972) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12282159239) (lf 89620667007004) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651925142) (lf 900805692213231644) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241869901) (lf 909834889686761540) (lf 6241869901) (lf 6241869901)) (node (lf 16846119099) (lf 8707691958588081111082) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269911) (lf 119859854393388) (lf 1269911) (lf 1269911)) (node (lf 68723570860061) (lf 918844280247222312) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876165) (lf 972870987127537672) (lf 1876165) (lf 1876165)) (node (lf 1056881) (lf 111063291478076) (lf 1056881) (lf 1056881)))) (node (node (node (lf 4765048839) (lf 3342661) (lf 4765048839) (lf 4765048839)) (node (lf 1053944578863022218) (lf 981894683016511560) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14564270217) (lf 900819985864589366) (lf 14564270217) (lf 14564270217)) (node (lf 16175194319) (lf 120956211920916) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892968591) (lf 10939293760) (lf 13892968591) (lf 13892968591)) (node (lf 33538661720085) (lf 119852807553048) (lf 33538661720085) (lf 33538661720085)) (node (lf 1531287651155066900) (lf 882810541331480612) (lf 1531287651155066900) (lf 1531287651155066900)) (node (lf 7986667575) (lf 990910676283916324) (lf 7986667575) (lf 7986667575))) (node (node (lf 85232590957988797898440714) (lf 981891931620196380) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 66524816023605) (lf 9297969746852769595420) (lf 66524816023605) (lf 66524816023605)) (node (lf 8389369885) (lf 14966997074) (lf 8389369885) (lf 8389369885)) (node (lf 139105067180253) (lf 101167015591986) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 4362346513) (lf 927848737299611694) (lf 4362346513) (lf 4362346513)) (node (lf 139100906021021) (lf 95661806960684) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040911015) (lf 7748515291257270468616) (lf 16040911015) (lf 16040911015)) (node (lf 3293449) (lf 115461874925636) (lf 3293449) (lf 3293449)))) (node (node (node (lf 40133852274697) (lf 3391835) (lf 40133852274697) (lf 40133852274697)) (node (lf 11745452175) (lf 1135020368882270286) (lf 11745452175) (lf 11745452175)) (node (lf 8634058123378647646346) (lf 1135019264605519936) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1974511) (lf 91270471270436) (lf 1974511) (lf 1974511))) (node (node (lf 5570453523) (lf 963877532305375248) (lf 5570453523) (lf 5570453523)) (node (lf 101716973625493) (lf 900818886352863256) (lf 101716973625493) (lf 101716973625493)) (node (lf 8191327264458147414166) (lf 118760074985514) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1693419988264583224) (lf 9002812839971183280166) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 85837127663781805736280084) (lf 109962102112296) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 33539064487979) (lf 117653515894824) (lf 33539064487979) (lf 33539064487979)) (node (lf 193522637176864) (lf 134155385634932) (lf 193522637176864) (lf 193522637176864)) (node (lf 9445872513899808129212) (lf 129754318340146) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 24741763391493) (lf 1080971125033140276) (lf 24741763391493) (lf 24741763391493)) (node (lf 96718788228421268288241696) (lf 900819985864507436) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136355549839560) (lf 1062968268442927112) (lf 136355549839560) (lf 136355549839560)) (node (lf 3522847) (lf 115462009143366) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335431) (lf 3162419) (lf 134156257230956) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 900827140340645946) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 918844288368394372) (lf 1117004865827602476) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 68726792233005) (lf 7748380189865518874644) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1663115) (lf 3375473) (lf 1663115) (lf 1663115)) (node (lf 92487031301390908245950482) (lf 810727101253877776) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1504262753983447054) (lf 1099000913752653832) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 9224480056519836713138) (lf 972878685588095012) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 85771907383428) (lf 112161125400600) (lf 85771907383428) (lf 85771907383428)) (node (lf 101717107957927) (lf 1135017065582231576) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733373595) (lf 122610043519032) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056315) (lf 14496874534) (lf 2056315) (lf 2056315))) (node (node (lf 270359) (lf 102265520603180) (lf 270359) (lf 270359)) (node (lf 9224227824150619963546) (lf 100059853537320) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990819) (lf 8707601867903835865096) (lf 1990819) (lf 1990819)) (node (lf 2023647) (lf 8117513249515194957880) (lf 2023647) (lf 2023647)))) (node (node (node (lf 11074084997) (lf 3375425) (lf 11074084997) (lf 11074084997)) (node (lf 25841543503883) (lf 112163272884288) (lf 25841543503883) (lf 25841543503883)) (node (lf 8486466154191170060422) (lf 1116991671687970868) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080994218402152652) (lf 103364025614356) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 112160656195716) (lf 3375485) (lf 112160656195716) (lf 112160656195716)) (node (lf 33538661834789) (lf 810733698323546136) (lf 33538661834789) (lf 33538661834789)) (node (lf 8929206034056095482002) (lf 1004418175557320724) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104664461493) (lf 108862657576996) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 31337759301641) (lf 878297595318222876) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953558581) (lf 1134992876326158364) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389369947) (lf 945863686705791044) (lf 8389369947) (lf 8389369947)) (node (lf 70926889492541) (lf 8707709972986590625834) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1237135) (lf 136352529055788) (lf 1237135) (lf 1237135)) (node (lf 35738221912093) (lf 927853678659469352) (lf 35738221912093) (lf 35738221912093)) (node (lf 15906676901) (lf 97865662087176) (lf 15906676901) (lf 15906676901)) (node (lf 17249050865) (lf 120958896275516) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13355786375) (lf 3162443) (lf 13355786375) (lf 13355786375)) (node (lf 59927477723179) (lf 963882483530252364) (lf 59927477723179) (lf 59927477723179)) (node (lf 43435877294091) (lf 1135007169977516086) (lf 43435877294091) (lf 43435877294091)) (node (lf 16040911055) (lf 8117513229723985657876) (lf 16040911055) (lf 16040911055))) (node (node (lf 149535729000462) (lf 89619861667856) (lf 149535729000462) (lf 149535729000462)) (node (lf 93091568025198314593222676) (lf 98959536521240) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1540295949585891350) (lf 1004418176631062564) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 16712130743) (lf 9003001990056021557284) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698127515) (lf 1135014318951071772) (lf 14698127515) (lf 14698127515)) (node (lf 35737953443865) (lf 918820090991345692) (lf 35737953443865) (lf 35737953443865)) (node (lf 139103053766813) (lf 15839256684) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224719069) (lf 9002839868166017318962) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10805805200) (lf 1080971124630487086) (lf 10805805200) (lf 10805805200)) (node (lf 138551150198940) (lf 837768490630152236) (lf 138551150198940) (lf 138551150198940)) (node (lf 16712081639) (lf 9002893888271801679880) (lf 16712081639) (lf 16712081639)) (node (lf 3490065) (lf 134153572876356) (lf 3490065) (lf 3490065)))) (node (node (node (lf 79791760533807327459983364) (lf 3318163) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040452239) (lf 1080983770423492698) (lf 16040452239) (lf 16040452239)) (node (lf 59928551710789) (lf 1135043453861691456) (lf 59928551710789) (lf 59928551710789)) (node (lf 2105585) (lf 6789167521225479897124) (lf 2105585) (lf 2105585))) (node (node (lf 14161191059) (lf 1134996725959720976) (lf 14161191059) (lf 14161191059)) (node (lf 134702859460773) (lf 1135006070465789976) (lf 134702859460773) (lf 134702859460773)) (node (lf 136903762043081) (lf 1004403883919212594) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905775554777) (lf 972878685722312742) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 103914386186389) (lf 113262784528424) (lf 103914386186389) (lf 103914386186389)) (node (lf 67623924949035) (lf 138546786959400) (lf 67623924949035) (lf 67623924949035)) (node (lf 942183) (lf 6051198663690790535176) (lf 942183) (lf 942183)) (node (lf 1056887) (lf 103366441533496) (lf 1056887) (lf 1056887))) (node (node (lf 88255274378863047984037892) (lf 837769597188259894) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 565315) (lf 900822184887795756) (lf 565315) (lf 565315)) (node (lf 7181262891) (lf 6125057704176870785044) (lf 7181262891) (lf 7181262891)) (node (lf 3260709) (lf 134153707094086) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597579) (lf 3326259) (lf 8707854110164899299410) (lf 1597579)) (node (lf 819750800901554310) (lf 927848738104918074) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1630279) (lf 6862999539014284247086) (lf 1630279) (lf 1630279)) (node (lf 110016824881924623630434348) (lf 93468420816916) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 10537279627) (lf 3506545) (lf 10537279627) (lf 10537279627)) (node (lf 133602945179827) (lf 810727101253910544) (lf 133602945179827) (lf 133602945179827)) (node (lf 1071978770998018190) (lf 860285395295158292) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8389599349) (lf 103365099356196) (lf 8389599349) (lf 8389599349))) (node (node (lf 98966516703364) (lf 117660831105048) (lf 98966516703364) (lf 98966516703364)) (node (lf 135802102669479) (lf 1117004865827602456) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003407790235) (lf 882810542942093372) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599027) (lf 1062968270456193062) (lf 16980599027) (lf 16980599027))) (node (node (lf 188431) (lf 13086752812) (lf 188431) (lf 188431)) (node (lf 35738222026797) (lf 1135007169977434152) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852630117) (lf 6936723444023752441864) (lf 7852630117) (lf 7852630117)) (node (lf 9445859000902036996286) (lf 1098997068683182136) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1613957) (lf 3506497) (lf 1613957) (lf 1613957)) (node (lf 90068884532267570048622626) (lf 119857706909760) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 180324806475784) (lf 7896125296833490157620) (lf 180324806475784) (lf 180324806475784)) (node (lf 1957999) (lf 7748515297854340235284) (lf 1957999) (lf 1957999))) (node (node (lf 5301985295) (lf 3539325) (lf 5301985295) (lf 5301985295)) (node (lf 64324987412517) (lf 1134992876326060056) (lf 64324987412517) (lf 64324987412517)) (node (lf 7852417093) (lf 1062954525352886292) (lf 7852417093) (lf 7852417093)) (node (lf 1117027414004498612) (lf 115459727441956) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10330428900450345598996) (lf 878304192388087836) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35737953558569) (lf 85766202294300) (lf 35737953558569) (lf 35737953558569)) (node (lf 761933) (lf 990899682979577924) (lf 761933) (lf 761933)) (node (lf 68726792364093) (lf 14496907306) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8191210140627507527822) (lf 878300895061114926) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 68723570810925) (lf 1135019264605519912) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892455) (lf 7231952413996934955016) (lf 1892455) (lf 1892455)) (node (lf 3252619) (lf 9002956967253887303740) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355901063) (lf 3457359) (lf 13355901063) (lf 13355901063)) (node (lf 1351139265865949220) (lf 1117004870861127756) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 99740291233317385788735498) (lf 9298059835337991585850) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974385) (lf 1098997066267262996) (lf 1974385) (lf 1974385))) (node (node (lf 9731956873) (lf 878300893047848976) (lf 9731956873) (lf 9731956873)) (node (lf 134702591025331) (lf 109955994976280) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804250415315) (lf 12819152934) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577781943) (lf 6936741474914936373286) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698111115) (lf 107214061027368) (lf 14698111115) (lf 14698111115)) (node (lf 136901614297269) (lf 95660598984744) (lf 136901614297269) (lf 136901614297269)) (node (lf 138553297944732) (lf 122610043732050) (lf 138553297944732) (lf 138553297944732)) (node (lf 141304224522429) (lf 107764085456946) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 352291) (lf 819754099167117364) (lf 352291) (lf 352291)) (node (lf 516155) (lf 927840484519739436) (lf 516155) (lf 516155)) (node (lf 16175112393) (lf 14496628744) (lf 16175112393) (lf 16175112393)) (node (lf 3490073) (lf 9002956971651933814852) (lf 3490073) (lf 3490073)))) (node (node (node (lf 900799099506311300) (lf 3473761) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16174669969) (lf 1135039058432458864) (lf 16174669969) (lf 16174669969)) (node (lf 13758980293) (lf 860268901815189512) (lf 13758980293) (lf 13758980293)) (node (lf 7986896947) (lf 8117333094534983532580) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161240211) (lf 10939072536) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759972) (lf 963870381587218456) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136354006221000) (lf 12819251250) (lf 136354006221000) (lf 136354006221000)) (node (lf 136905775325369) (lf 972880884745601062) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 121508719730843) (lf 119859854393384) (lf 121508719730843) (lf 121508719730843)) (node (lf 103916399648923) (lf 819754091852234792) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925349) (lf 81372987424776) (lf 1925349) (lf 1925349)) (node (lf 974959) (lf 107764488110136) (lf 974959) (lf 974959))) (node (node (lf 125356406513826) (lf 900827140072210486) (lf 125356406513826) (lf 125356406513826)) (node (lf 1614019) (lf 112155286831148) (lf 1614019) (lf 1614019)) (node (lf 15906726059) (lf 7231862348601457147924) (lf 15906726059) (lf 15906726059)) (node (lf 3506473) (lf 14497169482) (lf 3506473) (lf 3506473)))))))
set_option maxRecDepth 524288 in
private def p31000 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x384e26184bf1c2545061db913f8a8644da89ec1e30b96412c00482249fb707141d0814702dd219e2618fda832f1eac89a84a510da21bc46188bb10f2219c2b6819709ad44ee2d585eaa273071c442816f0fd3210c3f4513783a6445289ac14d0e3a44ce252850ca2631c941c9441b9c0e3ab46ff84bd1d6100e601c841aa25f172c2f5464d8c9a192c2cd512d82a20092895c7ab0ada1bac894c87d115722b44555127838e150c2b65125a24a449c56483431589449e1ad8349172d44961ae834706b22be2891d12312020d6c4b6512386ba0d6448951218b96179a88fc03500f94476136824aa23709d433782829be716f46f95021902e21127f4ce611fd213048104b038f0a1e343b444b38d2a12ca20ec41d16053efe70e8f1d09823c327d5ce3b1f7e13047d544b3820212ca4c2c985124a01b447a51198f6e425c880859aa22f26145238357124944563d9856d21460fc2889ca47074228b2888c4030c12166a838c03b20c131562c5801904492e7601f9070872b0f941ca441d883a0d5c1a08b9c883b2eac1a28c54808b011420e4b0396062b4c19f8b0ea21f03dc25a510d8022006403e510b802a01f2884c56509f9441e3c385f90edd441602a8224a207158c2b284aea203174c2e7879e852f078414b50ff880a03dc25950fd8e4a0e52703d0fd1c0612e470350fd898e130476550978f6e425a87dc40509652bee57d833f161143e62db82008f9f21dc3e750f792ee246c1ab8a3aa1eb00d404150f3880211142e48434a1e307942e58220872f0f941cb50ef87ca1c941cb50ed8c120274127420583c616ec1728204a1d7196432a859aa1d3077c0478242a1cb078c872484d90ee21323edc8770fb5439e33b866f0f3d439601e8204a1c71d9435e4df3808a08026f3cde71be612fc6e950e18b0e1624398503d8baa40f286fc10d02dd43762d585cb016d436e43f90d9913a226c333453b8f461c64307853b0e8a199445c88bb1131435e3d7856e8407078c17d8202a1ab167c39d8620a1a720043f84feb816e1ed43cf4ef18dfa1c3c3cf4241811e090240bc8b3102d080e02082029cd73bc4117822d1cd53bc6778822b1d253ace75985a70b463faa759ceb30b3e3ad2868d0d11faa169480b50d18b3e16847eb4847820212da189c3e1062501de015840f00ee1f2e3e58846a13b0f7484e50cf8056103a866c40100b6033c21c422383ca018413a8222a1973f4423d900ca193025c23550c782ae054c23550c58aca18f40128151037d430e41b880d91862032860c56f02da42fe43d87e591761f9205bc7210e3e166a059c0b3001602da85ec1e5044542ee04b846ca07b079481e50b98c0a11b4234801d0e4e166a85bc22b1d8942d66e690b39bc611dc6ed50b18b5a1c242f350af833a035a856c7230aae1dba855c1490a1d12762b380cf093942a604b846ea14f16ac2fe8636a14b074c84e856f214720fc440c883110142862d8909f807a080284ec1d307e5426e01d8e7f00490de638e814d06f142661f2872d212f192c3cf509580861062849c69502020aa2848c6850b361b4c35f4c5186ae0d14628508f8b86013c213508d8456422e0fb88b580f21fce3f987cb916a1f2a844c0e300f9045607a803b031a0452843c7250f3d42160c980b4a1071edc3b4488f914e1fd23dfc7bf111e1872840c03320ff038c058507d83b60b4412981faa0f702b40ba8181037d41e620786211092229e453888e81c3061c07080aca0ef1b84099832ea0eb004c0058080a0e7063c08b507189121072837c6710cd61e7a836c5a705aa07ea835c6e1026613c2834c1c7034615b43f588c310f1419e37a87010f3d22be09286cb02821bc43ef8883115d41962278084a0c70f8409186cd062a1bc441188c3115107fe3918524823f16c40ff4119823e003408c5061812a02b2043c1e303ce3622042c0870012021282dc6fb0e1a1e7a311c40320b5187e2e5831d00ba08922b9c6230ae6187a82fce7f022941762f984790c41416e304809d08d941661ff844b0835415e04a826d0499415608a801b1cfe03940564e7f81e603c40df449d8cb612723b9c2571cfd105e1ff84168ee31dc43c18772a0a7017c012503783d20b9c81b504f8ace127244bc7810cce2304461889690af22cc42b485187fe10723dec7bd10a1206e1ff904e900322cc40047c385d60daa243c48708390bbe3e1881a83fb078c17781fca0a30ffc20d504f8b721072826c0f5023908060f182008ffb22cc3fe504b83c616c410048039032229c401504983c60812823c1e30b620812822c0db208721fc3eac89d0fa918f60968131004918e631e857f0c714106097812b004940fe39181570a4940f60308224a077158c230849c834306840ce871b06f61d1441488c3116d0fc61ee83f08f8f1ebc05d86c383a215bc43f87c70faa035a35ec6c30b021af281cc47b1bc140de07a868b055140d60a9815708dd3d7626284b91f353d5e18b836483ef076c0fb4f4b9eae3d747a5502fa05e40d415882c31d0d40d67ac82b31d3d3d7681a8ea705663d727abcf57058e0ac41618e8ea06b0ad41658e82a067141c52c4f4b9e963d5e7ab82bb05a23a027abce9d056e3d5a7a5ce911e960afc7be5031869a0d3c492502f9e9e3a5415b8f76a05b016402e81bea05300fc814502b80760472814c47f0839) (ReplayFast.packedGroup 6 0x46be3918157235d47462b891530281105e01f8416a39f1fec427504380de036c8218570a39b20343e951cb8e3a115428751c9a0820cc28e3c0bf092d47163978528a38702ec8ce40af807602ba8cec3f12326035a8cbc8a10cc922fe3f488bea30f0e6c5c8919d230e30dc0e9918b107e1f5c0549197155911862308c48a383172c02a90bca37f09341cc50afa15e05c28dec5cb217946ee3d383f0a37316dc87251b782ae149a8dac645092946ae23091aaa367175421b51b181520a2a8c3d187169946be2308526a35b223c31051ab8a6631228d4c6451889469e2a09114a34b118424e51a383a219148bad1750cc94686440857083431c6c3a281a1116e2034134466982c21cbc293416f821205ba331c6690ef2198a8cfc1c523314676621839b186e466e0e9918ca3331ec41f8519781b601b457a5195846a09a28c9c7d7107d46460e987b307e220e48c7c80904b5463629f9114a3171ecc1f85189a17e05c28c3c39b230b44fc61b51838faa03628c0c0c7207545fe3d7864522fb45d4333517b8b5a17aa8bcc14702e145de04b80b4914321044504173838204240b95175a2d615c28b9c7df107d45c68918080a2df05248b6c719226545ae440889ea2d321643e951678c9209aa882c5cb22091f6606c87d90ccd45962b6874522c7222c43d51618082411a8a8c7ef10f144963e28878a247014402981be8fd7001c3f5511d8b56179a822d04522b944660d18886a22f035c33287d98fb2228286ec64f093d433e01980ad2183004c03e50b98b564482852c0bd01b1425e3d2908d8a9215b283ec1010d2a0aaa83dc009002a047283cc1e52231415601d9054a0db00ec83d506387ee41e282bc52f0f8d231e0f29150832f1b2c0cb48c5838e430203bc3f700ed230e014908c91831eac2b648bb87ba429245cc34920c522ce3909096915b448c88b48a383ca447220ed125083922760f290dc91370fdc86742418bee0902441c02d20d921de2d3907c81c300cc0704875880642e2421c1e720ad0a4e0f0829287e70f741f9426987c609a211fc1df047d090e0ef824288bf0fec22f442787f2109a18ac3e1062908660ee8218842f077410b421583ba0852135c3e304d5099e1f1826683f3076c0fc41f583b607d20fdc1db03f50a660f08298852b078414a43ef87ba0fba1f6c3dd07d90fae1ee83ea881f0fdc207442587f210923f0c8430fc121064218840902b210c40a47d990861f620d1c88303451f9e44187e690c3220c4304835910621d23ebc8830fad1f7e44187de8ff720d43fd47d1906a1f4240fc835103d001e43b8006912b227444d485f913a217a42ac89d10a9204644e8810901722744054863915a218a410c8ad104121a6456886890a722b4429488b917622e2437c8bb10dd20ae45d882a901322ec40447ef91861fba3e2c8c30f8921b6461886c90cb230c432485991862162414c8c31051208e4618822829f22540a74889912a228a419c895106515ee459857a8f7722cc3dd4781918e1e02443c8c50f011fbe46087808af7221c2bd47ed911615ea3f5c8890af5068e3f681a28fc31fbc0d147c58fd6068a0a7c7e1029d001e3e280068f831f0400347bb8f76001a8afc04310a10dee1ef837a88bb0fec22e448787fe121a8a1c1d3228544c61f2913080730ffc01c41ff8ac607fa883c78f220d44160f29104973b0ffc5ce404587fe0112888c1e7222143f61f290fca21f1014887515d83a2435a8adc7b3213943a62fb90e8a18f100c86350c988064322423c695108d42a620190a886f30f7c1bc411f83c6047a85dc4032175423e1fc908ea12b0ffc84a51598b5e416281fc557207d07f602081fc84fb0fa413e44a18ace1282124c1e7049109360f3824c8497079c1255029880640a220cc3ff083114862b18520882b0ffc20a4471880611c2235c40308d511a620184688937159c24d44998ace126224fc567093d0cb61f3832c86630f9c198433387ce0cca257c405095d0e661f2839887270f941c9439187ca0e42112c1e5044908860f28220844f0794113424f83ce093a152c1e905490aa60f482a8896f101425b44b1880a12c210fc1e5043d10de200843689eb159427a44f38aca13ca278c56509e10cae1f3832a865f0f9c19742ad83d20ab2153c1e9054d0aae0f482aa84a3079c1284439880210e221ac401086910c6200843088671004219446d880611b2237c40308dd12d620284b489db159427644ef8aca13ba81dc64f207514a62b185288a4b158c29245238ac6148a293c5630a4d40d62019034a29310048a451038b6e427a876c405220531560f390ec8b33166462a42038b76080a835c56520d5424e0f49092a0ef0f9c83b461f83ca187a40dc0431035455e0c88118a2ab04fc8a9c87d0fbb22b43ee51518b960892111c5d50445385e70b8f20a29f150489b514d8b5a179c7dfc5890d7521ae441886a904b22b441248a5909a2292709ce131f7d121e2da8486a2971894315859aa29301842ea8438a28f07a4392871f0559032606580c90049451600885830401450e3d9856c9fb71ecc2a18109224e42fc7ed4f09874244fa627cc4f098612fc7204c4f9caa132c7ec4afb989e2bec565834117312bee1ab8afa9c331c8c2ab876c989f2c246278345174912ce20284b29c2f3c2c2658e189c27384c70b84cb1e11)) (q (ReplayFast.packedGroup 6 0x1d941eb52698b722e72933c7f711121aa2932c48b10a1498e2d6844b24c300fc828525f8d121ae292ec6e506d1496e1f283e724b3040434a82aca4af16bc2258414a4ab16bc929c03f10a149463398282a2b3010c8ac524f914e186a926c48b0831205640a8780a497038c140524987ca0fa4919524798122fb41a38b66a48b0104825524398120d045f851db87ca0fa48ed5241831a0f4a91fc68b054d0d963858364a47b063c815523b8d121d84360523989ba43fa91bc4dd088a172421b523581ee046a919c095049100e622685af007148c6918833f068a2bb2918cac306822e0a917c6470cc948b61ef871b0fdd46760e7919ca457473c0fb44ad895a13d2347c6930d1d48a638d8744a44f38b47ca82d51d2948962b691290de547b605f91eca44700a411785a70596488603d921f8fe607e2829c1bf01f6414a90ec1610e5e1492622c7a51889030606080c30049464e8c983f2a4371b7c19952198f4a14c42b752178a5e115480052158f66484a857c1d1215d484e0e88570862b1b3c0948314a3bb0f0c11a91dca41f15240b85203824a1b2c26b51fba082009414e832ea13702540f3909aa3f3071c0a48533231346242b651f5826613d28f9c1cd028147a636586ec81f703fc07d81bea3bf2b9c3078ae2964f184c5934abf957e15142a48aba957f2c842a38abea3a307348e851d387ca05540df51c382aa0e5a8d7c15708ca149a8d4c7af0c221c64298874489ab093432984d4a317196c067849e9057010c08d437b83a608d41cf871d029a462c1bd882b1071202e04a88078bfe0932134c647073e08d412e88071016203441e8269033246628d3d0c304d1468e1e791faa30f074c8c5518582aa43f286fc68b0d7d17be0a4853921bd17b62f6857d0bdd45a601980aca24b04948928570a22f445c0ad82a4a2cb012c10c5117a126445c153514b8c0e093a896c7190e89445e3498524a22b04ac1954c4d90be21fa1bcc12503450a3e1478378989715040e68c44989303d41524c47826613ca622c56d22c61d0a0d0c2350341310e3d29164987710142018522917f22fc0b84c37807602b2402c007100930b633c857a97cf159c24f81bf085a44b25c8c0c70c9e10a424f4b4d9cfe046a57ac035155b448c03e49f3a2c615b245dc3b724151356304904e8287071c0848143224d118623084d5186e02a40718c431722047c4f9853f0f66378490788ba93e72e4461b87b30a56480c45d49f183a6469a26acb4d17ce13541db8c368ef315fc2c786be8aa316ec87244d5a30a2d32230caad17ce15440e88c37222e310c230815702aa3124616852f073e4452230d11723860fa461b87790aa211845f3918713e627c426a8c4b0f6e194457a8c3b073e30b43928397072a1dbc3b680950d1602c48a5800d00760aa40ca86df035a1e7a61dc6731f712bd608f84610f6e445c6218c370ef22ab42a881d117ce18348fc8c4d2229135688b8c43238615442308c370f661de455681d117ce461c30991a922d20e7c6168725072e025413880b1007606540d68af5208630ec8f491a30a5e3114624849f207e107c21484a3188e04942b884d5231b21a443e5169955a074461b9117231a310a88bcc37155a154423081d117ce474c1cf8c2d0e4a47cc6258155238630dc3d98aad03a246bc88b91af22d231243bc852d202546be8b48c49230e11845f38c3723a60e7c6168725072a154405587790c1a09643b882050a5a3b0a8b4c46117ce30dc8e9839f185a1c943bc8aad0aa207448d78527188a114c32280bd22d212528e9c55108c230dc3d98779155a074488a919d017a474a8e1c55108c230dc3d98779155a07448fa8286a35709547984c4d84b23b0a610ce7b04b23d0a3bccc370aa211843d98aad03a22f9c8c3852b0ab2155c88a856f073e21fc61687d50ef20554392839701ae30841238245017a11bc24e8c4488c32f9c5568c4d186e073c3d383b92386467461080bd188a127488a85450a621184621455197ce2ab45a681c30aa231348d58c4b0f6e30dc1db80b30c5e477a908c5ad0d7d477e8ef9114a3572f9c5568b4d0386197c61b8287076e1ec48ce80b3033a02f49058c45235612722a8cb4d0aa230da907c22f1d854836437887aa4170fc40b887e7107d42be05e80d68aa32ab40e191bb107e1f9c3eb83bb23c6035c8578c21017a154429e8c45188646946245117890a12746228645017a445a904c86510f215c2150c21b05420092862c0a52189481e0a88153004948163098664a4070d5c57a5201824605028ffc1bf064609f28fec86f10b51de60e891870176035c3e987d5101a21fc2b787790f4a09a46268233046a30b48fdc15521dd47e68c385450a5e31348568c488287454c0a151f78f0a1e343b751a98172033c8d49116a3eb1edc5f391871842470c1cf8c2d02aa1c94877876f012a189412651f38f6e461c8f9862f0edd47ce2958559222a0ee462651f18db21e7a8f7c45523db192424a468f8d1e1e7a8f5c64904d147a6309915d23cf21fc44a8662a34f0ee48d351a1a34220fa8f2c0bb0c8e445a8ddc3bb237545a68b480d690a7214c21f51e38176035a8f0c7a50add477e8c3852b0a661dbc3918c48a3bb051c38d837aa3b717fc12551d98f4e475e1f88745111620e242ac85510fd475603780d8a3a731148d7852d1891) (ReplayFast.packedGroup 6 0x12c0278c8b1a5600cc071844709ba0a1c25790fb086640ec68842138b4e19f40fc82970423205c3f8420f99be08a49548d0a8357334c69d859d19f6337c1f3830b1a1606ac10783651a89083e9248ce50cfa132469f8193099234fc2d38cdf03ba0f941f483d70ece350412a85f5110626343f8857b041e2d7a0d5c59d19f6337c1858d0b249233940748cd3057a00b41cd81dd07ca0824108867f1a8a169c33e84c903f234fc3f887f50326205c45383d705321ccc3b38375047608d411e8d410f76186c49882511339068e0768cd30b3a0f940d18c9f098e132c68181ab1a09068e2d4803119be084c0d184c7098a12e46608cb5197216b434487070d7e1ae415782ed0e661d8c6518cbf045209542fa847b235a07e20d1c2130736337c1f283e70346130426584911ae635846b485ad0d121c1c35f86b905da0f443b18d191ae20c2c12a8beb17da2cec5f88375038a1eb490544918996064c9368d6d25520f9422fc30307a5068e66f8cbd24da068c660845f04564a8463f445f997212fc65a85a90062337c0fc85f70fe215d42df85c310ae32b422284dd086210dc2488015096214142888caf011e117a2fbc5a900620fdc66f81dd0cfa0afc25f81f9196a1fc42bd85f10bee207c657467f87ce0d961768364861f07149054251838a1ec49054213a4920f9464e84c7099633c467a81ab832649aa0d1c2bf057a3302076c0ed1a45059e2d686c0829f084c2bd410f88ee17cc31040ed99a6167412880ed0b3a33ec15b8cdf07ca0f9c1f4924917023392076cca9005a33ec15b82fd060a06ac0a78d410b46096460f87f10ff21fdc3fa8801102e1f6c453857910660cd40748cdf07b60dbc2fa816705320a4c11f82430e6e1cd433f830f04120994131808d110e043c0d181c101d9053e074802d19be07741f283e707d2476c672825306de053c4cc8beb179a34bc108808f100a43a20d5cca907ca06ac0d98733190a35048ed876119ca34fc0ca825306de05a459e4c85805a0adc2d18259183e1fc43fb87f51002205c41988a702ce15e69248ce482cf03a466f83db06de17d411f824305320f1c1e482930c360994131808d0cfe1a043d88167061e4462128c25119fe15e465843c5800a0a620a7c5b3090a17f431d40ed86de20cc1e281cb0f4e0fcc41f883703461fbc076808d0e32053a2bcc0310b520abc60f87f1102e20040748c2704a60dbc14982990af2321411f410f855e0f94647810e990b337c10483e516c9309e9248cea983f0fa40fc81fb190a0a02128ccff19be0f941f382b7183e309c26084cb098e0944185927884a333a42d4803107ca094467082590be611dc0fd87f5114e18845eb8ced87462f62674d1db19ea33b467885b3247533866ba8d1b1ac635ac67986890e1649d4839425199c209448398d4d1a96343c2bf858f0e161afa670ccf519da33846788cef19d21a2440f870b24eb15fc35f4c27a492327260fc2b719be0f941f383e9170122c642088b097030dbc60f8c2704122e0240fc48324e91fb614c881f0fd94aae5e6820916c949e66138c29073e2f5293bc03b24b703dc08b4cd58afe32662c786b8989316b435c459da4b616748508ccf19aa312493b8cdb05ce326293bc59d24b6428466784bf19a9312692d83e507ce312466a8c99199d35763fe82169933130464c4b79889210da2ced25b051a2de42ce85a90b4e168c69b92791a8a3504173868b195212f469f8d5d1a752de65bc9276a5170034688c01b0161325600980b0991f0eec5d04b7996f232c466f8c950452034c945803124b60b240fc87f90f9e4a9c26080e3191d32569458b792556496c64a84c11a2135763b087070d71325692d8c95255235b42618d5ca557496c65a8ca3192a12fc66052a987ce1c4c1b44c9587ca0f9c34582df054d32169248cdf04560fa40718283190a19cc12a8c94a5172de492d8d37195249dc26180d3051a4a2c0168cdf24f2351416f8d0b045207e43fc87cf254e038c64552a7809604e403a528b855e0b5493c4d6587d219cc1434b79a4b6337c1f283e7206e4a2c62486790b1e0abc16e82e11aca34dc6a28d0b1a3e41cc1fe822919ca094c0fa87f10ff21fdc3fa87cf1112229c9508c8b00522de468f82531a8a0fa4143865f0ce64a9c6a04b7999be012c3fe83e507ce034c03a8b7925520d041ad8beb07461aa2954ccdf03ba0f941f38bed17ea084c11e857a96f3337c1f4821506822de2953c73b0bea186a6b2c3e701ea40dc92d8d64a54b16042c485eaa54716042c7863aa0e70f941f4824a9acb00ec6b2803b097e13148398d609acb359425c90731ae54a861f4924a911f223c30e529f8012414294ec68921f541662d69058a5371cfc82e529983f2473c2075297831a02d294ac7070bc94a4e1a4835b17d94a462c3863aa51f16cc35c858f0c654a362be85870c6d4a2e1f283e7251303d415652878bfa42ea918c5b30ec21ae25bfd23116fd01ee026807aa50b00b409c822f24414a0e2c786baa503213444d527f809a04e403d527987ca0f9c6a2923f19f509461f283e90c1202741284cdfa4f2337a93ec5a7057e07e23f9c7f303ed49ee05f81a2a4f30f9c1f490f0a0bb168c0fd888f20b949de1f48280a4eb1444854527380ae10da22ec08f0bee1172938c76703260f5a937c44b0bd949b60c983e524d7))) (q (q (ReplayFast.packedGroup 6 0x4d2e1be83d6a693064c1ec534786ba2c329a2c05d04494d0e24480b4a637024c98d53418c2231ba99fc4a524114cf62a98768a67705841cc533980c242f299bc2ed266b1c2c1b5431d80ba0c72999c6110c262efa998c04b0f9536665f88d98995b072c1f7ccad07dd4c566c893151d55139602f84e5086d4cbe1bf82aaa65b1f7441288ab062604fc16086eca657002c0098082a6531eac993c1cd0ae1343e0048d0ea64b3b1c15a8e86a6470d345b353218582399298fd03d08a14c760049316a63705ec056531988ee226a18ec31d04494bf60e992fca62f024c0bd80b490bb20ec412831490a7214c42e5315887a3ada989c34315b14c365b6930d16d14c4627081be90ab21542b8530f8706093a986c42116dd4c2e0e592fca61345542b853078c1e302a982c42109b14c0e085813ea603064c05952ffa286428c97152fd8f66468497151518e3a454297dc01b01594be607d84b69a97352c2b84ebd8d9a1bc2754cebd1d6211e47544ebd88ee11ec75e47cb805601e43e5889a97f7120c85d46a18d420d3c7be43a987520ed41ce8bfa87532fd41d48c0aa5ef2d9c5bb83a316c94bd604a80b08477063c11d52f396e62eec30b8bc697432eb41d68ba0a5e309848eb52ef975a0f0c59652ed81d24a3a975cb7716520eec5b347f380521fca86cc3fd21b10946341825098ff32e463f5125839a4492150c1e90541410e0e49042a0c7168483152a98a5a4aa2953c22d254d084e15f8212993b1e8464e528585924a12907c1c7241d312e3d28c4aa5971714965491f838e247a956c53325594ba60719168990b0f94642410f8b42043a93dc3e324f547be05f91eea39705348e5516f8a7245ba96fc5a925bd4b9e1db919e895b1b6425651af8aaa46ba8ddc1c523754b960e390968483077c120488383b6220a971c7b307d900de01b904aa5c3031c86e503f8ac640fa96fc031081d4b761ea83d925b705541cc52d9807e11fc8bb52d78a2211ba96ac52d2285111e02b844721e9311e3708c46a5a717142e3879ea5a31a2c16f86be9263172c49843138d9a0c4a967c073068a47ca966c05f08654b2e2fc85ab0b354b262e68434a58f1e743ca8565026213cc962c05b037d4b0e0ea80c3037d1cde39b82bd05aa3dc239bc7371ca51fce11587f300e94b0634782aa9f67159c06381be9f53072c09f491f8a6615b248ec91d123e166a7d1cfa308f611dc7d94fa39f5211e47d152bf8a86396a95ed2bd021a042457652bd9572042c5a452bb9b2636e415b8dc8a573191466052b78ca6166a45dc1c70f6622ea95ac6110f461992959c095049d4ac63c3878f0ed14abe392829b079a0e540d7832aa55b052494852a9a26a48342b552a183a24862948c1c702e116f63d591e8808b16f4022528f8cfa0a5a904c7ab039a4824901527f85aa0b0466252798a622c8235dc68b0d7543960c690708b7716ec17b90e4a47717fc91d527585da0daa938d271198a0b3c67c5271857a0ae4666526d8aca158c87684b10b0249ae0069050890f49a424350d383b6220c86982409ad316ec6b45265897a357a926c02724fd48ee3b18634a443063461b4201806e0802905c03301c602028fac18d023133fe16e8cfea3d70b7407a803b0235475e04a824ca0e7063483951b38e16442267bccf705660b0c67c4cf79a120adc67b51ad809648828d3c05522d700cc844515f862e0a9a2dac5b5007e493288cc60d091d41160e89044a1bf0d3409f917307dd436607786830fd91fa600d800b022d1e063f487809187012c461509d855e0462823c2eb023134460c885631a21010602082f5208d421e36687eea0e70bac1ec4d8b8bfe093a6bdc04121f135de0e987b307e6428c8a144a78f76129c2bd4d758aca13ea6b9c0f5055535c62ff86349adb45ac3324d6b8d1603d417382aa86cb16a41b24d6985e243926b2c483219134ee01f85b524c9121e01f84871a75358e0e68d618f5635362b68d4ba2521bc269dc7910f12158c244855b0aba34de0c9876a9a5f15f49484d2b8b6a457a691c26101a60a0268dc09d0c1211c268cc68b055534463b2855e9a1f004c0564d058aca158c4234d0386fa0f4a67fc0f5023533d605f91ea99e7071c86d856e99e31ecc84e8cef817e19248d34ce999820fca670c7af21b64572660d0d9107932fe07b84b6997b15942b18cb499731a248764cb581ee12c2658c6e509f9211e2028846995f0b540fc47478f4a1d1a656c83b195322ac37843978e5e05841cb4ca38f4e1c648eb4c9f80c246ca64ec5410d3e323e46091290dd9322e1e690fc990b1edc8434c7f81f643ea10bc04f042d307e2f485eb0c9e3bc239ac5cb0e692fc65f882bf058235da5f8cd7b05aa362a5e6c5c908692e063918520933b17fc31b49998dba166a4c6c60908dd24c613690bc8fb7140c3ed87b90f3d207e2ad81570ac120160ab85288fb7140c36a84fa8e6f0afc7134735862e089233fc78d0f0a17de35b876a89231b848fa4365806207ea128c0ef056e0a64108c21103f508f617390de847700ec08e820f803602d20ddc511221d06ae2d48031183d068e1f2927081db334c2ce83e501da068c67d8ca9005a0af40748d3b0356083c1098d4503761fc40fc85a31a821c1c3b186731aca0f5c054928e8377337c0dd83e90ffa205c14b85770cf21a0c10c8d37008e) (ReplayFast.packedGroup 6 0x2d52589cc6306ae2c4aa25d44f28963642a27c22d045e39baa23cef31d2a08ac6e04bb3975e2ecc5b48613288d51361b482d926f5512e1148da0a27f19b4a1d863128965132597cba5227e2cbaa26c66d0505512e32c85e8a87719b4963c5f90b9b16ac31b451388624b242e6943b0a264b1aa24c2750505511e5d28bb3288b198444f888122854e6e3ce879b09ca4b249cd81bea887012c45a5441809650fa13cc27927cd50fe2d188b4a87b381409c8e96916b00a445a81f8a04b094c7e1501b9fc6409425f901aa81b07a4a06543ba592173400a84b49e2301340258f10a87319ec35454098d2a50229c3c5a303f14d4e17e876506054176016905ca62716847594f299e5209547494e6d8b4200ac44d93ef109e013402587fb03f239b2787c04d00963c3a988c3431aed2d563ce879b0f2a13ec2ae931326224e1a5a0cb4116aa2ff41d58c589c3b1ebc86d4cc18f6233048cf4bf79c3a4d4c12a931496a7203467a4b4196820edc1d08bf696832d041cf8b52a62706bc27d855d0a2613d2921d24326262b928bac7af22e922c63d688b107e550de3ce879b286b03ec25854338d960fba9d0c00f003a02d28bac61322e9283611a8cf48b9b1e542e693a127ed1f7e3ef8a0c9caf395c25f8e42a86303ec34b542f92264d94522542da332254453b942b8a6644daa03c7b107e548ae2d4922a8fbf501c1ad87dea85303a410951e7a3ce4da28d0d1a122b5509e07a8116a57f042495f542583a6508e3d985712843428c8c346618f621982a0fc6b30e2946663d8866111424662a0ec0a1014e4102a0dc40107fe114242ac855055928365068924a83306fc00a8162a82f1a7c2a08c44916322c43775415a74e0c0aa09c04f043105be2a7816ea11b1e848465411859e394a912c6990a564892a07c88b0e81503642a80249a971eac3658d4aa817061c0eb5409820212d27fbcfd71fee10f46f253db85364f6c1ca53fb9bbe4fec7c753878f1e1e549c34d99828e3662a03c7df0686242a506ca4706822832a02c13309fd27ce2a489f290ab1e743cd80f926c510fe42a843ea807173421c5401818e126a1f7c7ad07dd4ffe0618062a11700a48454cad8f5a32b255cc1d3038e073455c4ff99fc237b421e8ff8a7fb377c7e8843d1fe14fee09c8e4ca75f16b49d753f980360aaa9fbc5cd08614fd6061812f00c54fce7248e5108ee38f2379d2930de540c69f9903108c20d6c48353f393ca291c1aa8912a7e33f4480384b920194fbe2d087ca8d430ed435053ed812602440df53eb807e02b29f4c05b08694f9e301824ca7cb026c0df53e3a04a0b2c76853e182ea02d29efc0210b2e12d29eec29b19164f6e0d7832ea7b3002400980b4a7af00ec9eac0b50036045a9e9c1b107314cb63d085450ad9483e0098434a2a3454448f50698a66052483450bf8a9242fc907486b90d620fa454c4552005209e3c787870ed612343b6482382461b3499647df92260d244fe43138626209c41188810fbe22a4460813f09921bb22f7c3b30bdd4f468d18b64989b10846268570a79f17142f44c4d989a471a9e6c01708694f2e07a923ca70715049c153c987a61dba59ec34d08c12ce659e8b3907422f5a9e3c62f091d41e63ce878f0f361e54326907903ce07a49e14b3d87660e7459e53c5865e0cb409790bca7874f0c19950d983c243629e1c1af07314f0603c87cf10394efe2fc8634a77b05541e593bb85360e529dcc1e503d20cb29dbc60323ad4ed689486eea7671e3c3c383d10ed54ec62e285e6a75f17142f253ad8bf218da95bc657256d4eae3d0869f0dd9454e2a181090ad6454c09e53a98022007c05a4bf386822fca9d3c79d0f364e9673f8116a74700ec08b53a189e213b40988434a527101420084eca4874a4c921539f83d2101434a859a920b240c482859aa73b26d44db859aa7370024009939982fa02d29cbc29f065d3af61a18ebca72b07340849155224d482602f8332a3d30d7c38a4777824a48248f484c326111bce31e84f2895312a42ae46ef8de61ddc377539382ae12d29c7c7a5271d4e4606881bea71f15142b4538d8a7e150460c4d999b3215aa9c5c3cf0ed54dc6279937109d94e2604c824ca3fb472c8fe91eea70f14a40d784f4a59f048c96753858d4e11824f9c9f324514c2e1ad930aa7070ed497f53818a8a07343a3537f894a402a625c1cd193a1a7c3bd8c4aa36f155c8db537d853641da9bdc13306651d1e4f98746825304a426b4b4b8212042c5a553798212042c59c5139a27215ba85fd0bf0ad94dde3d58bc4a5231cdc7638e0105823a1a6ccd0bf25212fc65f88d98a6eb1e942a0856ca6e7129426b5365839a4d929b8c12d0969474609191d0a6df0a6c645536d835e0cca8bcc1c7075645e29b5c7af0ae14da63d78568a43f487c03a5353a6a6378a1c4c389037d4d9e36683490de14d963d79174a6c703f40df536182c2056425a535f8ffa085a9aec13306614d6e01881f89abb35743f853598d3e1bca9abc0951b594d561e7876ea45700c4915524fa49e1fd29a9cfd5087a3fd210bc5c3042d4d467bf8dc1087a3e2270ecf391e7a10f46d64e0f9c1e0afc70e532f81fa4cba915d22b25bd22fe0a488bf225936f638985ec97e307ac5f88d87057a36f29a7c37d06051e063c0920e8bef1e3c3c385f6a69b4ce4030865b2591)) (q (ReplayFast.packedGroup 6 0x136e4b58979230e21ac26d44e989d2017c21b542d8daa13caa0ac43b281b4ff4a01c03f279b16bc82853b3a5a617929d3c1e504f9205662a827c8867016c219426b902a09aa458c1cf11614e9634484aea72f16349e649a19342268c01240818afa161c31a40578102014402b849e99db10c421b805b209d2f5e5eb8ced17d122fe0e183c3117d4d7e2fd8634a6bb17642ef80b6a69b1eb48d0c1d323414ce62ee85d7016d218667a91ed10c2204a677ccef230d465e3d8919707d94c7e2d585870bf63bc42f34cf38f5e33ca953c027254d065e2968196a4ef063c93b53138c1a4c4a964c6db272d471e32491c6a36f1c8c8db51af8dc24d728c2c5d5267112b609684aca0a71cac8d744a7879e46121fec3fd094d1fb6200905283c307843f64c1f8ace307a8ffc3e923fd473e3c787870b8a2ecc8e7876aa533196c3278282a3d30d5c5ff51cf8d6e4b2270ece1d26d545de2e7934c976719ac5d94c6d9e1608a475748a5914a473c8bb8c6ca39f0d641ae8b0aa2ef0d5c58f50d1801a005404150b78b8a16bc2f4501b890645da7e5d0171faa3e6e2658e509e4339347e884cb20213c3680a8e4f09963f4a77fc5a900624a6277dc4bf0996380a77cc0e309513bd604b8485016935b63d78d6d26d12286450940698a7314c1a28b0c9dbb3bfc6e4822b1d413a265d28bb506b62b2a736c29b226138be3d78d6d0add385e24884fc9c27074c8be4e119aee2ff26f5c0731619375e16f833297372b345d383411735374e5d38343173536565b38ac106b62dd26c3cd951d36361c6cb4d959b2a361c1148da49b2b37141158efa9b0f08bc1168e729b033c6485b8de29afb2f145d4835b15a1228645086608fd713247c3479b809e1faa289c51306d112a6254879d0f1e1e6c3ca90e6914b2b345de835b174d1a5e7158e35097e38ba32ec365239e4b7a2fbc307284e0bfa289c317060912a62fb8d95095219742fb878f0f0e2e743b444a98f0e19742fb878f1b0e17dc6ca83d1079a17dc32e88a51afa144c3c3909f08760abc3c787950ed217142f3871505b20baca0d845109520284053855305061e1c3c7876901a603140728edd0d2e00842cb84b52036313c6c08e13275e3b4a34bc79d0f1e1e6c3ca8025286243aa254d3a127b24ea422882830f1e1e5432d90eb280612a434b4d879b2a1daa6bec513263e36542e787870f2a47a42f348a58a26112c2fb8d95114a374c24185530a26029c054865d08e617dc84f843b055e446c2e285e7088a1c4c27b828301a6031407293a7286e36046be94151bae1694a238d869baf3a7476c8e75045a39b26e9c65d0bee1e3c3c38d950ed122962fb92530bee22946cac6b32761229632e93b327ae144c452878f0f0e19749d9876909ee17dc84f93d9109610ec15780d30e264d4c25982830caa196c5fd90d1288e36046c3cd7d282a384c02587cb1d8a11dc75c4d7d9afa16a46f54d7d9d6637aa452c5f72761212e2e78275217919762fb909f0a2610ec39982af0f0e1e549d684730152122c246865d283611442e285e70dca1acc38a882706be0b64175839b207a2ae430680d31afa4b2c33c884b1b0e229476985a928863c826c3cd871bfe3ad42648eb09b0f3f942d394431e1535f631f8d871ba6212e6be884b1da613146ca484ba5be16a442588891be21aa4262867d1ee9374e6e98eaf1da6229433e8e88914b169435488a51135374e1158e169b0f26048cc896a8cbb17dc9d6848d090a122c05380a1015211cc2fc860d213e144c21d82af01a61e3c31f944901ca03742e285e7088a1acc3899401104e4e9c32e839b060609849cf85211b0e50340238d810836374c2d487cb288608bc77c8e11097a3bd26e9c0291cd622d403c85a70f923f2c9af8f0c9b0f2ae4a16942e9afb374c6be84c91bad17de2d790a10bed215642a84cb09823e6a42acf8709863e022fbc7870f1e1adc2d587690506196c072944901ba17dc1e693b30b02144c3ca85e11b0e114476e940310aa0bac9ae841d1f1d3b763ce879b0026005402f93d9037e154c0b14d878b56039406e86b727661e743cd8d8700764e926c3c5ab01ca512406e8d869bd7510c7094dcf9df6095476e4d878a26160435b85f7079a178442a84fc9b03373c6be8d81097e361a6e7cdcf099613046f54dcf9bae130c6e754438456510a42ac795289a0c0c9ae8854a88313d427e420f801a083aa0acead1bfe130c75a53af84565102964c6b30bd544fe0b08c8a976717142d585e896ab045c18245138f3a1e3c3cd879521ce144a597cdc31d2e08ac77b4513a14203945aa9449014e0284054913f01ba1e3c3c38bb30a2617b42e285e90d66160c2fb876907360f342a993af289e2cba289cbb316aa029c05080a9227e039406e878f0f0e4b241e682830cb209d42f685e90d6616042c185af0ed2154c9d7851327f94ebe38993af282a018c09884faa82b5034a0a53af8f3a1e6c9d790f2a8331acc28153af89ca5062964c78f0f0e1dac35993ae9767196c1414b558f2a2d543c7879d0f36439a5aad13f0f1e1e1c31f879516aa0a0c32d82750bda1acc38a93b30ed61da417493d90a56105c96493fd1766513e6ef8ec104563c5a5aac2830caa196432d90bb16a9511ea259446a73744dc5b34c63a26e2ea25aad13f01ca03743c787870a061acc9d987692736) (ReplayFast.packedGroup 6 0x505e1d19416a98b3e5476382c31f75530e1af937c8a331e7c28c9200a9831d6c3a7879ea97f0a6c1b5485390a6471a8c4c3ab231152f60e38533227152ee72984c1201552e61d19228988715240e38c42a4e7174436a9272972f0d3419d8b96a72317e42fd879e977f15045df4b4ba7da4e421aac35517051d1e3538746957b0b2c1618fc48e8f15043a3438986460e22086cb4b157a043457954b795a24afc59954b585e60daa941c57f250513c623b8f8a825b04b427854b38d1212d2a58c6ab0d62166aa57c6d50dc20d9aa56c24d0492181c1ca54ab83220472a54c6d7066513c636a84f0a50f121494343c586de0f1412154a7818e5212551ce9f045e371a544caa3294e2a540398a88a94f01c40378ac095472da4551806d15bd4dee370937aa94b10a4a4145178a2e058a28ac6050a2a11baa3cc5dd0da54f9604e86090499480634684b4a33f0e848cf51f186824802617d269032921ce6178c39073e2fa242fc56523e1143e34782ac892b115438e814d2396143c439819910be12529d3c273217913ae2758438a1fb0dfc15640db8b6617fc08d801b01e603d4127839521fa1ca436040d581aa066406d47ed8f5220ec41e88ab112a1fb4378536387c2048c3f05347835e0e52955c7a7029214f418752478a5e1154287429f8db60cc4199829f06d5143e2b7920d0a1d490e040911ca483326c93f8cdca31b15f42c486c09f47055c8db8557215a065424294789ecb1a643b64099849202649f24ef586b2456a6ffc6470f5e436c854469790aa1a5a45cc20911713516a0484909a8316242c085e69a7f28dc51a80249233246448b80249a3f1b8427f4d0b9f463ee267dc0ef2319084e077821299cb072c7d44c618b26161431d4bf998c230641d18bf898c30ee41cf8c60999f490c9234c73a52613c40df80f70181308e0f58dff1eca0af47224beb86b24d1a592cb2506ae31ca5e5c5870afe179a5cac58b0b06179a5a1c58d0b0a179a319c5910b0618ca59dc1e7274d16766239185235d15e61f3812b26c60f6e36b832e852f0a7419541a38b5e172422185ea81d7068c0758b9521420f942ce80ed249233ec672836f2481068e5ca90a1199e1e4c0d983e707d2529468f80ed031a49245f58ce504aa08d46a08b431dea068c69f85270a66308a075c2af172a42846678cdf07b60f9c1f4859d19f615e45e58bed01da49240828ce506de0dd41318d1f05d60be40c68d0b1a8a2cec11485a70cfa07140fa816b0fe21f8c40b87c501d60a5a2bcc59d19f6428466f830b1a1615e468f82eb01d915e65ca836f0af12e5685080ed172a337c1f283e925562fae66f83e5294a347c2ce818d19f60f4c18582eb1a152e5685080ed07ce0f945f594a51a3e42846678cdf294e0bac68582291729529e1f383e517d65294920d2411a3d52968508ccf04b2094c6a091db19c93bd677a80eca9471c1c8bd46218bea188227cc70709f11e6e0ee879aa8f7004ca3d54a185f20462a4fc0e305155276225912ea93717fca4cc5ab0ce618d23a3c7a50e8d35766ae81f6a92f42a48519406a92b14b496a920d226914de29b91348cb30fa432c879ea313071c8c4415f85c641da0adc15f02b5524e0218116a92305843978394a91f16142cb86b8a91b16e420a415b82b60092a45c6d50bd5522624c849b0f2a06dc27a54878e4614a28e2c16123891c9e393872b0b355216327904ea907031c24f54818b9210c24ccc6d9133151fe00a8116a8fb096486a547b801601f277ac03b1de951e604b803b016151de04b80b0a8eb063c61b547381a6197c145506581c64192a38d0d1022d51be0488097209d51b624580b29deb063477a518d8d060a5a679c6450a8633ca26cd36b231a136230dc73b0b3e186aa35c3e70dae1e7a4c6c09d131951960309464a8d30f443b854678bba175c2cd502d801e00740584e25a05a089a6ffcdff05aa0afc71254658baa10d2a31c07300e22a2a279c6dd09e5452e1c2914a9bff37fc1608e84a8c3161c2bf85eaa8bf1a3c1535385a70a2a0c35289f4a70b1a7c9c2468d8d221a343cf545d8db21e7c34884f49d5b12ec7564ecb897e3b2aa2dc2e9023d1a1634386850f3d5166176870921c505c60e183c302e1515e3928398a8ab1c6429b874087e30ee41f854538222044c0645167839e0e7c1f84d17817e459a68acd171a2a06faa28c83b115647caa26c5ab0bc951263d891a08da71b4c368859aa2e70d5c8b954378bfe4acaa18c6450cc947ce36586f0a327073c036919301b145ce03691f322e6456a7d4c1250d961eb41f9883b0fba21a44558fa92406130c376542f850e033c32d8815093934de2ed8d36a1531ebc9094d378bc202da5f3c7b50ed125e6214918a8fdb1dfc33344e986b6456a26dc4db018e193c82792e10ace075405480a509d2412c2b3864f285e1edc339841712f113a63cc85d10fda40d485481bf09d240fa3f6c78d0f6e15fc2fe85eb0dea34dc3b444db818e4b84200864f209e159c3db81d5085210ac33985df0892178c221827f230a02a404f80a5213e13548d18979285e136c2c785930dc641045f344db8d8a427c20f9035215206fc81f812109461a343f684db0dc60c84a23542f8f6e22cc3cf8723215125e63c980ed031e06343b7486b9ea23e7c15f8e9689b725644b58967073e136a12fc1ed04bd)))) (q (q (q (ReplayFast.packedGroup 6 0x21be2e1941290b70ffc20287d9989e3f9472f84c120391dd63c6876a8e8b28442488a748d9f14ac2a4853111a9070e1f083e31381036600f8591049a468a06bc52f23f9020e06b80db138e0f8c0118019003e004429b8a3b01b202fc69f8745010602a40e189428107020c52580190022008c00f80d70a6e036469f86a7148214cc36747458106292c3538a4101ae0524367c0a912851a9e2a98b808a6f1004201940081b3020c52580db138e0f8c2028a3b017e0364520903f170214d44a1852b028a070e0e3856b10f21f145198a3d024a244a06cca3b0106292c06d89c70a5e11548f791fd10b6216450a886f10f203644a191a30466218206cd0ab0eea247a06bc0db0512239c0418a4b00320044011801f01b234fc29b85591286070c29580db138e02ec06b87d510fe15aa29bc083149600640088023003e036469f85058c5e390a06cc50501b114d62018405290d141647381d101b6271c2018405133e478c8e687d3046a216450a91ef1ff1068629a91ef10b221e42b5416f83a2035a041c08302de250c29585311885036629d8a3a81071e9404188e703a215bc43f87d501b6271c05d80d88107020c0b78943015225b451b408382de250c0d08c3b148214c444c87a51152036c4e383e301061414443408382de250c0d08c3b148214c46b68a450f4a22a43ec8a470ad221ec44587450736020c76a41a1834222646b68a450f4a05bc4a188a901b6271c1f18401080a14ac2aa8a41117a4f1c3a08a470d4e2794717887d10f21f7443687ef0a6e28f424885e313fa22fc489453781b61b3c29b89fd142a0d7c14d94c89c5f14ac3d28568917b14ac3d288bd0a0b22042b441a1946e35b4522816f1286068461d8a41080614ec90b8a3a83431ccc0d085050ab5068652080db138e05bc4a18403080a20143c78401093228ec32491c5142a036c51b85450f4a271c4cf83ad034135b6717852b01b6271c3238d6c9c5f197c0b789430e6630ec52085311c5e404c05486329c5f036c4e3864711ce07447174e4387fe100c2474a338802101424889fd0246244a454c403080a1c6c7fd416f913205bc52387a10fb2036c4e383e3080610140e385490ada21e44408887245a3fea44cc0db138e1004201863f0c92126451d416f8a92071c3d28403080a22648e28a15028e0ebc2b6887b0fca05ba44cc549038e0594399802307fe004420084051482157c44c8a3d09221b544fe92931226045c09184f70212391c7218a33087a454a44cc549038e1e948b7920d0ad914ee2008403299d036e29d89431bce28ec06d827f19e6291229dc0db04fe036c4cf94df149629146f38a3b0b06164431a8403080a14ec8e28a41015228dc3088403115114ee4cf8a4b148a1e8c3228a15075a02a451b92b50a762264520888b187614ac91454df81b6100c8db8a41133e379c51d827f148a537c0548a370c2622a2a6fc5830b2202a431b54dd803e02c2527c31f0449248e49191c5121d285e2018405142e471452752298c2248a2477c8e1092223ba469d32911a5436e86d856891ab235461d88f0a9b31eac3d78a7ca99b11dc80052e5927612444a54b81880610145c0416f82de244a90cc4f70daa4a4a76ac5e3146525b630b899e917f28cc967896c8fb3100420286cd0d9627f42488a3c81b7036c00f80110161036e3ec840307fe036c47388bf091d3a8e43f87d5215d22fe0e883ff080a1834317899f14961e94751887b111622fc4a18c3b148214c438c87411daa3f4a45fc549117d3a8e97292191d45310e61d8a40917f07443d2856f10f61f942018405078605c445f8c43028a290438b8528a78f1554520869f28a9036e6f38a3b11ce074405e90450ab215545258a41243221fc3ea80d981b60362822c01f002202b23eccde71476291432288e7017a411452587a301b64f1c3ec504591ce036c5228de7147602f482253c78392244a822d0451482074406c87d510fe14b48ae50458806101439185210a56411287ac5551875428e30786649bcf196c6f34ffb942a1c647fcd1c514813a8e5208c3b1285379e2008403019e12824a2c1af034e065206dc8e7122601b44b64083928a4f1c06d843b00320ffc008840109f6020c7fc40db81b64f1c20084051d461b5494984f5035e069c0ca87071bcd3d2620084030c9e12826f3c43b00320ffc200840521463d247fd843d21ea379a851c3ff1fa5402600c920a9e93101476ac4bf20113a8e9e3843b0b2a160c1ff84050d72140c403d0191fc212fc81140dba9b218bc9e3843b1d461edc6aa801f00220f940aa872523461db440386510fb6536ca6680da9d4730ec1ff8ea308123f4a751ca59143628dc4d390a306f623ac13f89cc8ee71dcc7e38f3504aa3a8a3b9cf490ee63b52a6dc3ff080a40647f084c11cb53d2612982591e9153663b8843b07fe162c20294a327e14f1e61d83ff080614fc2a0852d14b24f1c53d50a38f6648548519166928b0ffc20194d90a7e15044a293c712ad53660118011022e0ffc7e984051c9e130480454d78e0e484261dc157187553562a5853514f5534e3c784a0a9a30e8c89b54cf8c9e12628e6d0af239a33d2a66cc8b0e4a0b9c3b654cb85360f6a0ffcd1920fa03f40ff54c98dae0cb42e593c482a305440888194a69f4d3c18346a196ce2ddc5ba86a116c1531e1ae83591621) (ReplayFast.packedGroup 6 0x14bc2b488810cca267c44346658d961b344f2905711dd12564ea8dff11e10666a6c819901b61994322849513aa23c429f87c6833353640cc849511e214fc7518568917b3c24041466594ee035c4eb454b8a6e04f4332854b117a191432489d6917b536424a8a770a7e4da443f8895240a26ba332d4d907be0364200840514ba22fc52c81970a5a1c7452b863326d1152ea6c83df01b2100420280db0a96297445f8a59032e074c296871d14ae2304319c49110f2421c500454b81b614dc09e94d90332125453b81d322ea26ba24ac52f092906663be864514ee074c0a69246827b53641ef80d914d2299c0cb852d0e3a27f42b486cd1102221c32389cf2622036a06cc0d90cca28b206cc8c5027a100c20291c501b2156c2a540d9880a100c8e28a79027a297c4628a7d0a7e4da443c8859117a18cc06c8a6b08aa46d40cc9175136d03666f380d88ccb04f452f88c514fa14fc9b4887910da18cc332840311ea2a0c8db8a79239627ca47ac13d14be231453e853f26d221fc44a88bd29b2428a462c633027a297c29f8403080a231453c91c5207e28b454187a5271e21ec44588f52972020a47ac633080a231453c903f150604f452f85950b0616442c586172739231609e8a5f080219949708a6b0a7e020c8a1887910b247bc51e46338cca04f452f8401080623d42ae8a790c664b8490b8a6a8c67254c47a8a79029204f452f853f29b218cc46248f5880610148e28a2d12a6071c09e8a5f0a7e444c6cc466591ea04f452f853f03a215ac43f87d523c627646f390af14d5141620184050a52207c290413d827a29f42828a790a5a26144ec86650f8e23d2332c98513b2291443f889510f220342828a79027a29f445e94d90a6e29ac3328cf5148e095c8fc80a912a52616522813d29b229f445e887f112a199409e8a7d148a221442080db148e1844541898525ce254a4c2c5591309291e2ca85830b22162c9ce4a458a0a29e4296813d29b215a24f9c53714d5261609e8a7d130a42a405488f4930b390c43f88950c1a04f453e88bd29b21992282c50521ea254a282c6a71506101420191c5145a04f4a6c8984827b100c202813d238a1a9c5168a830f4a14142aa8953130b071c1d78147217d141609e86a715061e942028403238a28b41ff8c3b12a6071c1d7911913e504f60418505150604f453c852d07fe100c4db911912491416282813d94f204f42ac89530a5a26148a18082930b05240e3852d10f61f94319816c827b29e42ca85830d722a0c2af80a9027924963d283b92286458c896450d87fe10147e784cb201504f620287190a5a23d4950887d10f21f744368a450a1a066c09e900b07fe101472584cb1f9d04f647a81d1020a24944c2813c948b063c1ff8a45098613047eb4a4587fe290672984bf1c7918ce08489248a9716542c186b914be29f41ff8405150618cc2a5860f203e3f9c25f9026947b09fc4ec4a3b81061f7c6bb49918802100c4c849e78802101436589e6923b16542c185910b16100420286cb0d9a2474248890a946f0d441ae8460946707349964a178a9244da50ac6491899248e2018405124527fe23993a893fb10042028a030922298a477c401080a23ba3a2c401080a049409187448b7b1eac20084050dda16f44f3c6cd0e8927962008405138212444e849cd880210144bd849112c9272620084050d961b3497249c789d2020a4d3d40f10f5268e1dd92aa93431a0c077499f8c7e12624c8c0c7094125b63f28839230d250e0da879e923f0ffc202891f29b612f42638fd890430be4410491f87fe10147208e550972396a48ac5a926b5200e36b832c81df03bc1b78299100643a2087d145021d141e0aa8390821f043c21d900905ad043e08782d701c6004423994dc821f269c087839b1d8224542ca80230806247c4a183cf236e15641558991135e020c28382b30a5a4bfa4a1c5950b061b0401180111285247e16b801f25d104767a882bf1f3d043e760891507fe247c7d392df109e1fec087896d133e10147de83ff1f4e008c008811d098238e24cfc4051f7a0ffc7d385950b061b042ac84b91f8125b601180111f8a220c08d8e38821f0ffc7d392df1092229c2028fbd021e12fc7e2410f8b2a160c36084051f7a100c7d883ff1f4e1ccc0878fc30ec23f045c09032926714dc4f5491f922a264448f89330766020a283c403080a3dd47b985071ed1250e08d885a923f0b5c88680a9134d245648a82af1d82007c00882d706ca1fe442692df08e641fa48ac3ff1fa1244e01485a3111e07da474c5c31ab90b5e1ff840127fa0b5a2ccc29b065a0cac3c6934685af506c2c182d713fe166484f85832836162c2f486731bbe25c40118019003e1644008891500da23a413f89a1139209341048ee51ce2095478f42d79bbe506c20084050922293416b91451226247c1af8083122a3394528491fa8363e3c489c97111cf08bc76042d7a8360ffc4f388e705ae244c757482180460044a5542d7a836247c4f382d7283624541a8897085af10144738ec9097e239c2028ec908063aec4f382d701060e746bb8507142d0b5e47384051d92279c04184c105ae208441d9186923f506c4f3891392e207b44d148e78b06004482448d58b424c6245fc6470c8a27346f38a54917b191c3228a6b1bce2762454c78d0f061c5244cc7b5283d)) (q (ReplayFast.packedGroup 6 0xbc822801f0b22468c12680db0e4a04a451d8d77277a40c2094c13d0a5a248a093c52d0a86253a087c14d0046006400f8011123100be01780d90252150411e887b111621f445581270f5616542c186b90dd6100420284910ef61d0c3a084fd021d00be06c81290a8208f443e88ab027a00bc4fc86cd27560d1c4b4402f81b204a42a0823d10fa22ac44087ab05f6100c20291c5005e0f8436693ab06860d1c06d814b110e1c644bf414b8c92257a017c4050806471406c81290a8208f443d888b024e1eac50487190e8600bc06d83b9132900be2ca85830d72049c06c87ab0252150411e887b1116515438c887910b221f44318881110a0bec00c83f50b16100420281c3044e270432480bf23da471c443845b08b21b1436586c70d92281427a890b024207343f0850b029613342678f1d0b4200bc3cd4129824e03642028403027a28c48e28a7b0a5a08f443e88ab0b7a16542c186b9080204a4508849126fe29d2094c3471311049e06c87ab05f604f41ff84010806101434f86a50d461a749c28a3113ce471453d852d047a21f4440886908aa11640938a1107c204a453a8251097e14247e48493110d09462ca85830d7203642868250824f10142018a31238a29ec1fa840109220a6c53a84a51fde135c7b58423024e0782087c10f228a096476942fb8b2a160c35c813d07fe100c20282fb1fae402c80884b909824054520840b143e47140c7855e881710042018405291213f217dc13d01b2100c202869f146229bc8e28de70a6e14ec53d89dd11f22a0429687c684a310042028491142224a42a581cd0e8a0d248aa423d8f5615a20a6c14d027a16542c183ff080610147e68ffd08aa102c20684c10972401472490010d7e1ae411e82fb10421d847b38eb91f5e400c12c825088ab0ffc20184051f9a12fc7fe414d8a7e11540a68405207e27fa0a6c0d9027a10142018455238a1eac23985950b060ffc35c850514621c5c34f814d1fad11565ca813d0a76125448d84551245125606c8b950a761eac2b4887d1156125429a8455267e27f229ac0d908021014504849114e21ddc041449581b21eac2b4887d11564d9a1efc401080a288c24889f8832f1e343b6414d8a8a11dc4d3938e827b036409e80830e36074ca0b413d829a04f406c8401080a255c24a849114ea0f7c530819721ea29ea1efc13d0802101424a849114ea05344ab80d90c660f7c53d9135094a21c4434920312510f7e09e814d12ae18cc29a80d913ce0f7c3328a6f0f5615a443c88850fde210432489dd01b63bd44c4477783a61eac1ad87768c6714ac61d94d4892b125409e814d12ae14d406c89e707be100420187ab0c6629ec296854b10f21fbc31f8805093229ba402c64913ba036c1cf89ba8c6703643d5813d142205344ab853513ce0f7c61d86650a5629bc2b4887d10f222ac3f7864913ba3af406d4495827a28440a689570a6a03644f383df092a30ec29587ab0cca29bc2b48879110a1fbc42086490c662772332c13d029a255c2018405100a1e3c2008498892b04f453d8a11029a255c29a80d913ce0f7c3d5852d0a9621e444287ef092a2104319c0db06864b8a24ac49513b9152e46081cd125114d620184050e2e1c744028a7a829b020c06c813d029a071c3d585430ada221442083a125c60d644c444958c92191c537853b150105361d780d902ca16542c1813d0d720db401183ff0022101434f811707ae3eaa09ec0d9027a14d40a28b810a5612540a68082892b04f45c0852b0a6a101481f83df01b224b43d5856910fa221445587ab1392051447e81cd092a0d740cf86ed26121a64261850c892b1004202912526c64b920ccc1cb280d05363d683a1061d04f606c813d029a26bc3d583ff0806066452c862f0a76299c24a88f10152123c4a7852b028e462224ad21310f22214406884122ce036c50689d4833314fc041839f226d053609e814d010614b48a1887910da12548e5853b0331125629680d9080210140cb8a5709224c44500419981b2065c319414d827a18bc1ff8403029a1564247414d8a5a03640cb87ab0a761c741ef8401080a22f44e489491296124449d931101b624dc32487ef10f223040e688fc827b03642008403080a536409e814d14ee065c2968a730922282c0cc849501b6275c324948914d112561a192ff073e26ca0ccc401080a065c539849114161b3438e852d07be45443f7895110f223040e880a911e5053609e94d9029a06645338de70a6e12520ccc199101a191470980db13aa02fc8ca89ae833321e489390a9129e02a44784129894a04a20a6d4d901b205340cc85370a96191432389cf032e14b406d8633a62227f22a5d4d90a5a436a0ccc71d07be03640cb88ef0d9a06643f7887911a50666322864711da379c46e414d829a1c741ef81d12552036485488790a5a06642a586cd0fde19143238a631bce27422a5c63319c10666854888510f207442008405033218cc3f786c509ea04843f080bb017a152a319c6450c8e152e4fe8de713c90666854887903a21b343f786450c8e066406d8343292d06662008403080a52244e7413da9b20f7c06c8401080a152c09e8a5d117e296447581970a5a1c748ae863314ad04f606c8401080610140cc813d0cca29dc0cb948914e519960cc813d1bce125438e8de729b20f7c06c84010806) (ReplayFast.packedGroup 6 0x14b451f8313236e40fc39183d121f614643b486d50d7d11560f181e70817404c76182551e810fd60e89374824f07940f382d702d6194413e81b104fe07a447288db03a60fd447b9457024e238a1fac27f11ca27c446d43e1a8ae0f4a0b5c2d708aa05ac1f085930b0a163414580c5167618dc24b80e3274212840c990b125620fd21f0c45505ae40b452d834314a6191451a849703a60cd405f416b88aa164c16b83430516125c19a80c516761e3c3c385850c6e10142c690b10ed6038c25083e114a605ac52d43e187c2102a250c1e303ca3602205c9b1081629fc30b8fb8892f078c0f2849381c6511a0b5c16b1469115614582d70b0a164c24984970c6a11542508a43229e29fa250c2d708aa128405484cd133624bc50b89b8899b0b5c0628b3b0c7e18445248cc112a9128626684a108ab02a422a44cd821e129605483d68943078c0f28ea51e0608ac0718dca892f124c08782d7018a2cec3c7878703c63be42a984970c1a02a422a83d30942266c4f181ed1d3d128616b8455018a2cec3ca81e903ca1284252833506960cfc19689de894b0b5c22a80c5167618fc8cb44a1936227b48c388391012097a24bc76f01520f4a24ac1e903ce4b6a249c2d7068602a422a845b226e28e45218cf31281116e2a1852d1299116649792ab135911561cd84050846266c4a083ab1425108e211892f0742265a211c39f076e24f2210d37b09fd10364cd8a49075a284a205c9b114860e7c514440583d2079c1c8839303621e3c59d44038b0a16342f444018b0a16342f543ff836e09f21fac3e11362185c53f43e18c26183c4dc43df86ae464a1a1c0cf0cb62cea16bc28305ae271489b8343274240b44e5801d0b26151429789db13a6136c23691b686870b5c4e2896d07ba24d416b834313150f76054828086874ab44e9810f1386150c8bc42d7931627141cf83b90762270c4ed82d713790c4e00e800f1f4602b217dc7a32451043e0b0810e85af07a40f383cd2261099e32a827c84a3004499c90e6847b108442c8865092e1dfc9824227802202949034219843215dc14a41c389ba327a0cec3950722181c8eb416b83a6191405f414d84da0a0a0a5caf30c222bda09fc6f70e061e7a09ec0110e521cb4a3341298056418a087c1e903ce1cbc1cc40db8a06311a05fc7b119d1020e27a84fa80230044041407f83a24792011c7d500450046008801e804720f41f5401f8f664682008c0110b2a160c2c8858b0046007c4824023a84a020a00fc08300220edc1d8839f003e0cfc480401f803e0044487872511fa241c9de890a803f004400f892913e2020a00fc0110b2a160c2c8858b120900663b0863a8023004408782d70802101400c849109f5006600c80828023004403f8023003e020c1a089f914220e8c8a74023839a007c2028083068227e450292a91fb6282481f893a8023007c20283090022020c0e58357139a25a49548fdb12fe40fc49640118022008c29b812901b60d5c05f90f682530a0c011c5e30045049e1cf9422821f038c008d10d002101fe90c802280230b5c008802309ee007c202808306ae25a44bd8fdb292a24b44bf8c3b207e14aca68898880330d041ab896480230a0400c801100fe10046f380db06820d5c87b89cd11b225c4210806f1bb1042ea10921481771e3c3b6401f81060d041ab896501060d341ab8963003e020c1ab81cb00460cd414d94cb02421b5c9ee840507ba100c8e2897f13121e9c38c90690a6224b41e5914512ba0bfc1dc86991889007e041834d06ae0d0400f8de7017602f44bb40bb81060d041ab896501060d041ab834d003e379c19a80bb21ee236413f80230dae4f7405fc989130619149b2861112b902ee0418357069a258a00fc403066a008c200810b0dae007c08793dd137e237c05f940113d5007e05c8023003e16442008403017602f44df89cf29960a6c094410f82160cd4093810f12be02e47a480bf12ed04a60d784a10f1e46fa093c023003e27744fa88f9017e532c14d8a6f035e04a4401410f82160cd4011801f024e043c4f789d729960a6c05f81af100629a4094c9910f1e09e41cc412780461b5c05c84010806237446f86cf226e02fc1cd88ed29a64f6a087c10b033a101420191c5066a043c4ea89e50a62450c43c886d22d9043e05f89330c8e101420191c50046532c14d81af1006081c29b8a670a62450c89b8879073620341c8823304cd042e2008403138202ec05f88e12802280a06cc6d7066100be3e287e302d5008e06c810f03861014201810b238a04a408781cd01b21eac01189c9024e3532011c10b005e129c1468725080a100c8e2810f039a036409e8023277a04fc504883f0a5a220446040238b2a008c2c180110802101435f811b0552385c42d413f821e271c06c413d839a1eac36681230625042e094810f039a03643d5802f029a04f42008405143624fc0a586a70ab2289c29688c110fa1f7445588ad027e0414085891f13c213f41e884d3128a0f7c27a86cd0f0a1e347b286ec83870d6c041414b821e04f4091812507bd04a606c810f01060d6c06c87ab021e1004202912710fa22ac9ca81430242019416b84fd09ea1b14378410f81b21eac094810f005e02a447e912710fa22ac0e386a7024e008c0088117123a0ffc200840522561bc462784fd09221f7a094c13d121e))) (q (q (ReplayFast.packedGroup 6 0x5c007896700fa243403683f484c7051c05481e903ce05048988263145228640d085850b26265c31b8613092d098e0f481e7028244c450c81a1028e00742c984db08da284c8db8a250a5e44da0d0c375028e02a418785930b0a068432f863703d2079c0a09131132e0dd4069812707c6078c00e81e50f5e0c4c1b8836f1dd63dbc74382630b4642046db804b0fe607348928571135622149bd936313250c4e18781e703c639ec0f28ee3003a42046d6822b12b10c3e0d0865f024e078c2c2859303ce0c3c11a83110c6e3082188c3750152051a187c375028e02a40d0865f03d2079c0a091310b0a164c31b8a190c26078c0f38ec504cb094c7a141a186ea051c0f481e7028244c400e859301520c3c18884db034211b48db826503a6284a188c12703c616142c981e7145218dc11a8c2083430c3c0a3814106ea02a40f481e72262049c00e859309b611b48db8265143a28640d08a24861f051c0a08375015207a40f39131024e00742c989971362269426d846d135246dc0f94265824e0e7c51a8a3901ae28fa0f9c0d7135905c6063904e80ff1ebc03f414783e6051c0f481e7028244c4211899a828f07cc49781c703d2079c0a09131132e051c0b881e506ea09947748377125e049c4cd9187107e20dc41a880d1a2e26a406384cd294e114c17d89ad20764e8217dc533215509964cd8959230e0de441f41f382e2007400781f304ca095405681e903ce050489884cd0ce6125a132c1f303c63a7a0f9c1e903ce05048988127046a24f41db8a1282e305c40f481e7028244c4093826103ca266c4ac82810506108c76f918707be082441b8da9132620349bd8cf503e64b844d4417183d2079c0a0913102e2284c211840503ce07a40a0913104ca259a0b8c171075610140938261050609944b5918706f620dc4be880d19ea25d48c093a084cb079c2824171880a049c25481e903ce0504898812703c616140f2858d1282108c8c3837b19c63b7c73c8837129a2034391892b19ea08a41ef89471e4e36a49708449183d0506267854104ca133c0a0812704c205c417d830f0c2e0f7450c430f881a0c3c6308fb8861f099417d8a1302e210342678593061e52647e3430f8aaa28940e98ca285f705c42068141024e164c0f3823505f6526479b42fb824e09841408141081a049c11a84cf0c2e038c054831307be25ca0b8c265081a133c0a08127003a003c0b8893d046a02b4071831307be24aa0b8c265081a133c0a0812703ce12545098235028e477479a882f105a20a43f38811116e05c417d88e514860c441874495881a44da188c00f2036529a187ccf51471099620684cf03d2079c0878391092a0554132830f140e4aac49c430f83d2079c1c88155021e133c187854906210c3e0f481e7072205540a0812704ca133c3d3814507261c5c20681e303ca0c3c26b892b0412128226bd1d9039623ea202c01d001e02b2188c531129909960f3849513f610340a081e303ca09942028127041225aa132c1e903ce0e440aa93a11282133c0878a3f0a7a12544fd814507261c5c206812707c607942468f5b1e6a3c0418882650f4a1e02206c4cf028207a40f383b9078610342838940899f05040f481e71492133c1cf83b7145e141c4aa44cf899e23dc0a0812703ce261c26b8209141e125451782350a0b0f7c0718da889af05040f1859303ca079c7348edf04aa526478144cf9a46049a22cc1d3039a24421bac12704c20a020a0c459024e09840f2899b137225644cb87a70746074c8c3883b107e20dc3ee84cd0502050477e41f3802e16345bc414181a6203409381e9002e07942c681e70412264c9bd814107be33d46d489a916f24b820a0c1e903ca049c104899326f626ac2cb81e30b0a164c2c68265245a1b143658333065a4e74090833506f20d7c4818375131e050474181f300e6230a1bcc12707c607a40f2820904c6264c9bd89ab06f2240a266c127095309841414459937207a40f3839102aa24bc22c83bb133511660f481e70722055408784591335128676f82551cd1125e09381e303ca079c7818ea51e6e038c11a8dcb0456259a24ac1e903ca079c1c983910f1a4db2202cedf1cd2095478143f583c6079c6d48d8f04aa19cc6e543df83c607940f38edf045639e21a1c5970b0a164c2c689048627049c0f383ad046a36a216bc22d1ce105ae9bd84fc824f049c16b816b11ae09fc0628b3b12b225ac4c0863f0f0e1e3c0e9831312ce0e7c89b91990a561834309861112e6038c054898709524f22189c10f080a12544be839b285624aa0b5c16b024e25aa0b5c16b05ae049c1a180bd0f6625641cf919c82d7049c16b816b05ae049c18981e903ca079c8c3883f11020f7c328896704fa043c0d8897d28ae4a844c343df824e26021a1c34312e90c4e3d9834303d205ac89b9187257228740878a650a6614c44a384a714d905ae1cd840512cd049e09381e503ce0b5c0b5865104fa02e40f181d106261ecc1ef8d770ade512c43f806523050f7e0f281e70ca209f405c87b307be125c25083f5080a0e6c8ce44a18a8226e224bc0b907be06c42cb81e90b0a164c2c681e728ae24141fad19d073e2432189c2d707d205ac0f2827f03ce194413e81a9037a049c33983430b2e00842c2801d001e28e44cd902d015a42bc3ea887f0cee0fd4524855908aa) (ReplayFast.packedGroup 6 0x34da17dc01126710bbe00886d285430044a2942998022472211bc01126b908d6008946684630044a0e420d80224ada105c0112595030600880c083e700448fd41f18022426a0f7c01121d5078e00882a083c3004432641d9802222720e2c0111fd507060089090816f004405b4147802241020a2c0110c7900960088024821f00442cd40e983d2078c0f280e91cea0af477740e983d2078c0f282d52641021e0f481e303ca383c6fb400f8042003c08d407d824e0984140807d000e165c2c285930b1a021c1a28904810f001c0748087021e265c03e8cdf02820e6c09382610b0a1634141899b028e07bc49787b71df207141f5883b107e20dc4128835101a0c5468b89ab13521594a5294a7028a1c8ca45879e828b114c4d6871d05f5043e0a083cb079a043c49789b9135a268c4cd408780fa001c0a0839b024e09844c7833905060a044cd814707a624bc08781c5135a0fac0a2883e80fb03a400381e9002e079400789930382263c25080871006240c1a88b4303b2236c03e81f08383001c0f281e913264dec4d5812704c20d0c0f089b51686070414041f180da36720e0c00706ba051c497899b03823ea20f7c141028e0f5a0f0c1e903ca0d7c40141d9828e0f4c0a041458fce07ca074c1270412001c4c980e90942001c0f281e9024e09842c68803278a051448140e9800e07940f481270412264c130858d120603a440193c5028b1b140a08007136a0e6c1bb899a81d3001c0f281e9024e08244c9937b1356240c0a0839b066a0d7c4cd89b5039650ca003c375000e12840938261028207a40f38283028e19cc1e983d9021e021ca2b8449028a108c503893900cf14cc45d400783c6079c0038e7b024e08d40f7820b041208340a0806705da0bac19a826105060a040a38007073607a40f280e903b24dec1af845903c2043c5098a21286628aa0f0c01d001e02d42cb802103c612dc27e845b1d9e3b4c2448c4e83b305044fb83cd141d03a600e800f016a049c130828101c608dc0a082ed05d61334157873307ae043c0f881e103d2078c0ec8e8d1db23824074928f05de365c01387c083c3049c11a823902820bac157859703d200840f185850b1a185414c81e11c0a37e438990d90bd608c4701429982820bb4157859703d200840f185850b1a3b4c747871321b217ac7668231895212da0f0c1e903c61ce40f08e8b0912132c74241e181d219f40f041f19192233c4d188d083df050403382ed05d60cd4093826105020a0c0a3865f000e133415781e903c600740f281e7001e08c47318e651ce637dc73a87ff047208d4074867d0b3e220414c80b5103211cc453861909922ae48f04067800e133409381e303ca079c0338e671cc608d424a844908460d5c4844067824e09841408283028e13340a0820900ce0f340878087089224e450789a3140d021e093826103d207942c681e708a9019e093820904c2001c2668141073607a40f2858d00ce200c9e286c503de021c11a890d14260ddc515408783c6079c73b822d010d07be09382612495019e09381e303ce11244fb8909046a0d5c73b4007824e098414081f1099a0abc0938261028207a400e81e503ce003c07184cf05d60bb41418147016a001c0f78dbb1bea36946d98d8500ce19f41068209047208d4074937b119607820f7c1e704aa35e46da84cb099236ac2448db080cf049c2cb81e9004207940f38dbb1bea36946d98d850cfa083411c823501d2078486c88cd1bd2043c25b400788e6050417682eb03e207bc157812703d216140ec81e50b1a08ac26b8235046e095424b8f231dda386c03380730cfa03a478f82990e2620742f5884d000e1114225889b07f23c1226bc47303d216140f2858d03ce38347738edb01d23b9438985eb06d210ec22583091dc24a3c940881c899f078c0f281e71b0e0954267822b045e373a267c1e503ce369c1148d9a899b049c1309250895307940f4937b024e09841b485e30505128609382610502049c13084a1028e0a0a250c011024e09840a082830b2e07a42c281e506c20dac1e983d90dae41e419981b91909125e0a0839b121a23ec48883cd021e071449389210a7a328a24ac12704c207a40f2858d03ce200c19593c5035e1e341cc8a2b06ba243222ac32b278a06bc3c683988847049c0f181e503ce082419f84228893049c0f181e503ce27ec4888209068a108e6e78e66836706cc4a1440d83a6525a202c5d109d50fd607e90fc852f04ac14b43e3879a39b21efc095229503260088261024e03221eec1c722710dee0e09152867b0cf441143798f4a4e021bbc35b19590c4e322936486231e849ac430f8d1231fa131c1c1211907ce0e285ee828f07cc0a38141032602a463081410736078c00e81e508aa4204a2592fd1492151451a41f39336051c0a0839b230e20fc44081d326ea26e20a3c1410736049c0a381f3046a50944cd41f383d2129c0a0839b284a284a0d0c5a10c31051e0938261050205041cd812709b6051c4cd8cef1351051e0a084db07a2051c0f684db02820e6c09381a1147233d48c7880e834305041cd9190828f05041cd812713c633bc4f44141824e098c0a0823503ce06847984141828213340a381f309b60dd20f9c141028e164c188801d08da46dc1318127134a07cc4d44263899a07a40f381412262265c13188e30342)) (q (ReplayFast.packedGroup 6 0x11464b844b191a06b465e84cb190106b61a48045890e0112077cd751aa501166a981bd24ae19941018d5b01de06b41ca822f122a1fdc44485a90ac606f40228d550ab61ccc6a984bf22121b94354867921da353a101c563037a01146aa855b0e66354c33281ad072a08bc01480ef0aca351c30a85a703f21fdc4448cb10d5106f60228d55091a06b41ca822f01de11cc77f81bd005219946a385a703f21fd445387f90f9e354c0228d551a860adc69885f3040651f46968d21009a49340c988b519561fa406994748ccb18b46a944878aca10ec27d8d52872b428466c90a1008a35548848395090e334438384cb19b90e5688490a119360e5438391590d45159e97f8bd8856f01146aa85630ace35920d6c1ad056e354a319c1cd0d9635822b8c1492979105622885c90bcd0e5666b8cbd193506f602284871aa906e62448416836b122420a41ad835a06e40de81b5072a35d468a4395872a06f40dc81ad036a15c4686844b1a2915c62608d131972132c68e4395837a06e42b281ad036a34541ca84fc894700a411591ac872b329465e8d130e0e456468e84bf1a190d2664b8c91097e323215ad12106650ac62e4845083fb162435f40ef83fa0ac4a2d834901de0abc0228d551a020ad49e58cba856b0ad46b782d519b10ac615882b58b5a07f438480ef25a246cc68042b1856a03bc15780451aaa0ac466e8d071a520b3c9e58cc2869307f415bc71322110ac60fe8565056218f469342b185620ad4168834905a20b4c64d80ef198a03d4157882a85630ad41588cd71ace0b4469242b1894632e465e839483fb0ac415781fd1a3a0adc68482d105a633248b08ca4856f0ac40fe8d1d056a332416a866519490a3600d824e83fb0ac40da81bd037206b434f40ef85620abc14682bb05720adc0fe857101de32920fec1fd198515c63849109023e3362146c28d055e15c4319811f24e118ce2b882c1056206f40dc81ad036a18cc68e869f8c5a3452319c57128b6041414680450c6635522b8c28d056201146aa85710cca3294a2d8633a8b218ca0fecd1d03fa3372332c0451aaa064484e45718562342465386650ae207f46664665856234248d98d2685630ac415ac2af023d0ac615a82b10c5a1992158c2b5066a0abc0228d5503721e5c15893cb065d0ad635382b501ea0abc022923d1aa90ad615a869f1a0d1a9e3538cdd059a326a353c2c90596330a351ccdd069312fc66842b1866a01146aa90371a2233dc66282b1199904561708114868f19cc921407b86920d1c03d469f8596331215ac2b50566337234ec22f1dfd199e333835106962c22333cacb069a2e92332ccd9059232ea2b8c5711a520adc68346578b9617a232ac673223918de38492748ae30afc1688cf889f32f8c2988be8872b158c2b28633108e18dc65b42038aca159c222948081df080c66440458cae19942b8852b0f221e242b280450ede03bc25e83950caa112c27c4655a94232ea1cac69d01df195c65c8d4e808b195c65c8d4f008a199431486570ec61e440da84bd0972199c34f800d0036195410180f5072a093c3518d211a6234f46688cfd19ce46cc67b868301dd1a8e82c8d528d3f12f42b8869d292632ca34ec4b91a69199e2b392868ccb15c429685630a8615045ae46578cca353c65e8d5b0992195a332c4bb1ab5195e3328cba8cab12ec25c8cc31976416465545718ae2195465c865724ca32ea32bc62d0cab19542b88665099212f42638d670cae351a332ccc30976131465b8cab0caf112c93646558ae235bc2648cba8c9b002c00d811a8ae306342b8463d8e2613f22f7c7090d7915c602285ef0152158c2b385410a5a31f431e81d1017a195432685708cab1ecc638464d90fe1f540b7463d8a822ac22f7c1b50a5601140d681950f221e243b7848b0eda17bc32a852b0f221e243b6862d8aca16f2077c25301dd17be65e85651abe16f638384fc808b17bc29581ad036a0114332864d0c5901162b185bd0cce18f434e8045023e195c2b28563197a34149d29240808b14ac3c88789008a34ec3b48cb91036335c25e8c9a8d3b14b460981ed1771199e2968c408ccb16f42b1863c8caf335c25c8cd08cab12e469e464d8a561e443c483d10ede1db465e8d2b0d66442469e84b91abd18f62a0863c8c9349e458d463d8a5a31ea31bcd6705aa335a319c6331986326c15f8ca08c6749fc68382bd19b917be2de85630a8614b45ad45bd8b7a352423a8d351a7617ba316c3d1032918860048c948c2b19ec33e8d391a0a33f22f7c5bd1ab211e46a445bd8ac6159c864459b8f2a1e1c32b86530b2b162c38a415f85da057a2c9c6270c5a043a2c8c6290c620bba2c6c0331559162e35a86ad021d16168c28c468b07061c83045778b5a1c2435d456f89064c022b4c07d11fd155616a8e228a971c8c99e453d8daa1c5229dc7af0ccd14de03e89728a6b01f44ac45198b5618d2286c05f2589142e2f085db021d14261ad934c8a0f0c7c3714505876e44da275c5431aed135e8c2849d28c9133e12a85a3109e21243fd88a706ca18841578733250513362c685cb0b92018c01244a98bba04f4250c45302c5125e04993e0892b48745fd91c488b70b0c0fa4459808648d2008c01129611156008947888a700443934449802226620adc01102b5108e00890c48687004490343158022) (q (ReplayFast.packedGroup 6 0x3cc416589150ff21f3c9538e1f022a26b24e8cdad04aa36424e7cec1139b095479f49cb9e523e4a4b7d46104fe475a003c00712dd27265898bae9353079c2eb85e3135210c436a8824938f0f9c087891f0d1e4f124e2c4df0d2d270e37084fc93832e9c5db8cf116f926fe2ef85d903ce19dc3378931063e004c3168248937b181c24349bb9bde08bc76849b99bc608bc76249b7979a4c741a449b58df61ee40f39249104a1e4430392b292372e945d88b7b076233ba04cc249123602624b3c3e506fa1a7c351830292cb25941f3895d0706259a1c7c3e702661b840df838f090d25961f3824b0132181c4b249b395862b241a78ad2936311845c1930b158526be09986e105360cca371c5c70dc526b6195841c93572fe462d83ad18dd26a612582490b0e483a4a8c95118d20eb462c49a78f6e1daa4a8c3b9073e317a477c69305fd18ae312862b016e254231dc7510bf618ea45ec8ef117a0b2c72949a58fd248824d1c82507a9268604d930e933f1b146b1499b86fa0a9c2c792b2930f1d644c349998c16043a4cbc62d07ad26560ea817b014a1c5c0d447298e5a1ca428549938b5625ea4c8c7032161263e2e588050351262e4c083d89313175c41281c507ad16962d285a926263b624c3c6850d7d24be1cc8729125d26162ff8d7124760bbc3ae87148e8716aca2680810eba1d443a144978076125a4c1c1391ca1260614d83d6905720ac243497f8f2a1e1c38a49378e460f5a316c3e5090e18b449b497d8c1611224bbc78d12ed25ee3d086348847027c211495d8c0e25724bbc60b123d25d6397933a92e700cc98d858c92e31d0405a496d8c6218a448f496b82b206fc07c839892d32a6419d8a869237004c48d4967837e2596190848692c7011421c495fa0ee327a4aec38504951a3634690fa92af011421b4955900a087a3afc7530ebd254e315875112a3247c243494f80b208924a6ce9d1d020b046fd494b814a06a24a4c1b7128f0cc419982d906d5250e3da871892830d045cf493f8d4e089249ec31f090d24ee26387e292731f8c2658fe8926f1ca408746dd90be1b7408749258a62249249acaa915160d045534747839a1d1a499c1cd151924be396810e925b1a3407d90fa8ebf1d7c243492b8316075a494c617164d249e8c58d1a8fd7249c26387ea924f3e0c2658fa0924713147194921899613247f0491f8dbe1b6c087452788a6056c293491d8c0a121a382c6f90e0a121a48dc01b0269246624383990d1e1b8a388c7510eba121a37fc6ff0e22121a488c141016e23d2487c50f0601243677c93be921718ec38f810e92131e843cd863a920f0254a56490582821edc11b876a920705549dd49018ba6293a470c8e10c6923fe09c8e5c91fb372409c8e3891f751bc8a4446d812e11b405a8587218e1c9a47cc093273123de37081330e8207ca393c20719be06fc0a3872691eb1acc479c7b50ed506a61128343028e06fa0cac1b103520652478c18902fa06fa477c8bd1c01125604a860918aa125423845138a260daa476d2ef076e0ee459b48eb826a06fa00cc5b3003123967be82d51c51221e4438fba91c73eb46e3843d1f49238617781c491bf1d5434248dd8da64f6246dc2cd1d4d23663a080b091af03d401248d381ca03740df48bb9a320a9c09588ba91a302dc3b448cf88a6216a466c741004914960ad852491970bbc464cef9038914862298520918b0b241668ed282d305a439f8b4e917f03e409a48bd85920b3476348bb81b20cc42e385e4916f1cfc39e901691671c242f5836b06d2171c6eb48ad8b4e00b4657489d828a13ba3ccc0a100491e2e3cc878b0e29221e16a8e3690e31c0c2f544a98d1e0aa200bc015002e004c2eb84a890cb19bc9e7485b8c0a11c228ec51d036521661c7824e908f401c7b68f3f1f6a26847ff48358a3e11c2417cf911eee1cfc7c9482d88a6149a415c453086920961f2813d090d05760ae882382b20092410c71727b12076095810290370e5ca04481983aa1b4a408c4490de5203e064827c900b017402c81be8ca706c486390350ca6127a3ffd1af09651fce16092ec8fdf05d40df47e38fc61fbc72c84c51c7d1fbe25c84bb1c891f8e72b8e608fc3033c86e47df88da11ac30285248fb716ac0ec935e8f8f50f46c9450d8b4607d2022c0450a191636022858c84a30114128413f808a04fa3e2c04528bd1f060228b4a8f4301149c8479f808a48023cdc04529810e2602283888f2f01145a64791808a416a04cc04501311e260228c728a1f01142874659808a19622bcc0450af11e0602294348eef0114a2e4745808a4b023a1c04527651d0602293ec8d1b01143464685808a1a12393c0451c491c7602291708e37011498f4719808a51aa38bc04525851c0e02292d28de3011487346ed808a3212375c0450fb51a3e022868e8da701148e941f1808a07c207dc04501f51b3e0228af48d9b01148ff46c7808a448a35dc04520d91aa602288b28d4f011488046a3808a3bc20e2c04503891a7e02290668ccb0114837462d808a426230ac04520bd15960228e7e8ac7011482a4487808a1e7a0dfc045037d10d6022868d25f10e561ac8d7686930114286843481df1afc64586b8808b354c02280ee856f00cc0718203a18202c2022c44f008906f62c485810bd106b62e1857a808b0114649862d1aea) (ReplayFast.packedGroup 6 0x6cc316823708a60a540b180a913563a7a0b4c4a1061e081c66f81e5022a177c2ec90a1012a09e4260803f0896037413f867701ca210c49887cd21e248cc393858f002a02a424489bf0c5a0e241c191f727461ae470282fd1d9e3a847a5816889430c3c1038cdf04aa096425084730fa209fc8de800900ba208498b8f308fa311cc3e6c0dd04fe0394498923300ba2372250c25904aa0c3c1038cdf03ca04542ef85d90f9a09fc87891bd0026005402e87d1089619bc33b88d312324b644bb81b30c5a128248cc17b1e651f4618787cd022a4b843e84823a5be0acc8108cfa8fa309fc8de805900ba004c02380090bb243c48e082590b4609541038cdf03ca177c21d90a101a63ce44e88f310f9608bc337867711a63cac18f81b3119e0a523e6c259061e079408a85df0bb210ec069809504f2130401f844d0896037413f867701ca210c49890f124661c9c2c7804700ba26fc31686d3070602d424491f70d723f147bc84011b911306187809504f20454071845101ba09fc33b80e521e248cc1c784fc861f045418784c108961a0e8508ec089830454187844d0896068c12a85d90bbe00fc79f86770cde09fc0f39249012a475c919858f0c5a130446993ff104513060a284c08a23051c1b4446b8a220f5a1ccc09708d6234c27383988a23025c05280a902f642ec469858f09ce13060a386e2803b0394009801d013e1d041eb8405046e1bc2235c1af02b205849ff8025014e43221ccc8d307320c9c48c43fb81ca0fea187c11508764284069830f01c627443418eab1cf6095c74f87cd08e611dc23d8eb91d86025c0c980b50076380423584451d8111ae04b8eab25c211ac28884c11d7d1f36737804b0b42226c9f78845288e205c93a836906d63b1c18482af05b20bac74392ed1c011a0e12a82591e723b8c79893af0456012c15793ef08e611ec7a0823b21c6387c16a8f44861f09fc08a843b2142034c92491d724664edc9f2860701c60c3c7558e6f1b223ae402580dd0cee0394378847711aa4fbc4229447102e0da41b5831b06124dec4b282af120e3a1c67d8161086a3afa187c11504fe48cc9f291d7294e038c303858f249210ec0698259061e42d401480e50de20d3c1158683009601e422287d1109e1f347d2838307f51f3646a8ffe8d073c3c03c87c90fa21ef43fe884f084e3f2446a8fec884f170c213886f09a60c24371434f9e0e11dc789430f84b2168c13f93e5294e475c30385f124664924119843b0cbe034c18789d300521a0c9d7822b00960abc03c93ef069e1f347d280a9114e26b41ec434f974e2ef41a789c08d07492413f923323ae181c9f294a704b2274c77e868307061bc4023840511a5274e6e3838301ca1bc41fdc8d3008a1012187c2590b46076c13f91d70c0e17c49f29233249210ec0698451061e00a47878683275e08ac9f780791f9a3e947e487c907f60df42e187fd0af63d7c148c29110dd1a0e12c827f276e42840698f071dfa4fbc06e867701ca511c4b28368861f076c6e68dc71b4237641fb92df07060df406e80e50de2170c42288d31b6e15ec273867d0d0637941878ddc822b500c08a491b84aa4ebc115891a92df0d741ab8c6690e3518485d809708e202a434d854b0e9a16b4438469b87b20f5c16c897488df10dc23784308c333cbc1298f7a88df4f6424194a6880308bc165943e852b081c66f899513a64c5a08ac96f04fe045420090a10cbe038c06e80e513ae334c6c88e7b1d8a3aac0ef85f504ae168474f846f0b9644bc87891bd0b5a0c240048013025e2014763899512e211cc44d88451092205c45386190e660f5c1ec836d06fe0abc743867d052911be2d080e32142364433b946101a639bc02589d91d8e1a6c2e4846f08e61f2ca2389d51d8111be850946108de3b0234dce6f0cbe034c9708eb70b861a6a4ecd2a50b5a17ac381874d0d711a6e6c88e6f009616841fb869b08e6226c3e58845288e15ec1b5867d05b23a1a34dc5a107ee42ec75c847711aa31e442288490af6229c34d861893af25bc07280dd01c609fc08a89d71e863f546f182531f722764023804b237a3c624ecc5a91bc6355c20090a101a627642e5912f21e246f42d683090012004c0979017132a25c423992df0f96211411781ed102e3e4c1b5831705d63dbc9768e5093b316a46f192a51e323604a218bb5055e1a94908901693af25bc85080e304fe0454200946101a6274412a89d70b9246142f58ee30b5a4ebc1158f450d4a2ed24ebc25504b23cc479c8ceb0b46428407189d101ca19dc33780dd04fe034c9708f3d009a2184117822b1e563b8c30f85cb21e246f418f874111a626549ec8487106a274e1c3848f0ebe0f5a430cbb116f61f2c23b8860822b500c08a49ad8e66186208ac96f214226b408a90a112de038c5fb85c904fe46144e98ec51e86403c12989d51f71274e2e485eb0b5a09fc8c290a1139e274401589d31cf6095c4ea8e9e88df172427288d302f603943a086770cde26dc9ec94a7086e11bc271851f090d275627283691a3e251a4e9c25504b23d147718f3104560da41b5830905b20bac79294291c3d0456850896f01c62fdc2e4827f230a17ac2d68115135b3ce475582551fa904565fb81151f2626b48074115a88e034c4e784e513a2045474a89ad883a46bc27f411584aa09647958f451dc6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x56c29143ab87562d22213c09f014a109a232d46f087111761c680fd0559115e1cf83b7168d109e1f38147004a06fc07e833285fb0da415682fc884b2eb41a28c5687fb0ff421b441b8d8e23aa200c5430a7e2cc21fec009262e0112151c6e1026641dc9dc810f25920a8c1ea43fba17a002498b880487130f9c004812f262e0cac38b898a87071a1435c4353946e0e0c1a58353161d0e0e230835d06b22bb2187c3e70cea19b43128952800f19cc003429585de209211dc029243d077e2968b5c83673c9c74882551ef505a6198833305b60daa08ac331297e0cca083c0db0a01023e0478d8904ae363a047c25504b236a2027c17b06fe0f5a010c04d287d005e2be85890d71001e337804f01ca001c083827f0bae178c8508017012e4f946698ec109ca1e444698605106a00843938ec4802f013c00385dd0bc6529c5e6800920a2013c2f18007294e175c21886d5179a039408390a119a63b041a486f109ba005c0ba817d0835001e08390a11d8a19bc08390a1009e178c047816919a6025c97085dd0bae1ee40718115000e233c38c86a315f63a52047c66f009e17742f19261009e178c0d9800701ca0374071810704fe4284069823b2142334c2ee85d70f723aac75b8eb90b4200ac46a8477009a17cc42293ef10ae0a543938e7b03be023c22e830f21e246f4402871902f6005a187c7bd1cde511c2e1908f0dfa0ff4269882b1d7d0a564da8ec08477038c6c841b3809e038c2ee85e32142498408acbf7136a4ff2083c04f04fe041c08a8d5701ba19bc07281b328de529c26a82650042403a0d9c66f1aae17742eb85e30f7210c49cb834913521b5411d8264820f4b8408a804f04fe17742eb85e30f7242840698ff51aae038c3378de3009a0e241878007020e025c0b488cf1faa0e0c38c86a30b5236045cc8f93174a0cdc45a4107822a013c2f1827f01c619bc1c48265061e001c07280dd1aae17742eb87b9020e105c05489890f1a182c22a41079aae4284069810721e246f440286d70e320024009805d0529041e08381b2861f038c187804e871326d48074115809e09fc1fd93e5022a096412a90a1071233ac798866f01ca273c010c0970bba175c2f187b90df61e442728fb3070e05ec28f89890042058a1fdc11504b20954a538389809e178c2eb84310daa2f349cb827f0bba1ee433780e5135233ac7988045047705ec4c44115809e09fc2ee85d725c2045411d809703ca081c87888cf19be1b5c37843838f7243c433787188477013c2f1811502d2038c97090a101a609fc9f28bf70b46095479e89d11dc63ce4026822b10c105a623f8416822b095412c804f0f7209fc33780e5184e04540f290f1237a1b5c38c8805104a005c919817b1e610456337804f0bc604540b489b504750c3e2ee85e3214249845fb423b84aa500c79c4169822a09fc07192e1009e17742f1816901a608ec48d92611e0d08ee9308dcc82d3038c02785dd0bc649849fe41158cde038c02790a101a6101c08a87070e2626d45fb82551e8a3cac79e89d1009a100208ac4070cde09fc07192e1009e178c06993fd022a42cc48d834e822b101c9fe92df109e1fec01882590b460954850811512363c3c7718efd10c20f7c3519446822b09644e88dc724660f7c1be869f0d4636dc6f2944724f9013e08a8169009e1114807401d81ca176498b89630cee19bc2ef85d9262e0fec469862d003a051211cc5a904564cc2027c16921423b14072827f01ba4b840b48115047211cc02781e5040e1f448de8cdf00122014236931711f208ec2258279a04a3d1a132cf4304a63ee211dc2651a15013e11c8473022a177c92980d32142045421d816901c609fc11c810727ca177c2ec847325c221d411d8f110052076c7ea8ff51b023c646ab8f430b5201e4378804f0f9108ee0b480e31bc5041e13c8f11005211cc0ed8fd51fea36048018f1907ee16a42e1807908ea510c3e49013055e1ef411d84251ca2115c08387ba84f342cc6ea423982d2045411c844b201d08e607286770cde09fc06e80e325c205a408a85df0bb210ec069823903ca081c87891bd19be0c240048047002609e423688cf0de20c7c19286e1123e119421a838300520c3c7c28f631fba08bc15993c119f50e0e6ea8dc51b76208c6f4427981ca08e41038cdf04fe46f4402805d002a004c00490f103ca19dc33780dd01c605a408a85df0bb242846f1827912ee1bc43168295046e114c0b180a913563ee213cc20719be10ec91989bf07120e0c13c430f8b524b7c3e5884503da08bc40b8f5519f63e6213ccfd51f2640bc34e423981a6045421d816901c642840d9404f8ffa1ef41fc804f0b86085c2138239185906ce7ea8ff51b023c646f185a9009e1f2a0b4c30f02d209fc8c24169861e081c66f81e5022a428497084a102d209fc87891bd0012004c00a805d00b209e4225866f0cee039446984c1036611cc98b87279cf6095c74f44c183ca11fc23641b38bbe17648508977036618b411b845302c602a40bd89ab1d4109e6187827f237a016402e800909424b841038cdf03ca428407288d304f211cc23688f91d5109e6187816904fe46f41038cdf022a12848e08451002643c42ec92e103ca177c13c88cf13861bc213cc27f237a01741038cdf11a619dc3378059002a004c00485d921e207942ef90a112ee) (ReplayFast.packedGroup 6 0x20dc4068389003a1024090812301b22d8a204cb61069a072c1f5883b0fba4c0a1c4c00704fe0e245af43fb8f5a0d340e5945107d503ae1fd801d0132038c33786730832001c05483d907a61bb436280ed023e0c3c075852b160616b44c343fb800e1064076801d0132047c071830f0cee19bc339827f0812511c8de85cb00120fec98b81d507b20f4c37687250db61b8419284d50b5a03ba1f0c3e107b1106604c801d023e038c20c830f99be0c3c11682291905106633787b90132001c29a84090dae09444d1440981c6026408f801d04fe43c4a2341ab81520f6204cc01d000e02640d58ac1000e2dd45b387ad04fe2d7c1ad83ed107620dc455880d23e62dbc9b38b63235e0e2610391851a2e4b845b6429596de46bc5b141ab8132001c07681aa842308bc98a41ab813206ac00e85031f1d06ae33b866f0ce60264157801d000e14d413f865f0bbe17640d58df30072112c108847301da3a5c7ce8dc3165e00a42d190f103f6271c3fa85f10f7d08460d5844b013200e46f985d9003a001c13f80ed061e102459741ab813200740718295071211cc2ec80070a6a19bc13f86770bbe271c2f883e7087603b4108918508a206ac4e186a8835706ac27e42118ce6001c32f90a11b0e08442d0861d1122213444d92df1b190e2614a83e701c6176400e827f0712102607283fa87134284a2340eb81d644dc6b18adc852b09fc87880e30bbe007414a430f99be321c1158cc6842339ac6df41aba6fa1292073c35b01cd03b60768c0906ae2b92076c35906ba2b72075d1371811039e5b38b75158233945b74099803a001c29a827f0f7219bc2ee85d701320f9c38c86d705f6262405481d50dae0f9c29a83fb01b20e2426040998bc619bc33982af003a001c29a827f0cbe43c41088733079a0f4435982fb17ce14ac073847301321e44850939b01da361c2b981b91126334c07587fb035503b6359803901da00d4a3840ed81d6337c9a992590d2e08a477d8cda81331acc33980070a6a0bec5f385d70bc61774337827f11321e2c22a86d50132414423e800b0492182a073c211000e14d417d83d10cde0074073879124ae42849eb80ec81cf1acc33980070a6a0bec5f383d1079a175c2f185dd0cde1ee444c878b08aa1b54187809984fe43c43378673000e11a404c80e6861f37cc20c9095001a143c9a940e788de4ff206fd24f03f5026607380df2656434404c841b0a2e182a108c66f0f72001c29a82110df620941eb80a9000e09fc87885dd003a10b4187832181c60a5684f944684230c84108866f0f72001c29a86d5104a1292108c3210bae178c2ee866f0f72001c29a840907ae0a5421a8431042111ae5b38ac106822d8a234cb6917a22fbc57d82091ded0846108846900725052234c0e327f910d623194a6881302a419043fd845e08a46d143218bae178c33787b9003a001c29a83210daa1c5441286ad0b1652341eb842d042207541fe840901d50ff624386050e56529c4db9370864309fc87885e3003a001c19085bb291a10b41088f8f061e1024636432184fe175c2f1866f0ce61ee400e80070a6a1e2c38a88a908aa105c108832101c64ff49ec8436864307541e580990c160c841fe93fc8643075406f927321a2194c20d430fa3362d9a06bc0d717fd0ba666f86a6803b0074003853506420da418783e705d24cdc21a86e10de208dc281443589fe1edc19a80070a6a08dc26a43218e260ba621a801d0f6e1ccc19a80070a6a09fc235836b06d249d415782eb05d20b641f3830f064213543c682370e421d4c4ae872309ba4b84234851f10e2123a28fc3690b5e08c4897894688d311a47268ec1201e403482e8ffe89bb46142e49209086d13563b4852b1aee134a235c7b7000e14d41f783611df2177437e8d51131110d600e83d1086a0daa233c01f17b110d600e83d1000e14d41b083ef87ce089e36b8250818705ec469401d803a0cd4003801f0185007600e83ee842330448a78bfc803b02a400e80e3044e140c1b4830906d60b6417482eb055e49d40038ec12022377c7268f6d0b4e4bb4014821088232b740398b66844f089c00e8416844f001c29a84110e26089a216cc19229e2ffa113c1d50f72001c29a80dd20e6516c0bd809f014a03b40df8147028a0d84176866f0bba1bf42eb822688230e641eb43ef87ae001c29a83998f7219bc37e8824844f20ac3ec401d8bc6001c00e8227066a030c20885350cde19dc2ec80a907ae2ae431683eb0d8a20fc1f7888126ea3072190c58526f5089e2f1836907ce007400385350cde19dc2ef85d90346089c1eb862d0642039401f8970844f178c1b483e70732001c29a827f03aa0fec9fa822701ba135419088d2873300e400e40c398122b746258c0a803b00742f1836a803b19cc07185e30bbe176400e84450cee19bc003853504fe0da41f380e501ba25940618013025e4ffc18f8995132d030e06e83e725c219dc33780070a6a09fc8de84d50f1a25dc1cc846a803b09fc0718451230a17642ef86770cde0bb416c85e305d6001c29a836907ce4dec21a8009018610b4072801d12ca02a434d87810fb110d6003836907ce09fc8c285350872031ca5380e509aa247c23384350fb1135607280070a6a18b421383d689a7300c604863315b913060db84268943486c1b4446d92de2c241ac8b1482b7)) (q (ReplayFast.packedGroup 6 0x520a22ad323158110b6216866708aa30c21a9c35313660d561aa835b16790d561aa8baa8fa3071438881408f9b0f9c36b87a08f7f0bbc44c47bd8d4e17323b6c7b50ed91eee1ab833f16091e6e14d913e8e5714fc786471b9df21e6a38bc4dd0b990e8e1d183ae8dbb2b848f48b6a88d71b5c0f9401d803a11aa36dcc0715c60d5c5b946cb9afa2fac59246a78b0e15fc2f446a5a592142a00ec01d17da0d1456e469d860e2604181469b897240721f5c3eb173519d67e8865d1d8119b6106849e88db11b47444653923e0a62319c00d221516564b685939df21c422c2cc3f024a2bc22bbc7b91049115e59c83b108ad1526003890c82ab1a4c0aa451f8f56449a28bc2df0aed03a628b8592810f03a4043445d8d261172202c05f0809145e003837485d3081c17444f18396437a274c645288913762fc871a83e74ee40f944db831205f42c6435d86ba2aba26ad077043a4e7a269c2cf05a238d2076c0ed1b2913062788f92894b3f847f284c91c810e760038375073911f645e922688df3eec7d284cb1c6d0fae62883ea88d30d2c1a88b1088ab0d5c577443f897a24ec7ef442d8cce2e1214cd3b9053110967c98f7f08f63e4220cc0fd037d01ce0398dc28813175c3dc84550b290fae585833f15f90ed672784cb20290ebe2128b108747250456a439d83c226621ccc1cd16150e3e17d89a686e33fa449c88670fc50d0607d879e867b1aa4008431183c2121a14acde10272393a13fc6dd090d098e17d86a2844f0ea45eb42098f6e1dba0d2cefd1d3e08ac6e3419d80764a5a0aac381054d050e2ef810e82471cec6f240e7813e029401240db87b220641ea40d78262108a00ec357067e2b62003c123000e035c5b3801d1582050c5bb87b701b62ca41d083b316ca2d841f1872526de3be40d281b112860e3c0738b7481b7035c003814316ee2d9c13f8b5f003a136c5b6815516c20e741a68b6522b6468c06d883682ab001c06b8b6702862ddc09183e70a6a0554274822716e9055606b800702862ddc77c87b716ce072c09183e7107e20dc440880d041204945b786e1090e1c8c96a8b708287048c00380d716ce09fc00e839b076a0eec1d18b6116522d940aa829b0339048e06b800716c62b040918b670682072c3d9915b107e20dc406814304124e545944209800e09fc06b8b5f003a136c5b68cf524f608cc1b893d08287035c0038b67003a2ddc1dd8b2916c62b041a08310822b1eac35293b5224d03ae342921081b708cc5a940d78cee19bc339801d0736001c29a829515ba036c60580eb17fa104421680ed18121eac06b8143167d035e003829501b6302c29a801d073619cc337867701d610b460487ab04fe2f3c5fe8add11722fb41f381cd082203b44578c030dc21bc43918c050dda2fd426d80d7180103ae56e81cd0bc608dc0768c090ede269c3d5922481b7001c14a8add0cee19bc00e853501b62cfc2a483af17ea03ac5fe820907320da420c86e102660452075cadd0bc6177c2ec80ed1812267c31640db800e0a543d28add039a09fc5e7833d17fa104406d833501d60fac60040db800e0a5419e8bfd082207543d28add039a09fc5e784091812098c45c88af17da300c1f381330e2e3ecc5e680da88131e940e6827f000e2f3c1f58c0101d6285442991d10e26300c20f8c4717d90fae3d292e1083e10fa19ec007052a09fc5e786770cde14d42f185df0bb20fac2048b9106d230041f386e10c5a1bc45fa8453180a035e05480d6852b19cc00e839b000e0a5419e801e886b1c944d3442d85f6269c20dc7071aa21a7a19ec0ed06ae0d2c2ee85d712222b5a14ac01d000e0cf41e08294867b00741cd80070a6a007c076835706960cfc19e8ad715b204f448143c186ae007a104c1cd04fe001c5e7801d07361e9484b83c1075e03ac43e8bd917ea30043ee92e1259e46142cc8bec81d7073450a9327180621e410480ea8833001c07684d28813001c56e8c0904fe2f3c1f58b911802082468b8813110228cc0548bfe8413081c10491af17d90fae0038add039a30240768c030d9632721c4c78f0edd0c460038d7701524e32131c1cd02ae301429891e110fa22ac188411584fe001c5e78add1812007413183af10f22fd44068115040e461468b92e118010cf657383a315b5044e088811300490a5657383bb156903ae4068d16803b001c00e8099a84a2d9a00ec0eb0132007400380ed1eed03ae07185e30bba007413f80eb1be60cf414a929f23790a5614a822f045a39a219ec099003a3dda075c0e30bc6026400e800704fe42847bb80eb11c64614a2342959b1e08a46cf40eb97fa0d5c56f40998132038c0758335003a09fc0038295040e461489792e10b5e238c19e429581d60264071801d2142140c76e409981d60fac14a80070a6a09fc2ef85d9040e337c878831f0de2114c30f809904fe46f400a820719be19dc337879f28810a56850801d01c60a541f585d90bbe03ac003853506d20e24370937b09221bc42299408871303ac27e838887f71e344be43eba142111413f91850713038c00e8edc867b303c5fe8bd1181a1eb468b90c307d90a5666f8c890456332a075c71301333ed400ec007013203ac5b08b67003a2b040e5834d07d620ec41b880d071210245ba87ad067a0fec14a440981d6001c5b3809916c22b041a681cb07d6) (ReplayFast.packedGroup 6 0x47c74b86d70672446c3808d51038a1a7c4bd84f2867322a44bf894305020a2c0a682731e5a0c3c1298f78823b0ff419c83fd00e6176c2f185e1023e354459781e5040e231c878934502ce09d4139801502963a5c6a8828b06961ed4254811d15ae2f945ec8bd517c2073442e94068697036c1a543fd80e6115420b42d787fa0b5a20bc5e3023e2cbc20b86d72772176c2f08d5122361a7c0e2872907aa089c7bc4417915225fc4a1828105160534139830f06973e7c4758f7917b22fa439e8d7686730ce44728ad6851f1aac14781c4841b08340b8430fa5ba0c8c06d42cd8e521a7a147c1ef0501059e81e93452859052e38086f5069501ce03984551f1d01ce039810b86a63e3a039c0730f16059c454828f02162b0c0a58b8f000e18d20a5c52b0f5e479c30886130c1a2e4c5c387b50ed615642a9839b16562e34084857082170a3c039852b02161a1c564410b8f16059c7c7828f021601bc1a6811f0b0a25fc45488231536250c0a5428f823e1e2c7c7828f059a001c20b42cd91ce364c1fe85cb0d4e17a42d589bb04aa210c6d7428f82ce047c7c7807303da161446291571c09059e3c580730a5616b4187816715860b346a88a97000e4f3c5c7869f23ce1d2c3088b9282cf0c3c37a878b1f1e01cc6a884690b3a2a1c14781670de11a1e1d89136861f0c3c7c741678d0e1d2c0b3478b885a3e3a277cf9f023a1c6416a868f055203d4718433da0d640f427684ef0ba64d12039c33d00e61b06952921089e73a5c2798f9c867b0cf47c744f384aa096479683df1ef10d2e0e2868502cd0cf6039833d061f1544279834b06ea0c3c34382fb02cd0c3e37a830f0de113ce2a88007069713cc1a583fc89e7364c1168e71069716b432b433d885a13cc19e834a8c6b0b3454b433d89e601cc2a8833d151218d219ec0730dea13cc1ba8d510b3a2a1c19e828f83a21bd42d68d51279e06f42f48ad10d3e1b042e585c921521c9439188bb10f22b1c5679371100620a41d292a9051e2bfa31ac7010b5a35446c9886505860b24159869f0d0a37246c18db9070235ca2cec6f506ea35442a8859d067b175c19e85ad1aa21b0434386f08b3b16b46a893cf037a17a434f86c10b961d3439288bb2576200c037896889e710b40398469800e16b42f485c9282901ce0398f8e843f167410f9185044204c42794417a8c6377a1a5ca9715860b360378dde80e701cc1a9410b9be20b2c1668d9322c2360a039c0731f1d03a62e485e880e71e2c4bf807301d20d2c454811f17ce042c20b89bb08d208bca318ed31d9e1ce461e44699bda37c439c8af706ae30e220bca9717262e1456187a52085042e4548be70696115408f807327c6042c0f683511b263b4c7678739152601c458b410b91521e2c1cd828b0de21b5c411896902162b22074c67301d10d2e454897f08aa1e2c039800701d22f9c0a5433986960d4419c8ad886972b0419d8b62829725fc3c5800701d2047c1cd834b082e26ec0a583571872184461a4417a84a2e0a1a5c11f06964f8a16bc2d71b250d2e00383d9082e0d441a584690c222c3220bc00701522372074c6a70b5618d42f485c70e2101ce7c7835300e6105c08f881911aa0a2c3dc85d70e2a1b440748902903301cc20b8819105d23961a28bd4905f047c4bf88a908aa10b414587b90bae1c5438c86d1126a2dfc07480711bde372412c8d929033047c2c246158f720a2a039c00700e617b22c2cabd1d420b1c76941e391ca3a42039c1e3000e1a9c454876d0a32047c475882f15ee2e4c0398c3c83c7001c35388a90eda14640de811f0f16105c22a80a7015202840f180e501ba18548078ec10296096447e41e39e96039406e8281104a03e415486d703c60a6220bc11f082e206446a85851d2e3de412c86731f3923ae74b8f7905a23e7a20bc41706a5209607c82aa9033001c2c2c5ed082f161422a88d5000e1a9c2e68455082e10945ff944918291156412881908a9161620b897f1152047c475890d25160a2c3dc87150e321b4436a82a91e9616143398424921b047c00386a70b9a240e74b8f7904b23e72475c78b12fe22a408f88eb000e1ee4945871909522bec7a5893516fe01c46ef48eb8d4e173408f8ec111c7403c12c8fb491bb4ccc97948d59512370a0efc5430a82077a26dc4db06ff0fa4140c37f0501136e26d88b981c6021242bc01f174d136e26d88b906d516162c28856917b0b44a084887910e3a7a40ac033234e203a26dc0e311720da4a4f844d0ce617642ef86770cde45ac02891a706ea0a0426d881504cf0a6c316878d123e091c9e982669173178ca4f48af8c5e0a2a455c6d51df21ed418a8486912713dc6234385870a0f52448cebf097e3b1a43ac5ab0bb62382438c6470c8a2d12433c5e305150dfe003828286330c641bf81be90c31acc4bd4857955630cc5789173170d062e4c6849c82ff062c0bf81be90a748ac70244dba8f645a410184db091d080e0198202909b0b3c1b24837830e05ec0df47e387ce03e488a443f8f2a25da20cc57d1f7d03e607c841886e30dc43f184c9087d0cde56283371591208e1a88b96901b20344114835803e2e0a28ec51d068120965ec8ad706ae2d82411caf106ae30ca40cc35106962b72409c35106960ce457c46018c0218143518bca901b0d441a58b0a8fb3180448e4667841a))) (q (q (ReplayFast.packedGroup 6 0x172c0f2804f0126354485081a308621acc35a882285070a0c166443183ca045c368419d8092024c0278f8f1aa2428421884a308761a9c341819d1bde09546d783df23ae4acc138869f06fa23aa0cec0490126013c2188f8f2142128c341843b0d4e0b5c1578029201e09549c3819d1e761fc478591d725661ff4025826106fa08541858f60833b0abc85082d7122a1fe43e7843b0d4e354412a828b01a63c5c79f92a7096e02540ce8e4c896f428405480a101e610348a58967049d128e16b82af0946364c6f78dd1096e3bfa251c2af09463abc7f18f0b0b46095402593af1e764a14069809524423902251c2d7055e3b042d48eff08e612dc78f94430946034c47f84f3831a02ca25bc39b0c2611ec631443191c61a0a204c91f06610fbe8d78431259a174419843398c220fbc3e38ad484f32374807404f812617b42b88093009e16bc9d8912116862f2c01f8f8f10520254329841c809f024c2f682b1012617b421d8b431796354402482af1f1e09e406980dd01ca11442e485e70b5a0ce40d18ec1081240f40309185223622ec181829d064a1b34430804f014e1d7c39588a48813403c1f7c2551dca4ebc6d7433981ca037448192b3269e10740f885991342011213cc0930515057e32d82968127024c3dc800706ea354402485e30bae1774204866f0ce6428413c858f12060a040d1827311aa502c2bc86d70e320fbc38a857708a6057c1eb84b724c2064c9f842798126178c2ee9261214219cc0498049000e0dd420485dd0bae178c3dc8d511f1e0b5c13c93fd1d82403c12a8f3f0b1e20648888715121a1b5421b42798126012485086730bc6354456582790346045c9fd42798cde001c1ba84090bc61ee4303871915f5024e8508093120619cc133cec1139a403a0d1c1a304f2096412a8f3283470ce4768409383460124140809304cd0a5e067827c812700fc2da8651000e0dd433b9461254a16bc08785c70cb213cc20e82970ca60cc419680c9012602540d386cc89e32a1c54e835b1535099e14086510346001c6a8804928c23e3c236841d09e24ff48d782672816172413e89a112ad13c6236841d27fa16642788267a35e06dc86686df0661068e0248f8f000e19bc13381a306ea00fc140841d052e032413e8095004a051c0314439807e10ec1ba8d51055e343c83080b31d82403c47382550b4638847728daf0272128a133c5d90bbe19cc337867700923e3c00383751aa21144140841d235e099c866827d18aa127421c890d8012343c97a848f031205f402246d9800e0dd42c786d90c5a093a481c26d050123f6247809710b523ee8d7841c91d70c0c08b82fe91cf00ec079811101460092472c55f091e02ca46ac225268a088413988371a1d233600692fa918b0024a3f48bb83ca0b8401d856520ee23ec0124893923e0cb2430c41d05160a0410d832301ca2332411c2830bd20b3688d82cd07ad1b46850830312fe22a42e586d10506208c02e8d0f009e234a158c2b12239217612b82591ced1c062d686f50e0221823dfc5ed0d4e1efc28c4835963a1844590482f8b5a179a414c2810516037413e42838506061c0bd828b04e6029404f898e90471a7446346d19132250c14586d1268a0fd446948198c06181c34f48138ffe49623c5c1e713091d1e44981668e7b0dfc079d3a30fd203cc07888d3186d186630c8e9a8d0f23d43c688988c6b0dfc08b45f7a68231aa08bc18d0076269408b80dd01ca15922ced1b10bed161602193cc8ae337cc2d884148ac7025c24744f1a56609f2277c59b29050ff605086f286f30984140428f85a23dda085c0dd0ac5036e5e585cc80930124085407388c22b0c2848b828093036c03985e10bc6176c0248d5107fa0a3c4b08ac3171e07341bc86f509de071431f8e1c89df17842f18379171e2b0c4b08d510bb62e4c308831317122e0c94c89250d3e114c5c64379915225fc5bf8b83128627c45c9428f87fa354402480730bb6178c2f080db066e1b5c9dc84ef0e020a3c6a8897b09e21a641a68ba9175a0efc30883791f862e9c0d5828a89df036c1fe8337009201cc2f1811f115225fc4a184ee866f208c19b44ef89de13c65648ad50a821a1a277c58507360d345d48bad0c221d1a1fec04900e6176c2f185e1023e036c41a8e9707fa1c043da8f9f11d60b541ec818d1c610ff674b8d5107fa1bd4234897b0f421d8c0a0801088d33a5c6a884f31f3a1a7c12a8f2d082f0254206c27127cd0ff66a888a912fe13ba1e1cf2b1f26095474a411d9f2a0afc74a404988aa036c56081cd00e6178c5b985db0bc2047c21d8dc31d2e012437a811d16cd0c3e5948cf316d904766a88b7312b204740e2863f017d04765b0938316ed01265b08f9f16ce0b542d382d10f5e103427880492115036e039811d01b60c3c1a2434b9d8208bc6ef434590260d14576833f15d50d161ab834518510c3e36b811f023a01cc06d82d703ca176c2f185e11aa20a2c0a6911b061e0714380869f12f61ca44dd83d5011e08bc19cce7d04ae3a82187c97f1152250c16b81e50502053410d8273061e1614072857901ce40ac19c8aed15ee2adc1dc8a1686730d5c3e38c39169208bc1e18dc881b7176c2f185e1023e35445978e9703ca0ce446390f1268a016413a826d1e5a094c12a8f791f3a21d441b8d0f27b218a406d433983ca) (ReplayFast.packedGroup 6 0xe360df838d104911963f68198887310e4232846887270e4c40344699d5a3ad221cced71d963ac215ac91f05690e4e1c984c508710e4e34d8fe487230e5ca04839307221a449b0416b82d60da2232c4c509723b32231d18b207a057a21cc4bb1fb110be40d92588853221c45e8ec705a638021c5c6052175026e04d8858851b181c1c5828d0a1d107e229852887eb12fc7c643afa4b21cbca04439d816e1daa1c1c5c929450dde12a8e1e86b303d43a2434986b213c214bd0fb0d2d08b65738bf3181506ce1c5822c82f7007c5b3409d8e0e0082041c09d00421bec33787b9000e0dd41bf84870502020c40180d90d1e06bc0d381b7046a181c3664083813a177400383750bae19bc3dc867300421bec1bf848708a607142bb870701060cdc08f83d50f8a3d2c0bd89b5036505ee11384f90acd020e04e80210df6177400383750cde175c1bf81c50aee1ee4383848706ee0f5c14085e3214226d4a05818d02f60a5c13e8303069206dc92c808286ef0ce48259245001a243a19cc8ef075d0bf60c780ae84ff1fac71589231c6905fe92489bd2565027604e85030041045e39283d2822b07440e38a84813b027401088fb09f90276850837f004211142ef85d90876001c1ba811507360a043f0809d046e1bc4362944706ee19cc04e866f004213f433b800706ea0dfc13f86f109be139c42f91af022e1da4495817f0ade0e720bfc28106fe09bc12381bf02fe0fd447583d2822f511c3b280eb084a0abc17c8857091e18244e58eff1c0d027601084fd06fe19dc337838305020dfc33980210cee19bc0038375288e027413e8117036e1ddc08782fd084a215c24789c50fb10bf600393010906064c17e409d86fe0dd404e836510ae123c9a4819306710276304809d119e09fa1bbcb7516ce0ddc56042fd800e0dd41ce845311c9045601084fd0ce6177c2ec8677000e0dd48d782fd022a08dc3b594470d322dd45b388b1152904568d782fd06fe19dc3378383022a511c350411586fe0e0c140800706ea0c1c17f80f50d1e0ab4087872d048e470c08a42fd85020dfc33980210cee19bc00383750366025413786d9021e091c30386f109ce137c35d841f0ede1dac07582fd001a4a2c2ac9060883f1ae434b411586fe107ca238b7516c20454594441f8d7203cc18341b38c3221740d941b1835e06c4031441190060cda1fec5a3111e07ea1aec68518910d661ac835706b90d66546835915210fbe7a68e93057e3e1a1d7c2ff25120c1a19bc345066e2dfa1d1d24f03ed0d962608f7e8697001c1ba83e50c5a1e341ce868f07250c4e81e821d026611940a3430f86ae2ff216bcb7316ee183c5b54279875e1eec1d1422d8c0e1cc2106c18f016506eea3283ee833b1234059411d823a3d3a035c64f000e51bc61b406984360a02024c42f00c500860108d3b009201a4010820d07f901a63398020809f19cc14540218042013c29a8049033a08b42f680691be616bc2f485cb0b920b5c277806b158101a6027853500420674024822d0bda166c0de86a7055e3e3c6ef900f1fa22a242d0802b09de05c420f85c90bd2162c2d890111d8208bc1b28b6915822dcc3fa8069039a4fec09b936b114e21fc44a853b0efe190c320864709b235745b78f17067a10440dd9425219651f2116c04f0042001c187419d809e0c3c003822d033a37cc2d785e90b960b5c5b9827916d90676116804f1f1e377c9fd92451d8208bc5b493fd28ca0674a40422d809e2b0456f8f8f1bbe08bc1168ec11e2e37cca3293fc861f2a246ef4279839a45fa10fc30f16e5024e0848d82804342841fe85e30876013c29a8049055e024c221821f01a613bc13c8ac116e62db41898ddf1d8200847f8427986963e3a10fc86707f9024e10f83fd0bb6178c049804f0a6a354402484511f1e01848a49185207a088c139849d0dae226414586db04f21b74072946f129610a459480f30ac24afc56044299376183c5738357181509e611884630d4901ae1428a9504c2377c760900f1fe23c5c787806b0b4623a210fc3fd0bc610ec02482af0516034c6ef8ec1201e4ebc78b4167a3160a02049c04f0a6a35441fe85e30bb6178413c89030e8e087c0b3833d0446024c83b427980921b5444c804f0a6a09e42f182af05ae2b045bb8b73087611442148b6d0626183c33a43fd809e0ff2218c51d037d0ff60768f8e819b127c06691bc8507029c3cc42798bc6110c2d786d5051600fc1fe8850833b46bc00e409382661354a0484530c160a2c28d88d2809f067469d819d1be6013c0498d51009216bc13c81e51206172c0d185e908621acc14142cd8e06043a13cc04f059a25fc0ce8df305ae128c0498829009e22a40ce803f0092025413c8be707a24d0a13cc19d0126354402482791be646c419cd34b11d50b360ce8df305ae128c01f85af009e024c6a88049055e1acc934846905f24984428843b236210e4a5b80d3059a0ce480742cd83ce0b32251c19d007e37cc02780931aa201240a0868703460b3413c8df30b390b5e16b8b2e859b16bc35688190a1649820cec19d0092024c027820d9aa21c044bf85ab21420b340f287bf10ea0a2c2c785fd01ba03941068451229240f40308423115623dc01d869c859b3544380897f0b560b343c58828859b1c044bf85ab028220a43df85ff10e90676024819d1206)) (q (ReplayFast.packedGroup 6 0x562103c00706ea081c66f87b7062102b601d80ad073b06041bf87ee86270794189439983ca14ba0a5c5ad02950e362f1887485930f9c164400f801e130219ec5d306790cce383835c85630754211428d8d260e32125c141073905a6339846882b3038c2d591db0f4616546b883330a920e642ff83e902b20d7c35187b50e4a0a341258d8b02d202a4005801b16a905663d18d7107320fa40ac85ed09160ac22cac15900410e66140815907d217fc19991db03ce09c401085ab1ae21c442ca82ef06d10cce199815906c20082199c3e903ce0e64318896d04620a048ed85ff03ce09c4136840906660dac3da89430e4a362c00d874487d317fc2e64159a86e0a04122949b0e4a038c13883e90bfe1e443f685ab0b9a179c05381588fdb17fc0f384fd028a029c2e647eb82660da23f0c7912171112622482ef0a011e8e2ff81e72932476c3a487550e06004432a45fb8b561e8c33985cd01b64eb42fd837f0f221f7ea4f80208f4719cc38bc37f0e2d1e762ed88ca8b3b167480b4795805200b46bf43478bf20d1a3b0c44b004119b62e581e50cd9159e2b386008c931e4435180208ae300cca3b454585663dc2219cc9f02be10cc2b842018402020a195c12f0655134e2a284d31f4115162a28f97097e3e0a2a2cf5d09763e02162c6490a8a0b12335c18f0ee117968908bcb11250e268fb83890389126e14582810ca209f21e3c7a30f620f1a1d6c5ab010217e42f243a98f3a1e1c3ca866b1325089e1d488730e66089c1d683b918551266137828084f7126413d849a8bf31c3437d899282b30374469815909990e7e1cf92f685d316c432b42218f1a1e1417482208b670504359838e80331d8400c92a31a5e17e42d992308fa70bfc01d818f284d16ce2d9813f0f8f17ec48542db85b6047a109c30904251f162d692948f7f17b489780828f77169c01482cb045e07e23ccc379042d1e2e02a920a8cdb19cc2d5866d0ca903a62d880e88eef37cc041471d80664c6c83a80e10e391dd640288c68e8f16b438382cd18910706243813f0ef20702398c7850ee91cae13985288e171d5c3a586b30e06179a380c141062a23d2166c7570e961a1416646df810a020a1d1c5a307451b6e39293548db316bc32b46d18b0e15fc3bc88d08d9b093c12485870c060fa40e240d78282035a248c1bb09211aee2d382cb24ce07e235ac70b25a11ab687d83928d4b1edc2d687490c4a19ac46f82cc8d43424c90e91168d3f001c1ba86fd04c615dc1ea469b829244ca348cab5167e0f0459446878e0e16da341cde5099635fa232c35b08c908f605e90a5047a1f4a1b3c63f0f5e07348be412d8f5e4dda085c18f0215046e91a906b06ce04b408d40f3831e03ca126c24d090d19b626e88e089c3452c2704659901a2e9c566834d170d10462088352873316ac6b841d383a60e620fac5a703e911e67ea8fcd08f23f4a321c47b29990e263c383888b6f0214010431f890e0c6c3e242f18ffe10ba0b4c673237243e40058d8b05b616dc6b88c8b035e1c944ce82f1091a09b40c2876d02d20da2110c31f044117de2fb86170c850b5e46e82d68a132d9c5ba85091581194e05480f2849b181c126448b891612243b8464d80be04d2321c61318e9115e0e681d315d90e9e00f8c08874b001c494800710690b1e22b83a5074e0b1a0d9c68f0366121a320c7070c5b3504908462b8f0e1e3c3b544ef89de2cd230cc4b30605183e6a290768b4b169475945fd8896500a2e8c1e500c200922cecf4504aa3b1a2cdd42518c907f62be81fc8b1709d449e457b889213d22bcc69d07b10e9e5fa83a7167d15c664f827d02be4fda1d2c3a5058d14ee0e9853a86b318b41ac45678cee1f621cfc39f07722e8a047c08f1b951586059818911b114ee0e8893289530ee48ec410386ea009408180ac854b0a9425445338fbe148a28dc2ed0e124532215c01105de196220fc01724be107a1a1c42b0cd9040e1a181028a170f9c28d4507904218821aaca3706a911ae1af846a877f142c295850687530efc1d443f18f4e0fc213dc60304f514c60f488d68a5f07544a5452983ca263a0d4c1e50351109e0ea84268a3b16b445943fb8f2a0fea28dc7b70c55142e20389388a0f101c49d44f98c82190c2bd44f1a17209f2277c53317850b4e20682d285770aec2c090fe877b078c8268f4a822b045446043a5877a115c1d28b5089c3103424343bf87620e941df8c5c89a73d747c344b59d2a19747bf44af803e2b721d5d28b0166468c15642d3851a121a0c5c18b02bd0b26a0484af096a4dec13980fa822b073408a40fd85520a9c07e90ee858f115c61583ab17b109ee13d9388850f09dc14342c58a5e2c8a0f1c1e305920b1446d8dfc858b0b1c1628e0a83c7078c2698e9d05a637ea147c28f298a0b1c1658e9e851f53141478e9485930b2416182cb1c75136672d90230986406215dccb502ae0aea218c4e109be10c2160d46f0a290a961f282a483eb499c0fa42b9857238dc7dd82c11eb113565d68bc90a122b520bcc17911890aee87f8cb50b1220b215cc2b91c4e0b4c7b842b985720aec72944c18c9a046c0a380f506650cf619e8506896f2b542988ace832f37941158f1a81771e1c05d41858f0a065a0bcc18502f206fa251ceab1e0e08ac6e6449f8b4e499c0fd442188420da2234c7032239) (ReplayFast.packedGroup 6 0x2740f0874d07a21d643b283cf03fe0aac153801b002a04ac13b928b106e11fc068871d063e0c9414e942f050d0a768b58082850f1b44238427783c21a2c1e883cf05560a9c00a801b0eb21d3414e915f06360c7c270849b01a309dc0688286853b1a2c0f083d1079e0a9c155812b053a1c7488d8330853b07841e7868b07a20aac00d82a7025620dc124928b0eca07a421f85b9091d0926137824883c316b40f040d18c9e03420f0c28b0f6e02740f091f704121b6c6b58945032a0a7491f9259228e0b7c00d82d30c66126c010903d28810a760f0828b0f6e1b6c6b589450d1607a48fb8539013a1afc16f87ff0661078634581e9051607843db809d0e9606245ce92d10d7e121c1d58327053a0c9442e8741010601440198024875706240be85590f6e217c041803325ea0eaa177c2ef0e921d5404e846885df1d8c0a086a4813b1ac404e87490ec60504443862505de1992443c09d0e921acc3da80eb013a1aac3588389050a02a49d6409d8d561ac4443809d0f6a1d3435980ea910f0a041c4c261024e07ba04ec7070f6a027436d855923461c9404a9081081a1c1401041c181c6008204ec709038206040ba809d01c61b3a0e0c1c1234e1c2404e41c18e1202740e080e3071215640ca849a8713038c84080910935070638481410d561ac435987b524664acc04a81ef0b0e1c840e08389004220d62ac908090470d8410e88288f8f1d243aa86a508d10e565b58c17072a2ffa38ec7590e9a121a075c41b01d519ae392938a8c77063433545d3a51a16aca2687c70f210afe7d08e99057e3d4a2e7cb0f00da2eaa29ec58b06d1129625285d30f2a396a280c5010b6d14ce41b83d68a531e34003928b016615f4697863b10461bb4a1b880f04fa00ec0ca43db8b5a1a14087401986ea00621cec7030bd50d16029805107390cbe01f8489031e4f52185c67301b50ace29e90fe84330c2c1598218851b1e34146832e827f51849528141189216b490891cf059904d619b83db06a503ee07190a128960cd4010809f014a02a406e807d03aa14a498b818d032620dc4818805028e051409a88bf073220d407d857d0b9e118c299909f068a107418183d10796438409f4529866a008404f80a5015203740ea80072096172c2948399092e1c7418388758b5a1c1c2f3471d80d20d1219fc00718a6001c1ab833f1601146e28d87590e3921ce7ab82750d451df631686bc8a2b1e3c28a904e8cc3111422580cd089e020a292c77d0cc112ae01284ab0a492186384802090bf2014428462d8c5a15563db80ea89b30df418f41178ee2045c3b444bd929a12f472982bd1ee112f615f8554826f12f426c8e5309763952017c137027200ba1bfc01f175505a61bf81688fc30dfc3f0456186fe158229cc37f0a711e761bf879c8cdb0dfc33645f986fe17e21a3c37f068d159e1bf8566875b0dfc1d6438986fe0e22085c37f021507061bf81c0859b0dfc166401986fe00623a3c37f0e8d1a961bf86a48e170dfc385472b86fe1caa34fc37f0d3d194e1bf86528eeb0dfc3ba44e186fe138206bc37f01ad0c7e1bf831e86330dfc18c41b386fe06ca2c5c37f0b150d661bf835885a70dfc169443186fe10c2234c37f08d105e61bf817886bb0dfc1ae433386fe0cca42ec37f11e1052e1bf814a8d1b0dfc346482586fe209207cc37f01f10ac61bf82b08c030dfc300483786fe20da42cc37f11911f661bf87d88fa30dfc3e8471b86fe1c6a1c6c37f07190d061bf834084c70dfc131471186fe1c422c9c37f0b25030e1bf80c28ebf0dfc3af452986fe14a242bc37f12e520ae1bf882a87330dfc1cc474386fe1d0a428c37f127d1c161bf87048dff0dfc37f483586fe2552402c37f1009208e1bf89088a0f0dfc28341a986fe06a2410c37f11a516361bf858c8ccb0dfc332425186fe094209fc37f027d1f061bf87c08f430dfc3d0479f86fe1e7a3cbc37f0f2d1e461bf87908f130dfc3c4450f86fe143a3c0c37f0f011d161bf87448e830dfc3a0468586fe1a1226ec37f09b91c0e1bf87028de30dfc37846eb86fe1baa347c37f0d1d03ee1bf80fa8d9f0dfc36746c786fe1b1a354c37f0d511a8e1bf86a2838b0dfc0e2456586fe1592243c37f090d06fe1bf81be90370dfc49640678292019a40cc37f0f6e1c8c381404586fe05d40898181008920369528c488f2b131c3ca4807839247523ffc21d05011fbe0e591f08c930dfc324400b85d60dac1bf82eb12061bf438784e100161fb600783608e3b0dfc4c8874d0a35190e1bf871c88eb190c801847520250c16850830484f7462c9f2827a819b193c8c580cc8f4711fca3b424d86fe24c4136801304420932075c37f01d505fe376817e8f2b131472945e5800e179420e45e98b5e172422185e88f270154071911e8d370c241b44693a07a0a0424d846327d117fe6e48df10e7637ba25ec4d9099212f480e45d3894a248426390228ac323e446985608b9b05644144595a17220a22a4cc5527ca524449343f99002205c33e83c4835b0fe40d6426584ca3b121bbce5106ee3802013c7951c02009c6c843e787ce1b843544539821e02dc3d0876e8a5f122498044c1812a4212102c03d0409108e2ab9408874b11cc1d2800723bd03ce1bf80f287d314e434d43e587ca25aa146c793051907c61bf81f0862301649d34159800e)))) (q (q (q (ReplayFast.packedGroup 6 0x455c3cb804309a61a3443586770305052e2e581e502961df20c1c2af22c219040c184d302c210e20c1d0ff0d1a1c346a0417782ee060c0df43018f220e72174c0070bd10b4e071858c8593027c0a3883681ff03fc9c942ad890e0e043a241df8a7e2efa0d8c02d04b20b3c94d4161859615120adc0111a8104de47692ea820304dc0ad9403089616bc5ce9253014240a42268443007e194c080800700422d0c2f391210a220b64250413782b616bc92980a901422e748148007280611342258443007e176c01086fd0e1e194c07280dd0502098409382d310b2040409b83d705b213843c08161125d056e0ad8d3b0b5e494c814829f06ea500c2258443007e311c0d893eb012a0fec27687e9085e0c120d8c0a3102222742c790532812443c182415b853e16bc9298b9d2052500c226844b088600fc0ad80a310ce00841ba82810a22040415080ac82b70a7c2d7925309162e748148375280611342258443007e06c40ad81df201906c692d82ac82b70b24291815b0b9606c2169c8110de61bf45e542c98a4e148446282ad89660c12080c305026e0404a048695096619a462382ac853f0dd4a01844d089600fc2d7852f26360a7c830946d0516176433b802111a20b6449783d6853f0a7c1ba9403089a112c01f8281019220dc14585e30bb2008418e85110557025424d429f854600fc98d852f06ea500c226844b0b5e006c4669221030e0a04145801b0bc61764010872b06d220b416c8511053e0b2440e42a3807e1e8a14ec39f17424bda124cfb9046b1ce47db42278bfa008210dc0e3220a19cc8e090b90fb609d4100c6150e3107be9788216801b0df495980951336163c12482ab265e2094006812b1042160a0f1c6f90e3a1aac35881ee8353175403081a883c311143e241b3807615942e8408fa0261cec80a406fa98e2b541ad8bac806f0cd4037841d036646bc01b90650106112c27f4037866a06cc037808f083a46bc00382af0ce601a40768501004200dc21d803903c23c5c1148ec083c33f448078ec109aa185c77f41bb800e177c2d786de836701bc19a80070366140c2db41b380de1074140821b22d6177c2e5806f0cee0cd420e866f000e0dd4010844503661b8414e860e836701bc19a84fd0041023e0378352810b0084225808280df19dc33785d7024a001c1ba85770bba06ec2f18673066a16dc08f870705020cd400385b706ea121c22981b3010a01a41ea8337085a089c22a82a3011e0c44037832306b221740f18e370ee6518c09c84b680df10b419b8335026a3d2c83b84e528c62e2c8c58b89158601bc54b41b3890e01a419a81b30c0e228c20841bb866a01a400386770cde177409283750bae121c22981e103760a8c2f185b70e0e08041918301248a0bfa100c5e3066a001c2db85d700d219dc33785dd024a0dd4243845303c20a8c96482350c0a135c10042a3900603640d981b7093506ee0f0800706ea175c2ee866f0cee0494243845300d20cd414081bb100603640d983fe8377178c19a81e10bae17743378677024a121c03481bb12060c441408677290a03343ec82a3086506ee2f180070b6e0dd42eb85dd08a606ec100c60f09f50786337800706ea04942bb85d700d20cd40f08201129e4d1429942018cde001c092833503c2178c2db87070bba19dc04280830eee456493582d283c3001c2f186870cde001c1ba85770cee121c2ee83391be644f41004125800e178c042866f0f1a1922034c0690156001c1ba812504a21b5c19b416f800e0dd4339838e824b0f4433985b2817304949b940ab817202ac034809d066a17842ed828105160984071812700420c5437d864910b24b1c958812f066d02e60348335051602e41e880e30042100c19b86fb0b72189205cc141051602ac034809d0f6a1a9c3de866b0ee21dac31580b905d204bc19a8339066d02e69598828815702ac05488ae81571564034809d01521ed43b4837505f60a2a034c335083a01a41a9855907a202ac0a885b9014607ca034c06907a20d4a034c1e1066a107429580690a760d242b5887f0faa05bc06a80b900ca008427e813310b907861a9806906ea107419a815105020a2c3db8651090e1c7c285946903c21adc196821d0a71142e0a887b70ca2121c285821d0a5105468fb82ef030901a61a9841d066a0f4403482ef0c9e054438d8325060235ec17f415187a205040ea8151030a16e4073464f800e01a42e6cef90b9901a61e88141083a0cd4034812f82fa029404f8147104101a61e8814103aa05448fb812f066201a4073412f828204bc0734625818604ac07345b98012004c03482988aab1edc70c82ef215901be09281c900de08f2287cb571576007c1ab8b3089530bec3c844798c2212a201bc037004111ae25991af21250e1638e83850e090eae4bc8284864f2e1c5b08613171d075e5788ad70c262bca0b1c837119a075c0df8741070e24dc0b1431f843611aa171cd4b18050b4e18183cb0a1d0aa66f287391bc50a9e23a8478853b114c24342778aaa1af20f4c09522d103f616f836b05be09dc34586b10df21ed40f480fd062e0a041c480c50e3209f439293f90d9903f615480fd00360b4a143c70906d509de34582e324221ac413b874d0d1607a420d86f50de21c240f7802101c60a1213bc68b05c6535a0ffc68b05c61afa068c68b03d2) (ReplayFast.packedGroup 6 0x42840c68141031e00ec21581f3008a025c04a82bb108d07ce003941503e503de08882f302ea060401d8cff031a05040c780a30226011440280f683e707cc080845083e7304454485fe81ef19cc080848f0a9207cc14040c98c7a032438985028193032427b87ea819305d40c081bf00760b1407b80c905010b160ba8181037e06340a082c505420a02162c2c5295e13d2162c713088a140a156cb030dd907ce328880e830f16e40f94147830e051c0104269906a45a20bfc7b702fd091e134800701661bb433f87250412269c3db800706ea120c38181a90502091c1a541dd8f6a0e7a024c131009106b60ee81ac81af069c06b42a581c6433a0b9c57d02e509a61e7843484bf00fc1ac425d8bc622e20f0c5c903c1034617780d08157001c055425b85e64cd202fc05f062507b62f0879c83a7523c20f41c7813e0e620d4c5ad0599066e19a841081af06dc06b41738b120d0a0b6c4311035051e0718856815b038c321401380a2014c00980ac825b0a9419282ac818f1d0c5d983ad0df61c42033c0c701862dd40638b350a86019c0968bc5018e2cd40e38147110a15b20a3c84125ce2eaa033c0c7166a2dd40338bbd0a8e14145d54067800e2a740638b35038e019c5e090af0faa21fc0a384ef0ad5051e0038a9d00ce2f0485787d5107a18bc3db87230aa61dbc1cd91871755019e0638b3516ea2eac1408067234a2f0a063cbab018e2f242a08147229d031e5d5816d178614b4063416d82da001c055837e82db2eac1458555073650920afc19b02d9051e0638bc907722dd2063d1371aee01a459a83b716e9030e5e48bab166a46ec41f87e715a62f245d58b350776153c0b9407f858a2c740618b211616074c03f850f157e46ec41e889515c21844292847880ff030c5908b0b087201fc1198b0b01862c841628b1d230e20e44048ae10c22097203fc2c5163a030c590825b1616030c59082c5163a01fc58c854109d101fe0e98b0b01862c841628b1d122e057c574807f151e0754052809f018e2b841dc826907e22c1c41c86d31116051c8d48b1b072e25d41e581930d41057e067865b02be07b40ea80a5013e06a4a41425b8c222b820f6c2c5163a51cc54740c381862c7c57082c5163a2c2c0f6850f25ce20fc440851e83db01a400f8b0a809f056402740c383da027403487b501860f445858e19163614b46bb41ed95c2143c8a08b0a8187030c5708af116160ec456681ed023e3a7a061c11f07360b1458e8b0b0f6219641f6883910122bc45708acd03da245c12d825f0466183474a828105160dac1b087b503c61b5c229882910461d7c18e80c306c9114e07280c50f1e09d4958812f07a60c649e14435894e001c068843488730ee457042c5961619bc22984390589114e58587b3159a001c5478b1f1dea20fc440921288731b5c37e86fb07d63e3a162c5d70bba1ee448b81c5090e15dc5908453160e0b14a684433809a488a132c2650e4e09648d5442f8b4e168c80b43459df21c720f4c0e30165064601981e921ca0d140c8442ba5ea13cc0d144039e0e21bc7e443ff92be200a1f7c6030c0e1a8a1cfc6b10855050e2ec8142871f19bc1ed416182c204721c5c6b30ab204621c0c7b50b22121a1b2c11707b10d6e003864306b621848bd435b812e001c910856f054612921a3c673068d038636b82988013004c00480e101c64c6c3634359891213021a4cc07000e2a8219cc7ad0f52301a196c30506d506460a09071012a05d40c08531004a241c137856480ab01548444179a47216240c8923700b605e2095c71302550ca62e48190857f057c9f442978c1e135c8d7423d8c5e0a2c0e4c1c903810796322864710e22f4c8a08c248393001c3ad874f0e061234963879122390676339875b0e9e1c0c88e87df0e9e1e440f2819d0c7e183477c8ab90232072471641e58b5615649d641c9a57a2284086414b890a429a095c5af2939048615f805d0c3e06dc0d385cb03ca04ac8de82250ca204cc1948297024216c46f986770de220ac05b83330d2d04862e58297032201740958225064604cc30f8007057e052c09089310ce6033419694a306060f0c5448ad7153e2f845ed8bdf039208f2196c5cb00ba04ac11283290de219dc14b8133034e187c8de8651057e38b40db81e50bbe08dc225882b0666215214bc12b000e187c0d381af0b1a0082095c61f0fbe04ac3ed805d237a09d43f0412ba0ca017409585b1118e37cc8908133065246f413a870d0e0e187c15f8e2d036e069c2e581e510562152095c05d1262172c0c882bf0296017430f81e502561c1c14b918b04ea0894324832306060f0c56b8b61065a2a7c118925707160d945ee432d80da370214bc05d237904ae2f6844b0b960afc02e861f044a20bc6a0813302560a5a15fc05d0c3e172c1128793026600848ac85bd057e0cb46a090ff01e6134a196c05d237a09d42e587930c3e00848ac9245057e19243ed81911262052c079842526a20f0c25a42bf80ba172c11281330f26187c01084fd0bc613ea0c8c44509c9060e01c87608297172c02e8225064646f4157861f04ea052c0c1811f0979060e157805d237a09d40a581830b960894191861f036e069c8b0879702323d2c74e804303220fbc26282be8307172c02e8225064604ac09991bd055e187c0db81a703d609d40a58f4b097a)) (q (ReplayFast.packedGroup 6 0x5762d0825b089e10ec013840f1092229c0d0873306650496227844b08761c1c7c98fd52142096c7628e5125be213c3fd81250cde19dc93a90a11d8a4b7c42787fb1f720b3c4268eff04ca09346c04125a1423b142d691210a3636047dc82cf1229041e2258f7f0c463cac21d87070b42226c85090bb099e3a52066c6012175015e1a38b430f8d00ce81e91770e31004621d80330b9619cc02b800706ea00448bd864b058d015e01985cb000e10ec066831100ae187c9a294050b6d0336003812480af015c0198007087644bc2d7878b016603343b8848309ae0aea066c033000e015c68787b70166172c112843b225e16bc337946110861e2c08380cd02c6121a083c54b087651949fe82b911fa1da2066c15d019a0ad423140578066172c003843b024a44ec8bd831100ae00dc0904057906e21743b84033806610ec02b866f020d05fe339800706ea12a4a3087b70b5a09fc0d48383073a2064247918b10b5041e339800706ea12a4a30836b02fe4acc15f810706d105fe1e6824680af00cc832843b00ad00ce337803280af500c041403380ae00cc33982d3087609a40dc808327fa17240bf873106d20d6c3708cec82ff05fc15fc5c9000e0a0415f849a84d31edc003876916061dc41ef8021093625241b44057806610ec1699461000e0dd413f85c9281900ce33987b708760b4ca30800706ea41d401c803300ae09a42d6827f03520e7440c885b091e4202134c00720ea19cc32182690ee10b4e003843b05b60b1c169864302dd0b6e21d85dd10c90b4e003837505f61922166d065291a020a163c00706ea0bec20d42c58072008215dc50327f90046008917a8573347c3af42b58dc2327a156c765027d0aae14180208443121c37f853d04410aa625f8ddc850719cc141828a8543003c08c42838506001c0ac866d10510a0e0248bb284ff19dc1c741dd8e920772128c1250515006e3a2915f0036452c24d412586ea0494128424b85523782103c5ad040e4482124c1710b5a1ad4041421f90ba45a2004c03300124222105c3fb087e1b8a0f9c5ab275a174a0f2c00f20e1074e1458ba903a6079459941d383a602ac5e389f116e507968a08b7283a7074c8ad883f11022eec29f914283a702a42758b32827b19bc09e864883470bc47e7419f903e074c2ad41718b5a1904385816082bb4614066409b8c0e026a0add2b30345043694e861881d7195ca234049809203ac086876305da17ba086c049000e1374a4c8d3b01d60124003875d0ea211a438987670e2e02a482384a481d703ac0a08049000e13740cf81ed21721732075c049021a1c24075410d8092001c26e8519009203ac00384dd02821c5c413838c81d70dac024c1f3033e072402480eb1a7604340ad80ab03aa029406e879704fd056e69d815902320b1c1c88370821b001c0a58049033e072407580bb02e205040f9811f02b218342fd86290152029c1c68119077a38dc08680c509e103ae003819f009205040e481f30eaa1d2438180eb220e056c105404983ca067c0e48007029619a43b18d3b079e07cc8fa87510eba038c0ac80e501ba0f941b893df09620d04a04911b28760f8402480a702b907960cf876303e647d40e48d3b07a602ac13f410d88ae001c08692bd03ca46620f9c19f1df216ac07181f30bb619243c687d083e7067c77c8159000e16520cfc3a9000e020407185ab26be192488e41618e0e005c43a415582ee41ea098c131050505265718b730782301a08ec7830f0e527c324411b84ea046c48183e107a60a2c1c386770d3e162c1b1411b862e055443990f082233b1432e8fd481ef04740b0932481e311cc20040b981721a442958b67226e35dc1d0813708aa2d943cd801c81731a445b880f1152a2b040038b730f5e449c43e8879110a21a4436884101722dbc0038b7316ce05ec8cf845501da0074a618b6481e314ac2ae80f716e61ebc8ae887f112a03c43068481245e50c45af849d16d903c6295869116e205242af80f716e64574088839b10fe1f5443c886d10fa218c434855d01e22dcc8ae869110f221b443e886901a62b0405c8b6f0bda0eac10f40f181e2034c56080b916de046c5b48a89100e067c1bd411b88e62564295843b062a13dc47988f50d3215441c5885309a102e61f4877b017104463d780f107b903de2ae855f0a5618bc5b3913716ce1a441cd83b307422d845b2872511ea35dc19a8ccf05024abc13683e281e3042456040e784161e4206bc24b03262342064c2b905b610a2060cbcb056902461e982ad07b101161248fba801f024402280c9031a05d40c0803b0dfa035c073818102ea0b4c04880450192063c01d800f036e03c43cb835f0202193422881bd0d59003e04886fd0076039c0c08175008a03240c781bf01ee003c0c08175037e06340a0803b02220a84060828881ef16242ed90ff0b0a0e4a06bc28b0282035c3c440e78302024401d82f3013a463437c8797001f0d84188800e81230dac0c6814102ea00ec08880910152027c07385110a0d02461458045819200ec07b811b019203dc0f98007031a05040ba818100760da436a877501220114379409181220aaa0f9c18d0282060462381330e82011207bc03b01ee48d4064818f03e6178c2c28709072507ce1b580f7800e05d40c086cf007633fc06482f301ee19cc31d82af000e) (ReplayFast.packedGroup 6 0x3c1a02ac03b01de3dfc8508eab022a08bc1148dcd00aa3c1a092c03b1fae42843e9925b1fa612ec7e74115a1423aac12a80511fae03bc7bf82cb0a1a1fd445381070bea04541708fa521aa14fc3e98fd2822b4284755825500a23f5c0778f7f05962d82077c10723d601447eb810706da428475582551c7a220c08a80ef24b2130c7e740ef8fe2205c85080ef09b6128a08ace3d00a23f5c083836d09863f3c83e925906be019c18490a11d5609540288fd711061fd445385f5020e0db42618fcf20fa0b647d2861b0f520dcc3f8881724b203bc78384db1b9a1ff469991650b821b2444b410780a242847558f5f020e38f401682550b460af40fd87f1102e0dbc7d2836d1fae19f426487f31fa60c240c981151efe0f5c399925d093d045619a845e820f0dbc31a8fa4820701447eb40fd8dce1ba444b40ef86120c5c3f98f5e81bf3f442228fc8805f04ec017406d80da2b9a068c3a500fd033612983f881830df44094035806a231484440b187de093a051cde31b2209549ab4063812a0f0a029c03f0161014605180150032001c33986770cde0dd434280c10286018c01080cd00a21824319881505010146003947b091e45ac0298051043d033600c80150042001c101406380c603060038015003216da05bc7cd2931028e00c80150fbd024e00c802080c700540c1402b8d560e240e240178f56323a00ac0150e1216b400393b117963504890802b0c6e05041b480c1035e001c41480ef256500562d68019066a0a0c38480150c6e005c143828b0bb2050413f80a305e6136c29586991aee018c5ac8b0f155e173c04940a38b1e033435c40638dde44a408a40578b46037a00bc7090b5a17ac00b940311721c242d685eb0b9200649fe806300ae428415785c50b8e18dc33a94610506056c37685ec80c71c2400a85ed08e6001c0594015802a0a1a02bc7090d81005638482ed002a04fc00a87090b5a44bc17982ed128a147200ac2f305be0bb438480190b5a0054a4f841524d2015a00ac5d9000e005417681410e120a0c00c85ad04fe163c03180cd0aaa1aa492a82b70c424a2c0be818929660cf422880a321921014105885d04de1f02051c18b0501018e2d687090bb20bb40a08c9904fd015e0a0894501820da200ac01505da0504384805701520bb40a082830d5e15640a8848f0ace049200ac2ed02820bcc16f8709003216b42218413007202a42449029014625140ca80570d5e05448db9371274a040c00a8063099a02dc10340578b5a005c66a827f0bcd0066068837500321c1c2d6926300ae497c3e380fd091e15642a988cd296503f693180fd020e03441ba80570d121824092c1430515015e083844524c603f400c812502e2015c247827b0929015e3838056824b041c068837500321c1c2ec81250f8e0ea4338862707b5049608385d901a20dd4092858f04fd049608385d924c603f483280190e0e16b4888848f12060214124816a820f41942d6870724c61efca51801901fa51842f680d106ea171495287470506041c20c82ed0a2e0e0c2a4848e820f17142e386ed256503f608380d1024a21d40b085c701f9049608381250e0e19bc33b835d01a20dd42ec827f0d5209dc33987210c1604c41f384fc8263419404180d10032214409883d11a1d04c624191f6824b1c1c337867706ba03441ba85d904fe1c842d692d1044205aa083d06500321c1c2d687bf101a0a0c156848f012e006438385ad0bda21940bf828081fb0dd414582370de1034600c80d1000e078438385ad0d7e1de427e85970d1212b4098857a81a3001c0f080e300321c1c2d6926f0bda2d0c0b888751a8244845e580490cce123c05380a108e2005c068872309fa4ffc25540d189fa139c0a28345028100ae07e85168033006438385ed0032528c38381fd0b9600ac16f842080570064a5185cb0599006622281670056041c0b8802b0b5a1c1c0cf8125003202cc3a587570e060dd438380d1031e4284337827f0c5a182c9a9890302d5041e8648107024a02ca083c02b02e2176409283750e0e155c083402b805605842ec802b024a0dd438381068057049401583750d4a08dc10485d901660f440b1827e805704941ba802b088a112c38387c717960a248c590bb054d057681c8de28273260c6f141299b9a04e471e41258092001c015844508961c1c2d6912127622f2c0b89483217604941b582df02d5049623a8007168616b421283530bca3f540ff820505ce0682083ccd504fd03368fb86a880574284222802b23161c1c18585ad0a6e033409281072762520c144410782ba1982066c5370056113c38385ad066a198489088752896171c0b98067036e0cc46e9402b80561c1c452402b8e0e0c2c2278445089610ec2d68125019a37047bf8f89005616842078107108a213c7c587fb0be606c47bb81ff1e9e16ec0d68903078604a20d6ce950ffa3bcca2381ad05222452094cf7f005616842078849114e04a20d8c5f321423dfc01585a1081e21244538e9504b204a6094861d096a1ccc32f82af22990336383853702ba16b421d844f04b644840b8851b2142112c06681a10c820abc0d48e01098e3b0a0d4c65d1dfe09640d241a19c7a3aac7e68fd303623e920aec25b089e112c32f866f0cee17641ed85f11ad2009c0ae8eab02c60abc17683fd04b23e920b1c7070ef1))) (q (q (ReplayFast.packedGroup 6 0x160008df3000200e41408001004e013ca23800304da0014028800b08fa01d40408f2b045e36b2040c59f0b5e098412a81fb0fe220041208081045e40a46ed40819f1611fc92b8f8e80eb0144080944704da3a54002807504ca115203ac5af288e09d4130812700ea1b64897813d0c920bec1ea407588963b02027c001009e01d404040898d3e0daa040c36b00f71c4c760407580a20402027c0010502013c03a8713289d01d6000805100ad006e34782d906fa006c26c405782020daa027c12b066a04842e5827304ea09b42d7828304c2049c02791210cae1bf40e286a30e52015c299826480af01447269011066a0b540808466809f0cd4090827304ea09b4028828304c2001c02a80570bc62a246bf804f1bc9015e028851300a2001c19a812104e6040441b811a80ab001c0288265020220dc2978090809f378c6d6825521a60a8c6ed400380a2000a01acd7f1c0208ac70a402f95463dda005c9b91f2500162d786730556112c32b40039d8e37941178f948003000479c81e70006002c00285ab1ae22674405943704e21c941c0400580023ce4001800521423aac7ea802f04b23e9420b83df0f2200d40e090e4806b000479c90a11d563f540178417000609647d283df0f220144790402f9faa00147bf80011e72000c005814d00a23f5c017867d0cf63d7c7e780350e7603047d24035a812204c259846b0e5e0df49be88f5045900be0288fd721423aac0028f7f0596000c372802f093e07d4014813e805f000479c8417000601447eb873b1f4a0f7c3c88fd08017000c002825d00aa020a002c0030e263f42001c00320ca3f42001c0031faa428475580511fae169c0008f391b9a00a400285870b7e17242e58fc91e1e3c1c2518035005e09847bf8d5d042e09643fe8fa50fe2002c4568e3c800b42847558dcd0052000c7ea80511fae000479c80050cbe19bc33b804f00aa3c1c041804b0502098402b8fa5001638f445687f10ffa1a6c10a40578b4e096439d8d5d0aea0e8a02ac00112063ce2027cdcd00023ce48508eab045e128c1268f7e800b000479c90a10bce15fc42184a31b9a000479c85e70afe210c783804b21423aac01480031faa01447eb85a7006a098400285ed0876013c6ae85c301bd013e0008f3910863c1c025805121423aac12c8fa52566002c145837d01a6308ca1f40058bce15fc0008f39108600147e840358002475c79c40059b9a3dfc00285ec805f3c1c6e690a11d561eec3f887fd00023ce40f78fc8800b428475580511fae1eec3fc87cf0fe21ff4014843b088a019c7e4807b0805000e000804f1e7100060008fd500063e94339802f0caa00047ea80031f4a19cc017828300a208cc002821b01c64194142897f04fa032c8b5402f8b8e17143888080800b00047ea82831b9a00840008fd505063dfc8508eab00a23f5c3dd87f7111200a43728005022a0b2c2d385ab0ce617e438686fb0e661e8435d94390cfa3f3c9cf8f5e800b01447eb80011faa16ac0018fa505063dfc8508eab000a1ccc3ae87510e0600bc37286d70f9a4ee438a810f20ca19e46e68029045e1aea017c0031f4a00047ea80050eba1d440b4400580023f5433992430ce6047405b400380061ccc8508eab00a23f5c0008fd505063dfc1618253073608cc33985ab000a00bc230912105fe3c1c11481f50cf6068a017c00300a20e6c0008fd50282001401780bb0ce608cc3b681d9105100be33987331fae0a0c7bf90a11d5608f43ad874f293e036c6e68029045e1aec33c867b01ce3f3c1598f20800b4284755825300a23f5c2d380011faa0a0c7bf85ab0ce61b948908f070452116c3f888011a660524002814b1f990016874824106e6191c07e400380023f543398081223a19cc2fc8fd080034284755805501de000c6e680051f4a038c0178f7f0586040c2fa82550b461cec01a88010486000404481fb0fee1fd441988a7079251f40b28473015d00d639d8831111a0f24a3e816508e607a2017c0031b9a03bc0078034800b18d4077400381de01542fa90a11d5609542d18d33005203347bf822f03ee1fc43fc88010f9e090c0018089011602340028fa5031a488434880d3005e01d2002d0a11d56095402a80290b4603347bf822f03ee1fc440080570bea08fc32387f71066205c3fe80ef1a660b0c1e380051ebe03d47bf90a11d560b0c01485a3045e07dc3fb883300a23f5c092873b0792059481540058586090c0458005000608fc1e2829304320c34340826a824b3dfc8508eab05860e6c01485a3045e07dc3fb88331fae1cec1e48165024903368508eab005203bc2fa82550b46041c7d280cd055e0b7417981fb1ebe3f5c1fc87f0819b040c07781071f4a003c01d90a11d5600a42fa887705a21fc4066904d1ebd041e17582a080af4284755802901de17d412a8107045e3dfc0288fd721423aac0948057055e0a82094c7330e7641cc7d24107a1423aac01480ef00aa17d412a85a303ee0e8c48987f108e620041218089020e001c0e9410789e60bf47d2873f1fa503be71e80550bea4284755825500a23f5c44187f110020de411f4055a1423aac12a836d020e01440778f7f00aa04c47e7907d025208bc09fc2291b9a469c7834129a1420c1c7bf8fd1027604a4560413b889e02b2098cfd7098638f208ad0a11d5608bc1148dcd220a) (ReplayFast.packedGroup 6 0xbc0a683c301f6099401086fb0e1a014419f911b008a1d7c1b290a10082001c0a481d3288e00bc0a6911b00421bec132875f08161c341e1833f0e321c7c07d804307360144002840700fa07b405b859a808b001c0a482650e7a15e2021c7210e5a0f5a020c00703a6428407180378092001c060402f806e001c0a481d30d96005c02485ec802f001400b804106d6428413282ed005d010684f83c2802f0a041368321050209b4062800709b60dac1b490a100a22f2c2f385c927ea0394959801703e20a6c1964037800e05240e986cb0b6200d607185ab000a16042bf8051005e210c95994471b020dac1b489af0536005c0d29491060a096465f8890802f038ca2380050f8600d400b80da805f09941e1859d0f860332013c0a50591006e0c280bb028207142e58828802701242da401181ce52ea004c00900224284339800700a2004c1328043012a032400d840700a6040400284890916008e0228b928037002400880072142004c02180510ce600047e580db00a2096423740138012136c00980090cde01440038001053e0222009c0110012004c339810721420ddc02884cb0b39004e00481072142009c33b866f00a219cc003849912060f7c00d86a30de2015c00085a5002610ec011840f08e63c84980928b01be0efa011d0a10012041c9488027109e1fec06d81f9006a005e265819680270024028810707be19bc35180571e420f7c33780090d46001c33b84990036240c210400980260044850867300a20024132828f002e016412e830700e5005e00480170376014400986730106021401081b9007e495c2458101008a0202004c0170012020c0429402802f005c00890a10ce6240c13240178022469c8508673000e240c01083c3003219bc2e580370b3a0c44687873d044a0ddc030805509960002009c011214219cc002805100260f0c2ce80370e7a0332009c013000a101c48180090105004e3398011214209940028407000e004c0178083001609644988e95006e343a009c011214201443398265000a101c02c90651e41004633980072142014400880130046005c032806b051e010454f8307031e0a92035c065002614ac00383351aee2a82032c0130a56005c0e891e110fe1f540118011214219cc85780d500ca01c40208335002614ac6bb82811c2230042f1897905c63022020c02f00061cec00540178046004c295801700a242840038aa518161ecc6bb86c3066a115405e83071836063c0354023802614ac1cd9137002e001c32f828118160d243d2856f0d86127405e8c008027014400383750ce6004c0119083046e2a22011c01300820044003806d1549004e02080510ce6004c19a80230ee2001c55280d50faa20f48ad8c0a8047004c19a8041000e0e6c0568aa5181603540e78022815b0044002840701ae014400383750ce6420c11b80ad0d05004e8508011000a01042038051000e004c06b811108fa02cc08d8c1907a22f7208dc4070ce6001c153857102b9004e85080110082014433980070ee20a3c5f48c0b060e2b9c1ab8dc1002645aa088c011000a101c06b80070ce6123c04b81110276051c8b441119bc2131c6bf40d78ce6001c910856309e50106003867300a20114004824b1512178c02080ed074e312c25740458082011202ec05d00ea2dda008c00721422d9c28485e316d200445bb87a702362a545b381cf07e620fc3eb8a8901a9005e3378051000e0dd400b80d70bc605bc25480ad0041035e00b867300220144003837501ae420c7c8823708d9035e00b90a100220144339800701ae11cc980820d051e24141838bda81af005c06b85590729035e008866f00a21edc39990a10ce6001c32f80b9119a02cc002854b09121e7c06b8849114e15cc76290171f260b2c08840d7a5be224200bd0a10ce6004433780510f6e001c1ba865f066a098c6bb8e1116ce0d2460485d90bbe08dc482800503a2035c3788107219e343c3628901006a132c00b411b88aa0cd40288037003a1cf434e411580024fcc2659004821f003c39e4103887a10ca07ecb4100d22542077c5af0e1a4f3c18040e7899612fc72540df8f0a137c34640db9d8e033e2658e00819b132c1bb40cb800a101c032821126a1023e6bb808e81830a0c2d580ea816f000425c84c50f2a402c91c8ff6815f180496b409187a61d4c04883190b164f0a048c24509c1023e0038deb18c902363d883391811022e02885a480c306bc191830307c1016e02d8281018a022a02dc00f03020184140805b019e43ca030c28106520a2c13081270ca2018422284e3037e055c0a986d30a061bac12890e101361a4c2dc8113051901860df8153088e13ec2208083207a0184089828d040213f2045c18102ea0ca40df4081a0920a3c5c9405d800200e402e8081065e1dc2040c283030501d602e8001089601d400080390102403c04582c505e60a82045c041046a3eea040c283058901d6197800080bb1614000405981c60642021c28303ca0992020c8b7011d00e600085850002001401c9159089a0084020805d00b205dc175907a808345640208ec1089a377c014804305d6005439a8459118e40447b68213200d010e8ac844d004100e6000803905f2040201cc03900861bf43e1404380861fb2002c005000200e400a8101054200e601c91590041013e6f181231b8d)) (q (ReplayFast.packedGroup 6 0xa40018049008213dc00d800b015642840278001005e184c10786590032043400840258036000c0278029005e03b420e88a5005a184c23680490081006e0718021000600a4053801b06aa107405089c3030d006e012802900064284005801b050203140718021009e00043da84f70056152c00894090f020c0c0d381348057098409386b10d661bdc01583370b0e08741188408804b038c0108019001600a4027800301c6008428187b52142006c055854b004a0cdc08b8483052e13ea012c7b50a963be418383030df61d7ca04837080370a04130812701c60084003804902b218a40e486310892006c1aa94190b260c1a00dc28104c2049c0ee80c70035002e0718021068e000c014802f000e0104005828104c2049c0148043050202a40148003008200bc30880a1014e01bc13c8025175a030c1a680e1063e2e4a012d0a1000600a4071835106ae511c61c831f18ed002e16b8357001617dc36e400b8c264c1a001d0a1009e000401480e301a60144010856901ba00f4001806901f601141a38de31d8a405c045810304763fd402385c9088a0ac421b400381c60154a238007029a446c07280dd0ad2038c010804f000200a401780370006002c04580590c26014c03f80a1014e009402b8445207a17442f680f907fd009602384cb004a15941bb40598ad2038c076801d0c92010c068802d062a2b7a021c0a70085014e07194471206014a02bc04f0002034c065807680ab2b0455991411591013e0718226809b48dc78a404580d202a4068404381420a0422a801d01da08c418f80d88083038c09c403d855e11f48fa828e80530104014815901c6008400380510bda031c2fc85ab033a006a014c0291be6010a014c0291f26038c01080071d2a0f0c0318259081a3ddc8a587910bd900a601e804501c6008400380510bda3e540148407216e17a48ac86d901de0014a418f891c5a11f45b0930d09860c0c8d783af1f1900a60718021000e17b40288f95007a011400093510052070c1fa402981c600849a8832900020fdc7c98e950b46370401481db005e124c06c8ac103ee1fc406e882106ce2d8c77980511f2a1e4404d845d04fa3cac7a78b5f0bea19f40a7404581c6001c6f980e926a100f68508b69000a101c0718021000e03ac0018493099615f42d6803d0bda04841888e2d055e0a3c07b870d02aa03d4425812c808301447ca843b0092060c0008041008a00f4157847d051e455c2628f90808b060c021c00100a2010c7ca404181c637040c18001004211147c4804d00a201247c9843b1f2a00bc069861327de0104021d245099638b2020c043078500f600084b5099610940798e2c807303b40038149011a0e9c257846518122b7499481cd1c3a21f43bf8ca88067044c9eb402d800e10ec2f680e501c600843868019000e10ec0de84fb235e04cc3a080dd1042125c01680ff02da4f64425402d826646bc36b84f509220dc428a803280270014006c0e3002600b46e0800d1be600e40518053007e240c01e8afb01c211b201ec00d005a060a01cc00d005a060c5b4401380260032016c2831bc600346f98d91080e00b46bf803900ea371c12c8b7700ba52d4179809d023100b61408261024e0a0c6f18007005a371c01e8de524ea0bb40f181ab05ad00f60168dc7050600346f9803d00a6097c2648de0807b00346f98d91115a1fc416a802d1b8e0a0c6f185a3066a076c017895b16ce2b045b081cb05b236dc33e84f9017d00b60068df31b2204141418de307360b3c12c8b6116ce00b46f2804f060a130c5bb8ddd0ee2108c05c402d805e37cc6c882831bc609645608335033220ec3ee802d0b460b3c0fc87f1102e2d841cd82df1b6e00f46ee87ef19f500f656081050d12042434881d501fe30ba006c00d01c60004017803d0092378c0228dc1066e007420e86130c2201043808278808b0cd400680e3007a01246f18001005e0d8415790a11b223bfc309817a807b00340718001005e2da401e828321420d846f18d91055e184c77f403d801a038c57d8dc0801b038c0068001007a0114020853f1bc2064c05c40458002003402a8dc7008a370401e80570dba02a409b4057808a370401e80ed16d20124380405582820004006803d0a7e378409780b8808b00f41af8508807b01146e3803d1b820a0c8508de304b2364201ec0451b8e0504157833500aa3bfc6c891031bc6095c6d680e501ba00f404a89030fc6009414c859906561e143c682e50ed60a7202acdc7005e001c23986131bc601240ac863907c603f2022c02f000e010423986131bc60a0c02486391b82164c36b846c80830abc77f8d9105ee0bd4341400d81c6010402a8b8516d210b46e08283001a011202ac39b013201246f1804500aa0036006828104e2001c0a6819b1b820a841b590a117e21b5c1c24055800e05341408261024e0e6c19382310152340ca5489b0808b047c029404181c605046e3811f1b22000400380511bca0b4477f84730082377c02481f2808311cc00080071bc6057412c81d7025e042c9bc8d7e805f00bc00381492142010414180450e26099a029c9d11bc5011604a80070292105c071804105060cd485081d3000a01f401780510dfa1c3c351814d016213846c08729034a09646c88ec7098a023a021c9030925010600381d32142052402080e3288e) (q (ReplayFast.packedGroup 5 0xba4141842f01a600fc08082a1000e06d424485610876187c0098f0f116a03240c9801a800f000c00a800102020a84203800505060a041308127004200643b880228003000c141802f0002002c239800d08f6184c29a800f27b2001c23a8017012e00cc150400781c6000c0058473001e4f640038011087636f42f693fd0dfa1c3c1408bcd0cb612741608486802300bc005800d0c26000c07180e50506005421780d300221d0404b861f216a230c1a74011801e000c005800d000211dc23980150506001c05a803b0021003e001800b001a000423b847b08e600541418007001e027c00b8011822a02bc0084017800600541da400d8002000c1418015202e00340078f9a801b002c29f802f1572198c44f888121ad002e0018283002a10bc00080310016103c42787fb001a005c1508107055e00740fd401780060004005800d00fa0a0c00a842f0062103c42787fb03d600640fd80170e263c8200bc00305060cd401a80168043000c06e8361004e006a00ec1eb00060a0c132890303d6000c14180e30352360200dc00301ca037400a828305020d841ec836b0dae1ed404881168033000c07280dd002a0abc064873706c20c6401383d2801b000c07280dd0506005421780d3001a3bfc3e59331055e011c15080c90e6e021c1b0831706320c6c21383d28017000c08780030876001c6de80151e41000e027800101c60084005800300520064079802b003610f40128ff28037000c2e5831101c6008400c8029009e000400e85a90036002c85080d3007a22d402381c70e7900ae8c280c50446039401d81b300be1d02014c01b001a002c0718021003200940798de08007013c000801d0036002c07180210052000c6d0802b1bc200b46f282cb122a1fc43fe80370f32376201bc0e302f20aa2016c0e3012500ae001801b001a038c0108019004b038c010804f0049000e0278001000610f400d800b005200ac079873d0ca63fcc03481de8057002c071802100b61cf2012c43b01c6001c0de80b68007013c000801d0b52006c07180210052034c00180191e360b2c45a84bf008e01347874003809e000400e85a90062006c00580e30042000c014802f000e034c11c804b2886230c2398079055e0cec30987c902321ff4034805b10de18e47fa401d81c6013c00090a100420064763800b098a224493b8ec28037002c01480fb0e79002e8508003009e00a401780e3001602ac00d8025003a00ac3098041006e072407882948057272401683ea803b0074016830f16d10096012801b0052002c05580e30006012401586dd0d2211542a68ef90e020a543a98943003900ae01280e30042) (ReplayFast.packedGroup 2 0x2414590a10002000c00a8ec70016001400380ce80174284000800b00f6000a005d0a1005e019c3d4800305060004762800b066a00e45648613174e02a455c8b2d265221ec3f28543272a04240af400b80060cd400f4007821e000a000c001080e00142d78003002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31000 : (runProg 6 (evenMask 217) (s31000,get4 s31000 0) p31000).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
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
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h40 h42 h44 h48 h70 h76 h84 h86 h88 h96 h104 h106 h116
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s31000 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3517,(R (R Z7799 u40 40) u104 104),(R u1 Z4 1)⟩,⟨(R (R Z913 u84 84) u86 86),Z4436,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5365 u86 86) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2738 113),(R (R Z7046 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3762,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),Z4728,(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z1958,Z5960,Z1958,Z1958⟩,⟨(R u49 Z2930 49),Z7215,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4056 u76 76) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1337,(R Z4988 u76 76),Z1337,Z1337⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6432 u44 44),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u116 Z3108 116),Z7349,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u70 Z708 70),(R Z4242 u84 84),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1480,(R Z5223 u84 84),Z1480,Z1480⟩,⟨(R u113 Z2527 113),Z6742,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7646,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3566,Z7839,(R u65 Z31 65)⟩,⟨(R Z965 u84 84),Z4490,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1770,Z5429,Z1770,Z1770⟩,⟨Z2778,(R Z7077 u44 44),Z2778,Z2778⟩⟩,⟨⟨(R u70 Z277 70),Z3832,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1273,(R (R Z4788 u86 86) u96 96),Z1273,Z1273⟩,⟨Z2029,Z6120,Z2029,Z2029⟩,⟨Z2978,(R Z7243 u44 44),Z2978,Z2978⟩⟩,⟨⟨Z512,(R Z4102 u76 76),Z512,Z512⟩,⟨Z1377,(R Z5028 u76 76),Z1377,Z1377⟩,⟨Z2342,Z6496,Z2342,Z2342⟩,⟨(R u127 Z3152 127),(R Z7391 u44 44),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4274 u86 86),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1503,(R (R Z5247 u84 84) u96 96),Z1503,Z1503⟩,⟨(R u49 Z2547 49),(R (R Z6772 u40 40) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3265 63),Z7684,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3619,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1046,(R Z4536 u96 96),Z1046,Z1046⟩,⟨Z1846,Z5554,Z1846,Z1846⟩,⟨(R u63 Z2808 63),(R Z7132 u44 44),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3880,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1298,(R (R (R Z4921 u76 76) u84 84) u86 86),Z1298,Z1298⟩,⟨(R u42 Z2145 42),Z6166,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R Z3016 u106 106),(R (R (R Z7273 u40 40) u44 44) u104 104),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4146 u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1400,(R Z5078 u86 86),Z1400,Z1400⟩,⟨(R u48 (R u42 Z2360 42) 48),Z6562,(R u48 (R u42 Z2360 42) 48),(R u48 (R u42 Z2360 42) 48)⟩,⟨Z3198,(R (R Z7470 u40 40) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z759 15),Z4320,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1519,(R Z5290 u84 84),Z1519,Z1519⟩,⟨(R u49 Z2607 49),(R (R Z6822 u40 40) u104 104),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3323,(R Z7723 u44 44),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3686,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1129,Z4620,Z1129,Z1129⟩,⟨Z1899,Z5679,Z1899,Z1899⟩,⟨(R (R Z2881 u24 24) u52 52),Z7169,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R u70 Z390 70),Z4000,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1320,(R (R Z4943 u76 76) u86 86),Z1320,Z1320⟩,⟨Z2219,Z6302,Z2219,Z2219⟩,⟨(R u127 Z3063 127),Z7297,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4198 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R Z5194 u84 84) u86 86),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R (R Z2400 u106 106) u112 112),Z6658,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3220,(R Z7592 u44 44),Z3220,Z3220⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4376,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5334 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u116 Z2687 116),(R (R Z6865 u40 40) u104 104),(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3446,(R Z7759 u44 44),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3528,(R (R Z7819 u40 40) u104 104),(R u65 Z19 65)⟩,⟨Z922,Z4452,Z922,Z922⟩,⟨(R u42 Z1723 42),(R (R Z5371 u86 86) u96 96),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u113 Z2745 113),Z7051,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z194,Z3773,Z194,Z194⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z4735 u76 76) u86 86),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u70 Z1968 70),Z5986,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨(R u113 Z2946 113),(R Z7222 u44 44),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u42 Z472 42),(R Z4070 u76 76),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1341,(R (R Z5002 u76 76) u96 96),Z1341,Z1341⟩,⟨Z2312,Z6452,Z2312,Z2312⟩,⟨(R u116 Z3112 116),Z7356,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u70 Z712 70),(R Z4252 u84 84),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1490,(R Z5227 u84 84),Z1490,Z1490⟩,⟨(R u113 Z2531 113),Z6749,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3251 127),(R (R Z7653 u40 40) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3589,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z972,Z4502,Z972,Z972⟩,⟨Z1796,(R Z5510 u96 96),Z1796,Z1796⟩,⟨Z2787,Z7107,Z2787,Z2787⟩⟩,⟨⟨(R u70 Z288 70),Z3858,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1285,(R Z4815 u96 96),Z1285,Z1285⟩,⟨Z2121,Z6130,Z2121,Z2121⟩,⟨Z2987,Z7249,Z2987,Z2987⟩⟩,⟨⟨(R u15 Z531 15),(R Z4120 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1387,(R (R Z5057 u84 84) u86 86),Z1387,Z1387⟩,⟨Z2347,Z6532,Z2347,Z2347⟩,⟨(R u127 Z3163 127),Z7424,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4282 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1507,(R (R Z5265 u84 84) u96 96),Z1507,Z1507⟩,⟨(R u49 Z2551 49),Z6782,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3269 63),Z7693,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3635,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1070 u86 86),(R Z4550 u96 96),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u116 Z1854 116),Z5579,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u63 Z2826 63),(R (R Z7145 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3903,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1302,(R (R (R Z4926 u76 76) u84 84) u96 96),Z1302,Z1302⟩,⟨(R u42 Z2155 42),Z6188,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u63 Z3023 63),(R Z7278 u44 44),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4160,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1404,(R Z5104 u96 96),Z1404,Z1404⟩,⟨(R u48 Z2364 48),(R (R Z6604 u40 40) u104 104),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3208,Z7484,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z763 15),Z4332,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1525,(R Z5312 u84 84),Z1525,Z1525⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6834 u44 44),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3351,(R (R Z7734 u40 40) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z150,Z3719,Z150,Z150⟩,⟨(R Z1153 u24 24),Z4640,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1918,(R Z5716 u96 96),Z1918,Z1918⟩,⟨(R (R (R Z2885 u24 24) u40 40) u52 52),Z7177,(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R (R Z2885 u24 24) u40 40) u52 52)⟩⟩,⟨⟨(R u1 Z414 1),Z4012,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1325,(R Z4957 u76 76),Z1325,Z1325⟩,⟨Z2230,Z6318,Z2230,Z2230⟩,⟨Z3084,Z7321,Z3084,Z3084⟩⟩,⟨⟨Z690,(R Z4208 u84 84),Z690,Z690⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z5198 u84 84) u86 86),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R Z6674 u44 44),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48)⟩,⟨Z3224,(R Z7607 u44 44),Z3224,Z3224⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4390,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5339 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u116 (R Z2696 u84 84) 116),Z6872,(R u116 (R Z2696 u84 84) 116),(R u116 (R Z2696 u84 84) 116)⟩,⟨Z3458,Z7765,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3540,(R (R (R Z7826 u40 40) u44 44) u104 104),(R u65 Z23 65)⟩,⟨Z934,Z4468,Z934,Z934⟩,⟨Z1750,(R Z5381 u86 86),Z1750,Z1750⟩,⟨Z2768,Z7056,Z2768,Z2768⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3816,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1239,(R Z4749 u76 76),Z1239,Z1239⟩,⟨Z1977,Z6008,Z1977,Z1977⟩,⟨(R u113 Z2955 113),Z7227,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z491,(R (R Z4078 u76 76) u96 96),Z491,Z491⟩,⟨Z1356,(R (R Z5011 u76 76) u96 96),Z1356,Z1356⟩,⟨Z2326,Z6470,Z2326,Z2326⟩,⟨Z3116,Z7368,Z3116,Z3116⟩⟩,⟨⟨Z716,(R Z4260 u86 86),Z716,Z716⟩,⟨Z1494,(R Z5233 u84 84),Z1494,Z1494⟩,⟨(R u113 Z2535 113),(R (R Z6757 u40 40) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3255 127),(R (R Z7669 u40 40) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3598,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z992 u24 24) u52 52),Z4512,(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨Z1812,(R Z5532 u96 96),Z1812,Z1812⟩,⟨Z2796,(R Z7113 u44 44),Z2796,Z2796⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),Z3864,(R (R u70 Z296 70) u86 86),(R (R u70 Z296 70) u86 86)⟩,⟨Z1289,Z4897,Z1289,Z1289⟩,⟨(R Z2131 u106 106),(R (R Z6142 u40 40) u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3002,Z7253,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z556 79),(R Z4127 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1392,(R Z5064 u84 84),Z1392,Z1392⟩,⟨(R u48 Z2351 48),Z6540,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3175,(R (R Z7437 u40 40) u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z748 79),(R Z4302 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1511,(R Z5269 u84 84),Z1511,Z1511⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6789,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨(R u63 Z3273 63),(R Z7707 u44 44),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3642,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1075,Z4584,Z1075,Z1075⟩,⟨(R Z1866 u104 104),(R Z5599 u96 96),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u127 Z2841 127),(R (R Z7156 u40 40) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z349,Z3955,Z349,Z349⟩,⟨Z1306,(R (R Z4934 u76 76) u84 84),Z1306,Z1306⟩,⟨(R (R u42 Z2162 42) u44 44),Z6196,(R (R u42 Z2162 42) u44 44),(R (R u42 Z2162 42) u44 44)⟩,⟨(R u127 Z3045 127),(R Z7285 u44 44),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4180,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1408,(R Z5127 u96 96),Z1408,Z1408⟩,⟨Z2368,(R (R (R Z6634 u40 40) u44 44) u104 104),Z2368,Z2368⟩,⟨Z3212,(R Z7573 u44 44),Z3212,Z3212⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4348,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1545,(R Z5317 u86 86),Z1545,Z1545⟩,⟨(R u113 Z2634 113),(R Z6843 u44 44),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3359,(R (R (R Z7749 u40 40) u44 44) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z160,Z3737,Z160,Z160⟩,⟨(R u88 Z1159 88),Z4676,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1923,(R Z5746 u96 96),Z1923,Z1923⟩,⟨(R u116 Z2896 116),(R Z7183 u44 44),(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u65 Z434 65),Z4032,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1329,(R Z4970 u76 76),Z1329,Z1329⟩,⟨Z2238,Z6334,Z2238,Z2238⟩,⟨(R (R Z3096 u44 44) u52 52),Z7333,(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨(R Z695 u6 6),(R Z4216 u84 84),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1455,(R (R Z5203 u84 84) u86 86),Z1455,Z1455⟩,⟨(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),Z6694,(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48)⟩,⟨Z3228,(R (R Z7617 u40 40) u104 104),Z3228,Z3228⟩⟩,⟨⟨Z877,Z4414,Z877,Z877⟩,⟨(R Z1630 u24 24),(R Z5350 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2700,(R Z6877 u44 44),Z2700,Z2700⟩,⟨Z3488,(R (R (R Z7777 u40 40) u44 44) u104 104),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3557,(R Z7833 u44 44),(R u65 Z27 65)⟩,⟨Z941,Z4478,Z941,Z941⟩,⟨Z1761,(R Z5389 u86 86),Z1761,Z1761⟩,⟨Z2774,(R Z7063 u44 44),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z232 65),Z3827,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1260,(R Z4771 u84 84),Z1260,Z1260⟩,⟨(R Z2024 u104 104),Z6102,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2965,Z7234,Z2965,Z2965⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4088 u76 76),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1370,(R Z5021 u76 76),Z1370,Z1370⟩,⟨Z2338,Z6478,Z2338,Z2338⟩,⟨(R u63 Z3127 63),(R (R Z7381 u40 40) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4267 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1499,(R Z5237 u84 84),Z1499,Z1499⟩,⟨(R u113 Z2539 113),Z6763,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3259 127),Z7676,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3615,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1027,(R Z4522 u96 96),Z1027,Z1027⟩,⟨Z1817,(R Z5541 u96 96),Z1817,Z1817⟩,⟨(R Z2803 u86 86),(R Z7123 u44 44),(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨Z300,Z3874,Z300,Z300⟩,⟨Z1294,(R (R Z4910 u76 76) u96 96),Z1294,Z1294⟩,⟨(R u42 Z2141 42),(R Z6150 u44 44),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R Z3012 u106 106),(R (R Z7265 u40 40) u104 104),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z579,Z4138,Z579,Z579⟩,⟨Z1396,(R Z5074 u86 86),Z1396,Z1396⟩,⟨(R u42 Z2355 42),Z6548,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3194,(R (R Z7446 u40 40) u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z753 79),(R Z4310 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1515,(R Z5280 u84 84),Z1515,Z1515⟩,⟨(R u113 Z2575 113),(R Z6813 u44 44),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3295 127),(R (R Z7716 u40 40) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3680,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1094,Z4604,Z1094,Z1094⟩,⟨Z1885,(R Z5653 u96 96),Z1885,Z1885⟩,⟨(R u127 Z2850 127),Z7162,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z3984 u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1315,(R (R Z4939 u76 76) u86 86),Z1315,Z1315⟩,⟨(R (R Z2214 u44 44) u47 47),(R Z6216 u44 44),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u127 Z3056 127),Z7292,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4190 u84 84) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1412,(R Z5146 u96 96),Z1412,Z1412⟩,⟨Z2394,(R (R Z6648 u40 40) u104 104),Z2394,Z2394⟩,⟨Z3216,(R (R Z7581 u40 40) u104 104),Z3216,Z3216⟩⟩,⟨⟨Z811,Z4364,Z811,Z811⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R Z5329 u86 86) u96 96),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u116 Z2679 116),(R (R Z6849 u40 40) u104 104),(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3399,(R Z7754 u44 44),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z164,Z3758,Z164,Z164⟩,⟨Z1168,Z4704,Z1168,Z1168⟩,⟨Z1932,Z5759,Z1932,Z1932⟩,⟨Z2912,Z7191,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z446 65),Z4048,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1333,(R (R Z4980 u76 76) u96 96),Z1333,Z1333⟩,⟨(R (R Z2289 u106 106) u112 112),Z6408,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3101,Z7339,Z3101,Z3101⟩⟩,⟨⟨Z704,(R Z4230 u84 84),Z704,Z704⟩,⟨Z1470,(R (R Z5211 u84 84) u96 96),Z1470,Z1470⟩,⟨(R u49 Z2518 49),Z6733,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3234 63),(R Z7638 u44 44),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z888,Z4424,Z888,Z888⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5354 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2727 113),Z7040,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3495,(R Z7787 u44 44),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3521,(R (R Z7801 u40 40) u104 104),(R u1 Z8 1)⟩,⟨(R Z914 u84 84),Z4440,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5367 u86 86) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2739 113),Z7047,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3763,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),Z4732,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u70 Z1959 70),Z5962,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u49 Z2932 49),Z7216,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z455,(R (R Z4058 u76 76) u86 86),Z455,Z455⟩,⟨Z1338,(R Z4989 u76 76),Z1338,Z1338⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z6434,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3109,Z7351,Z3109,Z3109⟩⟩,⟨⟨Z709,(R Z4244 u84 84),Z709,Z709⟩,⟨Z1481,(R (R Z5224 u84 84) u96 96),Z1481,Z1481⟩,⟨(R u113 Z2528 113),(R Z6743 u44 44),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3248 127),Z7648,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3572,(R Z7845 u44 44),(R u65 Z32 65)⟩,⟨(R Z966 u84 84),Z4492,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1782,Z5438,Z1782,Z1782⟩,⟨Z2779,Z7095,Z2779,Z2779⟩⟩,⟨⟨(R u70 Z282 70),Z3847,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨Z1274,(R Z4789 u86 86),Z1274,Z1274⟩,⟨Z2083,Z6122,Z2083,Z2083⟩,⟨(R u42 Z2979 42),Z7244,(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4104 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1381,(R Z5050 u76 76),Z1381,Z1381⟩,⟨Z2343,(R (R Z6506 u40 40) u104 104),Z2343,Z2343⟩,⟨(R u127 Z3153 127),Z7397,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4276 u86 86),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1504,(R Z5257 u84 84),Z1504,Z1504⟩,⟨(R u49 Z2548 49),(R Z6774 u44 44),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3266 63),Z7689,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3620,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1048,(R Z4542 u96 96),Z1048,Z1048⟩,⟨(R u116 Z1847 116),Z5557,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u63 Z2811 63),Z7133,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3881,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1299,(R (R Z4923 u76 76) u84 84),Z1299,Z1299⟩,⟨(R u42 Z2146 42),Z6168,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R Z3017 u106 106),(R (R Z7274 u40 40) u104 104),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4148 u96 96),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1401,Z5089,Z1401,Z1401⟩,⟨(R u48 (R u42 Z2361 42) 48),Z6564,(R u48 (R u42 Z2361 42) 48),(R u48 (R u42 Z2361 42) 48)⟩,⟨Z3200,(R (R Z7472 u40 40) u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z760 15),Z4322,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1520,(R Z5305 u84 84),Z1520,Z1520⟩,⟨(R u49 Z2610 49),(R Z6824 u44 44),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3324,(R Z7725 u44 44),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z139,Z3710,Z139,Z139⟩,⟨Z1141,Z4628,Z1141,Z1141⟩,⟨Z1900,(R Z5708 u96 96),Z1900,Z1900⟩,⟨(R (R (R Z2882 u24 24) u40 40) u52 52),Z7173,(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R (R Z2882 u24 24) u40 40) u52 52)⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),Z4002,(R u88 (R u70 Z391 70) 88),(R u88 (R u70 Z391 70) 88)⟩,⟨Z1321,(R (R Z4949 u76 76) u86 86),Z1321,Z1321⟩,⟨Z2223,Z6306,Z2223,Z2223⟩,⟨Z3068,(R (R Z7300 u40 40) u104 104),Z3068,Z3068⟩⟩,⟨⟨Z669,(R Z4200 u84 84),Z669,Z669⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z5195 u84 84) u86 86),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6666,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3221,Z7595,Z3221,Z3221⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4378 u96 96),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5335 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u116 Z2690 116),(R (R Z6867 u40 40) u104 104),(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3451,(R Z7761 u44 44),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3531,(R (R Z7822 u40 40) u104 104),(R u65 Z20 65)⟩,⟨Z923,Z4460,Z923,Z923⟩,⟨(R u42 Z1729 42),(R (R Z5372 u86 86) u96 96),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2750,Z7052,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z206 1),Z3774,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z4737 u76 76),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u70 Z1969 70),Z5990,(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨(R u113 Z2947 113),Z7223,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u42 Z475 42),(R Z4072 u76 76),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1343,(R (R Z5003 u76 76) u96 96),Z1343,Z1343⟩,⟨Z2313,Z6454,Z2313,Z2313⟩,⟨Z3113,(R Z7357 u44 44),Z3113,Z3113⟩⟩,⟨⟨Z713,(R Z4254 u86 86),Z713,Z713⟩,⟨Z1491,(R Z5229 u84 84),Z1491,Z1491⟩,⟨(R u113 Z2532 113),Z6751,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3252 127),(R (R Z7660 u40 40) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3591,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z973,Z4506,Z973,Z973⟩,⟨Z1797,(R Z5521 u96 96),Z1797,Z1797⟩,⟨Z2790,Z7108,Z2790,Z2790⟩⟩,⟨⟨(R u70 Z291 70),Z3860,(R u70 Z291 70),(R u70 Z291 70)⟩,⟨Z1286,Z4817,Z1286,Z1286⟩,⟨Z2122,Z6132,Z2122,Z2122⟩,⟨Z2992,(R (R Z7250 u40 40) u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z550 79),(R Z4122 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1388,(R Z5059 u84 84),Z1388,Z1388⟩,⟨Z2348,Z6534,Z2348,Z2348⟩,⟨(R u127 Z3164 127),(R (R Z7427 u40 40) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4290 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1508,(R (R Z5266 u84 84) u96 96),Z1508,Z1508⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6783,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7696,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3637,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1071 u86 86),(R Z4552 u96 96),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u116 Z1858 116),Z5584,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u127 Z2834 127),(R (R Z7152 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3923,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1303,(R (R Z4927 u76 76) u84 84),Z1303,Z1303⟩,⟨(R u42 Z2156 42),Z6190,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u63 Z3024 63),Z7279,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4168,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1405,Z5112,Z1405,Z1405⟩,⟨(R u42 Z2365 42),(R Z6610 u44 44),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨Z3209,Z7567,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z764 15),Z4334,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1532,(R Z5314 u86 86),Z1532,Z1532⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6837,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3352,Z7740,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z152,Z3722,Z152,Z152⟩,⟨(R Z1154 u24 24),Z4644,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1919,(R Z5722 u96 96),Z1919,Z1919⟩,⟨(R u116 Z2886 116),Z7178,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u1 Z420 1),Z4016,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1326,(R Z4966 u76 76),Z1326,Z1326⟩,⟨Z2235,(R (R Z6322 u40 40) u104 104),Z2235,Z2235⟩,⟨(R (R Z3092 u44 44) u52 52),(R (R Z7325 u40 40) u104 104),(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨(R Z692 u6 6),(R (R Z4210 u84 84) u96 96),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R Z5199 u84 84) u86 86),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R Z6682 u44 44),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48)⟩,⟨Z3225,(R (R Z7612 u40 40) u104 104),Z3225,Z3225⟩⟩,⟨⟨Z864,Z4392,Z864,Z864⟩,⟨(R Z1627 u24 24),(R Z5340 u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u116 (R Z2697 u84 84) 116),Z6873,(R u116 (R Z2697 u84 84) 116),(R u116 (R Z2697 u84 84) 116)⟩,⟨Z3460,Z7768,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3542,(R (R Z7828 u40 40) u104 104),(R u65 Z24 65)⟩,⟨Z935,(R Z4470 u96 96),Z935,Z935⟩,⟨Z1751,(R Z5385 u86 86),Z1751,Z1751⟩,⟨Z2769,Z7058,Z2769,Z2769⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3817,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1256,(R Z4750 u76 76),Z1256,Z1256⟩,⟨Z1989,(R Z6012 u44 44),Z1989,Z1989⟩,⟨(R u113 Z2956 113),Z7228,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z502,(R (R Z4080 u76 76) u96 96),Z502,Z502⟩,⟨Z1364,(R Z5012 u76 76),Z1364,Z1364⟩,⟨Z2328,Z6472,Z2328,Z2328⟩,⟨(R u116 Z3117 116),(R (R Z7370 u40 40) u104 104),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u70 Z717 70),(R Z4262 u86 86),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨Z1495,(R Z5234 u84 84),Z1495,Z1495⟩,⟨(R u113 Z2536 113),(R Z6759 u44 44),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3256 127),(R (R Z7671 u40 40) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3602,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1023,(R Z4516 u96 96),Z1023,Z1023⟩,⟨Z1813,(R Z5533 u96 96),Z1813,Z1813⟩,⟨Z2800,Z7114,Z2800,Z2800⟩⟩,⟨⟨(R (R u70 Z297 70) u86 86),Z3866,(R (R u70 Z297 70) u86 86),(R (R u70 Z297 70) u86 86)⟩,⟨Z1290,(R (R Z4904 u76 76) u84 84),Z1290,Z1290⟩,⟨(R Z2133 u106 106),(R (R Z6144 u40 40) u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3004,Z7255,Z3004,Z3004⟩⟩,⟨⟨(R u79 Z557 79),(R Z4128 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1393,(R Z5070 u84 84),Z1393,Z1393⟩,⟨(R u48 Z2352 48),(R (R Z6541 u40 40) u104 104),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3177,(R Z7439 u44 44),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z749 79),(R Z4304 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1512,(R Z5274 u84 84),Z1512,Z1512⟩,⟨(R u113 Z2572 113),Z6791,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7708,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3654,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1081,Z4590,Z1081,Z1081⟩,⟨Z1871,(R Z5605 u96 96),Z1871,Z1871⟩,⟨(R u127 Z2846 127),(R (R Z7157 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z353,(R Z3976 u76 76),Z353,Z353⟩,⟨Z1307,(R (R Z4935 u76 76) u84 84),Z1307,Z1307⟩,⟨Z2189,(R (R Z6206 u40 40) u104 104),Z2189,Z2189⟩,⟨(R u127 Z3049 127),(R Z7286 u44 44),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4184,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1409,Z5128,Z1409,Z1409⟩,⟨Z2382,(R (R (R Z6636 u40 40) u44 44) u104 104),Z2382,Z2382⟩,⟨Z3213,Z7574,Z3213,Z3213⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z4350,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5319 u86 86),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2635 113),Z6844,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3392,(R (R Z7750 u40 40) u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z161,Z3738,Z161,Z161⟩,⟨(R u88 Z1161 88),Z4684,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1924,(R Z5750 u96 96),Z1924,Z1924⟩,⟨(R u116 (R u88 Z2898 88) 116),Z7186,(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩⟩,⟨⟨(R u65 Z437 65),Z4040,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1330,(R Z4976 u76 76),Z1330,Z1330⟩,⟨Z2240,Z6342,Z2240,Z2240⟩,⟨(R (R Z3097 u44 44) u52 52),(R (R Z7336 u40 40) u104 104),(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨(R Z697 u6 6),(R Z4218 u84 84),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1456,(R (R Z5205 u84 84) u86 86),Z1456,Z1456⟩,⟨(R u49 Z2510 49),Z6698,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3229,(R Z7618 u44 44),Z3229,Z3229⟩⟩,⟨⟨Z879,Z4416,Z879,Z879⟩,⟨(R Z1631 u24 24),(R Z5351 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2706 49),Z6880,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3489,(R (R Z7778 u40 40) u104 104),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3559,(R Z7835 u44 44),(R u65 Z28 65)⟩,⟨Z960,Z4480,Z960,Z960⟩,⟨(R Z1762 u106 106),(R Z5396 u86 86),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2775,Z7066,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z237 65),Z3829,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1262,(R (R Z4773 u84 84) u96 96),Z1262,Z1262⟩,⟨(R Z2025 u104 104),Z6104,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2966,Z7236,Z2966,Z2966⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4092 u76 76),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1371,(R Z5024 u76 76),Z1371,Z1371⟩,⟨Z2339,Z6486,Z2339,Z2339⟩,⟨(R u63 Z3128 63),(R (R Z7382 u40 40) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4270 u86 86) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1500,(R Z5238 u84 84),Z1500,Z1500⟩,⟨(R u113 Z2540 113),Z6764,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3260 127),Z7677,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3616,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1037,(R Z4524 u96 96),Z1037,Z1037⟩,⟨Z1818,Z5549,Z1818,Z1818⟩,⟨(R Z2804 u86 86),Z7127,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u15 Z308 15),Z3875,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1295,(R Z4912 u76 76),Z1295,Z1295⟩,⟨(R u42 Z2142 42),(R Z6152 u44 44),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z3013,(R Z7267 u44 44),Z3013,Z3013⟩⟩,⟨⟨Z582,Z4140,Z582,Z582⟩,⟨Z1397,(R Z5075 u86 86),Z1397,Z1397⟩,⟨Z2356,(R Z6550 u44 44),Z2356,Z2356⟩,⟨Z3195,(R Z7448 u44 44),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z754 79),(R Z4312 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1516,(R Z5282 u84 84),Z1516,Z1516⟩,⟨(R u113 Z2576 113),Z6816,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3317,(R (R Z7717 u40 40) u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3682,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1097 u6 6) u24 24),Z4610,(R (R Z1097 u6 6) u24 24),(R (R Z1097 u6 6) u24 24)⟩,⟨Z1886,(R Z5654 u96 96),Z1886,Z1886⟩,⟨(R u127 Z2852 127),(R Z7163 u44 44),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R (R Z379 u6 6) u24 24) u40 40),(R Z3986 u86 86),(R (R (R Z379 u6 6) u24 24) u40 40),(R (R (R Z379 u6 6) u24 24) u40 40)⟩,⟨Z1316,(R (R Z4940 u76 76) u86 86),Z1316,Z1316⟩,⟨(R Z2215 u47 47),Z6230,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u127 Z3057 127),Z7294,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4191 u84 84) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1413,Z5160,Z1413,Z1413⟩,⟨(R (R Z2395 u106 106) u112 112),(R (R Z6652 u40 40) u104 104),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3217,Z7584,Z3217,Z3217⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4366,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1553,(R Z5330 u86 86),Z1553,Z1553⟩,⟨(R u116 Z2681 116),(R (R Z6856 u40 40) u104 104),(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3418,Z7755,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z165,Z3759,Z165,Z165⟩,⟨Z1171,Z4708,Z1171,Z1171⟩,⟨Z1941,Z5810,Z1941,Z1941⟩,⟨(R u49 Z2920 49),(R (R Z7195 u40 40) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4050 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1334,(R Z4981 u76 76),Z1334,Z1334⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6410,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u116 Z3105 116),Z7341,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u70 Z705 70),(R Z4232 u84 84),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1471,(R Z5212 u84 84),Z1471,Z1471⟩,⟨(R u49 Z2524 49),Z6735,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3237 63),Z7641,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z889,(R Z4426 u96 96),Z889,Z889⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5362 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2731 113),Z7041,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3496,Z7793,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3524,(R (R Z7802 u40 40) u104 104),(R u1 Z12 1)⟩,⟨(R Z915 u86 86),Z4448,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5368 u86 86) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2743 113),(R Z7048 u44 44),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3764,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4733 u76 76),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u70 Z1960 70),Z5970,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R u113 Z2940 113),Z7217,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z459,(R (R Z4060 u76 76) u86 86),Z459,Z459⟩,⟨Z1339,(R Z4990 u76 76),Z1339,Z1339⟩,⟨Z2295,Z6446,Z2295,Z2295⟩,⟨Z3110,Z7353,Z3110,Z3110⟩⟩,⟨⟨Z710,(R Z4248 u84 84),Z710,Z710⟩,⟨Z1482,(R Z5225 u84 84),Z1482,Z1482⟩,⟨(R u113 Z2529 113),Z6746,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3249 127),Z7650,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3575,(R Z7848 u44 44),(R u65 Z34 65)⟩,⟨(R Z967 u84 84),Z4494,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1788,(R Z5456 u96 96),Z1788,Z1788⟩,⟨Z2781,Z7097,Z2781,Z2781⟩⟩,⟨⟨(R u70 Z284 70),Z3848,(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1282,(R Z4798 u86 86),Z1282,Z1282⟩,⟨(R u42 Z2084 42),Z6124,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u42 Z2981 42),Z7246,(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4116 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1382,(R Z5054 u76 76),Z1382,Z1382⟩,⟨Z2344,Z6512,Z2344,Z2344⟩,⟨(R u127 Z3154 127),(R (R Z7416 u40 40) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4278 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1505,(R (R Z5258 u84 84) u96 96),Z1505,Z1505⟩,⟨(R u49 Z2549 49),Z6777,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R Z7690 u40 40) u104 104),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3632,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1063,(R Z4544 u96 96),Z1063,Z1063⟩,⟨(R u116 Z1852 116),Z5564,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u63 Z2814 63),Z7136,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3885,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1300,(R (R Z4924 u76 76) u84 84),Z1300,Z1300⟩,⟨(R u42 Z2153 42),Z6184,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3018,(R (R Z7276 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨Z618,Z4156,Z618,Z618⟩,⟨Z1402,Z5094,Z1402,Z1402⟩,⟨(R u48 Z2362 48),Z6566,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3201,(R (R Z7473 u40 40) u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z761 15),(R Z4326 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1521,(R Z5310 u84 84),Z1521,Z1521⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6827,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3325,(R Z7726 u44 44),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z141,Z3716,Z141,Z141⟩,⟨Z1142,Z4630,Z1142,Z1142⟩,⟨Z1905,(R Z5714 u96 96),Z1905,Z1905⟩,⟨(R (R Z2883 u24 24) u40 40),Z7175,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),(R Z4006 u96 96),(R u88 (R u70 Z393 70) 88),(R u88 (R u70 Z393 70) 88)⟩,⟨Z1323,(R (R Z4950 u76 76) u86 86),Z1323,Z1323⟩,⟨Z2224,Z6310,Z2224,Z2224⟩,⟨Z3071,(R Z7302 u44 44),Z3071,Z3071⟩⟩,⟨⟨Z671,(R Z4204 u84 84),Z671,Z671⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z5196 u84 84) u86 86),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6670,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3222,Z7596,Z3222,Z3222⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4380 u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5337 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u116 Z2694 116),(R (R Z6868 u40 40) u104 104),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3452,(R Z7762 u44 44),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3536,(R (R (R Z7823 u40 40) u44 44) u104 104),(R u65 Z21 65)⟩,⟨Z924,Z4464,Z924,Z924⟩,⟨(R u42 Z1730 42),(R Z5374 u86 86),(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨Z2753,Z7053,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z211 1),Z3810,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1235,(R (R Z4740 u76 76) u96 96),Z1235,Z1235⟩,⟨(R u70 Z1970 70),Z5992,(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨(R u113 Z2952 113),Z7225,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u42 Z478 42),(R Z4074 u76 76),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1345,(R (R Z5009 u76 76) u96 96),Z1345,Z1345⟩,⟨(R Z2318 u47 47),Z6456,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u116 Z3114 116),Z7361,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u70 Z714 70),(R Z4255 u86 86),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1492,(R Z5230 u84 84),Z1492,Z1492⟩,⟨(R u113 Z2533 113),Z6752,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3253 127),(R (R Z7667 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3594,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z978,Z4508,Z978,Z978⟩,⟨Z1798,Z5530,Z1798,Z1798⟩,⟨Z2791,(R (R Z7111 u40 40) u104 104),Z2791,Z2791⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),Z3861,(R (R u70 Z294 70) u86 86),(R (R u70 Z294 70) u86 86)⟩,⟨Z1287,Z4824,Z1287,Z1287⟩,⟨Z2125,Z6134,Z2125,Z2125⟩,⟨Z2995,Z7251,Z2995,Z2995⟩⟩,⟨⟨(R u79 Z551 79),(R Z4124 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1389,(R (R Z5062 u84 84) u96 96),Z1389,Z1389⟩,⟨(R u48 (R u42 Z2349 42) 48),Z6536,(R u48 (R u42 Z2349 42) 48),(R u48 (R u42 Z2349 42) 48)⟩,⟨(R u127 Z3165 127),(R Z7429 u44 44),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4294 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1509,(R (R Z5267 u84 84) u96 96),Z1509,Z1509⟩,⟨(R u116 (R u113 Z2569 113) 116),(R (R Z6786 u40 40) u104 104),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨(R u63 Z3271 63),(R (R Z7698 u40 40) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3639,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1072 u86 86),Z4568,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u116 Z1860 116),Z5586,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u127 Z2837 127),(R (R (R Z7153 u40 40) u44 44) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3927,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1304,(R (R Z4928 u76 76) u84 84),Z1304,Z1304⟩,⟨(R (R u42 Z2157 42) u44 44),Z6192,(R (R u42 Z2157 42) u44 44),(R (R u42 Z2157 42) u44 44)⟩,⟨(R u63 Z3025 63),Z7282,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4170,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1406,Z5113,Z1406,Z1406⟩,⟨(R u42 Z2366 42),Z6626,(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨Z3210,Z7568,Z3210,Z3210⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z4336,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1533,(R Z5315 u86 86),Z1533,Z1533⟩,⟨(R u113 Z2632 113),(R (R Z6841 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3353,(R (R Z7741 u40 40) u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z158,Z3733,Z158,Z158⟩,⟨(R u88 Z1156 88),Z4646,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1920,(R Z5723 u96 96),Z1920,Z1920⟩,⟨(R u88 Z2889 88),Z7179,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u1 Z423 1),Z4020,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1327,(R (R Z4968 u76 76) u96 96),Z1327,Z1327⟩,⟨Z2236,Z6326,Z2236,Z2236⟩,⟨(R Z3094 u44 44),Z7330,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z693 u6 6),(R (R Z4212 u84 84) u96 96),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1447,(R (R Z5200 u84 84) u86 86),Z1447,Z1447⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),(R Z6686 u44 44),(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨Z3226,(R (R (R Z7613 u40 40) u44 44) u104 104),Z3226,Z3226⟩⟩,⟨⟨Z875,Z4410,Z875,Z875⟩,⟨(R Z1628 u24 24),(R (R Z5341 u86 86) u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u116 (R Z2698 u84 84) 116),(R Z6874 u44 44),(R u116 (R Z2698 u84 84) 116),(R u116 (R Z2698 u84 84) 116)⟩,⟨Z3465,(R (R Z7769 u40 40) u104 104),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3543,(R (R Z7829 u40 40) u104 104),(R u65 Z25 65)⟩,⟨Z938,(R Z4472 u96 96),Z938,Z938⟩,⟨(R Z1759 u106 106),(R Z5387 u86 86),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2771,(R (R Z7061 u40 40) u104 104),Z2771,Z2771⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3823,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1257,(R (R Z4768 u84 84) u86 86),Z1257,Z1257⟩,⟨(R (R Z2001 u40 40) u47 47),Z6022,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u113 Z2958 113),(R (R Z7231 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4084 u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1366,(R Z5019 u76 76),Z1366,Z1366⟩,⟨Z2329,(R Z6474 u44 44),Z2329,Z2329⟩,⟨Z3120,(R (R Z7377 u40 40) u104 104),Z3120,Z3120⟩⟩,⟨⟨Z720,(R Z4264 u86 86),Z720,Z720⟩,⟨Z1496,(R Z5235 u84 84),Z1496,Z1496⟩,⟨(R u113 Z2537 113),Z6760,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3257 127),(R (R Z7672 u40 40) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1025,(R Z4518 u96 96),Z1025,Z1025⟩,⟨Z1814,(R Z5539 u96 96),Z1814,Z1814⟩,⟨(R Z2801 u86 86),Z7117,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),Z3868,(R (R u70 Z298 70) u86 86),(R (R u70 Z298 70) u86 86)⟩,⟨Z1292,(R (R Z4905 u76 76) u86 86),Z1292,Z1292⟩,⟨(R Z2134 u106 106),Z6146,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3006,Z7256,Z3006,Z3006⟩⟩,⟨⟨(R Z562 u76 76),Z4130,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1394,(R Z5071 u84 84),Z1394,Z1394⟩,⟨(R u42 Z2353 42),(R (R Z6544 u40 40) u104 104),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨Z3186,Z7440,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z750 79),(R Z4306 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1513,(R Z5275 u84 84),Z1513,Z1513⟩,⟨(R u113 Z2573 113),Z6792,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3291 127),(R (R (R Z7713 u40 40) u44 44) u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3656,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1083,Z4592,Z1083,Z1083⟩,⟨Z1873,(R Z5606 u96 96),Z1873,Z1873⟩,⟨(R u127 Z2847 127),(R Z7158 u44 44),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R (R Z376 u6 6) u24 24) u40 40),Z3980,(R (R (R Z376 u6 6) u24 24) u40 40),(R (R (R Z376 u6 6) u24 24) u40 40)⟩,⟨Z1308,(R (R Z4936 u76 76) u84 84),Z1308,Z1308⟩,⟨(R (R Z2211 u44 44) u47 47),Z6210,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R u127 Z3050 127),Z7288,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4186,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1410,(R Z5138 u96 96),Z1410,Z1410⟩,⟨Z2383,(R (R Z6640 u40 40) u104 104),Z2383,Z2383⟩,⟨Z3214,Z7576,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z786 79),Z4352,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5327 u86 86),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2636 113),Z6846,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3395,(R (R Z7752 u40 40) u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z162,Z3739,Z162,Z162⟩,⟨(R u88 Z1162 88),Z4692,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1929,(R Z5751 u96 96),Z1929,Z1929⟩,⟨(R u88 Z2900 88),Z7187,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z440 65),Z4044,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1331,(R Z4977 u76 76),Z1331,Z1331⟩,⟨Z2241,Z6346,Z2241,Z2241⟩,⟨(R u116 Z3099 116),Z7337,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u70 Z702 70),(R Z4222 u84 84),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1464,(R (R Z5206 u84 84) u86 86),Z1464,Z1464⟩,⟨(R u49 Z2514 49),Z6710,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3232 63),(R Z7623 u44 44),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z886,Z4420,Z886,Z886⟩,⟨Z1659,(R (R Z5352 u86 86) u96 96),Z1659,Z1659⟩,⟨(R u49 Z2707 49),Z6883,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3491,(R (R Z7780 u40 40) u104 104),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3560,(R Z7836 u44 44),(R u65 Z29 65)⟩,⟨Z961,Z4482,Z961,Z961⟩,⟨(R Z1763 u106 106),(R Z5417 u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2776,Z7067,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z239 65),Z3830,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1264,(R Z4782 u84 84),Z1264,Z1264⟩,⟨(R Z2027 u104 104),Z6110,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u42 Z2968 42),Z7237,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4098 u76 76),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1375,(R Z5026 u76 76),Z1375,Z1375⟩,⟨Z2340,Z6492,Z2340,Z2340⟩,⟨(R u63 Z3140 63),Z7387,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4271 u86 86) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1501,(R Z5245 u84 84),Z1501,Z1501⟩,⟨Z2541,Z6767,Z2541,Z2541⟩,⟨(R u127 Z3261 127),(R Z7680 u44 44),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3617,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1038,(R Z4532 u96 96),Z1038,Z1038⟩,⟨Z1822,Z5550,Z1822,Z1822⟩,⟨(R Z2805 u86 86),(R (R Z7130 u40 40) u104 104),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u15 Z309 15),Z3878,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1296,(R Z4918 u76 76),Z1296,Z1296⟩,⟨(R u42 Z2143 42),Z6154,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R Z3014 u106 106),Z7268,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R Z587 u44 44),Z4142,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1398,(R Z5076 u86 86),Z1398,Z1398⟩,⟨Z2358,(R Z6552 u44 44),Z2358,Z2358⟩,⟨Z3196,(R (R Z7454 u40 40) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z755 79),Z4314,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1517,(R Z5283 u84 84),Z1517,Z1517⟩,⟨(R u113 Z2577 113),Z6817,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3318,(R Z7718 u44 44),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3683,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1100 u6 6) u24 24),Z4612,(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨Z1896,(R Z5662 u96 96),Z1896,Z1896⟩,⟨Z2855,(R Z7165 u44 44),Z2855,Z2855⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),Z3992,(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,⟨Z1317,(R (R (R Z4941 u76 76) u86 86) u96 96),Z1317,Z1317⟩,⟨Z2217,Z6232,Z2217,Z2217⟩,⟨(R u127 Z3061 127),Z7295,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4192 u84 84) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1414,Z5186,Z1414,Z1414⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z6654 u44 44),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3218,Z7587,Z3218,Z3218⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4368,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5331 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u116 Z2684 116),(R (R Z6863 u40 40) u104 104),(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3434,Z7757,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3760,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1181,Z4724,Z1181,Z1181⟩,⟨Z1955,Z5831,Z1955,Z1955⟩,⟨(R u49 Z2921 49),(R Z7197 u44 44),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4052 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1335,(R Z4982 u76 76),Z1335,Z1335⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6412,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u116 Z3106 116),(R (R Z7346 u40 40) u104 104),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u70 Z706 70),(R Z4234 u84 84),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1478,(R Z5213 u84 84),Z1478,Z1478⟩,⟨(R u113 Z2525 113),Z6738,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3238 63),Z7642,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R Z4428 u96 96),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5363 u86 86) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2732 113),Z7042,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3498,(R (R Z7797 u40 40) u104 104),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3527,(R (R (R Z7818 u40 40) u44 44) u104 104),(R u1 Z18 1)⟩,⟨Z917,Z4450,Z917,Z917⟩,⟨Z1712,(R (R Z5370 u86 86) u96 96),Z1712,Z1712⟩,⟨(R u113 Z2744 113),Z7049,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3765,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z4734 u76 76) u84 84),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z1967,Z5982,Z1967,Z1967⟩,⟨(R u113 Z2943 113),(R (R Z7220 u40 40) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u42 Z469 42),(R Z4068 u76 76),(R u42 Z469 42),(R u42 Z469 42)⟩,⟨Z1340,(R Z4993 u76 76),Z1340,Z1340⟩,⟨Z2300,Z6448,Z2300,Z2300⟩,⟨(R u116 Z3111 116),(R (R Z7355 u40 40) u104 104),(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨(R u70 Z711 70),(R Z4250 u84 84),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨Z1483,(R Z5226 u84 84),Z1483,Z1483⟩,⟨(R u113 Z2530 113),Z6747,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3250 127),Z7651,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3578,Z7851,(R u1 Z37 1)⟩,⟨Z969,Z4496,Z969,Z969⟩,⟨Z1789,Z5509,Z1789,Z1789⟩,⟨Z2782,(R (R Z7100 u40 40) u104 104),Z2782,Z2782⟩⟩,⟨⟨(R u70 Z286 70),Z3854,(R u70 Z286 70),(R u70 Z286 70)⟩,⟨Z1283,Z4813,Z1283,Z1283⟩,⟨Z2102,Z6128,Z2102,Z2102⟩,⟨(R u42 Z2984 42),Z7247,(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4118 u76 76),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1383,(R Z5055 u76 76),Z1383,Z1383⟩,⟨Z2345,(R Z6516 u44 44),Z2345,Z2345⟩,⟨(R u127 Z3162 127),Z7423,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4280 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1506,(R (R Z5259 u84 84) u96 96),Z1506,Z1506⟩,⟨(R u49 Z2550 49),Z6781,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3268 63),(R Z7692 u44 44),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z88,Z3633,Z88,Z88⟩,⟨Z1064,(R Z4548 u96 96),Z1064,Z1064⟩,⟨Z1853,Z5575,Z1853,Z1853⟩,⟨(R u63 Z2815 63),Z7141,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3886,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1301,(R (R Z4925 u76 76) u84 84),Z1301,Z1301⟩,⟨(R u42 Z2154 42),Z6186,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u63 Z3019 63),(R (R Z7277 u40 40) u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4158,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1403,Z5103,Z1403,Z1403⟩,⟨(R u48 Z2363 48),Z6568,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3203,(R Z7481 u44 44),Z3203,Z3203⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z4328 u96 96),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1522,(R Z5311 u84 84),Z1522,Z1522⟩,⟨(R u116 (R u113 Z2622 113) 116),(R (R Z6832 u40 40) u104 104),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3335,Z7728,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z149,Z3718,Z149,Z149⟩,⟨(R Z1151 u24 24),Z4632,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1911,(R Z5715 u96 96),Z1911,Z1911⟩,⟨(R (R (R Z2884 u24 24) u40 40) u52 52),Z7176,(R (R (R Z2884 u24 24) u40 40) u52 52),(R (R (R Z2884 u24 24) u40 40) u52 52)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4008 u96 96),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1324,(R (R Z4951 u76 76) u86 86),Z1324,Z1324⟩,⟨Z2225,Z6312,Z2225,Z2225⟩,⟨Z3075,Z7306,Z3075,Z3075⟩⟩,⟨⟨Z683,(R Z4206 u84 84),Z683,Z683⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R (R Z5197 u84 84) u86 86) u96 96),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6672,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3223,(R (R Z7605 u40 40) u104 104),Z3223,Z3223⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4384,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5338 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u116 (R Z2695 u84 84) 116),Z6870,(R u116 (R Z2695 u84 84) 116),(R u116 (R Z2695 u84 84) 116)⟩,⟨Z3456,Z7764,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3538,(R (R (R Z7825 u40 40) u44 44) u104 104),(R u65 Z22 65)⟩,⟨Z926,Z4466,Z926,Z926⟩,⟨Z1735,(R Z5380 u86 86),Z1735,Z1735⟩,⟨Z2767,Z7055,Z2767,Z2767⟩⟩,⟨⟨(R u1 Z213 1),Z3813,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1236,(R Z4742 u76 76),Z1236,Z1236⟩,⟨(R Z1971 u104 104),Z6006,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2953 113),Z7226,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z480,(R Z4076 u76 76),Z480,Z480⟩,⟨Z1355,(R (R Z5010 u76 76) u96 96),Z1355,Z1355⟩,⟨(R Z2319 u47 47),Z6462,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u116 Z3115 116),(R (R Z7363 u40 40) u104 104),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u70 Z715 70),(R Z4258 u86 86),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1493,(R Z5232 u84 84),Z1493,Z1493⟩,⟨(R u113 Z2534 113),Z6753,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3254 127),(R (R (R Z7668 u40 40) u44 44) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3595,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z984,Z4510,Z984,Z984⟩,⟨Z1800,Z5531,Z1800,Z1800⟩,⟨Z2793,Z7112,Z2793,Z2793⟩⟩,⟨⟨(R u70 Z295 70),Z3863,(R u70 Z295 70),(R u70 Z295 70)⟩,⟨Z1288,(R Z4857 u96 96),Z1288,Z1288⟩,⟨(R Z2130 u106 106),Z6138,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2998,(R Z7252 u44 44),Z2998,Z2998⟩⟩,⟨⟨(R u79 Z555 79),(R Z4126 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1390,(R Z5063 u84 84),Z1390,Z1390⟩,⟨(R u48 Z2350 48),Z6538,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3166 127),Z7432,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4296 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1510,(R Z5268 u84 84),Z1510,Z1510⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6788 u44 44),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R Z7705 u40 40) u104 104),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3641,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1074 u86 86),Z4572,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u116 Z1864 116),(R Z5598 u96 96),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u127 Z2840 127),(R (R Z7154 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z3931 u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1305,(R (R Z4932 u76 76) u84 84),Z1305,Z1305⟩,⟨(R (R u42 Z2159 42) u44 44),Z6194,(R (R u42 Z2159 42) u44 44),(R (R u42 Z2159 42) u44 44)⟩,⟨(R u63 Z3037 63),(R Z7283 u44 44),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z643,Z4172,Z643,Z643⟩,⟨Z1407,Z5114,Z1407,Z1407⟩,⟨(R u42 Z2367 42),(R (R Z6632 u40 40) u104 104),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3211,(R (R Z7571 u40 40) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z766 15),Z4340,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1536,(R (R Z5316 u86 86) u96 96),Z1536,Z1536⟩,⟨(R u113 Z2633 113),Z6842,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3357,(R (R Z7748 u40 40) u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z159,Z3735,Z159,Z159⟩,⟨(R u88 Z1158 88),Z4648,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1922,(R Z5724 u96 96),Z1922,Z1922⟩,⟨(R u116 (R u88 Z2892 88) 116),(R (R Z7181 u40 40) u104 104),(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨(R u1 Z426 1),Z4028,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1328,(R Z4969 u76 76),Z1328,Z1328⟩,⟨Z2237,(R Z6330 u44 44),Z2237,Z2237⟩,⟨(R (R Z3095 u44 44) u52 52),Z7331,(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨Z694,(R Z4214 u84 84),Z694,Z694⟩,⟨Z1452,(R (R Z5202 u84 84) u86 86),Z1452,Z1452⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),(R Z6688 u44 44),(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨Z3227,(R (R Z7616 u40 40) u104 104),Z3227,Z3227⟩⟩,⟨⟨Z876,Z4412,Z876,Z876⟩,⟨Z1629,(R Z5342 u86 86),Z1629,Z1629⟩,⟨(R u116 (R Z2699 u84 84) 116),(R Z6876 u44 44),(R u116 (R Z2699 u84 84) 116),(R u116 (R Z2699 u84 84) 116)⟩,⟨Z3467,(R (R Z7776 u40 40) u104 104),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3553,(R (R Z7832 u40 40) u104 104),(R u65 Z26 65)⟩,⟨Z940,Z4476,Z940,Z940⟩,⟨(R Z1760 u106 106),(R Z5388 u86 86),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2773,Z7062,Z2773,Z2773⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3826,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1259,(R Z4770 u84 84),Z1259,Z1259⟩,⟨(R (R Z2002 u40 40) u47 47),Z6028,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨Z2961,(R Z7233 u44 44),Z2961,Z2961⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4086 u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1369,(R Z5020 u76 76),Z1369,Z1369⟩,⟨Z2330,(R Z6476 u44 44),Z2330,Z2330⟩,⟨Z3124,(R (R (R Z7378 u40 40) u44 44) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z727 15),(R Z4266 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1497,(R (R Z5236 u84 84) u96 96),Z1497,Z1497⟩,⟨(R u113 Z2538 113),Z6762,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3258 127),Z7674,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3614,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1026,(R Z4520 u96 96),Z1026,Z1026⟩,⟨Z1815,(R Z5540 u96 96),Z1815,Z1815⟩,⟨(R Z2802 u86 86),(R (R Z7121 u40 40) u104 104),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R (R u70 Z299 70) u86 86),Z3873,(R (R u70 Z299 70) u86 86),(R (R u70 Z299 70) u86 86)⟩,⟨Z1293,(R Z4907 u76 76),Z1293,Z1293⟩,⟨Z2135,Z6148,Z2135,Z2135⟩,⟨Z3009,(R (R Z7258 u40 40) u104 104),Z3009,Z3009⟩⟩,⟨⟨Z573,Z4132,Z573,Z573⟩,⟨Z1395,(R Z5072 u84 84),Z1395,Z1395⟩,⟨(R u42 Z2354 42),Z6546,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3192,Z7442,Z3192,Z3192⟩⟩,⟨⟨(R u79 Z751 79),(R Z4308 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1514,(R Z5277 u84 84),Z1514,Z1514⟩,⟨(R u113 Z2574 113),(R (R Z6811 u40 40) u104 104),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3292 127),(R (R Z7714 u40 40) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3661,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1085,Z4600,Z1085,Z1085⟩,⟨Z1875,(R Z5607 u96 96),Z1875,Z1875⟩,⟨(R u127 Z2849 127),Z7159,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R (R Z377 u6 6) u24 24) u40 40),(R Z3982 u84 84),(R (R (R Z377 u6 6) u24 24) u40 40),(R (R (R Z377 u6 6) u24 24) u40 40)⟩,⟨Z1314,(R (R Z4938 u76 76) u86 86),Z1314,Z1314⟩,⟨(R (R Z2212 u44 44) u47 47),Z6212,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u127 Z3051 127),Z7289,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4188,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1411,(R Z5139 u96 96),Z1411,Z1411⟩,⟨Z2384,(R (R Z6646 u40 40) u104 104),Z2384,Z2384⟩,⟨Z3215,Z7577,Z3215,Z3215⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z4360,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5328 u86 86),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u116 Z2678 116),Z6847,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3397,(R (R Z7753 u40 40) u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z163,Z3756,Z163,Z163⟩,⟨(R u88 Z1165 88),Z4700,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z1930,(R Z5752 u96 96),Z1930,Z1930⟩,⟨(R u116 (R u88 Z2903 88) 116),Z7190,(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨(R u65 Z441 65),Z4046,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1332,(R Z4978 u76 76),Z1332,Z1332⟩,⟨Z2276,Z6404,Z2276,Z2276⟩,⟨Z3100,(R Z7338 u44 44),Z3100,Z3100⟩⟩,⟨⟨Z703,(R Z4224 u84 84),Z703,Z703⟩,⟨Z1465,(R (R Z5207 u84 84) u86 86),Z1465,Z1465⟩,⟨(R u49 Z2515 49),Z6731,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3233 63),(R (R Z7636 u40 40) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z887,Z4422,Z887,Z887⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5353 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2719 49),Z7037,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3493,(R (R Z7781 u40 40) u104 104),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3561,Z7838,(R u65 Z30 65)⟩,⟨(R Z964 u84 84),Z4484,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1765,Z5419,Z1765,Z1765⟩,⟨Z2777,(R (R Z7075 u40 40) u104 104),Z2777,Z2777⟩⟩,⟨⟨(R u70 Z275 70),Z3831,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1265,(R Z4785 u86 86),Z1265,Z1265⟩,⟨(R Z2028 u104 104),Z6118,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u42 Z2977 42),(R (R Z7241 u40 40) u104 104),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4100 u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1376,(R Z5027 u76 76),Z1376,Z1376⟩,⟨Z2341,Z6494,Z2341,Z2341⟩,⟨(R u127 Z3151 127),(R Z7390 u44 44),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4272 u86 86) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1502,(R Z5246 u84 84),Z1502,Z1502⟩,⟨(R u49 Z2546 49),Z6768,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3263 127),(R Z7681 u44 44),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3618,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1045,(R Z4534 u96 96),Z1045,Z1045⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),Z5553,(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,⟨Z2806,Z7131,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z320 15),Z3879,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1297,(R Z4920 u76 76),Z1297,Z1297⟩,⟨(R u42 Z2144 42),Z6162,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R Z3015 u106 106),(R (R Z7272 u40 40) u104 104),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R Z588 u44 44),Z4144,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1399,(R (R Z5077 u86 86) u96 96),Z1399,Z1399⟩,⟨(R u48 (R u42 Z2359 42) 48),Z6554,(R u48 (R u42 Z2359 42) 48),(R u48 (R u42 Z2359 42) 48)⟩,⟨Z3197,(R (R (R Z7469 u40 40) u44 44) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z757 79),Z4316,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1518,(R Z5284 u84 84),Z1518,Z1518⟩,⟨Z2594,Z6819,Z2594,Z2594⟩,⟨Z3322,Z7722,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3684,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1102 u6 6) u24 24),Z4616,(R (R Z1102 u6 6) u24 24),(R (R Z1102 u6 6) u24 24)⟩,⟨Z1897,Z5671,Z1897,Z1897⟩,⟨Z2859,(R Z7166 u44 44),Z2859,Z2859⟩⟩,⟨⟨(R u88 Z385 88),Z3996,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1318,(R (R Z4942 u76 76) u86 86),Z1318,Z1318⟩,⟨Z2218,(R (R Z6266 u40 40) u104 104),Z2218,Z2218⟩,⟨(R u127 Z3062 127),Z7296,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4196 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1424,(R (R Z5193 u84 84) u86 86),Z1424,Z1424⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6656 u44 44),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3219,(R (R Z7590 u40 40) u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4370,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5332 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u116 Z2685 116),(R (R (R Z6864 u40 40) u44 44) u104 104),(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3437,Z7758,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3761,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u88 Z1218 88),Z4726,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u70 Z1957 70),Z5958,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u49 Z2927 49),Z7198,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4054 u76 76) u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1336,(R Z4985 u76 76),Z1336,Z1336⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z6422 u40 40) u104 104),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3107,(R Z7348 u44 44),Z3107,Z3107⟩⟩,⟨⟨Z707,(R Z4236 u84 84),Z707,Z707⟩,⟨Z1479,(R Z5222 u84 84),Z1479,Z1479⟩,⟨(R u113 Z2526 113),(R (R Z6741 u40 40) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3241 63),(R (R Z7645 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z912 u84 84) u86 86),Z4432,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5364 u86 86) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2733 113),Z7043,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3514,(R (R (R Z7798 u40 40) u44 44) u104 104),Z3514,Z3514⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31000 ok31000)
