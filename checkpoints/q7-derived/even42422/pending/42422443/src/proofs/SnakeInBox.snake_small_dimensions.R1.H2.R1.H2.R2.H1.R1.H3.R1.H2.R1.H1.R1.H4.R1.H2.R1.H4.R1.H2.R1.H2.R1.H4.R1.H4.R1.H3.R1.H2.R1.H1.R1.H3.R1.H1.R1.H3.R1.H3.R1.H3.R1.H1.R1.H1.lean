import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s31541 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227955) (lf 738671709997269012) (lf 57349)) (node (lf 96218610196615) (lf 6443040803) (lf 8560280139982768406578) (lf 96218610196615)) (node (lf 1053962173398212802) (lf 1080959575597416494) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1925227) (lf 891820484734795844) (lf 1925227) (lf 1925227))) (node (node (lf 5033385995) (lf 3514795) (lf 6272640672762163413028) (lf 5033385995)) (node (lf 103365704237220) (lf 6715389541134645952528) (lf 945863681135755332) (lf 103365704237220)) (node (lf 132505178595473) (lf 119853210615880) (lf 132505178595473) (lf 132505178595473)) (node (lf 16846315731) (lf 120952453169160) (lf 16846315731) (lf 16846315731))) (node (node (lf 7748434236364146507923) (lf 963877532305375248) (lf 945846088949710884) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 9150404801462079504412) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733373595) (lf 114355585286156) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615707) (lf 1098981670956531720) (lf 8389615707) (lf 8389615707))) (node (node (lf 121508719763613) (lf 94568939421740) (lf 127555697705016) (lf 121508719763613)) (node (lf 139100906021021) (lf 9298275998224501112872) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925283) (lf 1004410480183771174) (lf 1925283) (lf 1925283)) (node (lf 1056893) (lf 13556596748) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1335435) (lf 3408193) (lf 107762072190996) (lf 1335435)) (node (lf 31338833174537) (lf 1080977173353726030) (lf 7674737348549831868472) (lf 31338833174537)) (node (lf 5436383245) (lf 1135009369000722484) (lf 5436383245) (lf 5436383245)) (node (lf 7584194661) (lf 122608700719172) (lf 7584194661) (lf 7584194661))) (node (node (lf 1171471) (lf 3408241) (lf 9002776810074652622884) (lf 1171471)) (node (lf 1071961176664227982) (lf 1116971880478572560) (lf 945866979670638666) (lf 1071961176664227982)) (node (lf 102158438020455122562727954) (lf 122605478772744) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135043461982863588) (lf 1098959680723648520) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5838921751) (lf 107212853280796) (lf 11140956198) (lf 5838921751)) (node (lf 8120639543) (lf 6862963506918730334248) (lf 8120639543) (lf 8120639543)) (node (lf 8389369947) (lf 1004393986301149204) (lf 8389369947) (lf 8389369947)) (node (lf 68727329366077) (lf 114356457701384) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1319055) (lf 981891932828155950) (lf 120959433146436) (lf 1319055)) (node (lf 581699) (lf 1135001672419278892) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 12819251250) (lf 15638241477) (lf 15638241477)) (node (lf 3318163) (lf 1044938474622779404) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 3490121) (lf 801722104780570644) (lf 11074183301)) (node (lf 127555698237604) (lf 119859854442586) (lf 7453367414664683094076) (lf 127555698237604)) (node (lf 131405666967755) (lf 138546787287092) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943791) (lf 1044946171204460618) (lf 16040943791) (lf 16040943791))) (node (node (lf 9346855575561) (lf 3219847) (lf 7305712384087305895972) (lf 9346855575561)) (node (lf 33538930286643) (lf 1080943082923098128) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327672045637) (lf 120952655151112) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577781975) (lf 891806189405683720) (lf 16577781975) (lf 16577781975))) (node (node (lf 1515681) (lf 878297596123529256) (lf 114360618450986) (lf 1515681)) (node (lf 32439015923739) (lf 92364614303784) (lf 32439015923739) (lf 32439015923739)) (node (lf 138553297944732) (lf 81371108990996) (lf 138553297944732) (lf 138553297944732)) (node (lf 1153060609606975708) (lf 846758097832804364) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 270353) (lf 138549404860468) (lf 134153975529546) (lf 270353)) (node (lf 47834058006599) (lf 1135001672419442732) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911015) (lf 14966997074) (lf 16040911015) (lf 16040911015)) (node (lf 3178773) (lf 990902974870536204) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13356032135) (lf 3490133) (lf 9002893894868871446548) (lf 13356032135)) (node (lf 1417261) (lf 1135043458626453624) (lf 7453376426261984362564) (lf 1417261)) (node (lf 53331750412361) (lf 1116992771199762486) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507124957392) (lf 120953527591004) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1543675923) (lf 878287698908119056) (lf 8117414159328276348964) (lf 1543675923)) (node (lf 33538661720085) (lf 774704903452196892) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430036119) (lf 1826828) (lf 14430036119) (lf 14430036119)) (node (lf 136905775456441) (lf 909824986230177800) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15944730714125) (lf 1080971124227833896) (lf 945849387484594218) (lf 15944730714125)) (node (lf 9224227823600260169882) (lf 963862685005971496) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843877) (lf 1004413778584485924) (lf 843877) (lf 843877)) (node (lf 2105567) (lf 936838887815544844) (lf 2105567) (lf 2105567))) (node (node (lf 88255274378863047984037892) (lf 927848738104918074) (lf 6936804531906789441586) (lf 88255274378863047984037892)) (node (lf 57729796874311) (lf 1135001672419639340) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807751488355205487820840) (lf 1004406083345154104) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3260709) (lf 127550597431308) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 155655) (lf 3424565) (lf 7748380189865518874644) (lf 155655)) (node (lf 127004935774343) (lf 131952334995528) (lf 7674692312553558081592) (lf 127004935774343)) (node (lf 8634058124478159274122) (lf 927841584031383604) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742763) (lf 936856487451033668) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476885643) (lf 3228003) (lf 7453232293481722200100) (lf 11476885643)) (node (lf 61026049810471) (lf 774698306382430224) (lf 1044942872938086468) (lf 61026049810471)) (node (lf 131955422773392) (lf 1135039055815114824) (lf 131955422773392) (lf 131955422773392)) (node (lf 2007157) (lf 738671705165299720) (lf 2007157) (lf 2007157))) (node (node (lf 46732801187861) (lf 107212048171024) (lf 1044925280752042020) (lf 46732801187861)) (node (lf 135802102669479) (lf 1080949679992668188) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191345281055680184474) (lf 120959097602060) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599027) (lf 990899676335603720) (lf 16980599027) (lf 16980599027))) (node (node (lf 8117414157133615939732) (lf 94568939520044) (lf 108864268189756) (lf 8117414157133615939732)) (node (lf 138551150198940) (lf 783720897994670124) (lf 138551150198940) (lf 138551150198940)) (node (lf 1876069) (lf 1004423674323501094) (lf 1876069) (lf 1876069)) (node (lf 8657969249) (lf 15570108428) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 115458653700116) (lf 7158066364012550996100)) (node (lf 57728185999397) (lf 119859854393428) (lf 9002920936257845018680) (lf 57728185999397)) (node (lf 7315628101) (lf 131948912115764) (lf 7315628101) (lf 7315628101)) (node (lf 8389500973) (lf 1004418178912763974) (lf 8389500973) (lf 8389500973))) (node (node (lf 5301985295) (lf 3539313) (lf 107763145932836) (lf 5301985295)) (node (lf 92484965266054652776169490) (lf 79170474934288) (lf 945870278205522000) (lf 92484965266054652776169490)) (node (lf 133605361344659) (lf 1564680) (lf 133605361344659) (lf 133605361344659)) (node (lf 138555110105316) (lf 846766893925957640) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 1499287) (lf 963877533110681628) (lf 7231952430489609371686) (lf 1499287)) (node (lf 8120639529) (lf 7895981175048344272936) (lf 8120639529) (lf 8120639529)) (node (lf 68725987057749) (lf 1004403881905946644) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672658419772) (lf 1098993765584617480) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1269903) (lf 107214597963828) (lf 111063962566726) (lf 1269903)) (node (lf 1630403) (lf 819749696624312364) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 12819333180) (lf 15369543845) (lf 15369543845)) (node (lf 3383707) (lf 909834881834975244) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1105927) (lf 3359055) (lf 7305739396888977145876) (lf 1105927)) (node (lf 90068884532266470469812234) (lf 1135026963804553306) (lf 7674737350748855124028) (lf 90068884532266470469812234)) (node (lf 113813078204559) (lf 1117012562409111604) (lf 113813078204559) (lf 113813078204559)) (node (lf 8855513644349823500462) (lf 122609103372362) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10035172900632860393480) (lf 3359103) (lf 8117369123332002562084) (lf 10035172900632860393480)) (node (lf 33538661834789) (lf 756690504137375772) (lf 33538661834789) (lf 33538661834789)) (node (lf 12544308438262509879364) (lf 134153237331976) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2039929) (lf 11945787400) (lf 2039929) (lf 2039929))) (node (node (lf 6107144219) (lf 878301994170105896) (lf 134151828045866) (lf 6107144219)) (node (lf 103916399648939) (lf 1080956277062271016) (lf 103916399648939) (lf 103916399648939)) (node (lf 794719) (lf 1004396186398179364) (lf 794719) (lf 794719)) (node (lf 1139548161054572732) (lf 990873288056143884) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10805813393) (lf 107214598111286) (lf 13959528528) (lf 10805813393)) (node (lf 98531217785703672605851654) (lf 981879282807242796) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266164902) (lf 1564780) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326229) (lf 945870276460675084) (lf 3326229) (lf 3326229)))) (node (node (node (lf 22541129293829) (lf 3473751) (lf 8117477200926966628372) (lf 22541129293829)) (node (lf 33538124898317) (lf 702640711539064848) (lf 891820485607211076) (lf 33538124898317)) (node (lf 53331750412305) (lf 1135009369000837178) (lf 53331750412305) (lf 53331750412305)) (node (lf 1990771) (lf 127558314983528) (lf 1990771) (lf 1990771))) (node (node (lf 5570224147) (lf 878296495001272336) (lf 9002893903664964468772) (lf 5570224147)) (node (lf 93091568025198314593337380) (lf 8855211860285916020764) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 2031830) (lf 122607894986764) (lf 2031830) (lf 2031830)) (node (lf 141303956283577) (lf 846777889042399240) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 33537050976269) (lf 1134999476013858856) (lf 101167015591986) (lf 33537050976269)) (node (lf 4094124061) (lf 1134999473396187176) (lf 4094124061) (lf 4094124061)) (node (lf 106994141370981130044981282) (lf 990882084351082532) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056415) (lf 11140382732) (lf 2056415) (lf 2056415))) (node (node (lf 125905692598437) (lf 107214866743354) (lf 9002857882564526833714) (lf 125905692598437)) (node (lf 44535120437257) (lf 837765192095268910) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789404841) (lf 1004411580903374904) (lf 132506789404841) (lf 132506789404841)) (node (lf 3211559) (lf 6272631656766815633428) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138821) (lf 3522871) (lf 93468420816916) (lf 1138821)) (node (lf 8486322024707362447522) (lf 138551552344136) (lf 9002857885863061717048) (lf 8486322024707362447522)) (node (lf 6241738821) (lf 1135007169977434164) (lf 6241738821) (lf 6241738821)) (node (lf 16846250187) (lf 1004418178778546244) (lf 16846250187) (lf 16846250187))) (node (node (lf 15944059559947) (lf 3178857) (lf 9002758795676143108132) (lf 15944059559947)) (node (lf 11142328842320922066958) (lf 783705505637187600) (lf 936857581392625734) (lf 11142328842320922066958)) (node (lf 50033618231379) (lf 117654187327572) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727329169461) (lf 801722100888010760) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10182981059645083369476) (lf 1116999919636250640) (lf 6936741474914936373286) (lf 10182981059645083369476)) (node (lf 9076653869361651925142) (lf 1134992876326518812) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 127558314950668) (lf 1810525) (lf 1810525)) (node (lf 16846315739) (lf 936857579513495560) (lf 16846315739) (lf 16846315739))) (node (node (lf 270359) (lf 1116987276527599660) (lf 120958896275516) (lf 270359)) (node (lf 1564847) (lf 837764092583641132) (lf 1564847) (lf 1564847)) (node (lf 7047258149) (lf 14966669354) (lf 7047258149) (lf 7047258149)) (node (lf 17249050865) (lf 882806686598234124) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2483101701) (lf 3227973) (lf 134150351650836) (lf 2483101701)) (node (lf 128104447402149) (lf 136352529055828) (lf 9002947957855609290808) (lf 128104447402149)) (node (lf 12249124504285802479684) (lf 113256140750900) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 7584210991) (lf 108864469827654) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892722831) (lf 3342709) (lf 115459727441956) (lf 13892722831)) (node (lf 102816619585683) (lf 1134986279256653840) (lf 9003056057440805912656) (lf 102816619585683)) (node (lf 1089990970752647314) (lf 122608163454984) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986896951) (lf 1044925280483049480) (lf 7986896951) (lf 7986896951))) (node (node (lf 12282159239) (lf 1080953531236483100) (lf 9002920926362240368678) (lf 12282159239)) (node (lf 16711622839) (lf 9150359772062875484200) (lf 16711622839) (lf 16711622839)) (node (lf 68725987057693) (lf 1004411578487455764) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792886373586534460) (lf 127550597431304) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1564823) (lf 113262784528436) (lf 127556637229126) (lf 1564823)) (node (lf 5704851525) (lf 8043618180232095678508) (lf 5704851525) (lf 5704851525)) (node (lf 7047274567) (lf 13154115652) (lf 7047274567) (lf 7047274567)) (node (lf 3293449) (lf 107759387836428) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764803079) (lf 3490127) (lf 8117396136133673811988) (lf 4764803079)) (node (lf 102815948431499) (lf 136350381572192) (lf 9002947960054632546364) (lf 102815948431499)) (node (lf 8781650092566125297806) (lf 138546787385396) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 70926084186217) (lf 114356457824336) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10035389081661512712200) (lf 3473791) (lf 6936804524210208047140) (lf 10035389081661512712200)) (node (lf 64324987412517) (lf 9150341751067296202780) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426781003847) (lf 122605478772748) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872528070710259515448) (lf 13288128520) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10537361547) (lf 927848736896958504) (lf 9002857878166480322602) (lf 10537361547)) (node (lf 138001394393259) (lf 819747496795750440) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827035) (lf 860288694903832612) (lf 1827035) (lf 1827035)) (node (lf 1056879) (lf 747687700647411724) (lf 1056879) (lf 1056879))) (node (node (lf 352291) (lf 107214598307894) (lf 14093746258) (lf 352291)) (node (lf 1035945575865442498) (lf 1135001672419541036) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 66527500754985) (lf 16375513183) (lf 66527500754985) (lf 66527500754985)) (node (lf 3522845) (lf 1098992666072973324) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9740205138888510980100) (lf 3473755) (lf 9002947938064399990804) (lf 9740205138888510980100)) (node (lf 59927477723173) (lf 756683905725431824) (lf 909834884116725828) (lf 59927477723173)) (node (lf 5436416017) (lf 1135009369001033786) (lf 5436416017) (lf 5436416017)) (node (lf 8255332435) (lf 81365202731016) (lf 8255332435) (lf 8255332435))) (node (node (lf 10403094675) (lf 878301992559493136) (lf 9002902910864219226148) (lf 10403094675)) (node (lf 31339772796967) (lf 783712102706954268) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626072694859) (lf 107758515421196) (lf 67626072694859) (lf 67626072694859)) (node (lf 17249018089) (lf 990893079265738760) (lf 17249018089) (lf 17249018089))) (node (node (lf 85835946946058649289785356) (lf 94568939159596) (lf 120958225186866) (lf 85835946946058649289785356)) (node (lf 4094074925) (lf 963862685006069800) (lf 4094074925) (lf 4094074925)) (node (lf 1876163) (lf 122606553235492) (lf 1876163) (lf 1876163)) (node (lf 2023615) (lf 891806189405683724) (lf 2023615) (lf 2023615))) (node (node (lf 8412490009117514285188) (lf 1135009371618508858) (lf 8117459203021131530290) (lf 8412490009117514285188)) (node (lf 1663051) (lf 1135002771930906670) (lf 1663051) (lf 1663051)) (node (lf 136904835899561) (lf 1099000916973879352) (lf 136904835899561) (lf 136904835899561)) (node (lf 3162411) (lf 6936714443421567451156) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 9002776801278559600660) (lf 1138823)) (node (lf 1384489) (lf 981897981551394894) (lf 7748515317645549535288) (lf 1384489)) (node (lf 6241738765) (lf 963872580610506804) (lf 6241738765) (lf 6241738765)) (node (lf 7584194667) (lf 1044942872669577284) (lf 7584194667) (lf 7584194667))) (node (node (lf 1946296333) (lf 3178861) (lf 6936741473815424745508) (lf 1946296333)) (node (lf 131403384938639) (lf 927820693310439440) (lf 8117504252211544850506) (lf 131403384938639)) (node (lf 50033483997203) (lf 1135026961187078234) (lf 50033483997203) (lf 50033483997203)) (node (lf 112434676543674628493180980) (lf 909808493555515400) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10537312389) (lf 107212853116956) (lf 107763280150566) (lf 10537312389)) (node (lf 3825655861) (lf 9150666010240467468316) (lf 3825655861) (lf 3825655861)) (node (lf 53332555816989) (lf 134153237331980) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846119099) (lf 111057922768904) (lf 16846119099) (lf 16846119099))) (node (node (lf 188431) (lf 878301994572759086) (lf 108864805060676) (lf 188431)) (node (lf 175930450870304) (lf 963864884029063212) (lf 175930450870304) (lf 175930450870304)) (node (lf 7852564549) (lf 1004410480452206634) (lf 7852564549) (lf 7852564549)) (node (lf 3195139) (lf 1044936275599491084) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630618117) (lf 3162439) (lf 7453286327881157722132) (lf 4630618117)) (node (lf 1044936279962468516) (lf 117660831187030) (lf 1044936275868319800) (lf 1044936279962468516)) (node (lf 44535523139655) (lf 119852807913524) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194343) (lf 936859779543466058) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706439) (lf 3449251) (lf 134151425392676) (lf 13892706439)) (node (lf 1089973376620322978) (lf 1116971880478834704) (lf 1098993765584830546) (lf 1089973376620322978)) (node (lf 51132995624981) (lf 122608834625544) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130775) (lf 936839987327189000) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237141) (lf 1135014318951071772) (lf 1098969576329019430) (lf 1237141)) (node (lf 33539064487979) (lf 783718700582027304) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389369885) (lf 1004418175557320724) (lf 8389369885) (lf 8389369885)) (node (lf 141304224719069) (lf 765693303332175884) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8191210140627507527822) (lf 13087014964) (lf 115462277578826) (lf 8191210140627507527822)) (node (lf 125357547602052) (lf 94563637723180) (lf 125357547602052) (lf 125357547602052)) (node (lf 16577798375) (lf 13557555274) (lf 16577798375) (lf 16577798375)) (node (lf 3375377) (lf 108858899480588) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208351879) (lf 3293523) (lf 7453331363877431509012) (lf 11208351879)) (node (lf 8633913991695816810658) (lf 1117024662070427760) (lf 9003002003250161090620) (lf 8633913991695816810658)) (node (lf 5436465225) (lf 100061195862070) (lf 5436465225) (lf 5436465225)) (node (lf 132507192074449) (lf 122609640243282) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 114359947894926) (lf 107214597963811) (lf 8560118002699601379364) (lf 114359947894926)) (node (lf 64325524332597) (lf 6715389547731715719196) (lf 64325524332597) (lf 64325524332597)) (node (lf 14430134471) (lf 122606686879756) (lf 14430134471) (lf 14430134471)) (node (lf 136905775554793) (lf 14764703752) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14698111123) (lf 981891932425502760) (lf 891806191956049962) (lf 14698111123)) (node (lf 7010609527555859234970) (lf 837761895305265192) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12986944728738600452128) (lf 882795693293994020) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 14093889000144529899614) (lf 828752495148040204) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 1400995) (lf 1116999922186387510) (lf 134155183489116) (lf 1400995)) (node (lf 8486466157489704943750) (lf 9150566939844758159404) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642281) (lf 1004411580500721714) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490079) (lf 1098993765584617484) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9740205152083120300036) (lf 3408225) (lf 9003001981259928535060) (lf 9740205152083120300036)) (node (lf 103365704237220) (lf 756683908678221840) (lf 8560226106682844512324) (lf 103365704237220)) (node (lf 62128917192777) (lf 6443139144) (lf 62128917192777) (lf 62128917192777)) (node (lf 16443662547) (lf 101158827950088) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161207443) (lf 107212047974416) (lf 8560226089090658467876) (lf 14161207443)) (node (lf 11437512781245968695334) (lf 85767544537116) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 121510733439179) (lf 122608834625548) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445854497302812360888) (lf 882808885621522440) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 121506572230805) (lf 878304193461829676) (lf 107764488110136) (lf 121506572230805)) (node (lf 8389107757) (lf 963862685677174824) (lf 8389107757) (lf 8389107757)) (node (lf 1892547) (lf 1004400584578973734) (lf 1892547) (lf 1892547)) (node (lf 2105473) (lf 12348489740) (lf 2105473) (lf 2105473))) (node (node (lf 30239724216359) (lf 5637734435) (lf 9002920932959310135346) (lf 30239724216359)) (node (lf 6107521035) (lf 1116988373153153070) (lf 6107521035) (lf 6107521035)) (node (lf 1080992019110461608) (lf 1004413780195098684) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3359023) (lf 7674584206371291693076) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 90117) (lf 3277107) (lf 9002749779680795328532) (lf 90117)) (node (lf 127005338443943) (lf 10939531336) (lf 9003056040948131495986) (lf 127005338443943)) (node (lf 981897982089117834) (lf 1116988373153251374) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449976939) (lf 1004411581708681284) (lf 7449976939) (lf 7449976939))) (node (node (lf 5033517067) (lf 3539297) (lf 91270471270436) (lf 5033517067)) (node (lf 12617883812) (lf 6862963493724590800912) (lf 8560280149878373056580) (lf 12617883812)) (node (lf 16107839694) (lf 131948912312392) (lf 16107839694) (lf 16107839694)) (node (lf 16846315699) (lf 127550328242184) (lf 16846315699) (lf 16846315699))) (node (node (lf 1220629) (lf 981874338628845584) (lf 9002956954059747770404) (lf 1220629)) (node (lf 101717107957911) (lf 837755297430192156) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410684874907) (lf 122609505796108) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615675) (lf 891820483057057800) (lf 8389615675) (lf 8389615675))) (node (node (lf 121508719730837) (lf 107213927120940) (lf 12348915768) (lf 121508719730837)) (node (lf 139100905906333) (lf 783720896652492844) (lf 139100905906333) (lf 139100905906333)) (node (lf 1990851) (lf 1004411579695415334) (lf 1990851) (lf 1990851)) (node (lf 8658034801) (lf 13959299084) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1597579) (lf 3440961) (lf 108861583835156) (lf 1597579)) (node (lf 57728185999399) (lf 1117005970372755534) (lf 891813888537444408) (lf 57728185999399)) (node (lf 7315628113) (lf 113254932742196) (lf 7315628113) (lf 7315628113)) (node (lf 8389533805) (lf 1099000917779185732) (lf 8389533805) (lf 8389533805))) (node (node (lf 1140973579) (lf 3457393) (lf 97867541135396) (lf 1140973579)) (node (lf 8781505959233624260750) (lf 1134986279256490000) (lf 9002956974950468698186) (lf 8781505959233624260750)) (node (lf 102158438020456222074355730) (lf 105014366601224) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 138555110105330) (lf 765702099425329160) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 10256777044238822162438) (lf 927831143905607708) (lf 134151559610406) (lf 10256777044238822162438)) (node (lf 66524279136297) (lf 774711499716657192) (lf 66524279136297) (lf 66524279136297)) (node (lf 6241869853) (lf 12819005460) (lf 6241869853) (lf 6241869853)) (node (lf 68727329235005) (lf 1098992666072973320) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1564833) (lf 107214061436974) (lf 127556503011396) (lf 1564833)) (node (lf 614467) (lf 819749695013699628) (lf 614467) (lf 614467)) (node (lf 15638241445) (lf 14966734898) (lf 15638241445) (lf 15638241445)) (node (lf 3326211) (lf 103361341259788) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221666949) (lf 3162443) (lf 9002812830075578630164) (lf 13221666949)) (node (lf 1400875) (lf 1080983768276009050) (lf 7674728343549600366652) (lf 1400875)) (node (lf 114912858300559) (lf 117654187327540) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040911055) (lf 1044957722653294666) (lf 16040911055) (lf 16040911055))) (node (node (lf 44531361898509) (lf 3391869) (lf 7453286336677250744356) (lf 44531361898509)) (node (lf 31339638579237) (lf 1134986279256850448) (lf 31339638579237) (lf 31339638579237)) (node (lf 51132995510293) (lf 127550328922120) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781943) (lf 1044928579017981960) (lf 16577781943) (lf 16577781943))) (node (node (lf 101165808402580) (lf 92369915904040) (lf 120957688315946) (lf 101165808402580)) (node (lf 67623924949035) (lf 963862685005807656) (lf 67623924949035) (lf 67623924949035)) (node (lf 138553297944732) (lf 122605479493652) (lf 138553297944732) (lf 138553297944732)) (node (lf 1153060609606975676) (lf 891794094777597964) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 6509830161) (lf 138551552344116) (lf 115462680232016) (lf 6509830161)) (node (lf 47833655336967) (lf 927836087681400876) (lf 47833655336967) (lf 47833655336967)) (node (lf 16577781959) (lf 14765514844) (lf 16577781959) (lf 16577781959)) (node (lf 3195157) (lf 1044946171204288524) (lf 3195157) (lf 3195157)))) (node (node (node (lf 891803995751956615) (lf 3359063) (lf 7453376399873705295892) (lf 891803995751956615)) (node (lf 33538124898341) (lf 6198808649475800924176) (lf 7674737355146901635140) (lf 33538124898341)) (node (lf 62127843434569) (lf 1116992771199860790) (lf 62127843434569) (lf 62127843434569)) (node (lf 140753663541456) (lf 122610311331932) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1812111379) (lf 756694357259911184) (lf 8560136017098110894116) (lf 1812111379)) (node (lf 64325524299813) (lf 7895981168451274506268) (lf 64325524299813) (lf 64325524299813)) (node (lf 135804116066455) (lf 97862910623756) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130745) (lf 945853783786012680) (lf 16712130745) (lf 16712130745))) (node (node (lf 33537051025429) (lf 1116985077504344104) (lf 990885383758381098) (lf 33537051025429)) (node (lf 1548349) (lf 92365419773992) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 1004417077119418404) (lf 876647) (lf 876647)) (node (lf 2105535) (lf 1044925280483049484) (lf 2105535) (lf 2105535))) (node (node (lf 88255274414891845003001860) (lf 107214866645050) (lf 7674674294856513683506) (lf 88255274414891845003001860)) (node (lf 44535120453641) (lf 9150666019036560490540) (lf 44535120453641) (lf 44535120453641)) (node (lf 108807456308923179341512744) (lf 882806688410271800) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3309861) (lf 1099005860212703244) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 155659) (lf 3359031) (lf 8560036929110215540756) (lf 155659)) (node (lf 100617059360903) (lf 131954482479176) (lf 7748479288848530505784) (lf 100617059360903)) (node (lf 5436432453) (lf 100061195714612) (lf 5436432453) (lf 5436432453)) (node (lf 7181262891) (lf 936856481008582724) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624369291) (lf 3260771) (lf 7674593222366639472676) (lf 13624369291)) (node (lf 1360112928808026126) (lf 774698307187736592) (lf 9003056050843736145988) (lf 1360112928808026126)) (node (lf 131955422773392) (lf 1135043453861691464) (lf 131955422773392) (lf 131955422773392)) (node (lf 68727597867093) (lf 747678904554258440) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10182836931262867980292) (lf 1080953530431176720) (lf 9003056033251550101540) (lf 10182836931262867980292)) (node (lf 135801968418983) (lf 1116978477548503068) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675162) (lf 120952655151116) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599019) (lf 1044942872669356040) (lf 16980599019) (lf 16980599019))) (node (node (lf 990895282853224602) (lf 107213927219244) (lf 111063291478076) (lf 990895282853224602)) (node (lf 138551150084252) (lf 783720899605282860) (lf 138551150084252) (lf 138551150084252)) (node (lf 7315726437) (lf 122606687453222) (lf 7315726437) (lf 7315726437)) (node (lf 1056881) (lf 884748) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1089541) (lf 3547567) (lf 120956211920916) (lf 1089541)) (node (lf 57727112224777) (lf 6443139107) (lf 7748569360841078079544) (lf 57727112224777)) (node (lf 6241689613) (lf 136347495497780) (lf 6241689613) (lf 6241689613)) (node (lf 110016824881924623630630956) (lf 990900776048754758) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9731956875) (lf 3178869) (lf 108862657576996) (lf 9731956875)) (node (lf 92487031301390908245950482) (lf 79171280240656) (lf 9002956978249003581520) (lf 92487031301390908245950482)) (node (lf 1089990970954113218) (lf 1826824) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2023543) (lf 909817289648668680) (lf 2023543) (lf 2023543))) (node (node (lf 1761431) (lf 981874339434151964) (lf 7748515307749944885286) (lf 1761431)) (node (lf 11511308765289750364200) (lf 8043555127638289121320) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 53332555767837) (lf 1004406080929234964) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672658288700) (lf 1044956066809085960) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1564827) (lf 102265520603188) (lf 114362497499206) (lf 1564827)) (node (lf 1663171) (lf 9150404810258172526636) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 12617244732) (lf 1892455) (lf 1892455)) (node (lf 3178761) (lf 936856480001851404) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1006706695) (lf 3408207) (lf 7453313349478921994260) (lf 1006706695)) (node (lf 102816082665643) (lf 1135026965952036954) (lf 9002902924058358759484) (lf 102816082665643)) (node (lf 131405532717199) (lf 1135026961187029044) (lf 131405532717199) (lf 131405532717199)) (node (lf 1974385) (lf 1099000918181838922) (lf 1974385) (lf 1974385))) (node (node (lf 10035389073414974177288) (lf 3383707) (lf 8560090981101837107236) (lf 10035389073414974177288)) (node (lf 33538661834773) (lf 756690504942682140) (lf 33538661834773) (lf 33538661834773)) (node (lf 12544308438262509879316) (lf 134148203995144) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 70926621122665) (lf 12348489736) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3959644171) (lf 878304193193394216) (lf 6936777505910978658346) (lf 3959644171)) (node (lf 103916399648923) (lf 1116985074618105896) (lf 103916399648923) (lf 103916399648923)) (node (lf 778331) (lf 12819136548) (lf 778331) (lf 778331)) (node (lf 1153060609204125884) (lf 1044916484389896204) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1319057) (lf 927848737836482614) (lf 134154378182736) (lf 1319057)) (node (lf 98531217821732469624815622) (lf 94564443127852) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 884831) (lf 1908841) (lf 1908841)) (node (lf 3293463) (lf 990906273405468684) (lf 3293463) (lf 3293463)))) (node (node (node (lf 40133315338245) (lf 3490135) (lf 909808495837659156) (lf 40133315338245)) (node (lf 59927477723179) (lf 9150287701274697891856) (lf 7674755369545411149892) (lf 59927477723179)) (node (lf 62127843434513) (lf 1135009369000935482) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852679251) (lf 134153237332076) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570256915) (lf 89619861766160) (lf 7453376408669798318116) (lf 5570256915)) (node (lf 93091568025198314593337364) (lf 9150359765465805717532) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1794139) (lf 103360468844556) (lf 1794139) (lf 1794139)) (node (lf 16712114409) (lf 882806686598234120) (lf 16712114409) (lf 16712114409))) (node (node (lf 51129237020685) (lf 1135014319756378152) (lf 103366038880306) (lf 51129237020685)) (node (lf 8389107771) (lf 927833887852838952) (lf 8389107771) (lf 8389107771)) (node (lf 1892581) (lf 1044940127917113380) (lf 1892581) (lf 1892581)) (node (lf 2056383) (lf 1098969576328445964) (lf 2056383) (lf 2056383))) (node (node (lf 125905692565637) (lf 1080966176089964602) (lf 9002893911361545863218) (lf 125905692565637)) (node (lf 57729259970569) (lf 95662343880750) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835915945) (lf 909832140437930040) (lf 136904835915945) (lf 136904835915945)) (node (lf 3227943) (lf 90169885884436) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204357) (lf 3178809) (lf 6567806583544469602324) (lf 1204357)) (node (lf 8486285992611741450374) (lf 113262784577614) (lf 7305793459875714990136) (lf 8486285992611741450374)) (node (lf 7315480645) (lf 102259413696564) (lf 7315480645) (lf 7315480645)) (node (lf 16846250155) (lf 990899676537126980) (lf 16846250155) (lf 16846250155))) (node (node (lf 1140957195) (lf 3211625) (lf 93469494558756) (lf 1140957195)) (node (lf 96218744414351) (lf 819734300642934800) (lf 9003002008747719229510) (lf 96218744414351)) (node (lf 63227757764691) (lf 119853210615892) (lf 63227757764691) (lf 63227757764691)) (node (lf 112434676557187077582389332) (lf 828743699054886920) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 83418980840616371454885892) (lf 1134996725959720976) (lf 97867675353126) (lf 83418980840616371454885892)) (node (lf 9076653869361651826838) (lf 981870487116922908) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555817045) (lf 12818677772) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846315707) (lf 1044943972181000200) (lf 16846315707) (lf 16846315707))) (node (node (lf 270351) (lf 1116999921515298860) (lf 127555966140476) (lf 270351)) (node (lf 175925887434784) (lf 94562832252972) (lf 175925887434784) (lf 175925887434784)) (node (lf 7852630117) (lf 1004406082405629994) (lf 7852630117) (lf 7852630117)) (node (lf 17249018097) (lf 891813885987192844) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630585349) (lf 3260741) (lf 6936777493816350752788) (lf 4630585349)) (node (lf 128105521160359) (lf 138551552344148) (lf 9002956965054864048184) (lf 128105521160359)) (node (lf 12249052440094292082700) (lf 1080977167783411764) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 7449960495) (lf 108858899685446) (lf 7449960495) (lf 7449960495))) (node (node (lf 11745222795) (lf 3252619) (lf 120957285662756) (lf 11745222795)) (node (lf 133603213631667) (lf 927820694518611984) (lf 990907373990936658) (lf 133603213631667)) (node (lf 8929206034056095482002) (lf 122608700391432) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986667575) (lf 90167201529864) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642887) (lf 1080971123422527516) (lf 8560226090190170095654) (lf 14429642887)) (node (lf 16711622825) (lf 9297933724652820332584) (lf 16711622825) (lf 16711622825)) (node (lf 8389369941) (lf 909808494965243924) (lf 8389369941) (lf 8389369941)) (node (lf 139105067245789) (lf 1099005860212703240) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1826967) (lf 13086916660) (lf 13288439878) (lf 1826967)) (node (lf 97926681115941660810297348) (lf 837764095133827116) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274535) (lf 14966882372) (lf 7047274535) (lf 7047274535)) (node (lf 3326217) (lf 1098986069003108364) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764852231) (lf 3162451) (lf 8560117993903508357140) (lf 4764852231)) (node (lf 129205167038635) (lf 136352529055840) (lf 8560235109484052758588) (lf 129205167038635)) (node (lf 8781650092566125265038) (lf 1117024657037197364) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129722695761) (lf 1098992671106433104) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10738606222) (lf 3506559) (lf 7453313358275015016484) (lf 10738606222)) (node (lf 64324987412501) (lf 9297915703657241051164) (lf 64324987412501) (lf 64324987412501)) (node (lf 47834326425623) (lf 105014366601228) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872496543863466164280) (lf 13556596744) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12550643867) (lf 92369916166184) (lf 7305793452179133595690) (lf 12550643867)) (node (lf 102816351084699) (lf 819747497601056808) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827031) (lf 1004403882979688484) (lf 1827031) (lf 1827031)) (node (lf 1007735) (lf 765702099425329164) (lf 1007735) (lf 1007735))) (node (node (lf 417827) (lf 1080963977066709046) (lf 134154512400466) (lf 417827)) (node (lf 963883583311200390) (lf 963864884700430380) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 57731273269289) (lf 16376389748) (lf 57731273269289) (lf 57731273269289)) (node (lf 3359007) (lf 990907372917112844) (lf 3359007) (lf 3359007)))) (node (node (node (lf 79791760605864921497911300) (lf 3490139) (lf 945837292856688660) (lf 79791760605864921497911300)) (node (lf 59926403915789) (lf 756683907067609104) (lf 9002920942854914785348) (lf 59926403915789)) (node (lf 7584096337) (lf 113255335444552) (lf 7584096337) (lf 7584096337)) (node (lf 7718199347) (lf 90162369495048) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013707411) (lf 837759150552727568) (lf 8560199067492894195748) (lf 12013707411)) (node (lf 30239992635415) (lf 837755296490618908) (lf 30239992635415) (lf 30239992635415)) (node (lf 50033349713947) (lf 122608700391436) (lf 50033349713947) (lf 50033349713947)) (node (lf 141303956185273) (lf 1044936275599491080) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 85837127663781805736280084) (lf 107213926858796) (lf 127555295051826) (lf 85837127663781805736280084)) (node (lf 4094074909) (lf 92365419872296) (lf 4094074909) (lf 4094074909)) (node (lf 1876131) (lf 1099000915631702052) (lf 1876131) (lf 1876131)) (node (lf 1958111) (lf 936842186350477324) (lf 1958111) (lf 1958111))) (node (node (lf 1026913085091496068) (lf 1135014320964337722) (lf 9002902918560800620594) (lf 1026913085091496068)) (node (lf 6107553867) (lf 837765193840148526) (lf 6107553867) (lf 6107553867)) (node (lf 136905372803241) (lf 882808887433527356) (lf 136905372803241) (lf 136905372803241)) (node (lf 3244331) (lf 7231862348601457147924) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 97866467393556) (lf 1204359)) (node (lf 31338833174565) (lf 113260637192270) (lf 8560172056890246201400) (lf 31338833174565)) (node (lf 7315480589) (lf 102261024309300) (lf 7315480589) (lf 7315480589)) (node (lf 8389501035) (lf 1044957722250641476) (lf 8389501035) (lf 8389501035))) (node (node (lf 3020038157) (lf 3244397) (lf 7305676355290286866468) (lf 3020038157)) (node (lf 855780147877691534) (lf 79170474770448) (lf 8560226109981379395658) (lf 855780147877691534)) (node (lf 102158438020456222141603906) (lf 1135043453861691488) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104933028083) (lf 945837291111350280) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 85771907383428) (lf 878301993364799516) (lf 108862791794726) (lf 85771907383428)) (node (lf 31339772813353) (lf 6420241649148895789096) (lf 31339772813353) (lf 31339772813353)) (node (lf 6241869909) (lf 134148203995148) (lf 6241869909) (lf 6241869909)) (node (lf 9298289549712696230074) (lf 1098989367538040840) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10551960966120767406094) (lf 107214061240366) (lf 111063828348996) (lf 10551960966120767406094)) (node (lf 175930450837536) (lf 981879282806980652) (lf 175930450837536) (lf 175930450837536)) (node (lf 7852564517) (lf 105014769844266) (lf 7852564517) (lf 7852564517)) (node (lf 3219847) (lf 101162317971468) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483200005) (lf 3211591) (lf 7674647256766074994708) (lf 2483200005)) (node (lf 127554691580068) (lf 1080981571400237142) (lf 9003056044246666379320) (lf 127554691580068)) (node (lf 100949364644900102929465358) (lf 6443139124) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194319) (lf 945866978798223434) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892968591) (lf 3506553) (lf 6789203550022498926628) (lf 13892968591)) (node (lf 1089971177395601554) (lf 1134986279256752144) (lf 1044956067077619804) (lf 1089971177395601554)) (node (lf 64327135158341) (lf 111057050353672) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130743) (lf 1098969576328445960) (lf 16712130743) (lf 16712130743))) (node (node (lf 1515671) (lf 774711505823563816) (lf 101166478721066) (lf 1515671)) (node (lf 33539064487963) (lf 819747494782468136) (lf 33539064487963) (lf 33539064487963)) (node (lf 139103053766813) (lf 990873288258060308) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224719037) (lf 9932275724) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 2214830097) (lf 131954482479156) (lf 120959835799626) (lf 2214830097)) (node (lf 125357547602052) (lf 94564443029548) (lf 125357547602052) (lf 125357547602052)) (node (lf 15638257863) (lf 14966931530) (lf 15638257863) (lf 15638257863)) (node (lf 3457297) (lf 1098987168514752524) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355835527) (lf 3342675) (lf 8560136008302017871892) (lf 13355835527)) (node (lf 8633859947400709554314) (lf 1135039058432458864) (lf 1044938474891575356) (lf 8633859947400709554314)) (node (lf 6510223439) (lf 100062001168438) (lf 6510223439) (lf 6510223439)) (node (lf 141303419314385) (lf 1099000918718709842) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 114359947894926) (lf 13086818339) (lf 828752498637864996) (lf 114359947894926)) (node (lf 31339638464533) (lf 6862963500321660567580) (lf 31339638464533) (lf 31339638464533)) (node (lf 16577650899) (lf 105014769303564) (lf 16577650899) (lf 16577650899)) (node (lf 16712130805) (lf 15570108424) (lf 16712130805) (lf 16712130805))) (node (node (lf 14698111115) (lf 92369916264488) (lf 9002902914162754109482) (lf 14698111115)) (node (lf 9224227824150620029098) (lf 837761896110571560) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12987084341976450695200) (lf 1004410480049553444) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105595) (lf 846766893925957644) (lf 2105595) (lf 2105595))) (node (node (lf 1466531) (lf 1135007172595253302) (lf 15570141288) (lf 1466531)) (node (lf 44535120453701) (lf 9298140892434703007788) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129453998121) (lf 1004418177570586674) (lf 62129453998121) (lf 62129453998121)) (node (lf 3178789) (lf 1044956066809085964) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1006739467) (lf 3440993) (lf 1044916484659019796) (lf 1006739467)) (node (lf 103365704237220) (lf 8855193839290336739344) (lf 936856481880997956) (lf 103365704237220)) (node (lf 53331750363153) (lf 136347495596104) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443662515) (lf 107756703023112) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013756563) (lf 927831143100301328) (lf 936838889694953508) (lf 12013756563)) (node (lf 11437512781245968695318) (lf 85768349843484) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 138003542139091) (lf 111063492804620) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056315) (lf 891816085010481160) (lf 2056315) (lf 2056315))) (node (node (lf 121508719730843) (lf 94568939323436) (lf 108863999754296) (lf 121508719730843)) (node (lf 8389107741) (lf 1080956277062631464) (lf 8389107741) (lf 8389107741)) (node (lf 1892515) (lf 1004403883113906214) (lf 1892515) (lf 1892515)) (node (lf 8658067577) (lf 12616957964) (lf 8658067577) (lf 8658067577))) (node (node (lf 88859811084653856798556166) (lf 13086916680) (lf 7748569357542543196210) (lf 88859811084653856798556166)) (node (lf 99740291233317385788735498) (lf 927837186387722286) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1117020816129425576) (lf 1004418178241675324) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3408175) (lf 7748371182666264117268) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 155653) (lf 3309875) (lf 91269397528596) (lf 155653)) (node (lf 100616656707719) (lf 6443040835) (lf 1098976173398786098) (lf 100616656707719)) (node (lf 1053955576127045770) (lf 837769590141796404) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8255283307) (lf 909834883244310596) (lf 8255283307) (lf 8255283307))) (node (node (lf 11476787339) (lf 3162467) (lf 6567788577942053109796) (lf 11476787339)) (node (lf 1433647) (lf 774698305577123856) (lf 990899677409542212) (lf 1433647)) (node (lf 14027440272) (lf 136347495694408) (lf 14027440272) (lf 14027440272)) (node (lf 16309182643) (lf 7247855624) (lf 16309182643) (lf 16309182643))) (node (node (lf 46731190509587) (lf 981891930814890000) (lf 8560280132286187012132) (lf 46731190509587)) (node (lf 135802102669491) (lf 9297996768450533867548) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407790235) (lf 115455096930316) (lf 138003407790235) (lf 138003407790235)) (node (lf 8255332411) (lf 936856480001851400) (lf 8255332411) (lf 8255332411))) (node (node (lf 846764701413228692) (lf 963864889196724268) (lf 134152767569976) (lf 846764701413228692)) (node (lf 103916332482716) (lf 6715398563727063498796) (lf 103916332482716) (lf 103916332482716)) (node (lf 1990819) (lf 1004417077253636134) (lf 1990819) (lf 1990819)) (node (lf 8658034785) (lf 14093533196) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1335443) (lf 3473729) (lf 111060607123476) (lf 1335443)) (node (lf 57727112241161) (lf 1135020366734786638) (lf 9002902921859335503928) (lf 57727112241161)) (node (lf 6241787917) (lf 5637734452) (lf 6241787917) (lf 6241787917)) (node (lf 68727060930605) (lf 909835982755938374) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3154255887) (lf 3482023) (lf 101166076067876) (lf 3154255887)) (node (lf 1466419) (lf 9150404794865009737744) (lf 1044946171472969802) (lf 1466419)) (node (lf 120410953375891) (lf 122606552645640) (lf 120410953375891) (lf 120410953375891)) (node (lf 136355885498596) (lf 11006148616) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1237139) (lf 927848736091652124) (lf 6936777503711955402790) (lf 1237139)) (node (lf 3825639465) (lf 7600833269868454576168) (lf 3825639465) (lf 3825639465)) (node (lf 68725718605853) (lf 14966489108) (lf 68725718605853) (lf 68725718605853)) (node (lf 68726792364093) (lf 990907372917112840) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1826977) (lf 1080971124630487086) (lf 13154222148) (lf 1826977)) (node (lf 680003) (lf 7600878308063751618604) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 12819300408) (lf 16443547845) (lf 16443547845)) (node (lf 3350935) (lf 1098981670956531724) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3293515) (lf 6936804515414115024916) (lf 13221798021)) (node (lf 32438747504683) (lf 1080983770423492698) (lf 8117450201319434911804) (lf 32438747504683)) (node (lf 131405666967751) (lf 1135024762163740724) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040911023) (lf 111063493083210) (lf 16040911023) (lf 16040911023))) (node (node (lf 18143082815497) (lf 3416479) (lf 7674647265562168016932) (lf 18143082815497)) (node (lf 31339638579221) (lf 6346436651858344083484) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327672045589) (lf 12818677768) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577650871) (lf 93465736462344) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269787) (lf 107213658423336) (lf 127554758180906) (lf 1269787)) (node (lf 11585104750433446281242) (lf 981877083783725096) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 16913244316) (lf 1099000914557960212) (lf 16913244316) (lf 16913244316)) (node (lf 9445872513900345000124) (lf 909808493555515404) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 794657) (lf 878304194132918326) (lf 120960238452816) (lf 794657)) (node (lf 98531217821735768226848834) (lf 9150512896649229615148) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577781927) (lf 14967079004) (lf 16577781927) (lf 16577781927)) (node (lf 3277077) (lf 111057922768908) (lf 3277077) (lf 3277077)))) (node (node (node (lf 22541129293831) (lf 3408215) (lf 891794097328144404) (lf 22541129293831)) (node (lf 24741897609229) (lf 6346382602065745772560) (lf 8117459212916736180292) (lf 24741897609229)) (node (lf 44535523123217) (lf 9298276005921082507318) (lf 44535523123217) (lf 44535523123217)) (node (lf 1153054011731804368) (lf 127556167499880) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 3422724115) (lf 878294295977984016) (lf 9002857874867945439268) (lf 3422724115)) (node (lf 64325524299797) (lf 8043555121041219354652) (lf 64325524299797) (lf 64325524299797)) (node (lf 9076798001593970114710) (lf 105015708942348) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283625) (lf 990889780730806280) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 18143888187405) (lf 1116985074618228776) (lf 9003056036550084984874) (lf 18143888187405)) (node (lf 4094124085) (lf 1080956277062434856) (lf 4094124085) (lf 4094124085)) (node (lf 942183) (lf 945846088077295652) (lf 942183) (lf 942183)) (node (lf 2056439) (lf 90167201529868) (lf 2056439) (lf 2056439))) (node (node (lf 88255274414894044026257412) (lf 981891933633462330) (lf 9002839868166017318962) (lf 88255274414894044026257412)) (node (lf 57729259986953) (lf 9298276000423524368428) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751456828358694338600) (lf 1004410481391730744) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3326245) (lf 134148204101644) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 747678909252026388) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 136350381572168) (lf 8117414170323392626744) (lf 127005875364007)) (node (lf 7315529803) (lf 100062001020980) (lf 7315529803) (lf 7315529803)) (node (lf 16040943819) (lf 1004417079266902084) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624500363) (lf 3309923) (lf 8560036937906308562980) (lf 13624500363)) (node (lf 1360147563759878158) (lf 8855211853688846254096) (lf 1098986069003436100) (lf 1360147563759878158)) (node (lf 16107839632) (lf 1117005965339295822) (lf 16107839632) (lf 16107839632)) (node (lf 68727597867061) (lf 765693303332175880) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10182981046450943836164) (lf 1080971122617221136) (lf 1098968476817391652) (lf 10182981046450943836164)) (node (lf 7010591510958326464662) (lf 1134992876326420508) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029609626) (lf 127556167467020) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599003) (lf 107759387836424) (lf 16980599003) (lf 16980599003))) (node (node (lf 990895282651873428) (lf 1080958479508570156) (lf 114361826410556) (lf 990895282651873428)) (node (lf 1564859) (lf 9150368781461153497132) (lf 1564859) (lf 1564859)) (node (lf 7852597349) (lf 1099000915765919782) (lf 7852597349) (lf 7852597349)) (node (lf 1056865) (lf 16375513100) (lf 1056865) (lf 1056865)))) (node (node (node (lf 872488965) (lf 3178821) (lf 127553281785876) (lf 872488965)) (node (lf 57728185999369) (lf 13087014996) (lf 8560226100085774745656) (lf 57728185999369)) (node (lf 7315431437) (lf 138546787188788) (lf 7315431437) (lf 7315431437)) (node (lf 1957999) (lf 1004423676470984774) (lf 1957999) (lf 1957999))) (node (node (lf 9731956871) (lf 3277173) (lf 111061680865316) (lf 9731956871)) (node (lf 92487031319405306755432466) (lf 1080943082922901520) (lf 990906274479308880) (lf 92487031319405306755432466)) (node (lf 981902380672499858) (lf 105015708942344) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147479) (lf 936838887815544840) (lf 8121147479) (lf 8121147479))) (node (node (lf 12282159251) (lf 981891931620196380) (lf 9002893904764476096550) (lf 12282159251)) (node (lf 12416639145) (lf 774711501327269928) (lf 12416639145) (lf 12416639145)) (node (lf 8389402717) (lf 882786897200971796) (lf 8389402717) (lf 8389402717)) (node (lf 114852675792889672121417788) (lf 120953527566344) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1826971) (lf 107214866432052) (lf 115462009143366) (lf 1826971)) (node (lf 1728707) (lf 9297978762848117375020) (lf 1728707) (lf 1728707)) (node (lf 7449944167) (lf 14966816828) (lf 7449944167) (lf 7449944167)) (node (lf 3211529) (lf 990899676335603724) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1543577607) (lf 3440975) (lf 7674674278363839266836) (lf 1543577607)) (node (lf 96218878664843) (lf 131952334995552) (lf 8117504244514963456060) (lf 96218878664843)) (node (lf 8781650092566125297862) (lf 131948912312372) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856946281) (lf 945870277333106768) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10035389081661512728588) (lf 3408255) (lf 801730900873592868) (lf 10035389081661512728588)) (node (lf 64325524299827) (lf 756690505747988508) (lf 64325524299827) (lf 64325524299827)) (node (lf 12544308438262509764628) (lf 134155384815624) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 66528306077753) (lf 12616957960) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6107389979) (lf 92369916067880) (lf 9002812842170206535722) (lf 6107389979)) (node (lf 138001394393267) (lf 1134999473396023336) (lf 138001394393267) (lf 138001394393267)) (node (lf 778327) (lf 14966620196) (lf 778327) (lf 778327)) (node (lf 1056891) (lf 81371108376588) (lf 1056891) (lf 1056891))) (node (node (lf 303139) (lf 981891933365026870) (lf 120960372670546) (lf 303139)) (node (lf 98531217821735768159698950) (lf 1080958476085788716) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454243881) (lf 1826924) (lf 62129454243881) (lf 62129454243881)) (node (lf 3391773) (lf 1044949469739221004) (lf 3391773) (lf 3391773)))) (node (node (node (lf 40134926016521) (lf 3359067) (lf 9002920916466635718676) (lf 40134926016521)) (node (lf 59926403964941) (lf 9297861653864642740240) (lf 7748542345840383574084) (lf 59926403964941)) (node (lf 6510223433) (lf 981886979791339578) (lf 6510223433) (lf 6510223433)) (node (lf 7852679219) (lf 134148204101727) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570453523) (lf 107212047810576) (lf 8117459195324550135844) (lf 5570453523)) (node (lf 93091568025198314593222676) (lf 9297933718055750565916) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 51133398278219) (lf 122608163454988) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905641238713) (lf 891813885987192840) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 51131384569877) (lf 783720904101576748) (lf 107764085456946) (lf 51131384569877)) (node (lf 33539064504349) (lf 927833888658145320) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925349) (lf 105014367191076) (lf 1925349) (lf 1925349)) (node (lf 2023663) (lf 11408850956) (lf 2023663) (lf 2023663))) (node (node (lf 774711505958748292) (lf 1080971125435793466) (lf 7453376416366379712562) (lf 774711505958748292)) (node (lf 57729796874249) (lf 95663149187118) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803301) (lf 1004418177973239864) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309863) (lf 6567779561946705330196) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335429) (lf 3211577) (lf 8560054943508725055508) (lf 1335429)) (node (lf 8486322021408760414342) (lf 963883583041880142) (lf 7453367412465659838520) (lf 8486322021408760414342)) (node (lf 5033730061) (lf 927843783054671924) (lf 5033730061) (lf 5033730061)) (node (lf 15772246187) (lf 1004423676336767044) (lf 15772246187) (lf 15772246187))) (node (node (lf 1946263563) (lf 3309929) (lf 6567806592340562624548) (lf 1946263563)) (node (lf 131403384971431) (lf 837748699420852240) (lf 1044943972449714246) (lf 131403384971431)) (node (lf 47834460741651) (lf 138546787385428) (lf 47834460741651) (lf 47834460741651)) (node (lf 112434676557187077582389300) (lf 846758097832804360) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10182981059645553156100) (lf 774708756574732316) (lf 101166210285606) (lf 10182981059645553156100)) (node (lf 9076653868811560468630) (lf 9298140883638609985564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321755) (lf 7248535564) (lf 6510321755) (lf 6510321755)) (node (lf 16846250203) (lf 108858899480584) (lf 16846250203) (lf 16846250203))) (node (node (lf 221207) (lf 1135001675037114412) (lf 12617351228) (lf 221207)) (node (lf 175930450870328) (lf 927836086473228332) (lf 175930450870328) (lf 175930450870328)) (node (lf 7315693637) (lf 882810541734133802) (lf 7315693637) (lf 7315693637)) (node (lf 3162371) (lf 909828284765110284) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409392645) (lf 3293509) (lf 7231925398996240449556) (lf 1409392645)) (node (lf 128105521160357) (lf 981902379597906006) (lf 8560280143281303289912) (lf 128105521160357)) (node (lf 12249124504285802430476) (lf 1117005965339246644) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 7449731119) (lf 122608834936902) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892706443) (lf 3375481) (lf 127554355527716) (lf 13892706443)) (node (lf 133603213598867) (lf 981863889644453904) (lf 9003002015344788996178) (lf 133603213598867)) (node (lf 51132995625029) (lf 108864469516296) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130803) (lf 1098968476816801800) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429905047) (lf 1116999920441557020) (lf 9002956955159259398182) (lf 14429905047)) (node (lf 136351858475176) (lf 783718697629237288) (lf 136351858475176) (lf 136351858475176)) (node (lf 6241820701) (lf 1004413777510744084) (lf 6241820701) (lf 6241820701)) (node (lf 139105067245757) (lf 134148204101640) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1564815) (lf 117660831105076) (lf 134153707094086) (lf 1564815)) (node (lf 15302435010) (lf 9297996777246626889772) (lf 15302435010) (lf 15302435010)) (node (lf 6912794663) (lf 13289119814) (lf 6912794663) (lf 6912794663)) (node (lf 3178765) (lf 990900775847247884) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764917767) (lf 3195219) (lf 828743702544842772) (lf 4764917767)) (node (lf 129205167055019) (lf 138549404860512) (lf 8560280145480326545468) (lf 129205167055019)) (node (lf 8781650092016033906830) (lf 1135043453861691444) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132323242064) (lf 1044950569250971730) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 114359947894926) (lf 3539327) (lf 7674674287159932289060) (lf 114359947894926)) (node (lf 33538930286629) (lf 6420241642551826022428) (lf 33538930286629) (lf 33538930286629)) (node (lf 12618104422856248672278) (lf 90166329114636) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710259417144) (lf 13959299080) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14698127515) (lf 107213658685480) (lf 8560172049193664806954) (lf 14698127515)) (node (lf 138001260109995) (lf 9150404808059149271080) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827023) (lf 1004406082002976804) (lf 1827023) (lf 1827023)) (node (lf 1007727) (lf 11006148620) (lf 1007727) (lf 1007727))) (node (node (lf 1351843) (lf 1080971125167358006) (lf 127558113624156) (lf 1351843)) (node (lf 1035941177349128326) (lf 9150548925446248644652) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500738633) (lf 1004406082942500914) (lf 66527500738633) (lf 66527500738633)) (node (lf 3440927) (lf 1044950569250865164) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9740205152082650513412) (lf 3318163) (lf 8560280123490093989908) (lf 9740205152082650513412)) (node (lf 59927477723149) (lf 7600815242275805528080) (lf 7748569367438147846212) (lf 59927477723149)) (node (lf 6510223377) (lf 113256140750920) (lf 6510223377) (lf 6510223377)) (node (lf 16577896691) (lf 93461307031560) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161191059) (lf 878304191582781456) (lf 909817291930681380) (lf 14161191059)) (node (lf 65424633258023) (lf 85766739230748) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357961242) (lf 108864469516300) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249018041) (lf 101162317971464) (lf 17249018041) (lf 17249018041))) (node (node (lf 85837127663781805736280076) (lf 819749701120606252) (lf 134152364916786) (lf 85837127663781805736280076)) (node (lf 8389107765) (lf 1116985074618368040) (lf 8389107765) (lf 8389107765)) (node (lf 1925351) (lf 12819152934) (lf 1925351) (lf 1925351)) (node (lf 1958079) (lf 1044928579017981964) (lf 1958079) (lf 1958079))) (node (node (lf 1026915284114751620) (lf 113260637044808) (lf 7748542335944778924082) (lf 1026915284114751620)) (node (lf 7181295691) (lf 95663149350958) (lf 7181295691) (lf 7181295691)) (node (lf 1117024664621465828) (lf 1004410481660166204) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3309867) (lf 7305649324896429572116) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 101165002326036) (lf 1597575)) (node (lf 22542605918217) (lf 113262784675918) (lf 882806689282687032) (lf 22542605918217)) (node (lf 6241787973) (lf 1080966172666970164) (lf 6241787973) (lf 6241787973)) (node (lf 68726792478765) (lf 107764958199876) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 3020136461) (lf 3285391) (lf 7674611236765148987428) (lf 3020136461)) (node (lf 1071961176664260774) (lf 79171280076816) (lf 936859780415881290) (lf 1071961176664260774)) (node (lf 102157552558725185994768402) (lf 6375440392) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104933028069) (lf 1044916484389896200) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1237015) (lf 837759151358033948) (lf 114360350015526) (lf 1237015)) (node (lf 66524279136309) (lf 774711498374479912) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718605909) (lf 134155384815628) (lf 68725718605909) (lf 68725718605909)) (node (lf 2072701) (lf 945870276460675080) (lf 2072701) (lf 2072701))) (node (node (lf 1319067) (lf 107214061338670) (lf 114362363281476) (lf 1319067)) (node (lf 1597507) (lf 94564442865708) (lf 1597507) (lf 1597507)) (node (lf 6778560549) (lf 122606955888682) (lf 6778560549) (lf 6778560549)) (node (lf 3285391) (lf 1098979471933243404) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630683653) (lf 3260743) (lf 8117369114535909539860) (lf 4630683653)) (node (lf 1044936279962468516) (lf 119853210615843) (lf 1098979471933669432) (lf 1044936279962468516)) (node (lf 100949364644900102929432590) (lf 131948912214068) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194287) (lf 990902975072010314) (lf 16175194287) (lf 16175194287))) (node (node (lf 7600842263877932630150) (lf 3539321) (lf 6936777502612443775012) (lf 7600842263877932630150)) (node (lf 1089973376418857106) (lf 981863890047156240) (lf 1098999263142969436) (lf 1089973376418857106)) (node (lf 46734814781461) (lf 122609103093768) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880279) (lf 11408850952) (lf 16577880279) (lf 16577880279))) (node (node (lf 1319061) (lf 774711499381112872) (lf 103365502009386) (lf 1319061)) (node (lf 33539064422427) (lf 92363808997416) (lf 33539064422427) (lf 33539064422427)) (node (lf 16913244378) (lf 1004423673115541524) (lf 16913244378) (lf 16913244378)) (node (lf 141304224522429) (lf 801722100888010764) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 270365) (lf 136350381572148) (lf 127556905664586) (lf 270365)) (node (lf 125357547602052) (lf 1080958476085690412) (lf 125357547602052) (lf 125357547602052)) (node (lf 15638257831) (lf 14966980688) (lf 15638257831) (lf 15638257831)) (node (lf 3490065) (lf 936859778536783884) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208417415) (lf 3391829) (lf 846758101054357524) (lf 11208417415)) (node (lf 8633913990596238000266) (lf 1135039060579942512) (lf 9003056046445689634876) (lf 8633913990596238000266)) (node (lf 7583965263) (lf 1116992771199664182) (lf 7583965263) (lf 7583965263)) (node (lf 1153054011731804368) (lf 1044956066809110620) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 13959954577) (lf 13086916643) (lf 9002839860469435924516) (lf 13959954577)) (node (lf 64325255864357) (lf 774704902646890524) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134423) (lf 93464864047116) (lf 14430134423) (lf 14430134423)) (node (lf 136905775554745) (lf 884744) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14698373275) (lf 107213658783784) (lf 9002920928561263624234) (lf 14698373275)) (node (lf 9224227824150620029082) (lf 9297996775047603634216) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106390194929471084095471648) (lf 1004411579561197604) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105591) (lf 882795691481792524) (lf 2105591) (lf 2105591))) (node (node (lf 1351717) (lf 107214866546746) (lf 134155988795496) (lf 1351717)) (node (lf 57729259987013) (lf 1080958476085887020) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500509225) (lf 122607492759602) (lf 66527500509225) (lf 66527500509225)) (node (lf 3195173) (lf 120953527566348) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2885787659) (lf 3473761) (lf 9003056024455457079316) (lf 2885787659)) (node (lf 11611226276) (lf 9150341744470226436112) (lf 9002947964452679057476) (lf 11611226276)) (node (lf 62127843385361) (lf 138546787287112) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577880275) (lf 108856348868616) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161240211) (lf 927848735286345744) (lf 9002947946860493013028) (lf 14161240211)) (node (lf 11437512781245968597014) (lf 1116978477548339228) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 121510733439131) (lf 111057050353676) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615731) (lf 936852081955274760) (lf 8389615731) (lf 8389615731))) (node (node (lf 103914654638229) (lf 107213927022636) (lf 114361557975096) (lf 103914654638229)) (node (lf 103916399599773) (lf 1116985074618466344) (lf 103916399599773) (lf 103916399599773)) (node (lf 1990891) (lf 1004406082137194534) (lf 1990891) (lf 1990891)) (node (lf 8658067569) (lf 13153894412) (lf 8658067569) (lf 8658067569))) (node (node (lf 88859811120682653817520134) (lf 117660831105096) (lf 9002947954557074407474) (lf 88859811120682653817520134)) (node (lf 129207314800843) (lf 963865983540953134) (lf 129207314800843) (lf 129207314800843)) (node (lf 1117024664621465768) (lf 122608163848252) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3506479) (lf 8117306064141126238228) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 90119) (lf 3391797) (lf 7231871355800711905300) (lf 90119)) (node (lf 127005875314855) (lf 13087014984) (lf 7231970454783723536440) (lf 127005875314855)) (node (lf 1053962173196812426) (lf 100060390408244) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7315742795) (lf 1004413780731969604) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624270987) (lf 3195235) (lf 6936723459416915230756) (lf 13624270987)) (node (lf 25841409253391) (lf 7600833256674315042832) (lf 9003002007648207601732) (lf 25841409253391)) (node (lf 131955422773392) (lf 138546787385416) (lf 131955422773392) (lf 131955422773392)) (node (lf 9224480056519836713138) (lf 134148203315208) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46732801122323) (lf 89619862126608) (lf 9003001990056021557284) (lf 46732801122323)) (node (lf 101717107859607) (lf 85768350007324) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675210) (lf 122609640030220) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255135803) (lf 945863679390810120) (lf 8255135803) (lf 8255135803))) (node (node (lf 990879889489084564) (lf 981879287706239020) (lf 107764756545596) (lf 990879889489084564)) (node (lf 138551150198956) (lf 6862972516317008347180) (lf 138551150198956) (lf 138551150198956)) (node (lf 8929278100447367282850) (lf 1004418176765280294) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1056889) (lf 14764703756) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1597587) (lf 3506497) (lf 114359142055956) (lf 1597587)) (node (lf 31338833158153) (lf 1135020368882270286) (lf 909828287046959160) (lf 31338833158153)) (node (lf 7315529741) (lf 6443040820) (lf 7315529741) (lf 7315529741)) (node (lf 7584194605) (lf 945864779774967878) (lf 7584194605) (lf 7584194605))) (node (node (lf 5301739535) (lf 3506545) (lf 103365099356196) (lf 5301739535)) (node (lf 32439284441139) (lf 927820693310603280) (lf 1098989367538319434) (lf 32439284441139)) (node (lf 133605092909203) (lf 122606686879752) (lf 133605092909203) (lf 133605092909203)) (node (lf 138554908754148) (lf 801730896981164040) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1237127) (lf 107212853379100) (lf 6936804525309719674918) (lf 1237127)) (node (lf 8120639541) (lf 774711500521963560) (lf 8120639541) (lf 8120639541)) (node (lf 6510321749) (lf 1004400583371014164) (lf 6510321749) (lf 6510321749)) (node (lf 114852675792889672658419804) (lf 115455969345544) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1269911) (lf 1116999921649516590) (lf 134153572876356) (lf 1269911)) (node (lf 1614019) (lf 819749695819005996) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 14966784056) (lf 16443547813) (lf 16443547813)) (node (lf 3482023) (lf 891820483057057804) (lf 3482023) (lf 3482023)))) (node (node (node (lf 107763146588293) (lf 3391821) (lf 7231952420594004721684) (lf 107763146588293)) (node (lf 90068884478223274941366282) (lf 1117012567442522202) (lf 8560172059089269456956) (lf 90068884478223274941366282)) (node (lf 114912858267791) (lf 119853210615860) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040714415) (lf 111057922941002) (lf 16040714415) (lf 16040714415))) (node (node (lf 44531361882121) (lf 3506557) (lf 7748434241857140441124) (lf 44531361882121)) (node (lf 64325255864371) (lf 756690502795198492) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135043605) (lf 14966161416) (lf 64327135043605) (lf 64327135043605)) (node (lf 9150697582724241866934) (lf 1098971775351734280) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3959660571) (lf 819747502097350696) (lf 11409391658) (lf 3959660571)) (node (lf 11585104750433446215706) (lf 92365419610152) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1826911) (lf 1004393987374891044) (lf 1826911) (lf 1826911)) (node (lf 1153060609606779068) (lf 945837291111350284) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1319069) (lf 100066497462326) (lf 127557308317776) (lf 1319069)) (node (lf 98530627489893313900199942) (lf 963864884029325356) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15503777959) (lf 15570821224) (lf 15503777959) (lf 15503777959)) (node (lf 3293461) (lf 1098989367538040844) (lf 3293461) (lf 3293461)))) (node (node (node (lf 40133315338247) (lf 3424599) (lf 9002902902068126203924) (lf 40133315338247)) (node (lf 59926403964965) (lf 702640710196887568) (lf 8560181070686570725444) (lf 59926403964965)) (node (lf 62128917192783) (lf 102261024423994) (lf 62128917192783) (lf 62128917192783)) (node (lf 140753663492304) (lf 127550597431391) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 5570207763) (lf 774708755769425936) (lf 882795694166409252) (lf 5570207763)) (node (lf 64324987297813) (lf 774704904257503260) (lf 64324987297813) (lf 64324987297813)) (node (lf 2040023) (lf 101161445556236) (lf 2040023) (lf 2040023)) (node (lf 17249018101) (lf 1098976173398310920) (lf 17249018101) (lf 17249018101))) (node (node (lf 33537319477269) (lf 1116999921246863400) (lf 1098971775352274986) (lf 33537319477269)) (node (lf 4094124077) (lf 1116985074618269736) (lf 4094124077) (lf 4094124077)) (node (lf 942187) (lf 1004418176631062564) (lf 942187) (lf 942187)) (node (lf 2056431) (lf 1098968476816801804) (lf 2056431) (lf 2056431))) (node (node (lf 95119098552453) (lf 102265520914490) (lf 7674692309255023198258) (lf 95119098552453)) (node (lf 57729796874309) (lf 819750793317351470) (lf 57729796874309) (lf 57729796874309)) (node (lf 136905372803303) (lf 891817741928415288) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162407) (lf 6125057704176870785044) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1106053) (lf 3506487) (lf 9002758786880050085908) (lf 1106053)) (node (lf 6715398561535624495238) (lf 136352529055816) (lf 8560136028093227171896) (lf 6715398561535624495238)) (node (lf 5436432397) (lf 1116992771199516724) (lf 5436432397) (lf 5436432397)) (node (lf 16040943787) (lf 945863680263340100) (lf 16040943787) (lf 16040943787))) (node (node (lf 909820593553129611) (lf 3342691) (lf 747687705345048612) (lf 909820593553129611)) (node (lf 1360147563759845390) (lf 9150359758868735950864) (lf 8560226107782356140102) (lf 1360147563759845390)) (node (lf 1728595) (lf 1080977167783559246) (lf 1728595) (lf 1728595)) (node (lf 66528305913909) (lf 9932275720) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10182981059645553156114) (lf 1116982327450206224) (lf 93469628776486) (lf 10182981059645553156114)) (node (lf 9076653869361651925158) (lf 85768350105628) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 127550328922124) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980598971) (lf 1098986069003108360) (lf 16980598971) (lf 16980598971))) (node (node (lf 990895282853224596) (lf 1080971124496269356) (lf 115461338054716) (lf 990895282853224596)) (node (lf 1564855) (lf 819749693805723692) (lf 1564855) (lf 1564855)) (node (lf 7047258181) (lf 12819185706) (lf 7047258181) (lf 7047258181)) (node (lf 17249050873) (lf 1098976173398310924) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1409359877) (lf 3195205) (lf 9932996628) (lf 1409359877)) (node (lf 101716168335525) (lf 131954482479188) (lf 936849884811231288) (lf 101716168335525)) (node (lf 7315628045) (lf 113255335444532) (lf 7315628045) (lf 7315628045)) (node (lf 7584211023) (lf 1044943972181205062) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745239183) (lf 3309941) (lf 114360215797796) (lf 11745239183)) (node (lf 92487031319406406267060242) (lf 1116971880478736400) (lf 1044949470007853136) (lf 92487031319406406267060242)) (node (lf 1089988771729391762) (lf 122607894986760) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121147447) (lf 990882084149297160) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429642899) (lf 107212853477404) (lf 9002902911963730853926) (lf 14429642899)) (node (lf 136901614297257) (lf 8855211866882985787432) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510321693) (lf 1004410478975811604) (lf 6510321693) (lf 6510321693)) (node (lf 114852565098911132447113276) (lf 1098999263142838280) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1237135) (lf 13086818356) (lf 120959567364166) (lf 1237135)) (node (lf 1613893) (lf 837764094328520748) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 13154902084) (lf 7986815079) (lf 7986815079)) (node (lf 3260681) (lf 1044942872669356044) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2617319431) (lf 3457359) (lf 7748461254658811691028) (lf 2617319431)) (node (lf 129204361732267) (lf 131954482479200) (lf 8560226102284798001212) (lf 129204361732267)) (node (lf 8191291231262545068174) (lf 136347495694388) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856913489) (lf 990906273606893648) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10035389081661512728584) (lf 3441023) (lf 9002812838871671652388) (lf 10035389081661512728584)) (node (lf 29140480991253) (lf 8855193845887406506012) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761367) (lf 81370235961356) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950943288) (lf 13153894408) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10537361555) (lf 107213658587176) (lf 6936804527508742930474) (lf 10537361555)) (node (lf 103916399583387) (lf 819747495990444072) (lf 103916399583387) (lf 103916399583387)) (node (lf 778319) (lf 1004400584444756004) (lf 778319) (lf 778319)) (node (lf 1056887) (lf 1098959680723648524) (lf 1056887) (lf 1056887))) (node (node (lf 319523) (lf 100066497658934) (lf 127557442535506) (lf 319523)) (node (lf 118211393151111) (lf 1116987273641623596) (lf 118211393151111) (lf 118211393151111)) (node (lf 66527500755017) (lf 16376127604) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490077) (lf 114356457701388) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9740061023700435124228) (lf 3391835) (lf 936830093601931284) (lf 9740061023700435124228)) (node (lf 33538124849165) (lf 6346436645261274316816) (lf 8117477227315245695044) (lf 33538124849165)) (node (lf 7583965257) (lf 9298140900131284402234) (lf 7583965257) (lf 7583965257)) (node (lf 7986896979) (lf 134155384815724) (lf 7986896979) (lf 7986896979))) (node (node (lf 10134659219) (lf 819744752043212816) (lf 891802893421166628) (lf 10134659219)) (node (lf 1499191) (lf 783712100559470620) (lf 1499191) (lf 1499191)) (node (lf 51133398212635) (lf 107764957872140) (lf 51133398212635) (lf 51133398212635)) (node (lf 16712114361) (lf 936849882931986440) (lf 16712114361) (lf 16712114361))) (node (node (lf 51131384569869) (lf 878297596391964716) (lf 114361155321906) (lf 51131384569869)) (node (lf 68723570860085) (lf 8855364989270316662824) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990885) (lf 90167202013220) (lf 1990885) (lf 1990885)) (node (lf 2023647) (lf 882798990016725004) (lf 2023647) (lf 2023647))) (node (node (lf 1026915284316102818) (lf 1116999922454822970) (lf 7748524321546269409330) (lf 1026915284316102818)) (node (lf 12101532530700077023300) (lf 1116988373152989230) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 132506789388457) (lf 105015709368376) (lf 132506789388457) (lf 132506789388457)) (node (lf 3326247) (lf 6789140490831622602772) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597573) (lf 3277113) (lf 765693307761541140) (lf 1597573)) (node (lf 8486322024707295297670) (lf 981897979403911246) (lf 7674728341350577111096) (lf 8486322024707295297670)) (node (lf 7315628107) (lf 102260219002932) (lf 7315628107) (lf 7315628107)) (node (lf 1126030764498567338) (lf 1044942878508122180) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 24740957921293) (lf 3342697) (lf 6789167521225479897124) (lf 24740957921293)) (node (lf 131403384971407) (lf 79169669464080) (lf 7748569370736682729546) (lf 131403384971407)) (node (lf 63228026200147) (lf 981902372954128470) (lf 63228026200147) (lf 63228026200147)) (node (lf 112434528969722038816768052) (lf 882786895388639240) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10537312403) (lf 89620667072540) (lf 103365233573926) (lf 10537312403)) (node (lf 1515577) (lf 1134992876326617116) (lf 1515577) (lf 1515577)) (node (lf 68725987057755) (lf 14966161420) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250171) (lf 1098987168514752520) (lf 16846250171) (lf 16846250171))) (node (node (lf 221199) (lf 1135014320024813612) (lf 134153036005436) (lf 221199)) (node (lf 1441222253529727008) (lf 94563637559340) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 7315693605) (lf 882798991828877354) (lf 7315693605) (lf 7315693605)) (node (lf 3187075) (lf 936849882931986444) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483134469) (lf 3342661) (lf 7305712375291212873748) (lf 2483134469)) (node (lf 101166412513444) (lf 117658683703382) (lf 9003002001051137835064) (lf 101166412513444)) (node (lf 1695823) (lf 1135020364117164084) (lf 1695823) (lf 1695823)) (node (lf 16175194347) (lf 1099000917913403462) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222791) (lf 3424633) (lf 11006738468) (lf 11745222791)) (node (lf 837769598262853778) (lf 79171280338960) (lf 1044950569519480914) (lf 837769598262853778)) (node (lf 64327672045651) (lf 108858027065352) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130791) (lf 11140382728) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416376981) (lf 1134996726765027356) (lf 9003056034351061729318) (lf 12416376981)) (node (lf 1531963) (lf 783718699776720936) (lf 1531963) (lf 1531963)) (node (lf 68725718556701) (lf 945837291984273428) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067049149) (lf 738671705165299724) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1826959) (lf 119859854393396) (lf 114362765934666) (lf 1826959)) (node (lf 13222035588) (lf 927836086473392172) (lf 13222035588) (lf 13222035588)) (node (lf 16040927463) (lf 14966898758) (lf 16040927463) (lf 16040927463)) (node (lf 3293453) (lf 1044943972181000204) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4765048839) (lf 3277139) (lf 9002839851673342902292) (lf 4765048839)) (node (lf 6862972516324592599178) (lf 138551552344160) (lf 990895279363031100) (lf 6862972516324592599178)) (node (lf 1712209) (lf 9150422830154240180278) (lf 1712209) (lf 1712209)) (node (lf 13577380161132323209296) (lf 115455969452114) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 13959831694) (lf 107213658325027) (lf 8117396144929766834212) (lf 13959831694)) (node (lf 33538930286613) (lf 774704901304713244) (lf 33538930286613) (lf 33538930286613)) (node (lf 12618104422856248573974) (lf 122606552645644) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872528070710125199416) (lf 14093533192) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12550627475) (lf 963877533915988008) (lf 8560181056392919564330) (lf 12550627475)) (node (lf 138001260109979) (lf 837761894499958824) (lf 138001260109979) (lf 138001260109979)) (node (lf 12987084341976450695248) (lf 882810541331480612) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 974959) (lf 801730896981164044) (lf 974959) (lf 974959))) (node (node (lf 1368227) (lf 1116992774085738550) (lf 14764834908) (lf 1368227)) (node (lf 1035945575395639430) (lf 981879283209945132) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528037642313) (lf 1004410480989077554) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473695) (lf 115455969345548) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9740205152083120300038) (lf 3375457) (lf 990873289130475540) (lf 9740205152083120300038)) (node (lf 103915460059301) (lf 756683907872915472) (lf 8117504248913009967172) (lf 103915460059301)) (node (lf 7583965201) (lf 1080977167783411784) (lf 7583965201) (lf 7583965201)) (node (lf 16846332147) (lf 98312) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013723795) (lf 89619861930000) (lf 9002920925262728740900) (lf 12013723795)) (node (lf 65424633159703) (lf 927827290380206108) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608357357895706) (lf 108858027065356) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712016057) (lf 1098979471933243400) (lf 16712016057) (lf 16712016057))) (node (node (lf 103914386186389) (lf 837764099630121004) (lf 103366441533496) (lf 103914386186389)) (node (lf 4094009373) (lf 1134999473396285480) (lf 4094009373) (lf 4094009373)) (node (lf 1990887) (lf 14966636582) (lf 1990887) (lf 1990887)) (node (lf 9445859000902036996286) (lf 1098971775351734284) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1368103) (lf 113262784528456) (lf 8560199075189475590194) (lf 1368103)) (node (lf 7181393995) (lf 95663954657326) (lf 7181393995) (lf 7181393995)) (node (lf 9150666052579048063144) (lf 1004411581171810364) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3326251) (lf 7453223277486374420500) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 103364025614356) (lf 1204363)) (node (lf 57727112241189) (lf 1080977171206242382) (lf 9002893914660080746552) (lf 57727112241189)) (node (lf 7315529797) (lf 1116994970222805044) (lf 7315529797) (lf 7315529797)) (node (lf 7315742765) (lf 107759388057668) (lf 7315742765) (lf 7315742765))) (node (node (lf 80999653353768227677749252) (lf 3375473) (lf 8560054952304818077732) (lf 80999653353768227677749252)) (node (lf 1071961176664260750) (lf 1080943082922737680) (lf 8117513259410799607882) (lf 1071961176664260750)) (node (lf 102158438002440724053245970) (lf 14965374984) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135043461982863588) (lf 81371108376584) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3691175955) (lf 878304192388087836) (lf 127554489745446) (lf 3691175955)) (node (lf 3825655849) (lf 6715389554328785485864) (lf 3825655849) (lf 3825655849)) (node (lf 51133398294557) (lf 1004392886789505044) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329366109) (lf 1044949469739221000) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1319063) (lf 963877534318641198) (lf 115461874925636) (lf 1319063)) (node (lf 565315) (lf 1116987273641361452) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 1099000916034355242) (lf 16443580645) (lf 16443580645)) (node (lf 3293443) (lf 990895278289027084) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630814725) (lf 3342663) (lf 8560090972305744085012) (lf 4630814725)) (node (lf 127555698237606) (lf 119857706958938) (lf 7305793462074738245692) (lf 127555698237606)) (node (lf 114912858300615) (lf 136347495596084) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040943823) (lf 1004423676739420234) (lf 16040943823) (lf 16040943823))) (node (node (lf 1187857) (lf 3187075) (lf 7231925407792333471780) (lf 1187857)) (node (lf 8929061901273685835922) (lf 9298140877041540218896) (lf 1099005860212736104) (lf 8929061901273685835922)) (node (lf 64327135158293) (lf 115455096930312) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880247) (lf 882798990016725000) (lf 16577880247) (lf 16577880247))) (node (node (lf 1515669) (lf 878296496611885096) (lf 107763548586026) (lf 1515669)) (node (lf 67624059232299) (lf 927833887449972776) (lf 67624059232299) (lf 67624059232299)) (node (lf 14832844956) (lf 105013293449236) (lf 14832844956) (lf 14832844956)) (node (lf 139104664395965) (lf 828743699054886924) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6509830173) (lf 136352529055796) (lf 13556875338) (lf 6509830173)) (node (lf 1630279) (lf 1116987273641525292) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 14094426194) (lf 16040911047) (lf 16040911047)) (node (lf 3522833) (lf 945866977925742604) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355901063) (lf 3424597) (lf 9002857866071852417044) (lf 13355901063)) (node (lf 8633913991695749628042) (lf 1135043456478969976) (lf 1098981670956924988) (lf 8633913991695749628042)) (node (lf 5436465169) (lf 9150512902146787754038) (lf 5436465169) (lf 5436465169)) (node (lf 140753663541480) (lf 120959097733212) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1204243) (lf 734172510832263184) (lf 7674692301558441803812) (lf 1204243)) (node (lf 64325255864341) (lf 7600833263271384809500) (lf 64325255864341) (lf 64325255864341)) (node (lf 16577650887) (lf 1564684) (lf 16577650887) (lf 16577650887)) (node (lf 16712130793) (lf 16375513096) (lf 16712130793) (lf 16712130793))) (node (node (lf 1286173) (lf 1080956280485314600) (lf 936842188229836842) (lf 1286173)) (node (lf 9224227824150619963546) (lf 92364614467624) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12987084341976450596896) (lf 909817291058266148) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2105583) (lf 891802890870751244) (lf 2105583) (lf 2105583))) (node (node (lf 29140078370853) (lf 927843788759089210) (lf 16375513196) (lf 29140078370853)) (node (lf 40136939708425) (lf 1116987273641721900) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751488355205487820872) (lf 1099000916571226162) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3227941) (lf 1098999263142838284) (lf 3227941) (lf 3227941)))) (node (node (node (lf 5033271307) (lf 3490145) (lf 1098959680724369428) (lf 5033271307)) (node (lf 12617883818) (lf 774698304234946576) (lf 8560235113882099269700) (lf 12617883818)) (node (lf 62128917192721) (lf 117654187327560) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880243) (lf 111055640559624) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161436819) (lf 107212048072720) (lf 8117513238520078680100) (lf 14161436819)) (node (lf 11437512780695877238806) (lf 1134992876326256668) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 138003542139083) (lf 122609103093772) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615723) (lf 1044938474622779400) (lf 8389615723) (lf 8389615723))) (node (node (lf 121506840682645) (lf 927836092177694764) (lf 120958627840056) (lf 121506840682645)) (node (lf 139100906021037) (lf 1134999473396383784) (lf 139100906021037) (lf 139100906021037)) (node (lf 1925315) (lf 882796792805621798) (lf 1925315) (lf 1925315)) (node (lf 8658067553) (lf 13288128524) (lf 8658067553) (lf 8658067553))) (node (node (lf 100617059377319) (lf 119859854393416) (lf 8560235103986494619698) (lf 100617059377319)) (node (lf 129206509461643) (lf 95663954755630) (lf 129206509461643) (lf 129206509461643)) (node (lf 1117024664621449384) (lf 1099000917242314812) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3162419) (lf 8560027921910960783380) (lf 3162419) (lf 3162419)))))))
set_option maxRecDepth 524288 in
private def p31541 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ebe43d88b7917222da9d6c549037e14ac2ad53ab8b7a17da9d4c413085a3f1a3f5c5a90fd54ad683c9287097a4ad289ac75d0eca1d023f9c39f007a04443f983b2895f1a14257512d8f221d0a807d00f226a12f489653a79a8a396c25e8e22a74b469c81884bd23a512be07f84aea7471e4499393950b0d4e862a4878d0ab64cc41cc539f875618542c3435d871a0d729cec19d034e050a3fbc81d0fed4e6e0d281b302850ef602283bc83134e4c0e381a703114e6607a84b0a72f15442a984aaa72b17142e087768557074c1555393838e050a9c8c2751ea94e3e1d680f5095d4e36387835ca64f1e44993538b875a12ba9c4c5b100a2179403a9387912a1ec643a87b0a70b04a41895383875216ec1ea538183ae16f4108537f814a0a3a9bec56903fa1e94447435f871a0d7a9bdc38d0e1e0d7a9bcc15303154dde30a808d04b94dd63bd868d0e554dce0e480d885430e4415041f583aa169c0fa53719eda3dec1358f8aa6df163c2f24fc18c8a19042c34fa983a201f412444119f5210447d684131fb910467d48fc108223ec29b6c3eb0b1e0eca9b5c1d5045e0c4410b4fc1882e3ea67e28fc108523ea29b4d119044a468a9b3c38d0cee19ec1b0483590ea20d29b2c5a9008a07ca792c5a70d4122ce073803b05ce12fc97c8889a5ea04423e3c8750f8d1fe639f86a28fe720dc3e4c81d0f911fae02281f08f771eec26284b91e511eee79284bf1e5d1ea62e387a88d6304240b9411f88fe070c3c485490c62029419b887710fa232c45287d30ff223243dd88a326c60a3c06680cf0caa195c12185b3009e01f401686090b1609243fa87f310ea22cc3cf88890fd600342b481fd023e1ac40cd8759028a1bec1af53638c620294146536191862314450535f8efe07149aec37907314d6e31886250ca94d663c08396a6af15243c4847f0ab94d563f887daa6a703743e05351a66e1e3c3bb46f3875215542a983d88dc31b8437987768fff020c12340dd917e1ffa06bc0dd0342035a9a7c1d5008207ca873d0e70b36165c94650e7a1ce164c87450a9a152087488c534d81fe12ca7d5c033005a3eaa9a5c5a303e14d260aa815108054d1e40f934591961fe29a1cfeb043a40129a0c8790f9b23143e653378e161c242c3529da15e447410e8ed4a4f7183432441f183aa07c2109c1d704251ea60eb87a89f7b3ef493d933724d53ef67de841508263f3a7ded29d085a3ef299fc611080a100401087110b0d4cf60cb80cca6771c3429d8746a673052427b53378836104c7d553358c62195a228c55501761142956c53b07061d2293bd27724f610ac7e75277885210bc7d54fcb9f964ab42169276a66715240e2932d0aba4cc6413887f910221fa997c31f265b07141cd532b8e0e05341a25329871a1c5c993c6370eed4c962a8838d0e321dda1dcc04307714c8e34280ff0575063e33a85870d6e1a920c6c18d033a063a990c59103c54c7e2da805707954c76039931b8fba1eb646087aca63318f4331531785c609c40f2531580a201d2989c15f0a854c463878776a61f1e443a0530d84564792985c71f098a1a62984c1cd006e09cc0f25307869e06e244dc8b311354c1617193038e421a62980c6c5026a0c4297fc64b090d4bf601180110771078601c81d104ca16740f052fb897e039c08952f98b360b9c0f252f782264bd63f087c5913a1f12979c6d90dca1dda978c63b0cc54bbe31e82a0a5db168c0f752d18dbe1bc43bb466787564b42183c5bd04660c1c02e82148cc319843af8666a5a31854046840481df03c407781b888a3191c228429f87220a7a3a5c5550c8e11523a4c7490eb61d2a421c1db25a11fbe2aa84508f4b1e943f74839917e210a3cbc79710714b9641c88bf11210eee1d383ba8fe322fc3f84857825606e23cec79d10ad224e2d883c88f371e6c44948038f3a200a41dc79b10750ede1d383b6908b0e9c2d483b88f431e843fa47e991821fa21ddc5a507750a6e1c8829a8f431e844224f5da5ca3d742d08f628fcf22fc3f352eb874e0ee2400c80111661fca974c1d503e94b9e07a811aa5cb168c2d48faea5c721f4970c8a50f754b7e0e48186825b04c40968028a5bb049c0928028a5b71c340aa850aa5b3029406747a980c208523d3c63108e61e242a580a50386157443b887d0f521e9c43687bb114613dc066841b0ca91aa607982ba8d471aa42b786a296ab0c9c18c832516a94b5e7b68273228d424e7aa90b704da424a96ac1d70526095a969c2731f192ec61b8836517622ecc2898baea5a303cc33d82baa44f05440aa8406a42b4b44913842d24294b4620d8415243948de0d081a90315479e91b82e321ad3e8e8f38fa30856495a8f3c42d08523e7a8f2c1cd03c1478e0eb85770566085a85dd0bb25a2479286fd1e321be0b0416a90c4a1bf479c16190dea5a34b4487282c323d142ee85d82d905820b5486752cfa59e0b6416a90b8a5a30b1c16e90bca59b429c168916aa3cb4b3485dd1e5059a0b8c85d51e5a1ba0b248f252cfa14a0b8c8c252cda1a247841689210a59748245598aad990611d45564ab388da11c422c8ab2a41311bc239845d18e9478e8f190d505924822964c05900ba06e2963d2c7259200b40188f36a5934b1c74480371ce14b1e0178035007639ca962c27504d63db2961c26b04e2424a960c1c5072d) (ReplayFast.packedGroup 6 0x5d2a28c5bd0425513e0aa850ca89b18bc21d544b80da033aa24c5c707ad03560d480d4a88f21044635417a82e1952a22c15d0e321432a21c52d0aad51060de9438a87f50c4a1ec82710fe157aa1dc1bf0a5e50aaa1cc78b073150de3de8826a86b313c61581c528671e341cc882710fe11b42af54318f1a0e62a17c55d10fe1ff2a16c0af281d50ae3c6839928534cc42ae5427814e10eaa12c59f0bf5508e4518656a843107c7be534182ea4d042ae541f8c5e50761e0843ca83720a445454198f2a20b2a0bd4130abd505641580cf17de0284053824b053e191c61a541390fe229aa08c0af0496503e31e829ea81b191c14f540b8c6a0a3aa04c5a10769501e3ce8832a6c34d843965405915a223aa01c8ad10f1500697180cea7ff089485a53fd904e4fee43f93c4a7f31fdc3eb53db80824eee2d181f2a75b460c8bc842d1ef14e8e0aa8c48a7231e7c3ea5389833622323dfc0cd0caa1efc45453858c76114a9b6c59927a922e638088b8a6d718ec332535b8976408299fce89097e3ad299cce771dba09b475e532f9f12476c1369144a64f18f414e532181fe1a1415e530b801e006c08d53058e56164c396411f871a047a97cc1d727450a661c88298a5b34dac10947a78a2a1e9a93bc6ad27593f2e1c7938491ab0f949c448d38efa4d6a468c5932615233e2cd9304919b49dc7e548cb871a4f6a0adc55102b523162a593ba918700cc9b648c18e164c9a45fc271272122ce0e688b28fff182c3ff48b98a964ce2449c3a11125229601d92f89103073499048758f1a4cba439c3ab267d0aa60e982a884930744124424783a2091a1fdc3a307f520ae0e092d88abb15242ae43c587420f121e5c3a1079507f60e781fc83f7073c0fd41e3839a078a0f2c1cd03c90abe0e982ae855b074c156449f874a127a1e3c3a1078d0f261d083c8879b0e841e6449b874a126a251c3a5094512761d2849c89ef152c27b443b8a9e10ea414c82b1051204641588108f7f20ac3df419b9102066a430c88110c11f3e44087ce90a322044284841910221ca3dec8810f7920764408840801b207400647e5903a1f923d9c81d0f65048e43a81228f3f21d43cf47b790ea1eda42cc87510b1228e45288a2909f2294427485f9172217a404c8b91011219e45c8866915b2314461486f918a21ba42ec8c510b9211e46288469037231440d4807918a201a443c8cb110d1e8e46587a290db232c43648639196218a424c8cb1091206646588189017232c405489d913a22b240bc89d102d205646088148fb322fc3ec4795917e1e52429c8bf10a51d664688758919323543ac488f919a1d62446c8d30eb1222e4678758910f23243ac4569911615a2442c8870ad11f6644285688faf223c2b447d5911a15a20cdc7d903351f4e3eb819a8f971f540cd47a38fa6066a091c7cb024500363d1800c8f3f1e7c00647998f3200323cac79500194c5e0e68593262d13d62a584f489ab153426a44d78a9a135a21ec54f087912861d284a08ab715242ad45578a92155a2acc5490ab14f160e293c4a76f0e349db43bd874e0ef29cfc1d9273d4e361c6938ca7330eb49cc535783864d5a996c78d26594d261d59348a69b1a149a653098b2e4c22976c1d525d94c7e1d0931e87730e9c1dc52ef87224bba9fbc5a125d54b6e29d92daa7eb010c1db429d87220a72151c391054507ce0ea81f283db07540f641ef83aa07ba22ac55508a9095e0ec825684b7076412d425983b20962283c5510a0d0ed61d383b488130eac20444038756100a200c3ab08011aa60ed86a8889f1554227444d8aaa1132229c55508a50c3e1c7830e86270e3c1894315871e0c52255c3ad09550d861c6836086b70e341ad4359871a0d6210ac1d7042908460eb8210842f075c10b425d83b2097296ac08525a90ade0ed82b68577076c15d44b3875a12ca256c3ad0959083e0eb820e87af0ea41eb44e58aa61392188c38f06210afe0ed82be8573076c15c42bd83b60af212fc1d904bd0f661d483d887ab0ea41ea43d187520f421e9c3a907a510161d58404880f0eac20344b1875a12c2287c5510a1d142e2a8850a8a131544284450d8aa21432913c3ab244d4f361d493cca78f0cc49e35397875a4e5a9bbc1d926ed4fce2d3934ea6cb07549b2532383b64c8a980c38f26010c1e0eb8306a7e3010c1dd53ef8b3e1a829f6c63d0cc94fae06d805904254fa629493a0a7cf05dc0dc53e5807a0eca9f1c0e70fe54f862bb86a090d72204435480d917220329efc05903714f7631e865ea7b7092c1ac53d982a606129ebc20f0422003c2b581f2a7ab1a5c9e9c3b3106a22ba807c0e50fe5401e803900ea7a31f1c45753cf8b8a16f437c42998eee0a640dc53cd80c2171c1ec53cb816e02cc01443b3873e0eca9e4c579003a084a9e3c38f0d7604a418853c58a921e342ad512ba05646440b48f86a0130da49e044af875a12ba803d0072012131c8955007897e12ec80353c386ee4f0629593a0a77f0e4405792eea77b15ac0f8527f898e12fc93f415b82b602ac0dc53ad8f0a15349dd849110da21bc46588c510ee21942ad819109a91f463c2852b275a06fc441817310561f429d0c1c527414eee0a68707092213d29dcc1cb02854ede387835a8abf15242af53b58aa613a29d9c5bd0bf54ec631c86370b0d0c361c781290619)) (q (ReplayFast.packedGroup 6 0x26fea4483b28f7f18bc05387be937b303c5cf809b1f05227e550889f15f9232e31194ae913f313c6079457231a26fc4de889f17de232c60f836b18aa52b462994bd181e47149ab853b10ee31244368707029a51fc27b8c3507e2114244fc78d181e3e0c0e09457014a227c6298b4b0f22198c13f862d0ece090c3a3828d0a2250ba5a5cc0f03821e34a2b918d18aa0dac60f81530a5a1574999887d25c25054a7294c3169608b41138119238e4eec85754c3981e515ca6154e5a8ae538e0e38184a9873e0c8e48283085a079c0f492eb233952b63c8931895fb2a846078afd01323e0a9afc12b09c9303e62781c5181e313ca568b9f29862bf49af94e1815e4e8aa6cc20b286b0ac401453a38392034a9afd457173e303c9d18c4f29862bf4a1a837918aa0d9c60f815326f6090c3c8878d090230d45f7863501520a343fe935f10fe1572a61c52f06ee50aaa56cc0f2746313c3c694d915fa530c2ae942b10ee4d1442494ad28ea2fbaa6fc283299b168c2fd54ad981e07249d18481186a515c05494d1298e533462482430a76055462a836b295a307aa6ccc0f2746313ca2b878d090230d4297855d285621dc1bd8369268a212462a8c1f28222fbc05494d1298e3124121815d26f552ce125937aa747313c0e28c0f18a6313ca6c8afd03921e24a598b9f0c4e4e8c32a862f186a02c406953a3981e0724453887f27461572a59cc0f18a6313ca6c8afd03924e8ca598bef29bb02bc06954d7829e054401454b3981e535ca5953a3a8ae4e8aa59c6310f12157443b9345296553663c4852f0aba50ac43b836906ee4d1460f8b9f28ae53645f7824b04fd536660786312966535e050946ca967515ca59828ca747144428a93a28fa74b843e954cda8ae4de40c58c1f028a055462494d128fe212e437884aa98b054c9bd535fa8ae14b428a935f18a9530631880a510ee21f49a292e111464d8ca6080cca9471d743b287469197528c0d088caa9571e041bc9498987f1e041b594649857212421d48cb82a6232c12594a3030a03cc13c80412795303ea558c4f091a30fc6158c0ea6bf4cec6244c0f95422e7ca2b878d0382338466f8f7b26be0d9c62a8c1f0f22054c387938d054a5314288855d10f621f440692e1019a52a4050819917de4bbc31e81f70eee1aac18582ff181d530ea2b852d0a2a31546248791267530ae61f8c4f28ae52ac246878d154207047bd94c50a2230ac2ae8bef10fa53349708c55019a1e4405093dd05064bbc2d18231276530fe5508c3f29855186122913ca6bf1e349af4c3fa8ae52ac2468c4f1542070461f8bef0c7a535c0c6923728c24bbc60f94d918aa1e443a482830cbe536e11893f2a9b314b41b59190a9af18f462794570f1a14442ae942b10ee21b4a668c550f2214ec624827f0506197c12585a3183e0ef4383814d09ee106ca6ac41523495336a2b871d06d6307c0a9824b06be1c6429e4c3f891a52aca2b89bf137a30ac0c68c3f18aa1e443a4874705064fcc2d38767266e17a432f4c3fa8ae52ac6158c4f0a5a46441b58c1f038e4de2615caa1014a313ca2b94ab091a1e340e089bf137a14442ae933310ee21f49a2884925c2033ca668c550f2214ec61f8c4904fe0a0ca688243186a0a2c2aa863b0442197c6158b4b0bd2168c1d89337077a44b46d784e90d4a534e35e8776a99b2a840e080a5189e52ac246878d0a22157443e92e1019e21dc9a2933328560dac60f8153299953461f994cf8c6a10eaa66c38d062e515c4df89bd04fe0a0c1218253298e0a2c1468c3503ee08843168555169607a411f865b0bd2161ca65c71306ba532633f8776a98f18d414654c5a97a3e1aa61c09b173d53061368654a97f0104974535fa87a4d7aa5ec527187d52ee2f2879b0fb952e69138454a947054ca5154b7a96e10ac20c919aa96f468420a91baa96b1c5c1af489f8f1218c4a5a8b9f296e195444f88a9268a20a49b18269286152de13a826d28624d1c9b154b58f12515ca5a855ea7474e8c0c554b590ee4d149b194b3848609faa58c7950fb60792a57c0a50c621efaa55cafd189e14bc5508099037612343c6855d10fa4b84a548bef0c7a52aaa56c71906bd52ae0dd878d0aba21f497094a917de50ac066837706d202845cf9461183d52a605280cca94f01040a154a584961d6c3af835f0352518299ac87d11464b8443b9345014a18c499a937f044a033aa51c24b28c21d9c1af54a1838a1e342af48578aa6215aa4fc781293b0e64396949b915a2082a4cc1c101365192a4bc5cb27b9525608c81170051524e43384d6a92314b4a3bc1c528ed521604b9484a91f0a6c150864104b952363e688790ab1522e0f194898fca20daa43d2e30abd52160528245019a4d8c9a287b8a907072ca369481835e050aa3fc70707e613daa3ec12d062551ee18b8142a8f302a421e547786c650aaa3ac0af28d951ce38c850ea8e31514286546f87821acc09084d6a8db072c069546b82520c42a13c62f284d51a62b782baa8cf0294a32c399286e033215ac7130569518e05680da856b055c15a8360a8bf18c4a2f546184960a7aa2fd44128361952a23c6230efa14e40a4870107e61cb4a2384f69ee709cc7b9545d829a1c1c1a35457a8ae313ca2dc36328b31e340e2943ea8af313ca2ac46d1855514e0a684f6a6e702bc9b9533da67a) (ReplayFast.packedGroup 6 0x1249c082192af6331267ac57d04bd33be37585f4998b078c3f187b1195201d41ef8db4996b0e3c1c89381046636920f0c38f07224e0411995648363562c6ba81e1036233d41178da48363075c1c7839127ae36bc662957b1b6a36bc6ab8cef043206c40f481b50346034c66f80510b6200ccabd8cb51c624dbc2f186c90d9a192c03a87ab0f2e0f2421b845d085a105473284891ca539961c783910d4a15dc2be821700325622718c033090e225267ac1d7071e0e449eb41b199de36bcabd8cb5036233d4654821900664c546da4cf5871e0e44107800f071e0e449de8210996b0f741f58cb483631ecc44b8cf503613876a5392e89a33003c9744cf5aaf60e3c1c8856b0b4e084410c822f1b4a33d42168e6b1c3a38c267accf51a32387636695548363387411792e90362068ca534e1d871e0e441078e17801e07c26b5c38d071e0e4412c957504ad355e6ab8e170b2a39926abc58b0b1e38720f0d58b03c235ac2c8858f1aad35ae70b859d1ad50786ac581e11ae9563e32585e2ab0713e42554e45898e403a704c6cd113d366e01d82272a5d36562be86a0956701f455949bf937e078a6b6c38d071e0e4410782110036560a686cda1071a0e3c1c88cfb85720adc2bb801b042d07860f08cef9c2e39942168d0c83c307846d78cc5998a334e2168cde83c307841158cd283c30784abd8db483c30784669cd571ada10b46694cdb8aea085a243c0512b1d07862d883e500a255ec3ba81b50062078470e8cdb2b221f6c3f187dd1b2a1e5c3d8879b2b2e224c03985e308aa02fc325846b090e382266dd1e504e633ba0f0c03119f607842168d9b23ca099c66d4d9b87ca014498d41e180620f940288d9b263607846894cfb99f6565c72284151a25565e1c683912b2b1854046825e99f710b42099595011a33eaacac38d0722097c30a8db8ab2720dc3d98074ab230144133931b23c9563e3d88074aafb55f424f558d80620b44440558b9aea0ed41c8838f0ad6085c00783b6ab131014722558780264baaac2c5750809560e2bb82beab031e7441e54bb8b2252ec44047a7829a1c1c3d3531ba63601d2abfc83b0f31556e07282cf2ab54bfe05f92feaafb21643f14ab38f3e1f8a553caa7156631d422f8aaaaaf70e3c1c895798b8e018410b557780760b6caad55758aea006410b557389b20f5aab8c43f0ccd0f162d883c4aadf16941da556d8022097aab5c38d071e03fc34282beaad3010c9fb48018006001412488010559211624080da900b011442243238cda039440283232acf04449e88696a8f706c40d1947aaacb06c40d18142aac719ec15c556186d23082aa5d54b03c5557e2cf86a4aabb2bcc1b58afeaab7044497a8880aab30f942d883cb80a20f2aaabc03b2a9955561ee85b126dd554e26c938eaaa31364aa7c5bb07ad553644481e2aa971a5caa4c89d0fc1201615588052a8f1f1c0885545802607caaa1c66d0d2d550633c9398aa7f18c432a538589024e12a9ec37526b154ee3818886aa730dd41b58c12aa6f1e2ca32c1c128c954d62bb83d5094d53260ec81d70539129e25384e4a4631e4c2f9865ea1ab1a0ca64472d8e061cb2826d04d24620b9c86a54bd80524f2ca5e55338f2a1f0408854cf8152533aa76c75d0eda197a434c1c3014e53b42af4863814e21a4431884f10ee10f43a89520aa6300c4113859b05ba54be03a952da636078aa95c15d0e32142a464c77f119154a605580ad005150dea1b839aa6f70dfc9bd55278d860c5294cc51507e6116c94c55258f1a5482a91c1c308d226f2a90c1c308f6157aa8fc7e50fad46c68d883df2345547611390b4aa3716741d955199d96460411590a4aa2f3e2413990b4aa2b3de413990a4aa274ddc0ec850f0112056412e857f0051544609a84e4aa1f1ab4368550d829e061207ec0fd01f206e258ac52d0a5e145458a550b83164de40a8825c962314b42978527162154261c681530371541e0a9835eaa0b1d6c3314c8d991a11a455c55038c8e02ec2295501a14e3dec132913ca9970484a65545d86ce0914a2e54c587025312a18c1c528612a9e22d847508da2a9aa7fc15327192a9618c8aa4a6c719ec35248cb83824d8c3c59345103e0e6a28fc1490a3e1ac21a3c707068d17fe0dd877d0132232a2fec5fd0ad617fa99ec1bb0f7a1f3c99e52e3a5c60332a59c15329651efe3c481c30f7d53f605b820b05411f4e3e980cca90f070ca4380cea9f7013c0fe54c38c8e530aa7cc29b035e0c52a7bc61304b953d6246918ca9e71c0439654f1a66a047aa77c2d11dbd53b621d94eb909e21f2a74c2a72655500e07982b69193156ca01872a9023204446454e7a7960a82a72c3ad07561422a61c0bb05410d1e122936329860d1aa65c6b305f5524e2289377281941e6348810920f12136a49884ca9131d743af9488a987206c3fd54bd849a0a7aa57c1a90a1952260ff82a1035e0c4aa2ac1f906364452a06c0bb2819313e3cf87f4913f313ca2a889ea8af0e34a655435a806156aa17c05f09c2170c1eb542b82aa06e2607c1c52855227e44f8c0f01ad50562b6857d0d493ae62d381ee9d5b07b40f7801118ab15b412d4c538df60d7a624c251286930d6385825c983f3c7c756821f1d712fbe0e3818a973f21bc43c4b4b87322bf60ba8aa18f9e209a4dec0a70199227e550889f1379))) (q (q (ReplayFast.packedGroup 6 0x4bec34c88d102be1c742a28eae8f4b1284275840708363aaa30ec66b01ce0e940e682e70f4a3a1430e849f0942133c27583d7080e39f473f85b10c0e13b42b48e81113a1f1434c92fb0f831c74989461d85ce073442d879d10a61f944558881114a1a6434b85d10c3a15a23d2c2e7039a1e9442d87c90fca4bec04e88a48f4b22cc17381cd0cd6039c1d2849f0942133c27583d7080e3c5478c85b109da3cb41fb85690f8a555429f409581ce15bc2c4856b0f821e943f4866b01ce16242b583a5216e1fd40e982d30fae1f1c42c92fb02be05ac7ac8051012a1e7a3fac4270ada43143fa88551076106c8618405087e10dc86088af8b620f9402883c88feb128427584070836430a3ebc8af1ea11e962c4856b1d621e9410c822d044a1f5c86d8f01211d1f5e33580e70ade15b42c4856b112e51a415e8225045a1f5c3fa489785ca4c0c0b488af0f8e4bea3fac8970fea216424f84a1099e13ac1eb84071d8d225e80583012a311f5e1f2805108361f5c203840509d610dc250958111251f5e869830121111e962b585891d6219ac073856f0ada0e947a982e505be0aec15e87a5107e216c44b849f0942133c27583d7080e3b1c2d883e500a20f242f189f907e61f5c30c90f49d8f3b1c87747a5866e0bbc3fb87a51d3a402c18090db21a23d6c1a49096a0170cdc8478f5b210e0d248404f5b8c1209b47d44f59893e128426784eb07ae14fc8764f5381ce551c2c48f518cd6039c34b86c9201619ac0738f2fa02a127a763c41b21d53ac607387e985ce3b1a3e0c66b01ce0e943e087e91d623b1e115954c9d630e9433587e91d623b1a780c30104293b1e33580e710b6127c26783d71ebe0f946124eb1874a19ac3f480e72b113a762d994fa8fd30b9c17282df05760af47b28f5b1eb20bbc18083491ea23d4c0e785b3044a013c304937c8f831f0416982e71ead1f063e0822b1ea91f0633580e702221f043e187c510a61eb43f0849f1102133c1eb8e311ebd00362b785890056004c0068f671d0e08ac3f4955b1f1d22262d883e50bc91fa60738f67045655dc7ce8fe5093a55323ccc3ed0ca6178a24ec22b05c20aec15e8fa505de0c041a48f6b1eee16cc027826703fa56ac8f2400d81ce15bc2c4802b00260e94006910d1e6a07341159577247a1274902888905c20aec15e925f05de0c041a4913922ce16cc027807d03fa1fa43cc4889aa9a443224ec22b0056556a006c56f0ada162401580130022003475a809326121f6c429849d1dce5684275840708363c6a24ec0e71d6a4c243f187c7022605ac79781691e0209cc0af8b97057a0dfc2a2409384e60b3c1708ee71e02024c15e8ebb066e0d2410f95b91d8d024e16d82bb06023bda006c42701ce15bc2b685890ad600ac00883a5012643f420d90f7080a56c421b90f10b620f9402883c913f220fc3e4800d012a0432049c0e70056004c008800f039a09cc11591e52aee1f6c3f188530f62222416782e10126013c0288eb107ae133c24e84eb080e106c74e4eb1a44a47cc627912e9d3b48a48fc9131189f0c0415d409390a61f9c3cb802b0026004400783a50f2a01f403f8c4f05760af4177809307ca3a741eb84cf093e12742b284eb03fa101c898830124513a768ad83492495024e0498072989f004400791f9080e10142758437093a133c1eb91f315670f9444943f98ade16240158013074a3a7407383f9257e442c7f18f3304e6313c0e6802b00260b3c17082db2b66480c92e923b06020af489b8349043a013c8b28ab323c9313e073802b2b690fe6073856d0ad600ac0098011001e0fe48848f311fc20b9c805866b01ce00ac008800f093e128426784eb07ae101c94a92a500a201fc75843f98cd6039c2b7856d0ad6313c7ae8e8305ce414c7589075094213ac20383f91f8541d6173900aa0a7039c0288fb707ae133c805849e9d630b9c0e680e7074a54ca627c0e7074a22cc758905305a60b9416f90cb21c6436415d82bd06020cdc1a4908d213e073c027860904da01f46278fa8a0a722cc3359052a0b7181c9c8505381ce106c879840709d61284805d58910b522ce13988b29d3b41ec83e8fff1d3a3d2c335900b26121f8444e869720ea1b2480ac4cf09d1402e13982d105c60b74adb903f20b6414c15e8301066e0d248059015043a56e630491e526aa3ea283ac66b26121f6c3f08853113a126c34c84eb0e3a1c7c29e9074ab6f0b4415d903eab6b222498455b3859e0aec90155118d8a5442ad8c56d0ad610fc1ea8019080956be01f81e4ab4f03b416482ad2b4e0792ad6d5a703c556ae3f487dcab53166c33681e30556569e06e87daab4b1bbc3fc55a382be042a5a5c1bd1695568607686730941567e5c8836915ad002e00582acab3b1f8c3e3810aab371bbc35255998736564641488bcab171e1c1cd55898f920442aa3d547115d30fe0e08c3eaaeb1594155555582be4beaa53c3eb0fe54ef633185fca6df0e341c79562a60712fc33593029cd70e341c794029ccb09cc8f24e5387da16c402885e300e611ac1e44e3187ca4c526bac5b10ca60f842f14d5780e634369c385e290030ce44004cc58b62178a65ac679271506c62cf92ea809335d41c783912b1606c49c08231196a36bc024803f0066328a024c38f07224e041188d4b00920b0c68640498b3a0e3c1c885bd042e) (ReplayFast.packedGroup 6 0x101c20284ff087e11042758f17094616c426984d1099e1f6427486030c0a1b24085815f02ca05842a2878f0eee1b8c77b82290bca17841e186510f2a223403d819a800f003c00880130056025425c84bf23ba039c2b685890ad6074c7f28f671fbe08ac30c91e50fb61f8c3ee879710a61ec43cd83c91f760f541eb8437099e187400384a309d614f429f849d87060a0a003c4bf0b1212e47ef822b23ca1f6c3cb87e30f621f743cd83c91f761f7c44d87c71072039c2b785670aca125c33987991f1e3f44ad88fc707f6001c24e810b00de057c05f8545091a1c74325862a8c3b123c25f858909723d9c115856d0c3247943ed87970fc61ec43ee879b07923eec2b583d5107215bc30e85670aca125c3398f8f0f323f44326849d85b612747ce464d886e15b4ad88fc707f6020c7bb825d06aa0d4c2878b9a8c3b3f7c115861923ca1f6c3cb87e30f621f743cd83c91f760f5c26787c710a6039c25184eb0c9a3e3c30e853f1f4a057c170810a8c9b073407382cf0c990f2672983c91fa1193642980dd0fe20e9415682ab066e0bbc12e8f770c121f642d885b31f763dac1eb8217099e0a1425187ff09d6101c7e3461981ce098413382711eee3e9412e8337069218647c741d3801e0044009802b012a12fc0e990b889e7192c24141d3801e0044009802b012a074c27946198ce60b3cad682ac89e712fc8ef41d3801e0044009802b012a12fc8ee822b0b1209cc8f287db0fc61e5c3e387b10f6e074a276c62b0ca2193444641d3897e12e42b681d3080a10dc45784ed084e13cc084806f000e027a279c56d080a472c07395b10886110494984f328da1232279c65f0f22568c2a244ed89da56c48da44ed818e472a0e9c41b2381025681680951d1d03b60a0813b037102562b7856d0b1215ac79d80ed012a15b42c48feb03a6409224cc53d02aa15121fcc53d0a8a0fd60aa850e87930f9402888af00e610dc05f848483a71014115827323ca1f6c3cb8437115e408c213843f204d025683f900120d619ac1158095080e10143ed87e309d610dc3cb88530f6222bc83283d7087e133c83784a307da031c004807281db0e9403f841b20fe400433581cd012a1f6c42981d30ac6182c80b83c9208203b43ca805120ca0f5c26783f709450f2683f9001012a1f743cd87e1113a1f6c3f384b720ee08ac33583c91d3a0bbc15d43c9a0fe0f241158d431a7e40341fc83f5111217942f0906507da192c1ea83d720de1384223853d091a15140e4942a87eb0fd480643f9a0fe1c7434a83f58d9a1fa21e4c2e3057a0d2482e41d3812a1f8444e87e30f6e1f6c41c80dd096e41dc0e6866b1a8201fc1d287d90b5e16b42d885b320ca0f5421b83fb09d6126427984f10f2a0134025853d0a7e1c740af81d32082187482e82e304de1a5404f81c10f0e4e220e9c2d105561a5436686cb10220bf204ac22b0c325634820400d8ade15b42c4856b0056004c008800f074a0fe4006809503a63d3479b8f4f039a19ac1e487db0fc21e5c429889d119e3d041fa8f450c0e1f642d88f4307ae133c3fa849b1e7a13ac276861d1e910fd6203840509d610dc24d88af099e0f5c7a143c9845615bc2c493172b1a47947a08f3d04ce0f2479c41d38ade15b42c4856b074a074c83f90010cd6073411587a520ca0f9402883f50f561f6c039809b23c90fd62d887970fb222bc1fa8437080a41aa3d2c22b0cd60f5c26787f5208218643eb87db20d6214c3d284068feb08ac33580ed2afa56323ebc22b039a19ac1d286190fb61f84429889d09360fdc20c84eb0fb241dc2d9900d0fae0b743f4c2bb060241523ebc6990e3a14f230cd1e504de099482e901707930d2415e41d38ade15b42c4856b084e074c1e490031ff218647fa95b108363fda30cc66b074a16c41f289f908363fdc203840509d610dc457883d107622743ce88850936186c26786930d9213a21e4c427045609cc8f287db0f2e0f24838841b20da101421f8437115e419a1e4c22b04e647943ee879b0fb607341d2866b0792106c30c866b045609cc8f287e1113a233c3ed885320b2418c1eb84cf093613ac21790690c3b14f429f838105790f26335822b04e647943f0889d0fb6214c3cb8407080a13ac21b84a10936002426783d7156613a4364869705ba0aec198904883a715b42c481d30fb60f241158e648793109c7fc8fed08363fdc2038405087e13ac21b8ff52b4216c41f2805110aa20ec1e441d38ada15ac1d288530c3a400c7f6866b03a603b4ad0849f09d6133c20383d71fee3fd403f80510f291876429856d0c3a410cad0841b09d6101c836461d84e6162411591e50fba1e6c0e68427074a19ac30e82d120761f5c81b86198b620f943ec86190bc51f5ead8841b207118763358273045647943f0889d10a61a6434b871d0e3e1b2430e903d09d214f426787a589d6126a30ec85301da3cba04ac56f0ada0e9474f8e891d4239c4335809526121f6c3f087f110a622744678e950c3a3a44ad084eb080e106c74c461d857a0cdc1a48f5b1d1902560e6856f0b120b4417182dd1d223a5474982bb057a0c0419b83491d163a342d9860927f23d6a006c56f0ada16242b5802b0026004400780e7001a19ac04a861d1d6639cc44b8ea90f4a216c42987c90fee22ac3eb82d31d4e0af419b83491eb63a8a3ebceb30cd6)) (q (ReplayFast.packedGroup 6 0x14942a08d888f6b154c2aa8d908b9b16c42d98d87027e3c6c37783bd1b020fac01985af0ac215942b185470f4a1a8c6bd871d097a039c1d9882d106e20c442987c90f66226c24f84a1021a05243268219045617343da85a703de09843158e348c9b01e403a81bb009a012c3e584d6877b0be42d885b3111626fc5a28eab0b4a193416d83bd0f692d1617c85cb05be12ca445c5cb113216ac65c82f90b6216cc5a28eab0dde1694352867b1bb20b3c4454b4585f216c42d982e711172d143da42f98b6216cc2e58d87194e22642d885b311163aac17c8d810ac2154c2a8802f1b061ed42e987e30f8e377474c8d7a9bbb039c25f81109b0716cc2d88d8705f236042d58cb9168b1b2c6c1488b9c36361a365c22f26c9174e11581e285f316c42d9864d05f2131c25e8eab0f4a35ea17cc64d0b6216cc2b085530aaa174c17c93cd201e35e44fc93e31af50be6326803d0ac2361c2d885b305f23aac37785d3076620dc3f2882d01ba15942d58d830d96403c6ec867b0576227c00d85d1042a078c11787b48d970bbc1808dd901ca0aaa2e9c5b10b66174a17cc5b10b660be42e9c3eb194d0be6326803d0ba61ed42d885b31b0e16bc2d685610aca16ac2a9855527aa1b2c2e882f907a2360a17cc03d076620cc44e8699062e154c2a38555279a08bc5a2888b101a403c6ec82f906022cea5a2c22f0aa21c045a245d38ac215942e993d507661744a4545d38ac215942e785d32a953676aa481e29b331eb43e14d919bb24f346bc4d879a7a19326bdc5530aaa361c9e68e288c9b16cc2d885cb0072193269ec103273534d608184b29973154c2aa83d0994f154c2aa8cb9279a329a4dfc5530aaa37a49e68d7a8c9b154c2aa864c919f00fc4df4899827e027a3dac5530aaa3cba3ccc7b3107d1806027952e896700e4670409f99a200e63cc8039013e33e42168d2e813f344401c879919f212cc3dd858b1ce215442aa842d1b32360470881d100fa09b430483a51c0e109c3da88991c1a14f429f8cb30e3a057c016862b25fe027a259ccf91a6900e63cc8d110072163c67c8e20807334443cc8d431a7a35c42598e591ce236744678e350aa2155420086010ada33e471080391b2220b41d9842b0976398c7378d751d1136460e88ddd04c252fa69ec7991a22364470a8d431c6a34f42598e589c6b154c2aa85b30b623cd269ece351ce234f42c881cd0aa215546ee8601080138d67388d3d006e1f6c79c8cc69bbb0e943f887d91f5219cc33583371bba3b1473748cf919e38d41f28cc69c2b34943cc85510aaa10042b6842d077236ca703c6090fe21f647ad86730cd60cdc6eb8ec51c4536463cc8e711b2134f613982651b3934d6216842f1c291e6669e8d351c0e392471687690ec239fc3a187991e7938b62a88f409c0f106c7038e2c9b7736ec20d8dcc9e87057c29f4f41830614fa703cd750f3210b470341fb8b66013c11281fa9e7b10547104f398b224c3279ace35279a362a6bac1830aa235d2797c5b30b62351e6a393cd1ab93cb60e2878d27fa0e6a71fc3dd076534d669a841b1a8534f671f8d3c9e37154c2aa85b30b6234849e68d309c7f38fc7164f1990a210ea78bc469014e521a6c0c5530aaa16cc2d88d81279a380a755c5530aaa36349e68e369c5b1d843b78eaa9b13154c2aa85b30b6236249e68e2c9c7f34f49f88e3f1e2e105470a4f17883238fa763d4130ca938fe71f842b1c0d34f669e84191a693b1633d8ebb81e60af2758c59d2b5d1e660d281ad0aa24fc43cc4e698cd6225c97d4e438ee61d842aa865f09051bce2569397003615dc3794d3fa75e1b523e5c8670f9534466888e431a7e39a2755c13f0df24ed274fc5510aa63a6625693971d2b15bcac34e93a7e23a369cd8e1b8dde4ed2259c5530aa215542018401003e15f42594d119c363442745c36107113a2613f88109cff154429e4e718aa2155404686150811394e33d82bc9c3739a42168cf91c3535d639f85409a7f106c6884cf98aa2155420184010022332e2b692ea999322dc36a4ab386920e1a4fcc5530aa219ba467c5530aa215541e883d30aea006420448b386920e1244bd3d10d31216605494c6902301040fa47ff8ed21d840c193f10e851f5e3eb839a8feb1e2423f93570fd3504c32b47d7a8462092395d49b0e551eee2a985510ce11ede26384bd1a3a341c3d2c679272d1e660c2853e8ce303d4256466f875a4d32328c2e703c5193667c93cd19b118763bf87308c331c640ae835e8c0b1e04380949c882352dc208460383ae075411c456780c25122276d3af0da1128e3c8931087930cb418942ad81ca19b4169811126a60ab206ac19d01a90f0e13988a483a70994762416582ca0b441698e8882cb3a441738ea6812b014c1da40938e1a141a03dc25b0aea084a02ac615080d014e02280430056004c008800f075e123c2b585890ada15bc2d285a1001a025425f80e723ba001c79a87bb267e332c743809304e64c243ed87e30fbe1e5c3e3889b00f6159c2b2866f092619c42138f2308363c6c202843f086e3c5c1e6805500a6042c0af816502c215140cd871d09d901ee98487dd0f361f6c42980e700f63c8c2068f1b080e101427584a3099e0f5c78b95031aea086410f82131d7501ee98487dd0f361f8c3e387db10a607346648ccd1996039c1d2841b1e36) (q (ReplayFast.packedGroup 6 0x223e2a7905d0e0e223aa6cc24306c1534622d9062a98f567c1b9836515b504c6188830f0262084aa5ed4bf290552de09584e88d63051c1b686b0a967075c0ed830e911f21bc44754a78b6e17d2703c6431c0d52763bd868b0da13d3e347810901323d3aa4dc20100c526464c889930b0d262e4c4898b0b0d523e383814d09e952362eb85dd165d1b5e0ec81d721b51b4e36b874f0da5510e3bf9442a91705540c35487825251ac0a1947f81e63daa276c7850d1e149c27653918c764e42a34c68f0d1a2dda543ca8708c22a12a24c75326e905ce0a38461037e14ac0b94bd9a8922f62a33c3810e85517e042825aa89321248314c7d991631f43478c2c909741744259062a86b418c5cd542b8a1e069c2725429815210f6090843ca8471a4444f541f8d1a1a2c5a05405a80a53ca79ec45b1e791ca645b88ad0d1a1ca221ec3c10d6610f29fec25b010a034a9fcd3f908da11645e153f99776116c5db44ed89da155a9f1c53b289d4f5e54c845b15394f56543845b15154f461a48258a75f18ec2425391890a198299fc09915b9497609a831482e752340b9461da86a1872865ce891d1a0f940b250c582421352744ce89267e432c8854e999d3243f47fc82d3218905960b2925c8e531ca43a986d0a1970b4c17390caa70f1a345f0484d8efe14a42ad443d909a10f29c2c53106f644da875c32121d5036e05780daa6fb069c18a53578f1a50a481253538f12157a9a6c7890aad4cfe7448ffe9feb0ccc1204e8d9d1a3fd2999c37322614c5e0cc843ca407480c0dc406faa5a01ba989c46122614c462d894baa25f01448978cc4a61b14b45e84f95a42a3e6c7c884131f294c0e1b99136a5ff16d41e6415782ba055c25852f780623ce41f2805126394b8e09a83129eeb39d47b883e51ee94b6e01f81e2a52300c401b8e849e433c8495783e525214b06798928907be4a52953d2a51fc21054944524b81f6492a949c1bd06f64d62947c86f104105960ee81651d420b3c77347d182121f42946d25f00c2191c78d526994f629d4933c46714f143c602e821481b7072c06d50c185a63fa27fad0f11fea0b4c860526382ba0d8292fc061042549760b28eb4a40706a4901829aa4970d2c15e40db8906036a91ec77b0d1a1b4291dc30703714216193831917553f9e7f382d3210947ce59291f3164548a645a88bd101620a417e8191072d480e1a78089291d47e61a7825ca3e70f045944d3f8f0a34fa664c3971992208a8e0d21b085a3e628b2c1c51a7d44c60e29130a2b706bc069513987ca0fac9345137a78a4cc481251318f1a50f4812512fa70e01ca87bc647091143d65cb8bd10d1a2f3a69fcd3f0abd43ce0ff83c8a1db110433350eb8d5e1b5286dc0af053543665978b310bae2c8a846d08d176b0dd41b28bb4a1a72ccc1b58b20a13f1a443478be4a12f06740d480d2a11f4a3495384151fc942365d0836b172142260e48184a10301040f6507f852a0962734c4bf1cd141f633995a6a0f3163ca53432385be0c8a83bd4c9297941d63b39504a0df076ca6c4e638382398a6c5c5131b1541b616895a890c71194431486988d221a26cdc2db1b3541aea8b91da8f7f11ac3df45ff88ee17fa834c78b28bd419e0e09466a0cb14dc83c4ddd838637722e9c5910ba5399601b8e64994f00ec6534d838b1e360a251c38d09450f0e0e683c2a0c702a4a68505d829a51fa82cc1c12951414e231941ea09307549eb424784da091a782c1311e093ce60188f389d3b089474e43c982520f22253c6bd094d40f61bf94b291870e7c46148a5839a2292812c78d258140560589384a01f154496d500d870e402e1c58ff782a60d8200ac015002e4ec26c3c4bf1b0d091e03e8609048d3f4627c84069f53523c12b4f6b8082060c08d4f5981de046a7a9c5b70b721dda7a8c6af05f53d1611b85a3047d3cf62ae94eb08793cd602f83d29e5f069c0cf81869e3f006c09795349e3716fc1ea4f1380b606e2788c46d08e211bc5604f05840a0c4a781c22d2a39398e1c9934726fd390e0e480ad037138d67818e351cc60f947214e359e0638d478283e11e153c0e7818e631e22390a781ce351e053c4673183ed24c5390e72192789cc70fa47314d7781ca35da74cce99059e0b9c8fe4e99a0e20b4481d4e8d9d1a0b4416790669d1b40dc17391f29d133a2490182e7207d3a2616882cf20f9398e1f583df251d390e1f683e324cd38d671a8f1f07ba3c4271ac3e707b63c4a714c049043a32a270ad0d50579383615382ea9c131854046853b080d381e31f85869bbb029423f92e326ad37663c693329b6f022c28084069b231d7c3b387409b1723145cf855882e706fc0b94d898f0a543a6c3c03b05ce39a26c2c2e705a6353a6c1c3dd27c9360633d86a09aef00ec97b81e29a8f12cc0818e8c99b309dc14f4ca785b6078a5a2ce431b0a33642138d8a937f15bc0f947b7885a1eda445c5a72b3520c601793148de7154c2a886f28f97154c2aa8d468f6b154c2aa8d77279a36da326c0f3023517361e9800f25d516be2e58e428ac356740f243bd85be382217cc4bf0d2d04362d985b1194e172c6c388990b6216cc2e68eab077a36041f5803305f216bc2b085650a8e154426382d3076620b441b883310a61f243d9889d0f6a27e46bd80e7093e0434250815f029219342e886930e3a) (ReplayFast.packedGroup 6 0x17d2b02ced10b7617d2b01d603172e0d945d7560386e20d9c60b560192fa57fe5c98375178125f61b88379185925ee4bd897d005157c6af891a123b2131c815550f8986467a5b0cb61167946062359536a127460484990a496c32d845b3950f14e54d060ed812502524d02afed1a1239a12f481555fb8c221002afcc7670eb6197aafbc7872beb0714a1e55f38bda179c99b55e382520c52aefc859299e21443fe55dd8bd217bc99b41158be61e4c332410f8b3a12f40739556800b0454002810ea9ff16dc6775479893242242a253e382d605bc80f53a5990e0dec5834d878b36361a93bc51324ed4b8e31a9478a0ff183c83f4f1f8d7a3c7a2e9c0310ba539962cb8e64a5af1c349f1525f8d8a4b8a253c5c724bd04be09784a6a51b0e04a7f522fabbe4d4a88fd11f043642d262ed5dd065231728afd51121f717049464c5d863e317278dc4451e35424e10f91149f7b3ef47e2d5e31f893e6e7cd9093083e109c7c850939f2e10b490b4f9ba45e48742108f9a9f9f424c9ff92d704ca3e2a7b0cf6122be3f3c13290faa6b728ec5228491145d49c630684009f8b3f14207842124e13f167d8840b1f892d965b2847316c519262db8648991f11bc2368459191d493e927935b274957c6af8903109824082af8c4c50986469a8afcf6122bd57ae2e082109d8f1e2476355dd96ce0c845a746558caa57527b9cecb2302089488a4f619ec2099c7b94f619ec209b484e541b9bb22eea9fec1cb01a602bc9fe53ffa126099c96b4ea39dba08ac85b4e739ce609b41398ea2a6db1954a1c535f9cf20fac7c850ffa30245e41f58eca9cfb39f41ee8e828cab506c32a4ffda1fe3ff425f91069fff401c10e8ffea467411c82b84bb209d3ade1138eb68fe7039c25e87f2a43f12ec9b652198b36477a794c591257d3c1e2e082129d4300cc9b64e9b9d36131c25e92329d37487c25f92189d2f3c1c74b8e9b09763a82783cf07098e12f47944f079e1e12fc783522da6be3b6c9168ea4a6bf4d7c9ff9082a6bf08ac10e911ea4ff3b6c1148ea4a49f4e9425f84c7233d48b6115821f1d6d46c633586989fff401c112910b24fe3ffa768ced1233a46c47674ed1a45a46c41ed8ed0a45b57ac76a51b187c60fa48cc5133a2663b548e383eb233944ce89983e707da3b3a899cedb07d2468a87cd0f91db63b441ee8ecea1f346c41f283eb2331422e9af84e89d0b0da4aee4c1f9d0a307a759d2171dde0fac9164c7788b631da742ce85044a08ac8454e85a1f208748994e759cea3bfc77c83e71df939d673a83ed07d6490a73ad24707d2493a739ce7504ce39ca0e9ce8503a63aca98ec031263a078aaf7c051009e446aadfc6852b7d57b62ca90e6abd70f7c8d549c593de27a44e295e9864237628bdd17922f60f7c76555e7a34a46cc1ef8edcabcb42bc1398f82a5874b0ca805145a16a451413391daabc7103420f919aa5874b0c8a38263216d578689e826d23294b1613492c5228d577e3c487e8abbb051c5a555db837a3322a5bd4b70285117622e9062a82f1e24a0b55d98f0e56441cd55d781fa12b2a0bc4730c4e505a904c5d70cad320e9048c82abab1e2c1cd46558f1619529add35b205150f6a1e932caba70f7c7db4ec79d8e1562a1fc78d287d5746125815306fa0d7a9b9c48326e5573e0f382408d6314d435855cd88ae1982ae4c383267554f6ae4953ca6830aec2c192dc811f069c0d7808f25b9433623a93409ea31dd43b9860f04be433404281b8832b3d440ca8344ab97079c141534183864d02464c68b0a522322947d28f20b923f622d88fc9e333c64413534181324d02ac8d5910da55726ac8923cab8f07640ea8278ab8b4c84a88405780ae07f2ae1c6230e59223e28d888eaa1f1a343bd81c1064e54f4ac8950ea893512491e48b5916a48f2ae0c1c50abd56b61d884cc8e4f22b439353df8eea1dccad693df042d56fe07f84b0954b3bdc1ef921e95272a94193832115252a96552889eab7b1abc8b255bb825256b2664c6af0642332297fc05725fd45963c39164ab7321fca8e4a6d94da0dd41bd8a6694db29b41b98aa2a8570f3c03152398ece1db4a15429181520a428e0d1c12471433604495aaa003400416990ccab6f1d9c3af888b0e8556d633d82baab6702c4227504185a24102664c787199156be0568062ab5b0174abb55ab8c1e097aa53c59f294d56a600f82bcab4f16fc1e8515b833e456a403c80710412c161b2837306ea2c12ad1c27d05060df412f55a183b2075413e559f864e3172acdc27f06ba097a550c0f3154148a6914923c9543566ca944171837a0dcc1cb8aa102e1566e2c182baaaef1dd43b387730ebe55daac6c60d0809562605884829e4b19ec7924a7588ea116c53a52038eea1dcc14a829724054c1e3ba87732a96517c983558781f60d2c15b558180b60f5298bc6ad07824c5c26b54cb854e532aabec089037155de9ca8216aab70af418a55558022096aaa6c1a906c1047608e8314a68314bc9a0554b8c1e0962aa4c68905d953e60ec81d703b653e228fc3730a3d551e4288826aa6711841e095330abd54d62db85f8aa6753aca3c4a8788f62a1a21ec0a908c210f21cbc1bd06e60e5aa97c1d703aa08daa96c5cb21d554760e184690abd545e32c80d6a6070c9c981549d837a0dec9ac9591293954162bb857d0c91))))) (q (q (q (ReplayFast.packedGroup 6 0x14040bc853e800f001c216916c9dc308549c08059053d001e9fa80071dc2502481f4ee1883610bc770858b000e201481b842707ca4fd481d8fed04e608ac97b964d017e22bc21b8484a06f001c213841b207240dc86193f5207540de9fa9036a0734fd481c50c3ab6210fc9758053801e0044ac283d4800f001c006c013076d001eb2c91e9100a040c213841b085a10bc003940921860ed4ab783b7001a47ec02991f4800f59648f4841b085e430c8f48103084e106ca048007076a169402991fd097e47ea029c56d100a56c41db801100a610148ff91ef086e0f948634007900a47d41da956f000e0eda861c8052716136486190c91dc650248fb50c9a8124802861d0c307ca47c477191eca187162c9c584cf21863b8cb3990c8a187162c861967123d959ce8f8967184565934aac50c78b16431c8f7822b2c9a22bab24c797115d47a620d842f1dc13b9633c8ee389f212c2770c3b5076e15b47728ee10022014c7e88ee2a0670b4417182e72065410e82182cf05c247a2821d05f0592410ab11c6bb2c4551061b49440879f18ec1e78452ab8b5714980425784ae02d4b24566f8ada15f435352f784564bdaaaecb052ab959b627c9540acd70a9c8f054d38aa6534aab3c5770ade17ea9f3c2c7113d21c6240866690bb435415f484f813a2d2a27bc3f30e0e053482e84f710e2064c427843a81df19ac073956681a303bc08d813927cd032e065819301a113362ad84cd10ba21e2b34c781029214945a55181814e46022aec51507e613de2ae8b9f09ed599e16990b8ab871df4ae1566584ae096400f941eaafb15ac2bb86a6832b0dbc0ca54c184ae0214abe5115843608747654eb79d6e44523f4c6310f123d5c23f87e8a90b1e247ab847f298148ce0dd94849d373a6c919541f8aea15f415e8130a55f507c5a64fb1ab7e5442212c42508463ec293cd279084210b49575279a512109c93c56638be61982b30c5eb0be2161ab2fc57b0ae617d220ec41f083947ae0c18282a0c307747f991eb059e4182b0bc57b0ae617daa14c5750ada17d2a12c1d92c2d4f8e35d83109fbb4ec432f45e58b66178a20ec3af119a108420e8fdc85571baca1242238c6a50a20fec31f03f244520b6d3e31e7605b47bd40098b660bc411185e511221f9c06e81fd00120aaab2ec04126954d660e8807d0f2936762a985551cd922d62cd8d9d2361202e239964a8e531e04193935910461ca4410461d8efe187218ec0e7097e19ac2504195863a0a9c3578703116a202c40c8194abab3d5c99895d490df1474462486590de2192322c3910c8a1dda736c5bb07a10f16736956f0789596e22696550fdd5276190949c9caf057438c835c9c3f395c25e8e1eacb315bc1da5655835211242875653889a113c3b684e5835e1392ab9c1a90a1d52be386850ea8e711342278767295d501e0ae94729c5f1c4438a85869adf18ec3f74d1b8b32501a65bc5b90d7a161a1e2ccb7083e0f14b294cc389b213e47e8857d095532de65b83c5878a0ed265bd6551c3d0f1673683c5196e16842b78cc31a363952661c3b70026330c9c583e309b238ba65bc3ed07c215ac68d83b7001e32dcab98cbe9a37014c1db43c59cda346cb2c85a9078a35bc2138cd4878b15bcb2d83b70026010c0298ccf193a3414173938b0ba61f6c3cb83c509b233dab2dc4271b95596673685a11a1e16842138e66acaf0b9c2e954078976501ab2ac4211a29501e1d994070937152c2a6866b093539b67368e1f2ca7109c6784e6d8842107c68a4d1b9cda109c68d43c58a9e15341e256518452329ab27c01b040a0adab26c83f0f2e1f944488f390c4e3312022c0450b524ba2b25c7890ab94d5e0e29356ac93552caca87ee9c0f1a6c34e8e06ac8f0e3c35d877680ab023402a54f7890202bc97792c980c253da8aac5ed0bce161a35cc6b90df1454e96482169fe73fcc17382d120693afe8a9915507ca3afa533d64714fe027453356478132026c56b533f81364cfab22c13f219553de2e383d4a6ab4d540f250bf86a253da7f9cff305a642fab21c5750ada17eab20d0d5057131f663e9423184a1a3463d563fac7e28cc530868f138558fea118a310d1a26ca91dd23b25dd58f600c80b3042a4bbaa11c68b284546ee8eb91bb08363e1a33ec6810cfa1ddab1dc6bd0eee1a04272563981660a7ab1bc23525d958d62de8214ac6719dc33a8776ac6308cc9d9562f8b4e1a9ab16c70f06c14d760e0935ca8970704232944aac5707041b38398a81702a4a0556298c6a07e49bf543d8f16071423c943cac4f1adc35a8586ac4b18f4918559983825662b11c3311f955666a1b80cea1e71aec8794f578f123d5a6c4c785064e56646c450c18f1e1d027abc1c308fe157a79bcf3705a63d5a84ad0c12129588624084a98c7601e63c8866280ef12a4287400180f2000403b511f8d1e1a2c6165093a126447c11482232105587e2e18776ac3320443a05609ac1217f2912d4692c3131a6a9c8c68954b2a94912561d8ace0a8432395a6ac37046408b8391279606e40a89494ac33227c5ba869117012d262eb8b48ac2f075c151561583824db25b0cb6116d1584e2b592eaac2307041cc4c6986ca31a2904c7832411583ea1b80ccac1b04a40a1559d807656740f155d983825762b05d19d238a130c8135609846e16f42fa56078aee) (ReplayFast.packedGroup 6 0x29140e2845b029a15721b7c193142628745108a1924ee11cc28995e91395092e1d483ad20261db4845419387520eac1d68a3114a61524293851f0862296494c96af08e64d3443b8879115a064c4f7836f2b8610ca0c9c43107560eb4a0381930a7a4af20c9c3ad0756501c5238a53086229642398a310a4e4d3443b88492d5e147c31094c50d62288c1f99063289a269c0c9824b282e264a358c55501624d021b7ca53086229642398a310a4e4d3443b96af2532147c2a483a907560eb41b7843394c24b5c52387072d9e221a1b7c36f113d10c61d4851f075a10c452383ab25060fd2218ca530752188480a8a2308b6147c5188527074e0eac27583f30d6214f49e2887710f22124436884720c641744d389ef28220e044c98a0f076210c4219827524811ac61d48621202a5b34511451f94a624d40df8a310a4e0eac1d693c510f21f3428f853f280e27bc358889e8a3f294c5188527117224d49e288790f9a06fc0498a470a3e227a45cca53126a06fc3108a310a4e0ea41d68a610a8a213495e8877202a21b451188b9148e141e94185068c4318844b389112896269c52984751462149c0e1855910fa4b8482c54858d4a44b2a25ca532d22288c488862108ea28c429381c30ab221f4970952312cf0e9c1d591a5082a46fa310c91112ce18844d3496794a611d451885270386156443e92e1074e0eac05280cd085a106c8cd46219222188452c8a5308ea28c429381c30ab2220c414887d25c25a444b38a228a0f0eac1d6850f0932141a310ca530f125abc23a8a310a4e070c2ac887d25c218844d39691144621a499ac41b2a4518863fa86210f1211d40e1855910fa4b841d383a9075637740529335085a106c067886924c222bc972d2e5111127661ce81c3290a53c24b3c911014e294c3c683a9075a283c274908b289654443b689672d562762b67c6ab21154af62c185710d3e296451883a7075a2984299862325664a1425d92bcad9b283c51896cb874e0eac28d83f3076249bab5bc63b0cbd5a9647c96912d4a27dc50580a72d6d5afe23a88f8a033118423c8a20a0270ea41d596be9fd33fa480982d1203152160e19484aa6754cc23c8a5ca04b0dd41939024ad93172c87c56b986ea0de44b953318efe4d74998951caa67115c23096a3144d52ae31a9532942b242450a8a570b0615c42bf83a70af20eac4c58fc529555a7e1d483ad0d5a1abcb4f4a15814e0294b5c49cb87520eb44e59511142923c61d483ad11e126661d483ad133254444cf491b87520eb435686af123528d651a951113991c9e3938878ad8f0ea41d5845708ce56cc4fb56c58f1a1e0452b56c3935e0c644e456c187520eac241848d2d7f02c422a56bd8f16195ab5dc62f0c625ae650e969113455ade1f9944c91730fcc45c4b4b812e2d2ab5ac1ad0eed5acea8889b4a5b7167496d56b18d760c3aab0c15306b152c60e6803700fe52c2a8fc1cd0b2e181ca8f81e4aabb5574ab056af8c6218bc5119691134d015e2da8056ad5b1d943a156ab838248c41cd83210632227ab54c5cb0cbd5a96b52969109095a9e3559165064e26a2b52c1c30f1a11d42af887d25c25a8cb5283a707523b444fb56a5874e0eaca9191b7082a4672b4cc5110a62145cb4c53418392008c00b928d26825422313c6272bcd52be1d583ad295d5a8e1d483ab2d11410e15d928ca06740cc82156a187560eb44ee940713fd5a7e4e89511147123c6478951112015a763c28556ad3714ac289969991c249944825299a532294c3c48a58a5331e0c3c28a4e925327fc94c89f69237246ca88892881270eac1d68092ad2f11d422f8a1cad2b07cc14156938a2a13dab48c6472d21218e1e0886328dd5a461d483ab01761152b47c3a9075618ec22a568d8386362a4a2c945127d5a2e293851b148158ae3c69525266258aab44c63b08994a0e3b2908aa4cb0554a724a4b8a66146c5254f09a5063c241f29264ad0f0e9c1d584108e9702ec3a5494586e22512b42c56b0aee179c7ee5683a7ea061ab40c4730c463b1ab3fc7a9298559f65988327163959ee0e39508aabb0decaae5561aaba2c14ab0548b838e522a464c36b1191433e125838905052d967888b649fdb3fb417190429fdb433c80182cd1fd9433e16582e5219d59e6aca8410acef0c9c898567586fa4f62b39c4810cc1043e16d810e8e5b0dac396484581622112b38c541082159661bf837d069e51c42a0564d8c260d4412f50618a5a149c5bb4c4d88c231324a9c9530a4e256a7f9cff320c13cf605486351e793656a61958d2c992dee2b68d9496df2dbc2348b7aac9b199c14e55858cf212c2a9fc69b0d3a161a54fcc4d08ea2a7aa75c73f2c5d4f4e9e98698a67f117c5b652f7816202ac202400b8672002c12448cf8b3a233a962c095076d4976058863b09021fba829c0a720a64806a758f56a3ff1e449ee51fb88ee54fa878c12921e1002633682c7001147de1b192c526e122fe45f90b704de3e2a8fac6c524b943a68ba82cf2061418683090e8a3e313e4adf51eda3be3e341369148910b094c38b8360892b03f427c95d71dc613742be91ec805b01442d883a5005a162c0e8807d0c1222143ea883b0f3e1254aac51efa67e2a128f6cdb7037113fe30884ff080d47a621f92c8a1930154a068402a18f021c2218402a07315dc2b785f4a06f)) (q (ReplayFast.packedGroup 6 0x466a074c3ab075a03a47df842d254103a61d383ab09760fda016c149005a1444b45809301d100b60a4802d07560eb412584eb280e27a4205819307625a820c9c3ad0756501c016900f123e06fca5781450e1a064c3c2855710f2211c3e684350ae2160c19f8149028a00b448f826109ea521221ac3ad0756501c48f801d074e005c4bc9513013a3dbc21a826b02e9102e1d6824b0752141a125c24b081614f4b43440b867e5a3c0d483a92d22160c01380230afe0eb42ea840b0e1e10c412d83610aba0aea218c70f06fe44b2205c3a9005a0eb4382424b867e00b42c185710816092c4f08a19086214fc29e86a5092d132635783210da1125e3c8870f28cd10c60c987850292160c2b883a7092e1a7c513868b0e0210c49434497805a278419f81490326160c0138571074e005c1d6870f0f221a944d887450d1e0e0408d92b48497064c0a483f30a3e092c4db440b94820fcc50e433f829200b40c983a907560eb424b89ed280e29142a5851b2532293c205935b2a22275435784c908ae155c43b833f09e2221c31696c0867f052424b83ad075600b44f6940708164d6c522851b0c420ea4a88833f0b06009c1d3926f208614f2264c3a707520eac1d696531442116c1f9862124d5102e24b8a4f253205241d683ab005a27b4a038a450a36064c27b840b08ae155c43d885f099218861d88a0a88170eb41d583a7081649b493a840d2501102e0c98149092e13dc2c185710d4a102a27bc68f1375102e1d583ad2546102c955433f892e293c24b83ad075600b44f69407148a24cc0a4851b03264c0c4dd40e981d214cc19f8938892f052401685830ae2125c27b87070126279428d86a50c4113de24b8149005a064c2c185710d3e13dc4f94707892e144401683a9075a27a42398705938a1576a8884e8892f15c41d583ad280e125c2ae87050e0e14fc9b1928c8e0f1c142ae82ef075a0eaca0381490b060e9c927853f0d524a32382c55d075a0eaca03853c8abb05242c185710d4a0eb41d594072d16188224bc55d0baa125a310c3a7075a47648e684bb2341125e1d683ab280e05240c984970b9e1a3c24889b68bab160c2b886a48b9f0e9c1d583ad233e46e420991d08abb160c2b886a50292064c24b868f13520eb41d496b289ef1a2c31191de89eb00b40c983630fa226b41bf8972829300b44f184f51466052451781930f0613dc1d683ab280e14fcb4344f789ee2674b48903d145a284c4c181c50c5e505a27bc3812d0e28b428884730aae21dc42483ad0756501c51488dd20c6276450986b111fd052601689e309ea28cc38785830ae205241bf94848293064c3c383ad075600b44f194071452260c27b8149124d13de4c184f514660eb41d5802d13c6501c51480230afe0e04a62825b2d22284c1f983ab23160dc44d941498292148c1bb884e89eb00b44f183ad0756501c38e83a70a7a1042016c5830ae200b434f963f092d10ce219872c892f0e9c1d583f688674fec46344318a5a102c209872728850fde84793a924e6106c7d9436f8e060714464436d819e2194437433f8a22499452540e98a7214d4519402d81d200b484b94ae81d300b41d6900f032603a4497892711c211d448d891904970c9c27640e9805a52bc0d483a9075603a422b844f2d2e23f448440e983261e1c0168017075a403c013811b06d203a401694af028a064c2c185710d4a092c4dc90cd11d9092e19393331e9e2422074c02d295e05140c98a2d11fe1e14866836d136500b601680e904950a3620d89668497290451487910a4e4f1443d88b7032629043c283a9075a422c274876d2a22197ca9689cc81d300b41468515029a1c1c2a583a707520eac0e293c510ee21f443692e128a641741fb833f2d224974b4796a30142115c3d180e913f6267447f8123a0b2106caf340e98e0e05349e2887710da13d4074887d25c2152c3c88193073a0ea41d69277092e13a484595110d56092c46c89c911e22664b5385cf0baa20ac3ea806702450cfe383854b0f22064c509927713961abc125428d805a0e9c1d48a2d0a360a3422b833f202a2874503884b07625b2c4d18daf0a7e13a405781c9212e215a19fc28d12121214b4889a3145a281c1d881c1051a115c0c987870a361c1c1d383a9075a13a4a8889d106420e6c41387bd10824164a29841b23490a360c987872d4628742198635295a268a125c785278a21ec43b88b7110e43ac31696a8819f1244862402d8496064c1d483ab075a0cfc1b7802d145e293c522927714761234b29402d867e0dbcb489299032600b42a58707019e5a7cb5d89090eb211dc4519209140d033e383854b2d224a640c983a907561454239855710fe033c446862d091a1132067c6ad0d5e26643d388f0805b064c1d383a907560eb45148a411342147c48285270a9211cc2ab80a50fd218c40e18ddd10ee21f47639345110e4b8420d842d051a1c140679261005a49b219fd299086210cc5148a41148a2414293845b0aae0714434887d1d8e4b8499a424ba532092c1b7833f086210cc5148a41201224b219fc24b06de13dc19f862f0c6a269219fc54f2532064c2198a29148229144d0852708b64d3443b887f268a147c44693a1067e216228fc3a9075a1ab43578a3489ef092c9b944338866145422d84f68867064cb4f888f145910c63aa862f149e) (ReplayFast.packedGroup 6 0xeac4948a06810302045168a07004600b41d383a901d6281c033864b004615c41d3857912ba17e42ed84832d220ec49e4921b0abe3c2a040c45709e9019e0408067004600b41d383a901d70ccc8bd408180ce0204016801d0af2282c2f980eb042e0ccc11f40eb941600b4b128066819f1e4c9ee4067851a03ac0678067003a02042bc8215005a0e9c1d481210752272447c9015277e27dc4cd80a90c6a07e41479345103e21d4503412182421bdc87c412180463b2a075c06701d602fc2788a0681d7007406780810af2085419e8023074e0ea48bd40b1804600b41d383a91c6a1bdc77580b11dd9033e00e80810af208544b08949019e23944a780eb08ae1194b51895081d713d44ae40cfa77e25044a783a9202a254431a802d09ce255c21e895c80cf00740408579042a00b41d484e7024625844a7894912ae25544ae8067202a4efc4a8894100d718d421e406782421acc2a6894f11ae008c1ce83ab075a2394431806b00ce070c12589512d225a3c4a080a10352149c2ac887b10ee21e4433880d0f4622b426b84d5019e0bec17e80eb0b6a124c4ac94070a1e52bc4a586fb12d60cec0a5877f2a761e7c98286330fa9048e09184d28abf00b42b883a7002e0eb437786f7027e07cc7ff44d389a6147e50396bf09eb008c07444d3804601b448488ff1e5a1444b4d4123803a02042bc8215051a048c19ec02d0ae2005c37b81f32459048e1d48023074e45ec091428d8af215c41d383a9141617e487c41498a4e3762091c01d0af208549df894f139207f44cd40e98f1a57d206dc023074e0ea490983e9244102c61ed8eee810300b41988023074e0eac7ca4023804603a41d383a90102293c3c596bb0162242423e80db005a020451684e7024628e2058c081005a008c52796bb0f1628b42738a3901d213dc05886570247048c52084910a3d048e4548829114222b40118a4f07560eb4a0389e9288224bc93292d70a22295c1b595c2816303a41d383a92d910206011802d075a139c07483a707520eac3c6808121f2147c76885cb08ae570443e88a30246404c05893a30c5a195c517935b1266501c80489ec824703a41d383a91da2008c24640dbad92195a040c0e9074e0ea47688483004703a41d383a91da213d422b802d01d20e9c1d484852d225a3c05081a90abe1e34ae0887d25c2008c47f899d105601b487c85f312a9008e22b84f5005a03a424296912d1e02840d4855f0f1a570443e92e1086e139c1d383a907560ec4011919b1202048c4cf40238f1a570443e92e110ee0714a1f854901b6098407480230afe0e9c1d483ab075a0ec48cc919b233e134c24887a3010244fc12f8337280e05244d0828d20b10206040860b067a09243d083fa8abf00b41d684e701d20e9c1d58a39145a24241d881c12336467c2488a41280e5394a57850f13d2144452b86fb187e0dac20d949e89eb00b427380e9074e0ea480a84f5147228b450e83c10762466227ac457038a50fc1b185cf01b615c400b969481b7157c06d84f48abf036c31085d50abd18860e2943301d1175606d837706e20d9c2ea831f128917564d685d5075a0eaca03838d01b600b427389a9136a24644db9623025253140e3815327920a4c0dc89b3092237022eac0db0baa18844b58325138518860e280e907520eac1bc943f2742115c23d84612d3214a4ad98a128bab036c2afc93f064a25ca27ac95d064a26e206dc0e9074e0ea406d85cf0c42157c2ea83790c4e13d4527462781d20ea41d581c5287e115cad990188bab03a452b8a5d038a11e42ea455f8abe188606d85830ae215fc2bc89831316265c29496b92741157e06d80e90abe295c0e295330bab50fc1b889c28abf0de42af89092d324e822afc0db2d8a03a49ae882710fe549450a44f58c4a579a06dc55f09ea03a401685cf131e293c48684e701b611b40e2878d14762694a1f94ab06ee0d9c51089330d6227b22e7c02d0be603a41d383a921f1157e05f80e9005a0e9c1d4855f0be638d4310848489eb13d405f864b0abf0e9c1d5855d891a3ef228fc0e9074e0ea41d68ed7235a0f7c8cf44f58c9603a42c185710afe0e9c2bc83a90a3e23a44c580db038a5b2427a451f81d20e9c1d4862681b75a4406d40e98a3e00b42ae83170b06009c1d48a0701d2282c80a85f313ee08fcb6181f721e64f1c4cd82bd28160cdc3fe96a110a25342074c02d140e07144fd84e72d8e50fc2e789fd075a124407489ff20120dac490900f1421157628f802d140e27ec2ea88f90386092ca1f84e713fa15745088375135d157647c81c3049650fc1b1878d0abe0eb436889ff2d42403c2ae46d190ee212447c81c30496236c10c802d073a362cb5289dd1336047ca688a0b13ee188631d92308bab23e40e1824b287e0dc44d744f191f20704125878d0abe13c443e89f725c25a44415899a8a3f147c4a7455da012248228fc325135d141e3c985f30df113de1d483ab08ae118c23c95b3143913d62c18027003a15c4011857f0af2005c4bd898b131e25bc23c878d0c62157ca0996bc89e3029c23494012a39125e88a8eb683a739cc0e94435902a1f72205c3eb22ad0cfe0fb828e849711ecb5f41938efe156a0a4c3ab075a2414a0388f481d327f424896a0805b00b41d383ab1f8900b60168193029200b42b885830d4a03a20c9c3a70756))) (q (q (ReplayFast.packedGroup 6 0x594203bc15900ed0f161e28e0a8ab30f14727451f878a340228ac3c51ca114261e28e3889e30f147264491802e0a1405093ca8757323c64143a78c1e4c1a1a3c1db15410d0e2e093de85e71e1c8754287892e09e684190a504423a920a2d491004104762968c0e804302840ec827905e651841438279028a0084b1095c71312239c0e18475287d00860ea81d904f6051408e85810042101496b827912fe261c1f9918a850f0a1cae3898d04f22624a18882710fe07144058527130105360a6834685e7076c0ec8145276e571c4bb8287875609e613c8286851311d40a4428783b607640a293b72b8e25dc1b889aa84f307540ec836706ca09ec4b841bf83aa075c916411dab8e09e40ed81d9028a4edc05081d705e625dc48a8989028e06fc1d38509222e0d0c1448287092204744ba4491854e25c21d3c1db03b205149db84f0823b15240ed81d70f1a50c4413881f0336047444342f383b607640a293b709e20eaa13cc1db03b205149db95c709e244f20a2c145075609e20a2c14506f209e20a2c27903b607640a2836706ee27c4ab08936828b09e405081d9028a25a41d381f913b61244a3089f0828b09e4050858503b607542b981d9138205144f882452296426415382d113b6454428a86a0828b076489e8145062e02840ed81d906b2054c49b81bd0726207c0338a490a9612444ed835b0df6075c1998a5f0f0e1abc4438289222d051613c80a103b6076428f824513e2019c1ac849102a629240a289db126e152c0de89c106320bcc41383928a3f076c0eb81d92222452c8a782f1061a276a27ac36509e90bce05081db03ae076418c91e1224e453c179828703350bde40f9345104e02940e0937f05ee066a27ac3192cd509e60ed81d92b8e265413c84f506f60d640a9891484f309e4ae38559066616142b989710d42147c8cb4559aa5e09e228fc1db03aa4b3228ac1db03ae0cbcb58450983b645aa13cc1d503b209ec050850904f216140ed81d50ae616040eb857b03b226544bb84f50f02445c6d590a7227a07e4144821b12ea0e548fa881f130a54ec356962313210476355811c84f309e44b4849113b6076c0ec835902a624dc05081f903ae445c1b989c084f3076c0ec835902a609e428a8375122d14561bd827889a719cc400907c84f3028413c84d303f21426ae3893a84f3076424881d504f225d2269c1d703aa0cdc03381db03b20d6c37d835902a64444892908704f624ec4c38915063e14940de96690246181401b82d10b364d547ad449183b6075c0ec835b06b21d949be44878d1a465a050c48703ae076486d80a085eb00842c084050a2a14bc2968a4312624b5c52d426fa93224ea050c0a1090e124428f84888143121c050826f0dae142417a84690a3e242a137c0a1090e09bc0ed81d703b21b5ca64932705361db43168767121606a4a7c836111e607540ec81c509a6239c1b39141215e099c9b644d391de134c47583192261134e0ea81d906c609ea137c0a1038650fc13781db03b20d068b78339228109be24380a104de076c0eb81d929924c9c14d87672a9a27aa17ac49103ae07649938a1e84df070ca1f849103aa07641b184d313be09bc13d897684df07540ec826f0f7e09ac138909c84df07540ec826904de4272050c4870922286c28f8a4d0c5e153c0ed81d703b21b5ca64829b120e14243b68767014206a4a7c8361139e279c0ed81d703b21e2c0e0916f228244741a0834305e60bd49c4451f83ae0764993450f814e5662284c4870922143c28489068a1f121c248847f08d6286a284c46711f513de0ed81d91fed13d61b58976803b176c00e44f189e224541b4897689e30d9c1bb891c89a7076c0ec835906b606a43b3942489270d8c269837f09e2124c04c9181144a59a450b44f191f6244c481944711bd134e26988fb1206237c4798523037a4a3ca1c44d3892602648c08a1713be148c3c58e848927248c495862f014e0fcc0e08f192871124605d864728490db6359836c890f56844b6843d83aa07647e743ad88f657da1d5c1d503b254021d4c47328750e9e0eb911680cf0574033439d8e621d34397433d87be00cc1788057090e1fb219dc4d90acd0c8e01e859906450bf636d86e70eed0bee6438b070a4a3202146c6b70b91092e612847b153505b60d0814b8352061a091c7810e560e52075d2b31fa6106c94f40db802e1c4c38b9154816305b489540938c7602063c9865e80cf076c0ec871906c100b628785090e1a1512011cf81233610b48df401d8f161f5a00bc01d002e26e200ec067004650f400e84f4804f16641d94017802e009c03384790059009e0408017004e02c2016c47d09ee2422013c023005a0e9c1d48e350dee036c1ef9216802f048c04980170b06009c1d683ab280e0af4275851100ce008c01689fd2d42281c00e934d10f62034a6593c71391005e50381230102019c4fe89ff13f6124400b801dad8e5afa00bc023005a00742b88579002e0eb491583330dee0cc40f9894f042a307a049c09301d5048e273802c812702041d683ab012649941d49473280e019c2c180270ae2005c08d86a70246052c2338a13124a4194513414b8b0615c43538017004e046c5168a5720ca24ba091c5830ae21a9c0118389160a44c49288a2d0d22295a075c0eb0a3d04860e195d481d70ea404083ab2b66) (ReplayFast.packedGroup 6 0x3d922b9c52d26ad13de9b19623108513be2d1882a801719b42c987210c121a6445587f101ba002a249d559045a4b9221ec2df01dd0c3e2ce803f09764f4a137c59f0dda36020dfc15d0e3218641ae87b9022b4c8ca0340a195f614946234067ab42019c21e897080cf019c0ea81d7037e18ec27b80a1022a160c1874115814213dc08a81db03ae1d74af18624814313dc08a81db278e124c2778573014225344ad847b0f1a09ba050c0a103f201b44e345738142238c0fc88ee861f48b43328457061d13de0df81d503ae228427b802106c615cc4878a0d14a211ec8984623885e46922b9c02106c615cc47b890708da59da2b9c5850ae600841b181d503ae08ec2e585ff838233222c2c1db03ae0cb4186457391de275c4e3802106c61e1cb08882710fe54944e744f7837e076c0eb83170c0617cc186832709ed047623a811c8a331df431191fa89ef0c644eb424584da44320dfc1bf09ee146412288e28a3307540eb823b2cbe13de0df81150142076c9e388ef092616140fc84f70666238a0dfc1db03ae14642ff81bf13ae0c34196824512c506fe28c802106c602840ed81d70ae60c3418b832d2c2e06fc4af81c1072618c4412894d114611f49044573822a14642b986248b0b124c0ed81d50b0917fe08a82ef0142124c0fc85fe8c4b0cd45aa84f68bff04542498573129a17fc23e895e8ae714642bd85730bea07540eb823a8a331464199952e8b0b0bc48ba82dd2145146608a849303b64f1c05085ff0a3207e42c289d28bff0284052802106c618940fc89d3038217fc31895a111961954a9b826d12e9189605080a500420d8c4af81c10bfe18c4ad088cb0caa54dc136893a8927076c0ea81d7092517fe19285818632251a277c1db03aa13ba27bc1db03aa0bde8c290a505a245a208ac11509ee0bdc2ff89072b4216022ffc115111d160605080a500420d8c52889890f0e526227bc581037e13dc37685828b030454187426f814200841b180a52b4209ba187c02106c6256c4a98c0e85ef07540eb823b0dda08da0a2c1c30199045622b8067028a0c3c31d811505ed0c3e187890b08ea2932187c47708e6241a0a2c1db03ae051428c81bf2c2e1bb436c830f0b02274c477858588fe273a2c0c0a103ae515228cc95f11c611fc4ad414588ae019c0ea81d70c760bdc3c986650dda051414388e308f6253227bc1d503ae125c19290a4828b256c192814485ef16142b980790d4105164ad81bf120e280c2c1806d0dda3b2a033c06705ee0512277cea529de3b22249d11321060b4489142f788be11c44fa414591f6019c22c88f680cf00841b194592b42019c483843d12fe16044ca40678142241c0a280670c6200841b181d503b20bdc49183832c2a4ffc4bf42f78142241c05281450c6200841b1878b2c2a54dcb08882710a2106ca134067920e051403395a11312028491989e685eb40c480d82d11fd50916b0b81be80cf02840a28067048a02940108363013254da122c02106c602840ea81d912260dfc47393ff20d1019e0a28067014209142ff877d00420d8c050890311ce1c04292862526c2234a122c14500ce057c2498020828b568405082f7014a09140a2802106c613dc17a89150f1a526217ac1c300420d8c05082f509de025ca5492e1104a50c227bc02106c6286c4c489e700ce1d4451f44ef92ee019c4c342f7848a051446f890711e6019c48182f58a3251dc0104245ab42051401083370709051617a802106c60514a2c8906828b00840508145111e295450d83810706279c4c482452bbe21641f887fb25ae206ca2e8a3e828b0bdc0a2802106c602840ed81d71436273c3c091f52c2228dc413885125c60f0450142f780420d8c050888f14361e042a7863520ce5844413881f104221449a288ad299e2164b14895b1152279c1be84f700ce262437d8a3f04da221ca7984ef05ed22a60ea81d72a761abc52888a18be608ea447d45b00411ff6adc87fc85eb2934010836305ea303a2c0c0a100420d8c3c090672c22209c4108851115a418ca67898708361064033858112ed22360d981b700c521e62cf86a680bf017c789487581324cf2437c09728c921a63a281868f73023430a825a8ea3029c0e0809b29320fcc066875118561ee2432c36728b1218e0e3939d0309213e15e90ba908f439416990bc908302e4014446b88d6499a415c235269d205601f822726364b6a250c0e7094120363868742852318d4148480b8fda197a400d5c52592497a3f6c76d0ebe1be23f4c587118217d23ebc52d2d011f461c1818c8b7f16fcb0f47cd864e54f200bc0172a7d1efe00b96848f4f005ca7347a3802e59823d0c0171c5d1e0e00b8cb68eb3005c7ee4745802e535a398c0172bb91cbe00b95f28e5b005cb13472b802e586a383c01728f91c1600b8e068daf005c8aa408f802e023a368c01718911ace00b90768d63005ca9446ad802e5252348c0171f8119ce00b906e8caf005c9d84633802e4be2317c01726a1063e00b818e8c4f005c99b412d802e04b2310c01725b900a600b80288b0f005c2c3460b8cce432493896388c0b3cdc7b345d5acce428a2e7c7670cc917260d596b48b0715cc2bd85fa88671e0421945818f021cb22bfc3631fd9107622b841c8af302dca4d45718b3e53fa1d3d203074d157e7148d4a879f02e41e741598b22)) (q (ReplayFast.packedGroup 6 0x155603e84190a8f44dc5ce42d3993e0b4c6598cf9197a106c66344f78b3a01f43da822b07d64c7405f859d00fa1554086822b0ba61f743cd958f091113ce3ee879b198913462b785f68967359c3dd8d1e893f01f47558e230b3a0eca0dbc1a5036606dc21cc103028506de04f8d53195e154c0db84e8876700c410e8600836f34a43dd8ded006201f436488e50dd63674ab48df11bd2379433583df243d03662cc88e0813f0ecc06c81b70ede10e469a80410b4607cc9da85070ff6027a21cc0d927350ece1d988b91a210ece06c85cb1a6a4e6a06cc3b301b208d410c84b31a22163c01e8cab0f6a0fac21c8dd3098e564c013443980fa1e943f98dc0876720146d940d981b24d946d940d981b20b4e663842d193d03666e680d909661edc06c8d1109660ecc2a9855105a6037c2568dc085a7230c41b87c9007a01f420c8dc50aa20b4a1d9c03d00fa10646e2855101ce12f446188370f920b4e7a1811283a315dc35240d98dee06940db80d30ee61d842aa85fd090a198a03ec4f7036e06942aa80d91a221bdc069848500fa13dc11a87730ec24ef206cc5af0ee61d842e5865d036e027e0d280d9118d01f627b813f05a601f41b184f71056027c1d98d731a3e12fc0e886c90dee344441284391ac6127c9628d5a893f04342aa8d8307ba20bc3cd84f30bbd10e608680e7097e234c1f084391ab6360c4168833105e214c44e879b0942127c34985df09a2151a21cc55519f231cc21c8d608a8f1df438084190a8e193c329940483a3027c1df81d10ede422a1d9c3b305ce34921ecc5530dee13a21d9c2d31ba5027e16983d90766367404f82e71ba50f66169882b074a154c2aa8d7311a635743e58d1f1b3a12fc6888ca5104a0f6441688c31ab632e42b585cc87b304340e787d911ae35c21d9c2d31a620b9c71b407d80fa0b4e70d84f680fb01f41698d731bfe0b841d98d4485a70b4c03e8d5505ce22321d9c13f09ed0b4e03e82e305ca221a0e8c48f0f4a1eec415407d85a60ecc03e87a513f2377a03ec07d05a6368a03ec3b309ee1da40d685510aaa19bc1af807d046a168c9b281f30022004c15e8e530afa34747118409082a392a03ec769035a19bc1af83b30d961e7c25980351a2213dc46c83d91cb6367c6668e23274e0e9407381d100fa1ed4a0c88c28d971da40d6866f06be0ecc365479f84fe0112365cd1d07b313dc33d85a707b119be6708e711b750f6672982b9002607cc1979362876713dc46c85530aa20f6433783b309660b9467685510aa613dc46c83d90cde0ecc25982e51bf6039c33583a51a22163408680350d96364c0e8807d10b21f543cf87b5196121663048dfc8d9715442a984f711b20f6433783b3096600d41728dfb01ce19ac1d28d110b1a04347388df900fe21646fa86cb168a37f465881cf009e416a42cc5510aa613dc46c83d90cde0ecc25982e51ce210546fc43d985a637541728d268767168c27b823503e6003c1ec88d926ca237447382e51bf632c46fa8ced1bee21641d280e7097e166402883b3105a37f49ac8d931ce2106c6fc48e789ee08d446c93651a5e33442168d4291cb00e467444f789ee369a471c01f04b90b4e16982cb059213dc16688e3117212ca471cd4511c634d246fc03919ad0b4e27b88df05a623946f08e1b1bfd239646f88e509ee0b4c6f884191b8a1cfc73f48e591be10646e295a505a6374a46fc88d1a4a13dc6d38d3511be13bc44348e39be213bc6b948df883237146ba84f705a204fc6f8488789ee221a446cd2b09ee04fc6f044f78832371444688e311ca237c6d184f71a4a0b5c6d6873f0dd63c9227bc5a329b613da46fc88d0832371416282c11a4a35d46d6488d91c6239446f81f711ce23b46e982c705b222346d1841928fe3712446c31700821dbc0d9831303aa1da40d68dd501e6500c1af82510052367444648ed862e4e6a475cccd1c460f7c71b48e7862e06cc47188e50b46069470e48df91c623942d188df25da52fc1188d8d05be348246fc8e311ca10646e288e705be0b1c16c88eb11be35e4a3f8d7c91d7168c3b981b71a4234ac11885bd04ee07cc14f88e9801e084a473c8e311ca168c3b981b71b1a237c11885bd1a8a07cc16b800f1bfe336410948e589660b7c6a38dd291c710646e2855111ca238c4738d7305b23d046aa48e791ca238c16e82d51bfe10647168dc491cb22e46a348e391c635cc16f8d1e91c70b6c16e8d4491c30b4c72248df8b4608c49a748dd91ba00f40198ca091bb34bc0178cb287b3154c2aa85bb07b1231e2aa848b118d236e2de85f891b313bc69a44d38672134a42cccb107be37da415c5510aa620ac33788591a71234e335866d11a6359a46bc6070c1235847388d4891a727e46a748c98bae176c56848c7a59636f245cc6eb276922a6334866b0cda4e5c6ed48a18a52144c5ed414590fa4b840a2488f956a14a455f48879a3e04fc6a948599cb60b9c6b3482b9056351468f82d11a4d20ae6c28ddf059e35ca3fdc55509051ed602780510f6910662aa85510ff6100420c40a181423142412c58d0b2235ca40dc66b0cda38444fc8dd68ff71fec20cc81b1a2e1064724481b885e105c67f47fb8ada15442aa840325fa1fec710842f19e51fee214842b1a2d1d463b692308cab14b46ec46318cae198a312d00105ce41022c1cf4d05ce) (q (ReplayFast.packedGroup 6 0x1e0a10bc7830d8a085c12a942c92df1d944b74973a43a3bd41ef922292e34f3c37c86bb042d258e309896292df185c361496d8e32498a4b5c7910cbd259e4a085548f6b195c31b876703de4ba411f800f002255dc12d87b492c70d4412c49618bf24e2a4afc141027e061a4a4c2610476090419689489257319c62d892b184d202e3c9880a92bb068c0da80d292b7197c3c8838a8b9f1d6c2e7495980720f5a4abc5cd0d4a15ac36349558eee083a4a9c00f00323154974495187b216ba201c40308210d1e0208346929f1abca4e494d80824b9c01649238e6e248a4a3cd6b0342251a4a5c545082125266b59097274607244a3d45f0aea16ba4a2c5912b3925063b2834d06211ed61c382b30f6924d649a8e7d07d6574a490c00f124124fe0bd841092731e3c2aa48fd83da07bc00788fc926f0f6410a49359f4e3ebc1f28e7a92670c240db4931894a14f2497c7130b0d1b06a6986c10b0d24b62be825c92570654642488f911e144c28b8aba92532c5489b4927802e1fb2249c6cd09250ad615a8361124b1c5c2c340fd81fa4e2a491c73d036d24862df83d48d871b0c35f85868c2318440db491fa9a64e7a48ec473153923ae37186f5036d0f6e475891d1df60f6c77c491d87c60fa491f491ba12e1e9248cc7310e8d245e73c8f9107be3e4a05ec0850179244e3b187750cbd225e44b811292234b04487d1391e1a0f7478a490d8066163c897440b9d7e24342058ec0921b0f741ef8ec292171cb437c4909813a026c5344907827204f40d94905a6be3e62004c6cd0b1a0022481d097211124063338fbc91ff1fb491848fd8ad60852016c02d0a7d23ee3c7874291f3590c12e48f78eca1d6c37c48f589464c9429e48f389b24f32478c88d1ff123be0e3885691db4844173904491d7492477e83df2485239e396830e91cb0bbc26786c691c317342c344e189c20f4a46fc01310492376196957891b30b7c87248d787b2085a469c7450365217607980288e4b1c7c39291968bab21742ea48cf82a6061a463c2db05be42e2204c7a10811230616d90ae917342e496991de80bf421402f8b8e90b321649ea48a9abca472244cc75d0eda198a446c2db05be43f2443c27d069e0a0a42cc88710b22eda443ca8708ca2f0a42ec2e721d121662348bba8ca3166c01d8650908f2cb458f8b23164a2ca40358b1a906f54548c1482faa565652416c34b06a60a022c1c5831fc920ae5c98b9d08c22e52412c4b3057511e67e596230b7217ea233c46708f2118c626447988ce30cc23c8c308fe71fcc4128fb904ca4562412c26704e63dc2204c6110811206e1aa827e81b70e3406d81b68fff0b8417190308ff70b54161916a8fe73d7c877826d2135119e6148c2308ce309a3f4c63b2a691f5624092f08f9711ec07447c9834252023ddc38f025206ca3dbc6ab0eba525c69f47b5a0160d6a3d2c1cb015e06ca3cfd033108e3fc238ac3fd0e2a55cc22a477d836e00e478d42a389220a8a3bbc05d00b206ca3b9c58d098e38fa342c0ff0d0a313a3b7c3eb0456233a3b4c35303651d862cc93e48e5702240d946f3a17247741158ede8807101420186110a1519de34f86f30cea19dc32c87018cb606da379d6070d3d1b865aa8b3b00bf0c8444f40398072017a2dfc0390b7d1b2e01c87e885fb00e417e469580725902349c0392cf5034601c80d08cfb00e496840ed807203b2337c0392981197601c885c892b00e424a464580721912329c0392bad193e01c963a8c6700e470a462f80721caa300c039247517e601c867c8b9b00e4b1945af8072454a2aac0392c8d154e01c8f588aa300e472144f780723d4a251c039094512ce01c90d4893f00e4a8440fd807203f221cc03928ad0a6601c8298883f00e44604419807218ca1ecc03927290ece01c86e0861f00e431742d380724bca0dcc039265106de01c8776836700e40dc41ad9e0649fa0d2c38302aa14ec5f7416186523cb2086c03900be0f52071c0e302c2044a04fc47f16d901f62bb856f0bf100e616981a50072043404f822700620c5c03e87610aa61dbc27486c90df24e6c6ce956911d6166c0f187e1113a205c19582ef013e166c0868317273601f420c8dc50aa214f429f871d022e1a5433482bb115106960868317083237142a8853d0a7e06943ff939a834b00e4086809f044e00c403e81ad25b61f8c3d881a5262a127a0d2c07d021a027c11388cf0aa210646e2853d0e3a0694263807d25b61f8c3d8859d00620ecc98a8d7b0f761bcc69841ad8aa210646e2853d0e3a00e4086809f044e00c403e8e231036166c0f187e30fc21ec444e86950d9a34446ce93151c050696335830e8073027c0d28e93020622e4688803919e6345c27b841f1a050696476810c813f043418b81b3034a10e40db86c9013e329403e8d1f096606b46888d9d0dd655a46ae8d731ab6234c25d83df1d4106de04f876f036e34446ce83d91a3e1eec84543d9821a0c5c69e41b7821a0c5c0d981a5028606b604f85cb0206237a086c09f1a9a06dc16981ad276a00c403e86c90dee3444086822b07d652ea0d6c1b7035a0f6444c41ad85a606dc08184191b8a06940d685510a7a14fc38e815f030a0d8cad283830aaa16bc67982731c4116be018807d07b23a7c68885910ba61f8c3e385af04e634747348d068b5f01f472c92fb1cdd) (ReplayFast.packedGroup 6 0x278e397867c93c32e8c0fe8b8893bf1ddc10949dd894609724edc9ab179527661a6863293af4e8cb3849218fd607b449090f889f713ec29e49d5975207e45c549d38b9a557a0e7c325039d27065dd8b8917462edc99681f9138127461bd8ad6939f1a2489649cd8e1e44b24e5c0e917bd27263b38746938f0dd41b98aec938b27144e390e3044e3bfa4e3c229045a3aa24e2d20f21a208ac77449c3978a4c4c5ef43958f0e0e5212ac76504a927069a3940a93732e849c28ad6934b10b44d2421b809226e4110821b194526ee194831f175526e60248cad043a35424dbcb8d28162f124dad459177526ce02483d8936344c45dd49af8b7e25624d6c3a32a3d24fe9a4893e9357149c98649a98a3a2f5a4d2d129044a3baa4d1c213003210224d0c37106f22bfa4cfc35701f60afa4cec36706ee2bca4cccef1246a08ac86b497792ee475222cc2bb2019088e5a98b3916f22db422c8222932f14bc2938aca931f1e1c74241ad835a54624bbced907ca46ba4adc6bd0371254e85c8265229124361c681b28b1f2d542c748e98042005c3a147d989ce569a037c03100dd1dce759877307da0fa490d47739dd60f9c77945df881a3f0a1f1c1ef03da15ac47443e19e420f8494a83ed1e290f861f083e31e6110f6017843c87ab184c12c405780ae035a05fd45916c501ce0748b6280e34e84613405787aa50b405f807100e60bbc3c986c90902015c130864b0cbe4cbc7e787eb12a6267499c81ed001e004478389772b1a177c44880230fce265c4cc8e9d1ed10f561ea80bf00e2015c130879327ba3ab21eac7b5017e01c4039879304c24f7432f863727a24f1a05fc07100ae17b405f826103de3f3a05fc07300e21e4c32c85550bda179c1c781d90c26161c25993c680e701c4364848100ae098432580bf0fb21fac486895b03de07b42b585890b4e003c0158041042a0f549df8ead23da4ce499795ef12ee177c44a87b1106a01cc112911922361dcc802497d96c621945ab495b8fb224344a9c05704c21fac03887930cbe43e478d800f03d9243602b826125da1f663ec8fce90e72cf418c8b4e8fb31f64038879304c2197c31b93fc8fb3015c038879303b21efc13087b510e607c43ec48e596862cec59a8b4700d62cfa439d0bf2c7a258a3ecc6590cf9138601c84e103651da6665825a83e3337c6e482731a95014ead8805303e11b862b58e16881724d4205826d122119a640685448c3f07bc0f6856d002210122cac38f026a1da4980458f8dc2073e194889e80e31654a16858f29da015c0e784810c9609843f5932f133a4ce48ad80bf0c3e07bc0f6856b0ade003c009802b07aa084c87c95ef062a25dc15e833700e2267c3d582250fe23da48878f5b2241187e8ad826103da0cd42dac0412771165602b8261039e07bc2b693fc8b1f073c02b898e8aa347dcaf09370873f31745b4857316c5085e2dc86c6839f015c130895d212e456c3da8fcf03b2073c2ba856d0afa183cb21875912b653b43c893a30aa20e1c057821306920c5491683350dc220da0e7cfcf04c24ff202bc0d7039e1204a7b8057134609848fb895307aa15ac2ba955525d1073e4d1880500ae09848ad909712ba47dc0e794ed21f2268420f897c839f098411a915b039625fc0a1405780ae598c10b80570be6464c4d180bf0c9608642408805230e163c1cf81cf2325015e06b89a3042e02fc3258219090220148c380572326163c0e7839fa3124b2488b85b31d9a00cc1f5804f1aad073e05f821907ba24347664057842e268c4028481017e086413085ef0bd208c432c865b00ae34641ea4057a30e46542ca8ecd0066445c02781cf073e36a48c489a50b6a0f7c4398073036e1eac30f87970fce1f6498f80570cd223924d3d01f05ce465a4d2d1952316104c8c349a3842e1ed24d0d46d0f4a517a3dac8bf214e3dec1399194842f098410b89a1066607543c985f324624f743df88ff0c6e169c00b87b49343085c2f98ff4932b321462d95db160d0cf66d78db5067a368217dcb1505f5085e10b80bf0c9608647e780d7090220144ca94ed265e51b4056899b045e25dc99c899d133e0fac89f8f7d04da46924cfcd0d000126762c7858b2349266ea3680ad0156075411f94832592010435692e72115266613694d4932f451c20d8f6c932b085c7e782610bde58dca5e49778b5616cc2d883d52235252689d918304da3de210bd475042d24be7c584131ef9085e0e582610f7249744b181d9017e192c10c895d28da456ca2f866f074e15d42b6857d0692560410b94ed083e256c5bd8949100a43e463e8edf236a477448691a6842f51b406b909722b6257413082170cb60cb4b1b81b712ee24ba478c59724312236478888d05ba41c24c9c993058e0b7c81d4993a0e20b148fe4307835e0c1c1504991811247e24c7c26125d90a761c882a1053a19f405990be931b4e74b0689788c2f185c2c3498b92f208da4c3c08904b926169d9952693070ec46d749258b321674af6910c8e270d8438989249303167c2e686a092ff168ca5f497b9d1a3fcc1ef816492f316f42d74977827e25d626d81012812011c358421781ae196c0e588450bd251b4ac080ab015a25748ad85ef0be654bca4186ad09d2193ca5f838b070a08dc3988217083124be2c386c7083e0e1c0dcc38d036e06e449742558c2e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x557c3478aa487670e3c0db86c509d10d7e02b80af07ee09e42e5846101ae115c0e5835f2a5e086c398865b108a5284898887b06c6219c42f88b7225a1d1c4d186890a222f145d5946f17aa04ac9dc8bcf020656b21afcbbf2b7a2e8a10dc27901ae196c32c81cb108a0fdc05780570766086c5ef8be106be2ea41c785b52c1a4fd44c08b9d0d1a2a921afc05704362f8405783f717be0ecc13c85cb05e622ec43094831796040c34585332b59086e05781cb08c2015c13c83f701ae196c32c8457108a54bc2f785e90b9644c41af821b22c90ece02b83b301ad118613c85cb07ee014c02b8b310f0e19943c8846108ae120432c8b2516462cb40e29313294234fc1b1887b0d561d5c45b84a30da62c843449693101a2caa230c66500ae02bc0299621164a2cb4591846122f919960298057165a015c0298b3307ee2cc413c85cb121e2c7213cc1cb015e199411f8241108a2014964917b00ae072c4228bbb04f22eda1d9c457076519961fb805300ae2cc433084572bee2cb21fbc0af00a6015c33285f30bda179c49d83f70902196448d862709ce47cc7368de70cf90fde02b80530cca17cc5918b2d0f26072c05792f1164a0fdc23084e723e64882332c793039602bc360823f0482199487982052c1a20444b84665815e1b041208805047e139c2b385cf0f26072c02b866508ae45ec1d94665a7da199421d95768d83014c02b8b2d0f1a07143308481164a2c8c48d91ff163652ac3bd460383fe4efa2e7c5f30c061e4448994ed0f7e23fc20f80168b6b4b242dd925f07a115ce32b81b687ef518c9c1421b8d5606e484641bf977e2e345ef8bc529562f5206ad62f048102be02b831707ee07dc06a8457090202bc1198333065a06fc3c893dd00ae0c5c1fb81f701aa115c24080af04660ccc19681bf0f22072c02495f9212e25420dfc573037e538410d89c7226115ce5ce8bdf17522f843c386af06ea48a2276c6c1036d0ece2b98bba815f072c02b805301aa2cb4240845707ee07dc02481d7062e071427685b5285a18f405785cf0c0202241d98b312c861edc4ee43b38e5e0eca2e7c05700a6035424084ed23fe16d63be892089db035418b891a89931e4c3df40d587ee0354119866081ab0fdc0fb80490cc216f406a8496887707dc02480d50eed0f660fb804927d651442e783d887ef0fdc9df831700a6015c06b845709021df4490832d09da015c4c48ba9173a2f7c3c3843b15ce0e5c41188b709921a3c5e5443b80ae4efc5c58481178618d40548bdf08ae16d42e582f31176214421d906307e24b5c5eb45b58f2208ec02289132bf253b42da90f89313115cafb8988934700842e58731139e1b4a4c4c48108ae1e449df8057171a2f1444f933315d64c4ca50836310ee4cec5ec44ed977e2e4c5dd8ba30d5e13b45dc4921862e2c945918b2d16621184afb477d86620ccc5968b1f16362c8c592806b0ef7139c59443f783964efc18b80570efa035c22b848112360cb40df8b8b17522f845ce8bdf17762f0c0ca86af0ef61a3431a8bb3071a0fdc4c485cb0cb6196411a85e90bde1b3c0dc88bb117a1d94435885110524c5c97194cf20c60e5c5e983bf07e22f5c573812b2b5e05540ad83f511de1ab4991897487ef015c9df84570902246c0df8b9d17c22f7c5d48b8b17861a34357823b008a48f445d8851299e0fc435183f6837f06fc5d68be517421abc2768bd0837f44c4a50836306ea423443b8b83172a06fc42494348ae72f04aff85729237014c02b8b1d16662cb41ba8774921f1a34ac89024920b071422d477d862e014c02b879306662c74599837500ae014c5968b330eea4bc49fc85728eeb115c2b9472993a22e822eac1030ba916d60e490970ef9116e1ba872886bf2efc44f8be506ea270a13cc45b01d1086e4dc8b9c80a70864029835f0b6a086c13c85bd212e125e87881cb0eee1e94109427986be086402985b504f2015c24b89bb0dc3497c2744497892e42921afc05304f208641af96430dc24ff4a1646e1a8a202b4a36435f80ae09e418b86e108ae014c10c96430396211406980ad25ee4e0c2a3821925da50241af46e183962114029821925da015c9fc929c86bf579c0118413083642a473d405383960864029835f035a1b84840960c86bf014c0fb804904320d7c370812912360f8a370c21928ea0844370820e86bf51d402989a306020c5c13c821900ae129c33084570a8e0d7cab790f886bf0c5cb228b9d2bee227a029c2790396211402b93bf245a19841af94ed1f9626ec4f082190fd63e548e0890500a62694487435f843248b433084570396211402b831706be1d7c3b387751242151e0748bba86bf268c10c922d062e198422b87eb277e09e40e5884500ae04a40f681ef1d5a3ae400880130ada15bc84b84050cbe57e4a7683f708221e44aad851106be0d8c4d889c3226e4e1c2a349a384320cd413cc1cb043209e44f285e7134618f432c93ea934751d44f285e70bda09e40eb81f700921e4c10c90f113ce1b7c0db87a1061e4ee4ab481cb108a51444d180ad13ad279e37b89e584f21e4c10c89e5035a4f741f149e584f208641988081138318f4af5427992ba08644e089e5092e09e42dad34b22b616d24f2c6f71383588c9df87930396211410c8057245a27044f0865f0ece24824e0c79304320c5cafc89211381) (ReplayFast.packedGroup 6 0x2c046308c5f02e6315a30bc363047e172c30b91371329185e11b880522f5100e0ad861700ae014c0e5948328da2114a6e952f212e25749fa80ab015a25e435682370a8a079c97384028c2f53b40ad96730686015c4cd824087ef09dc745434382b61e4c2f993dd00ae056c2f99231047e425c0e58342842f085c58b8533161d056e30b858f02b6185c1fb86df0bda179c02995a12a2e257418743f78f22015c9ee865f0c6e18e4af5892703aa424c1fb4617a12e25748ad87a50c6a1994b21956700a6056c02b946d0156557c218825f0c2e09f2360c37f04bd199631a951712ba014c0ad95a113c518d60ad87910cbe18dc02b915b28da4ee497b93f51f29129607d81b2839301241108ca882b7056c02980d712ba196c25281c9100a1684975828304fa4ecc2fd8011277e593427b41c9894a163c0ad80570392185e2d18581a2b64d3c9dc44a5a2b6257484b87a502b6035c32d951700a6568436f80db12ba19f42f684a5050609fc0f986132ad912960ad951712ba035c32d80532b421b7c06d85ed0cfa456c02b8389274602acb26827d269e4e4a1cfcdaf073e10a42158d12873f397c2168d0886bb334c6e4406b96e22dac5a8806b166d072602b805304fa3e6c4388f9482b7014c0ad8057212e57e40e48283068e0d720e4c0d708ae425c029815b2822015c1b181c9100a09dc82484a50b1e3dcc87f839e868f456ca36834727711296a768793094a1be20e4c15b00a60df4a7680d70902015c13e86670b02163c0e445818f261be42a2956f0821132e46f81f288772b241bd8b6887ef16044a1415b82b6015c029858f01ae12041fb9365087609fc3338f9488770fdc06b845700ae056c2c78363071253848248f7303290fde06b845702b6015c0298283035a0d8c0ca42798156097a0cac58f226206520e4d15b2ce6015c029827d0cce3e549fa93b882b7015c3c9865f0c6e53b437c93dd2bf21f54029815b0b4e07cc9f9962f002219e484b8279080a0fd429e92de82b7014c14183890392056a1dfd2711f79088e606889f2bb62bea02bc22300a6015c3c883f70cbe0efc1bf8431050656dc33d909727190fde02b86f7046a08cc84b895d22b64efc09f843a877f014c02b82230f22244ca76865f27ba107c1fb880528da4bdc05442178a6a14e464a419596a62dfc5a38b7d032a2d6a02bc053039604fc422805712060a0c13f88050cce252a02bd46d0156425c02981cb108a088c02b8389042e08d413b88052bf20d8499185450805085e111805700a6425c4ae81cb29ba211413e8667077e17bc10b43bf847616bc2b58217876a252a02bc2230666014cad0946d015a425c0e58845027604fc02b837d015e085c11a88052bf20efc1e990f8877f079c358813b027e132c1df8100842f014cad0946d0156425c4ae80d70396537413e815b04be59342ba857d0b5e0ae411d865b042d088ea3680ab212e25740e594dd108a015c4aa83350f261bdc273865f044656349168507900a02a2265c2b71e3e0ae2111c22316c5129613e93672c5d11863a4880d0a7d02be4958c8680af015c05787910faa072ca368333027e04eca6e895d212e02ac21d8235100a197cac680a88877014ca3680ab039656843c8828304fa0dfcb268f5104be197c34a8217836e25d410b43f784fa08ec1f7d5ab003255da057c0af00ae014c141827f046a079c0f4967325d6199c1f7894a85232c5444f969d10ee4d14424829087df02bc09f890285230a449c28c371896418c5f8429195de0a4457b42178afa184c10b81b687b3195c30b43bf84ee079c1b086b10712129429e895e867f008439786ed2259015e02b80af067e0d7e37b8334867f1e4432f95f9066a18dc31c88e8815f0d8c06b8457062e44c2054c0af0151086e044825e80af0cd402b86f700420d8c0ea81d7062e48b44b487750cc1015e37b866108ae086c40287930cbe18dca3692f700ae252a13cc3892b5609fa02bd097027e0c5c02b895f06c614449ab421b8cc2115c3c981cb062e1efc32f93dd042248b409f821b132e014c141836326ad086e029967502b506fe57a837b1859056e029915b1ea209f2057c0230826106c7be40a9804653547c54057a8f20632029c057015e086c02980a904f22e741938bdf0b9e0d7a054c1cb00a6211410d80af00ae09e430180d708ae056c2e783b3037e1e140e294a1064e21dc5c18b95268a02a431a94ab17320cfc92f41bf838a1e34a5081bf10ee497c9a281f7136d056e13c80d708ae02bc0e580532c1a040c30188452a5e086c02b835f07660efc3c281cb2c1a04a41c781c529420c9c43b8b83172a2124a559063299e2e645cd83f10d8a20040ad94451e0a1ab42a243bf97ca2f145c681c50f1a52842968f3d037e21ec1df951110be123c5e7942309950ece5df832717250d7e02980af01ab1aec9e385f30a0e19ec06a42798436015c02f80af00a61e4c2f9823f048248c447f93dd2b7620449dc405380a6015c596805300ae086c3c682792cfa015c02981c503961e4cb118b2306be120459284e7165252aca3a8b1a86bf10ec98c83d884f3014c02b821b163e0c6458e421b839602bc02b83f704f2172c230952f108a035c22b86590cb6086c39883b306be2f7c5dd8bc317520bcc45d886b103a51bc5e9812b27724fd45e583b107de36bc1df864f173a)) (q (ReplayFast.packedGroup 6 0x275e0748a8a93a3021c20349cf88e211b453c49c7aa0e1864afd49c38a8a142a4ddcb2716ee2dcc53b933116d526e6a2c8b2c92b70054033959512b64e7a48fd597123d26de0638f9c936726cc16e82c71d4d26ce77382c31d69269e1298586934b3b3c1109118934718f4210499f801e0f5a4cec1cf167a0c9c5b3499b96fa0c9c5a3499587fe00a24c4ca75267e29e24c2c5db17c525e65398097159125d6309871a92e30fc44ef4313a5920c4a27acb1f163a13d4590496996a20c645a0495fa85e11524aec4891151251e00a848492871154242493b8b762562481c7b50f7e0e1246fd2cf11be240c8cb492f87fa1502495c453125302e4a284921a15e3b54113917c8b8713dc2c34313a4be0f4479a85c30625247604e809b14c5246e539847516c5244ea5a85868d8f16f477045bf836e16fc36342459ece091485048799b320012372d4510036507a36cc6e50db20c3c2e68878921f005454b490d858e428a476c8ed21a1240e16e90a691ff03dc15e48dfa59e45da464c4771239221660d836b18a11e7e7f48885059e0b9c8a6420d8d761a44106457f86ea0dcc5864425aa7231a4616441d919a10742129285084e3eb21a5cdd917950836106830e86070c0c1a581b2834f15fc3cf419f834e067a463c18102f606ca2eec2f50bb9230639a84f6917720049278b40801746348e5916f2282002c8e447798ad64f82252c7791fd503de07b84a4911b44c45a347638ee21d8c37c4885a12a4282438cb23177e17645de420d841a0a32437d0cf04f91006306840090c303a45a3485f81d2309a428d021096a40a2422cfd10afa3b8a40ed24b057a0d4c13f481b86f65162406c0fb01ee243415c48018ef6429480e82e72309177644f85dd167a176461445dd8bba2d223eac60d080d1ede17087b68c471f547be862323411f563ea842908563e2a3ead1d7085a3e1a3dfcfcf06921ed23dbc2cf22d51e9e3c786f88c23429480e82cf22d1183630686108f4b1e94af8461784c2185a3d2c4f9249d1df627c84ac8ef7231c7f582dd20611de617290b88eeb23048134757a49e12bc17a4747934e429a358c69d061d193e81382e7239517563278a8885eb175417a440f8d621ee2206c747081a103c7c5440d884e10347c047479f0646dc20d91c8881f103c8df47158a5e2c32388d67f2a051c1e12b8fce857f0d4c67a82be8e0350349bb874a8da3444c88c90050646448a358d5030ccd199681384c52395193e5e5847f179918be8cb901f098e461a30bc7b91f9d13462bb84d080af015c5af446b91922c642ee8ace813f49a45b7926908d6027a301d4fd0d65035636180d48047026c49780228c0340b485a82cf22e5067e0cf818481b71e4c06d458586ee21ba21ec4bf0879002e166800a8b03071c3174497892e531a2bcc371138d125e1b8899c89030a4c4a340e3806a038a191c4c706451086a6487a6839307246d244198c7e1c52201c03f2a35049e093857887ef1a0c4cf40778e2201da1f9c4f90ada101c00f856f09610fc60fb89b287470e8ca5840ef897e03ba1ecc3910c010d1e1bb8b4a85f707146c4429183b61b420fcc1f91cc507f617082e320ad07ae7f5902f04e63cea0adc01500ce0f62096c88d2099015e5fa81fd18b1014e0ad837506f62bea00ac057002a4f1c02940ad8cb2196c2e440ab862252cc09640a180421ab4a714053a12e015c1c7915b0f4a035c2408347002a02b402994ed2bf251ac18a81f7092e4b242b585750aee1064350946d0156425cacd92f701ae115c050837d04be141c13e40a186c60e241fb94d90a8a143418b81eb2c8a0a4405091ba83d70bec49481eb18ea0fcc6404397910e0e221a3c015015a015c1c7805301ae425c8ad84812c8609e42cf85a10b4609f4141866728da1e94055825f06fa10c44a54279930a17ea00ac0150f26076c3df80ad00ae0e3c84b84972c4507ae6438781072d005602b81db01ae014c0568481068e53b413c840305620acca08946d0d6207ac02080150eb2128c3bc946d0b020c5c0e59675100a115c4a590c70cce18641b183f125ee15d4ac080e921f22c1c6438539072f01c463a8bf7160e533caa38396880751b4055842103e6004c15e857d080510862b68403880a141a13cc05302e60d1ca7680d70902015c09480ad071e014c13c85750afa425ca3684972b02556c07f908a868f035c0568057071e014c32c865b2c86559c1a385a30bf613dc9dd8013057a276440d434782e609e60e5827d28da537413c434386863e2ca108f8286870d0c8ce842d23910d0e21384212349088e00c821282e709f41a4828282b72c5c1b98c5081ab52cc38340ad82b6015c19680d500ae16140e580d3065a04a40a180ad01ae2114301838f00a613a4980925f0d8a200407992c92116478c35893992b9e1c64a8b870082b7072c4228057065a014c2e7832d039604a40a1858501a613a4980880101e60dfcae586b080af100c3c881cb01a6425c4ae94dd015a015c46b89792bf1015e0ad805308060d0c02b952f0396034c0559483015a13a435680d708ae53744ae915b212e040c3c887d5047e08dc7a285cb2a2e1cc49c183470c9e13b4442955f0e861d041b18511129a0fc430b822302e618d618c959e8447088c44f969d10ee21241908c09299e2f9a0b9c32702e60c6463141738632) (ReplayFast.packedGroup 6 0x15ea2c8b468047015c4f5802280af008c2f685f3275a1e4cb11801509ce1bac02b80db269e4eec43989690f92559400992ef249e4c8c4b0863b0cb226244c988e481b7015c01185f30dd61b7c273829d0bda179c9d69623002a019c141827d0392196406d821b061e0e0c4398391036a5594acb930b2806553c22a88e5067a26ca10dc0230be61b7c00a80672c464eb414e80570392196406d827d05061e4c43989690712086c977824d0f9202dc356421b838e260caca86eb09ce19f434a86132c9a086c042893b120e11544bd88e483931e4c978890104f9015e01185f30dd617b49d687932c460a1c0e480570cb24d3c265832280af0a1c01185f30dd6139c2f693ad0f26588c33192f126321f647688057269e1b4425789ec853b008c2f986eb0dbe139c2f685e7275a1e4cb11801500ce0d0c32c80db053a59749a587c92aca004c97781b7061e258432e87a1249e0c8c1b6805714ee2dccb158b58853b0d0c32c8457004617cc37586df09ce17b42f387932c4600540338287053a1cbc3a1830f06c607c44dc429d8dbe005403380db0bda179c2f9829d0cfa0b461ae8dae853b1e841b68fcf0f6a0a741ea42b592fa2c8a12ad5f9225903ce91292af113d008e01193ad047e03ca0dcc117023205e42488906832b5adc2424133984e046e1938c84821b25e459140f3a9da3f2c2c74063838e4e740c3402380c6008c1a1801500ce03cc274810d04fe05dc0c1848502661ab405a839f11dd04361a1806309d2497c0118457021a0d8c1be838304ee0a1c11b8194821b00541a1802300c603cc274925f0232071c32c865b00ce0a0c2d193db0bd204340bc811b05a218d4a01848502661ab404288ef1b5e36a40dc82c11b4106e61d88438821b019c0c5810d0e89046e1a1806301e613a408c81171346008c00a82830b46196c32c93db0bd2256c0338179090a04cc356808511de37bc672841b1bd50436099848481e71dec03140f18022079cb21840680c7018c0118343021a08dc0f381b904fe13a497385e90bde196400a8067023603c407982b507121cc4186801500ce0954208815b0ff21a1a186c30d0b0e04bc21f8f1e861b00542be955f261e12141fe853e837313a41a1810d046e008c13b806303ce17a42f786590cb60054033811b003e06e44a5891f12b6530c20441b981e217a42f786590cb6005403387311232247c4a640638dc2018a080caaf064e2a5a031c30d0686196c32c8023021a17bc11b87c9037211e41c4801500ce1cc4ab281b70d2a09dc9ce81e709d2019c095878304aa136c0318101132a121223cc37f0a8a188a21cc89f0642302a0dcc343021a08dc011830d04ee55949ce85ef0cb2005403381b91f9616d421f896e837317a42f786590cb6005403381b907121cc40db84df09d106e600a806703721c4c3b284df0cfe16fa186c3430cb61964011810d0bde17a4ab289d30f924bbc00a80670cb619649ce82d10c4e09fcaca894a85a310e44d38912821b008cab382d108f204341bf8ebb061a250a2ffc085120d043623c93db05a20d0c0118389021a0a1c2ff8173061904361c6813d0b76221c4838447021911e645d85a308f2250e2c793ac91770d0c3e492ef2aca0b44b2180230cb2196c45d837f04fa097caca801f0c660c342c78f949183230415548bb86860a1c168836308ae005445d85ff050e497c5b0917b28b2266a2ffc58f0bfd22ee1a195650cb2196c4c0828709d2136445d42d180460b44481d3db05050b461a19643004619643e492ef05a2537c2dc84a305064eecab6827e85a3008c168827108f10b46ab283430cb2196c4c087c925de559cb2180230b1e0b4448185a3277617ec13f8011002616e412f932509623a6c8bd80569207163c14385ffa2f6253a168c0230b76537a138c5a30505008e2e58015004625fc14382372ace557c37086a90b1e45a48c190a5230a0b4444f8b1d167629c413885fe8047008c3bdc1c7296d1a66314869880474eb4011897f050e08dc2c7830d120659f219ec33d0091008e9d680230dc2017a011c77b07160e149d686e1068619643e492ef2aca4e7432d80150b1e2a4c2f7823725d2004c412962d0f72008a3bdc3430f924bbcab2939d275a196432d801500ce283402f830d24be3f2c2dc877b0b464ba400780132a9e18cc48987b912851dee1438237163a0aac3bd4a0d8f924bbc2a887b90151282e7bf83df1ced281e1ef91888c4f189c3a142f385e62b62063cf7b231a031c7664a038f2224624ffc62100c527ee3618fca88b7070422d494f96ce2d3c5b48ac9129e2d7a029c05308f629b231ac63513f51cae042872a93f727ec44f49fd88da11c454549fb8642301a489c439122527e6079863293ef25b43dc940693eb244449a842f085a3c224f9c38d2a561002484c90923dd246600a8067123127c6398930e93df3b3c2168e7693db3a6c74b8221200d0db658f8b3316422c9c595836d165127ae3c989e9802a279e9c8865e93cb249c25149e3888606ca4f0c73505f9249e00a80670c6e18e4493472781d22f820c9c77f0e4e064a4bac35512e9277672b853c934b03a459646d1850e4d3c191c9a50da20884191457fa32e465438f9190826704cc2bf43239dbe3b241918e8e8edf3b5485791c70ede46724ecd02f202209b479d457f817250aa0dfc57f037d))) (q (q (ReplayFast.packedGroup 6 0x1c14571905315bd00760e58a6503862b7431683170666007456247d78c5a072c53281c30fad191e0e58a6503862b743af862d0eda245451d8ae90fea592c2e585db10fa2b1445183330df2139c571905315be191c3828ad50a322bb251dc78d0396299431d8adf0c7a2b540e18add295628e62738ae28faf1f5c576447395ce11cc23a88e395d2005453247bf9f9e1efc47182b6946f0bc483649c98ebe272251ac65905a6274a0cac6610f260652519c015275d0c160db83050d29251e11880228e8b00dc8f241d983b218844a345ff8232045c0ec80290e8a17fa4a3c25d04b612443494483928e120a33bc6eb0ced28c68b98ec90456428a517cf551cee08ac7c44933a986191c4994a2d9d023f6c1f28fb48a1715b4a5f439f8f1e1d4c1cf88fa867b1c34286850b0f720cf2514d1371775289ea2c8ae6944b067c337819f093d1c968d683e5239d1c8e391872523bd288e8eb872123b125d62598975036d28862c9858b23b919a6334853e93bb1bac39449db89a2557a4d5d28d13b9017e02f8a0e8ea71d7c3b387428d9f1d4c367430d9356276a0b2c1651d1208ac1128fe7061923266ec8c788c3323241b986188e5340e4aaf468ba8d21a2c5a645058882022c28285c880d701ac5af443b887602fa2ecc6f50dc61154475808b0e510f4e1e983d1001e584a235c46b15922c2c2ec8b08943f44c463c4847ac46424c4234a1d886a220250dcb27165a2ca45908b2b038a362a50ccfb12601262e4c58240942f508c84f8ba08a6f14dc295852915d9285639c87330b91249649290e6941b482c90884bb240d14de5f0853715cd255e4ab81b693332bd45c98c27278630923f9c7f30575036e06d89988a0b1414203492da4be588c274406b80d62dca0e8c56b03a11ca628287d48a6351645e543538a3a2e7429893a0811302241a9892d11fd15e64b789188a3b15e4394437186e20dcc56e42bf8a3a0afa412c05f14191ca641287289427468c4c2cf8910e310b48ed47f3aa0a1b822c1d0d910e252344c241d3a28a074c1f287f284cf09941338582942323c485b858b21690afe57f852f18a1098e30482628397035c0e580152b12034a07bc1b301ee0afa005d1c9231a4504135800a9097303c5a3482b9056212a4eac9d5165926861b3837916b90b26164901a904b0ddc4d047b7a03e1edc85346e18dc22092425cb9517062e6c4258b90935726ac2998be0896b130425a91d2941f3cb45ce4a0da2622e724f1d13117951cb673b82251ed108a68e390af045245f2322c4bb2339148e00b872d0c890b86857918d05c2409a290c523162a2c5c2908b1281930704a1b80c88a3b14b429c8afa89a7473425d91d88813102461d853318a11026293852d18810b5e14980bc81b7036c79582291d5d0b564f182d705b20b5488343f788120fdc628851d188d098e13184d28757323c1d545238a5e148a4e3c667138d0afe04482be94130dc45da448183521202264c57b099126ce30789b290bb076c42e49ff80ce005450449578eba255a1a8c3512cb12636ab2898c8cef167c33b44d38592134a474c78f11d110262048c3a93db3d247ef84bf1fa514c65d08ad70a622e72090cae715d2048453249b3852e517a476c32d2c19236629d84b088ef11dc2398475151911de545847717b91afe75d86a902521a4a0b0c89f163a05845ce41318aee1afc0984341868246320dcc39103710b5e87082dd24b107f60fe89b305ae23647f842d785b20b5c80141fd91da07f486e82e51fdd278e8f3920c825b1224965812c93670b6c16a82dd20bd154e0208552934f45dc8c282cd22d1148e29c85229347557492646438fde113c32183d69337361c8e146d18f521d2c368405380a606fa332c665238921ce22884a710e52656925818693273a3c81683e52045250e78889429307473481584bf23b1260615e85b4929714a426646b384021aca447c88f12952216442833492ff313c2bb8f0092fb3d4422a49798cfe114a370c38d056d16fe126829a87cf16fc37083e707d23cca4b7d61d016e02ec1e945238a46326208ac115057125a600793ba92c327fc014487990f201d24add22d06020bd24aac22b215d253e263919c8537124414d494b92962ada4a6c52923b1252e561851d1579250e556847708e62aaa0a2c1450aad247e8cf91a7096e468248cd40d00aa1d2a489d5fd0972543a1d5c3ab08e631da472c30119f5237616587b721452326609836915e922ee46e823a86cb2fb41b28bf2910b1b0c2da4873889e113405c8f0690831364257480da26230ea3fcc1ff04751f660d481a103091e0e85791c704563b52389d0b323aa08ac76c46e19e1e0fb494546d1894e083caf5805908a919fe05a88408c330d9458145bfa56249f41f58f228b6b578c19a45179b6e278a265c13f29c501de03b82b688f305fc0bc81b2887311bc2388a7a82470dac091435783660d5c47f44099882145c61c43fd86ea0d9463543f78a2614a4625435d86ca31ba1adc88506ea0d946384359838e0d720abc6192b7e0d6c1ac868102ad0c8e6b68322873f1c3c34a436d81d22dca19ec33d2b7d0d760c693791d750cf630c9320864708444aa83f707e10c3675a910b044a4242065c09901950a7640682ba8417232454f41c98416072210dc1cf2cf9072609485812725036e113822d2209) (ReplayFast.packedGroup 6 0x140c20346c1802a2a9a323c9ed0c8e40c425c8fd88c8f12dc2628f468c873ff432190030972440a321c4b7098a3fea2f5c5eb169a0dcc56945c7a3c6161c10382ba8b331e1c3c68c848aff0a0c360827c8ae7530c2e3950289cb168c46d42c3887e120a08ac2c30ffd01de9918115280e01da1fad23907ea11543b284e48aa7106c94d44f389e614e42968b0689e71c5464344e18aee005403386c32a4e128c15e4485a3ba3e348da90b91dbe254c2794473831a11ca232d3d708ca11ec6184459831a0072227c57f0e46288a160d16b232e0b1c8bb4249934e0b0416c87fe8007224444a87f10f62092400180748897336c12f43c1a1663e1c13991d686f322844d48be086cf227c1908c10833b0e340ce81a902a6154a1b0c587055b081c4fd429da94e167c33c8656852f0a5c1e08c4310ca306214bca99186258ac60a41af852e09f207eca0901fa2e841b38c2081fb1c741bc908c81df0214323403982a60e340e5806709ce00e408b8119120e124433f80ef030626ac4e384af280e14f43c794c50ae617fc02c96230fe503be0e580670072045c0a9838d120e046433f93f5090a107201cc1c702a600e40e5848d09061e4c31d818711ea1b7c32f403989ce071c0e582ad01fa00e409280ef251a14f44fb896f2a0503be07e81af01de1d7c37a87c908a503be09281c7055a03f40d7829d0a7a072c2738039280e10640778153071a112c1b083312c19112e0e580670ade19ec259890b089603b21b0c2bb00260edc1a1429d82a60e040c241af824a139c0a9838d038e06bc29e878f0e1e26ba0d7c0fd09ce054c0e3838d12b215dc2b3962303960ab401c87192caa0a72092c1c7119d00e60a9838d095e4a3401c8869095a4e2c38c896d289e15dc4ac840e807312bc1c684fb0a7a13e41b08451024a256401c857528be190a092c44d1366113a07ec4e7038e049425788cf13560ab409280fd035e139c257928d02a60e340e384fb06c20e9c2cc40fd89ce12bc1c681c70ca603f44b6856f076a2402092c1cb055a03bc0a981c710f2127c3dd8125030a0e340a984e1154e0d8c1c088cf0a7a1c64a03866708b215f42b78405076a004471a92e91ec226d243cc153038e061c4b48381035e0e3429e8719280e021cac6859991d64e4a156c1c72ce903bea048153038e0e34273893b0dd61bdc19b81cb0d9221e4a818aa7204e45f48e5919d0b32131c16f803d055a03bc8b784af238521e6a048153038e0e34273893b0dd61bdc0af898d0396008c4a19027235645f476a91cb233a4474768802f00a2131c16f822110f11b6eabe93ce8ae71e4c1c689cd0e661a6c34e86db0ae525a60e393d892bf268486949578e7e1e9a17cc66b05f1251e554847518f1231640288c48ec3131c3b048db8462236a087c227021d247e2cf8cee922b17f49d980229207166c01882dd044e078a279c59104563ce41f284f291f71aec3d348e3846225a4a2848e1846a4eea3ffd205000e3e3a3e8c4f900a91d1e97a80048bef1824303915c8bd70dec1ba8ac689a31d742da44a58e8e1ffc25242718b3e1bac1df93ee831f06dc17e9415031d07861c181e080f30e0c13884d100f2170e010878f0bd617c43134079870601e4138819f050608d49c940798706134424e92ad00f240e49cc82830b4617d42dd908a89a31bac03c8728893b1d74b564271870609c424e838327b6067c3ec8079038e4e4c349950d0dee17dc9d584d10b7226021dfc7390e6617342e141e1900a0a0a03cc7912b9200540f084850fa217bc03c83b5077d1f46a0487d1002a078424294ad28a2003c9dd849c8fa30e0c011833f2ace557c0f08383002a1214254d0752259078647083832812127446287d90706238431d87d12812127425481e10b4617ec2dd84551c1209fa0f0c79100421cbc19f88fb146a078401148e191c64fc447048e3870600848968731120523861c1828327b6231611a8946914f1cbcafc486980ce004c00d8868912f26540c6414b82960a7a43dc5a127651fd61da83b70ad6267a0e8c1d10b4e23823ebc4df135d1e262d088da8f0b26440c3414d972e2a6c5f68c39187a053460b44d3aa824e643848740896b247c25a84d28d6319fc4834647a17e26cc0db41758dde4d8a061c197018605d231bca7f172601b458e4537835e257a239d2c301620072237c1cb0919118eab393ee826f04dc0cf431b83ee01240eb86b0803b2b9c239801d0a3a289a090c1f70515007618d8121158a52840748877065221b400e8aea86372b640908ac515ae0c6c074412182422ba407483170b9e11bc575412188c62bac0e5864b024211be1938ad688c7072c53281c326a6220c414887710da118c56c864b02420c6456b44638f1200740e58a650a3a584200ec01d12721c3c3868ae115b62b9428988c514710f2633680e5112d0bce351873512ad0076573846f15d218f456a863b15be00545328463003a2bac56e862d0eda1e14a908f1710f621dc03688b7268a2124562937f25c607dc1f283c905e511be231801d15d62b743169209114e21fc0e58a651eae2b9a231c46315b9007656e801d08c7118c56f863b08de2ba2231c46508c6238a00ecae7122a191c288801d15d218dc29b8ae08c6f18e431b8767002e430200ec1cb14ca070c56e875f0c5a1db448a801d0fae48bc2e586f909ce)) (q (ReplayFast.packedGroup 6 0x139c257833103960d340d18801249e30ec5cb824b1ec10d3602493c70d76072c2aa834d070e0e14319892307d7071c43443d3865600ec50e42e58baa14c2166c2cd0ffe0b9481a8e9107d640fa166c2cb059a40c21dcc049022e04640bc86b08757012433e43a38d820eaa1c8c6ed08c50e36008838c871f01240e388d2871b007c2df43778d661082158c013056202aa1b8c0490bd200540338791083e16a21acc7b5016211621a8c0490c1e27821a0cb97173a14ac289801d201e2e6a19ec33d0106476a19ec98523460cf48ea83f3258a473a19ed0b5130a468c8ed842f06a10be68f490f885a3068c22a4291ab2a25f2112c2251f1208941488219245a4d944389368844b0a4410c922d26ca4da41129121085a1cb2160c67911150a4673b922d04323b749b2842d1d9d0356148820501a909ee1ac864c84d709ec961885884d318eca81892a84af273447c425383962a12086c37117260ddc57a40d784d6459c1348fe4812f172c899825301ae04341688096821b172c89987eb04a6035c08685db023e3b541608ea4823f0fb44aa410d8b9644cc08683ed07ca46ac08f858309ce00e44dc83d312de2c8450d836312be095c1a081550a760cf208fc7eb1151043608685cb22661fac1298ed51d4a11f459782731db904362e591330fd6035c537810d08723b52086c3ed1151025e76a85cb22661fac857822b04a6035c0868097123a29ba04bc7eb215e08ac0e683e52356025c454801d127a139c59689b912de0da43c5952106c62c6c08f8b2085a31fac1f68ea50872176c160cedd04e62a3423d8bdc812f2b3c04b8b2e84a73e0c1f68e76821b3e0c8e390af1daa11ac2c1822b012e29ec53e85d702190356129825101a9002e8e1800b0c8a472a124c249058107ee8e3917d23960ef481341f1a38e16c48d541b58b2e16448ed407b843201ec91641ab8c7a43da0d1ca330919034e1dc856f2aa50246048879480930b44402855f01a6068c36482f91b4a0e346e7936f009207dc3b883a28347172c17c838d0da622f441481a306c60e520d1c1f119be0e3c0d181ab030a0a0c1fc40d3871e348c6a582f91b4a0e346e7936f1b420b3c06986ed113d034e0248dc70b66352c2c8838f1a460be46d2838d1b9e4dbc6d082cf007622043ee879b0bc21f6c3f380e503ee06d40d186ef195208ec0698cdf009e07ec4b28a7d26b2232a1c6cd4b071e348c01d82d10092166c173838d1b8e16cc10f88810fc222741c88dbf2ad6368433684450d2e13146e18dc903e226b41f98db8888b0e446df956b00920e3417c8da503ee1dc436483a3847616d21c8c0491a960e346e3821f071e348c173803b11021f8c3e387db10a619ac25f88b509424bec38e84eb0a4a057c2a18dc2871b352c1c78d2305ce166c2af838d1b4255ac6df80e707210e366a5838f1a46157c173859b01ca0e346df8391897e555a1c6c0491952013c6a5838f1a46157c32887db05a21684173859b00760e341c892eb19be07c400783a32aa236e46da959507424d646c7438fa7ea0b4217cc2f91b8e51ecab482d085f30e341c784451b42558c2228da11cd6348cab58dbf05a2373c2c686cd05be0be445887e502b220146a5444585a251ec9f885cb062e373c3b186cd27cd0fe600e86051a4500b62418445005a13a437586e70cbe11ba016c2c309b2120c22284df093200b4223956f03961234477876b2af60fe439f84cb0045126650a84988efb1ccc39c83f08e9b075c32b863d02622702367c4d919690b1e16395428c4b1b34116888884eb1364312426b84d609d47bb46258efa007c66141bd837a562a302c1691b5114be11a94cc84db1f6451242678a5e0072122c79f04ce0914302826d0c49189e3dc866f07aa552c1f781b685b745dc46f90a70ff60b6c762901e8c0f1d3436745a9940617bc1df86268acb072c10545379d1e14dc10c8565205a20147f59343044e4ecc37b901c8a6f16a42d08feb0a6e40b22b2c537100a3faa29bc22b1d1d108e21188051ec5108e04183511f9a108c7ed85371faa0fce1f992eb0022004c42245378a6e55bc7f14537a7ea3d2c01d83511f9a108c7ed859703ba020c1738553097e13ac02a9145114a1f8c3f087c7113a4bec3e091b083cb165c42d88530fca22ac43281e484c7165c1314417810e19fc202435186a2020c8618fb703ba3a0c028956f258a0edc1da8fe31faa0044009856d0ade0fcc173840527163f6c21b84cf082e28bc32844178fb61f843cb889d079a159446840838fe6077483591bd0826106c7d78537082e1fcc303808306a34fd47a5408383ba0ed4ab783b7258a120c2b6856f1d063f8c00880131faa10dc258938b114a13ac26784d90fb63edc3a58797107201441fd83c701063dd412f825b06a20a0a43cc2db044e555a432c6292361105e8de841b082e3f6a3f9d1bd0836104c3f98fae903b14ecadf47f3a37a106c2098f5d07691a6639f85448bbf0784022455385ce164c33584bf063a216c42987e511561a6445245378a6e109c2ef45378aa63f32077c1b501dd0d5e3b5835687df1db429b4295852a0fba16bc05905ad1fc61d78fbc8db3167c36c46e58dca4e02106c38f04191a0e39d88c081f703ec40e43578d060d5a391c36311b9189e01086268e2b072c5374467984e308c2338469121d1bd6141851c8d87) (q (ReplayFast.packedGroup 6 0x3ae2988805038e4fd41db83b5258a55bcb4180110ada15bc0a98407130e12c413280eb0a4e146c5eb4531838e072c08b88688a2f006424c43fda44e0d821bcc53d100a071c0e593f5076e0ed4962956f2d0621a4008856d0ade054c2588407130e09941bc80ea87530ff460b836b188100ee01d856086cb0704b07424d8396019c248824d0c42047a053cbf503962a440538b3717fe11ec074832517d9029e5ff80a706ca3002053c51717fe1e340e58a9117ea11ec273952117fa21dc91888490c5a18ec5fd80a728390d9628b81cb15220ea4578803906ca02c21d4cbed06e60ea228bcc0317ea2ffc0e58a910f960c9c5f644f7861e0d3225bc9db0f2210e21a2c98309ee40a425b9030828f051c1a242658c86191c13282730a2d14ae27a90be87930f245184517a02e458c25c916089ef260c25c84c523a510f676a91cb204e42bc8e1859b08790b462418db705a10126024862689eb012439541d180920742179c04905e5063e024818e877f01241df44ed80921f5a138c04904e109b6024826c8997012433b439f80920e7a182c04906090c0e0248302896701244994499809217fa24ac049146911fe02485d881130124044447d809225d223cc049131511ce02489de81ef012407b446b809211e222cc0490a2d111602489f8887301244e9443580921a0a210c04912e1107e02486d88803012447f43f980921f521f6c049118d0fae024860c87ab012420043d3809213b21b6c04912450d86024890686a701244a8434d809224da191c04911cd0c3e024877685fb012436542db80920bf2169c0490d29034602480d081db012407642cd809219ba15ac0490cb90a5e0248494851b0124329426b809218ca125c0490bf108a602485cc841b01242d742098092215a103c04909ed080e024841e83eb012496c41b780920c3a0d9c04905a5062602481b6823f01240d940b188fe516204bc0490f221c3427b407380921cac12f402b80921e3c00b81cb00561e9c18b8333027e139c04b80b116ca2184039836d094a01141cf82cd0c5d02c60e5822511fa1294105885f091a471c08f8ed4812f072c09f814106c6025c11288fd0162115c2b292cb05ea1c4419140b1844a23f437983170162287c42f875705ea14dc34284bf0a8e077c85840b1839602c42ed818900da123476a4189a8b22b02058c48d238d025e5b28363017e123404b91c680571bbc024869d0f1e005c0e5806709ce00ac05881b7061e2784387828d2ac625bc1ea8225047e07bc0fa40b18396019c382848b0d3a1a6c348802b09ce062411c92e901620044ac6418983964b2c24581ef1152211a058c0451f7900ae34d869d0396019c01585c10e0a1a4493d848b2ade3ef2015c0490396019c00b878f0d3a1a6c01584e70ace0c6c0db89e10efa1c3438780b1040607bc380848b259646ac11490df056a0a5c50d40b187aa081c10782411022062405885510039081e007820903e606b40fad2c309e900ae02482b92b6a1c3c00d81b70d22235a00bc26b0396588c033802b06621aec0fa84e70ace1e9c34e93c70cf61b2400b820706c20c6c31f848b259647248d591c70b16471c10c82411daa01147d588d4802f092c13581cb2c4600ac19886bb03ea1e9c34e93c70cf6019c2738567041a1e3c1f182db002e0c6c109863f0c1e06b4007848b25862c8c975913285b70f8c1f8877d0e1e0f54762847284d700ac19881f50f1e249c32f41f58092072c033802b0496588c35d85bd03ea1cbc20f88e883eb588c015824b278e09ac0fa96030dd60124990878f0b861d4c3c489f9249d09ae3c7870f0aaa1bac3a941f58496072cb11835706620b6c10594f4805700ac375802b278e0d34729801303ea092c07e8ec5203e0cc417786c922ee464c85389c505b60f4a015c24b069a03f49e3932109ce588c19886c904d645dc8c99197231e3b342b3858d045a10f48c4901f07ca014446a8ebb2a6200ac2b792e9214d09aeb11834d06ae092c07e833105de1b24135821922ee465c85388df1d9a0cac21a890284d7588c1a684e70ace0d5c12580fd066209ac3c49177214e462446f8ecd230e01441ef881484d701240e593c72c460d343788357049603f419886bb00ce17b41358ebb0dae195c3e486e50cfa184c14f426b809212cc83f863b0cb209ac8c6434d869a092c01c851d2c464f1c19886c906a6139c8ca91772326465c76684af0ace2884116918f231210f446a901f005619321a9c34d049600e428e93c70566588c19881cb00ce0d5c1a987a30dae1e24273918711be3b342b38a0713310d4e0249623069a092c01c83310e2e19f41ab860f11be4b0c1a9434da78e0acc353859f0b4e16942c4824b00721474b1183310d92139c2b389c52326461c85391891d9a00fc46a424b869a00e41c583312c46092c1ab83eb11f50d5e11892ec869b092c09493c706620d5c3ad876707f20d321abc12906621aec1c38385038e4e4ca43878f2c31092e12581292c464f1c1a492d520fe22cc1c381c706ae24e2125c24b07d74f1c33d81cb07d64f1c27384af0dce55bc09483310d76072c033803912820e2c34c85550e0a27cc20843eb870e0e1415e8ebb0e7e0faa125c24b066223ec1c58039070d092e09493c70662072c378940904960fb41fcc04912ce27e21f6c1a30685092ea0486f1278e) (ReplayFast.packedGroup 6 0x91e1c08baf06c60a94990932b201e2f220dbc16106c609140e58a7f173a50c4413887f173a11d4a5041a7973a144423a8c0e830b2c7410d831f002e2e3a0b0c1c70ea6091c3ec829f033e1d24288849d048a072c033818527b213d4044825d0aea15b40f781b70f6a069c0b0426d894a283a123c247062e218a123c2450e9214440e582470aa2283c25292ed07c6095411284771349091e0e3826c848b0914123838300f209540f081cb128646348e391cb22663b5409f917d045a0b6459e4247870601e412a81e103961d243a987d904fe382424687ef120109160e5838300f209542464227a15e409c4cd91ca841304a41c741e592262144afe41db903a493a0cec94708da11c455b41318c7a04c4af5802282af1d6c3c8900c81ef321c5558b0717761e042c28197068d00f62129561037d00de2cf82290b0d00b622380ec800f001c01b802d0a92026401e801515560ec455b403d88de00f2003c037000e152458383b1161d035626d8188800f035407b819d0a76055c01e8037075e00b40038549082a10b47238d41087e13e47198e1f18f20f742658e66833b00dc2a5854919020ec4649415782ae00b401b8415085a391a0abc0d5007a40dc10480f7890600f206ac037005a10b41f740959d8a19ec326827b070200e4351403f9d8a19ec42181db0b4e4fcc40880412c5e06749b1832f01aa4dea01ec02d006e10b428a4037800e55bc6d840338b3e196c0d982070bf500b60038037199e00b49f88cf0805b00dc667851f000e34542148d0b005a33dc64e803301ee0f7c41f87b3027e4c546738219044e4fcc66a4037800e00dc6858d15085200f201bc007006e00f6ab78cf0806f00dc25e8d05000e19e468a841319fa3b9427c9583003e14f426d873907f100de64e803719ee147c0168006806f00dc678854907be31e201bd56f000f153c2a58dd1000e00dc01e8ccf100a502466a8d0f193a595c3ed879710a622bc67b83b7076a003c2b583d7063a1364682403da7ea00de0038cf1006e001c68a84291a1500de0038cf1007e333c0038d15007a3744263841319fa00dc1618cf7048a341468d83df193900fe0038d15012a335401f8d05048e13e47a08156807f00fc0038d151ba212ec24d81e505ba04fc6734095800e345401b8dd1012a341425d849b10aa104c41d8cfd193a03dc1618cf6812b001c68a809502ae091e2098cfc82af001c675854b0a9213e43e891f119ba055c671833918d900de28f8007800e145401b842f0ab100de0038515006e13c420d850907e610b41e2409581ea3daa01bc42d258a0f12003cdcb085a001c01b80951b96374412393f5052e10bc69d42979ba2372c04a8037100a001c123848f096e0de4173842a848f2014247854f0a224fd41f983791a6650241da83b7078639042b78cbb00261f6c9c58797115e13641e34007806e02540038dcb1ba2091c71d849b10b61f949fa88051a660f0c6af4247806e02540038dcb1ba2430c123854d28124b1472a8527197d091e402883f107a1f943ce849b085e0de41e193f51a6d00de04a80071ba2372c2c9854b0a9a15247028037052e383c1d2866b0936216c42a879d0fee20ec241843f1c0214dc6bf84ed00aa28f464b8d972a2218241238569050a16ac2d8821104623862276c0951c0a37446e58297090610fc2208443000e10bc70980370a921404276900f161e02640e58ab689db10bc7098e0f0936215441d8e010a6e35fc3ce866b074a164c2a685490a8a28ac6488c952a221c8430d86291be615a45e58277030216ac14f820c852f372c14b842f1c250a5e04a8e05000e09162a5854909f2324a01bcdd11ab2372c00380951c0a00dc707842f1c2609cc27c87d104fa091201bc0370a96126c2a981e51a5a0b7409f8de2812b106c6e540079ba2372c04a85310906157c0038e0f097e34b46e5848309da110c81b8360800f152c2a484ed09f247c43e884430a7a14fc003928d1b2e0a5c6368181067237ca2afc42d1b9514de2a7854d25fd14c604a84b71b9610b470944ed883610b4702442b8a9e35a42769308812b201425b8dd11b96153c9fa8095085635a469d83c309db106c3ed8e3d0f2e430ca048e2b1cba22bc660442b891e20149fa83b528120fcc1db856f00264e2c26c853109da10aa298c41b06f113b62a783c308361f6c7208e252c9232ea04acdcb1ba220149fa854d09da12fc6b2940907860edc72a841b0fb6025471d87972186149eaac8e2689db4b1469b44b7885e372a215c41b1a650fbe2158e60878f38941f98e2a86f3357c6b483f31ac909162a5854917ad025604a8cbe8413110c1b040f78a9e153402883df078d017602e820501ed074e25b86a2828705540e3965b21160f5c224820880e320140e5837901d614449fa83b5258a55bca04856d0ade149c39e807108ae2a9c9b5894280e30ed42b683b700220de440280eb0a224fd4962956f0ade101c00984b10a4e0e0412e82bd0e7a1cdc0bd83632812071c0e5853111da14dc24181a306da0fbc0a186e309da0c5c0389645048a151a038c82503a601c229bd2a9252e106c7e445318a623a6478e8f610c6d14c639e81a30cbe1232293c1c70fb206149ec89872586071c0e58401034e2e4c5cd8b91173a29fca478b9f2a49146e08c8117251a531435f808503b1099615b8e950571))))) (q (q (q (ReplayFast.packedGroup 6 0x17e0d984388093283c022c7b70e460b247f5403f83c20e0c00581cb038e011401f81a50506063413f819f27b2015439c8067282a074403981ab1f7900fe022800b282a046408b83830016072c033828304fe4fcc01f928d00921ab4310825f016e11ac4e483768093145c13f404580161a6c03c878f0396019c34e875908de07841a1400b80160e0c03c825503c2072c3a4827f1c121572005c05f27ea01140558511025a072c00580a7172e2a6c61d80a5013611d43c68144808b02ac02f81830092237c0bf8248801702ac02f8183025a01140e5814d026a52fc0d3856d041605fc9468259091a002a0bfd4bf0ade15b428d8eba826b02ac02f81830a7604b40e5813503ea07ec2be817f03b60964961417f80be02ac0bc817f025a01240dc804483f73aeca628e09015107d60e5928d0f6a076e5ce8b9b14fe2e445cc84752d1904d6055805f02f205fc0968049008a04d40ed930108f1076e75d86a9298a165492f8059093104d60a680ab00be05e40bf853b025a0124022857d0e121af4343813503730acc23c4135a80604d450c846b062627442238fbc829b02ac02f817902fe14ec0968049008a4e6407a881d095a15bc98094bf08f1017e0a681cb00be0124246894322fa472c16f9026829b02ac0dc818102f60e041b181cb025a017c29d8049008a05340ed81cb091a07aea04834283b71cf40ed895711f61ae435b86b5041a12ac11c8805249d076e105848d03f506e6024886280bf01143c881cb00be23144f3405f808a017c0d3c753093a086a02fc049008a173c3c880ab0a2204b40e58381030220044f384e902562634166925f1f9e017a055c0ab0092018a055c0ab0396069c24492cb02fb47248e2842f1f0502ae3a4817d02ee0e040228049226a04b405581b9297e15ac2b78f451d7651ac10641b9816a1eec23c40ab8e920e0489a812d00920114055804103d502ae0be8177015652fc0dc81db08f102ae2b5856f1e8a3aec055820c83d70114024812d0e9244d40dc81cb00ce1ab20edc85d015506e60be81771e0a11e20d3c1cb00ce01144f88d9112d504b6024812d0e92018c0bb8117023212441b041858a763824a06860a825b06e40248863039604b40d5836d0e6e1cf429d8483281a530c48c857909c60a5a096c73d07020e0c29d93192926182c09688051f7904b60e592cb03060e0c1b18049025a22a40d34049830a07d41c0838303b6524c02481cb259607aa0c2c049039612340e5804903ea0e0c1c08185046607ae0fa838107060d8c0c2813f008a08640e5871d02be22a411390af2642193c0f581a7834e29fa119c4770e0e4b2a0edc1cb091a01263c881f507020e0c1b18185027e0c5c02281db0eca1db489a94ed11320c1428881810466502422b8483298601247e7834b14520ec47f98a0e83b707d41c08383030a04fc18b80450396019c11a8d910c7618f4288853b2a963f3c9fc882b06960bd40ed88e5281208ea11ac36d13e225aa10dc37104a907d609f818505061ed418b818d0a2209b20edc1db2be107ae17a90af22de409c33288f11aed06160c287910bbe011411a865f1b2218ec29d9271015106160e5848d008a08d409f8317039620144a191cb204e467489991c9098e10a4464416182320e3a077c21b030a005c1928319163d01c614c8420808b011409f8045048a420403887b50e921444077821b030a005c1cf90ba81df4204077414b94fe2e741448b9681df237c5074071808a09140c1807101de1e3c10d918322fe10bc7bc40ef80e201140c18381048a072c03387410e1a03bc10d8185114e139c1928b65143503be12280450702060c0388d91088a1d04386908109a645fc17b834080e301140c1913502ee05f41c082452102072c0338fcf106e01c43c780ef06c101c62c781290f76599405b8580808b091402292ed00e205841c08fcf26ee0226a0480a8808b05840228071048a0e043ae875f0f1e1cf40a587911f9e41ac0e38187035202242ee414b83da07bc00880130ada15bc12e82bd265e27648f683bd129216d40e3814b07c5011612281eb008a07b40f780110ada07d429d824683eb09140f581ed002605841c081ef0ade0af4008856d04ba15ac007804504f6072c7978d91226a197c18a81f5281a4b2c24488cc83d70a7c0f5827b00e205841c082450396071c094852b059a0e9c14b94c30cbe027c4ae429f9f9e01c20f5c07102c20e04122822503d641fc7e741eb84f608940f5830903590a5e14983ed0e8107ae1228161070201c413d8225053e0a5c38e815f06da28441e088b903d6131496383c8853f0c2c13581891f9e007c61a429785ea0c04400427b852e1d9c038816106c609140e58d910a22060429d817b09ee089413d845716ca4bc44c4427b844a212c13d82f51f9e183c3df429780e2058412282970e6e1c2c14f82a11f9e011431142a18eca258c07782a0853f01c40b0824511fa3f3c0e38784852f072c122816107020b4c32f8741031214440c0853b02f60a5c2e2830f04290a5e1b1822516ca212c17a827b808a07b40f780110ada091e20380a8836f229c1d54071836e01c41228247179501c60b08381048a01c499082f5008a07b40f795f1002615bc46c4071848a403c038924e848f09140db816106c6072ca18881f10322c9c12382f525da08941f191ff05c9) (ReplayFast.packedGroup 6 0x204c03a832b0d922014b02401d8132026c00e410580165802071c5bd03b103862de81d7083e074a038c0711f0503162ba856d03f1030623e871904d5024610381f880df1bc436f8142806b0a0c1ac4005839a01441d088010432329c6cd806f0fb61f8c1ef87c70182001401a959d01ca50248b64035806a0414048400581320012060c6c90432200465387e1102e0cac17787e30f8e01bc06080c5046e07dc152823510f2038c00280e1026e05a4407882705fe1d3c1cc42358be20ed4991924e84670eac0fc42278f92115210ec00b0a79086e1818400842341845bf853316e507ee0fd8211258a4742109d40927ea08440fd956f04264b1495c92b71e4e2014880822b100a44047eb9073042b13140b582e70e8e1942109c21103f64b14959421189b21fd20fdc1fb076a0edc962856b001e0f5c26c8f85258a106c8dc90c3238508064e7891a83f70ed41db92c50ad6003c1eb84d9084e3e1208ac2dd022907e62fd80490be907d63f380dd2aea53ea0f8c8bb0481079698784110e1a01520e8d0551e7e07940e890470836412c1f992c5209d07460e8905483cb3cfc828842f20a907862dd81d883b7072c033856b0aea0ab20ecc91f00920aaa019c049006507462168f3e83731fac48a41b5842208920d9c80505f106ae9b2827c834f1ccc39c8188834b0124330419f91ee15520cdd45f01d9063e8e3822d1da9062e024823a830b4fbc2cf87910c61043e8be8ed5204e467408791c282ff11042414173802a1bdc0ca414d88aa1d2c494403b97ee00ec5554149871205cc1c5414383121e841fc40498092502431140eb8a0203b2024d4090092120c1a14049829a17cc27485ef0bd20054033863b0286196c0a4818907a6137c0758419009214f20a6c5ef0bd2005403387a10e6214f20a1c63b09d2226483a92f1079e1e442a2853d0286136427c968882970154208414989d2136c12582fd09f606220a2c2010b01017602c805c81d7120c20c853e81571194233409f8dd615c4a14903904e1025604a873f0c45025633d8095013e0af204ac095013f004c1dd409586fe19ec15d80170cf61694352407182d6409a02fc3f1042500fe18585c5042a006c15a403b814a0d92005c071038e0514024803f00161a2405580950d26047c0aa814f2b0a00ec729805f06c604d41d38fcf01de03ac308809f175e2f245e5932d103e2064a748ba706620c545e782fb22be2f1a04fc00b00e202ac0e38095023e053c3498e53007e017c39f81552b0a027a075c03f028a071c00580710156025408f803b029e1a4c729805f026a0e9c7e7873f02aa56145cb809f81d6079202fc145009200fc0e5805e8077002c03880ab038e02543498145009200fc0e58675080200ec02fc7b5008a03bc0a5403b80161cfc03881c7028a00fc01d8fcf0f0a0d44a0a403b80161cfc0e3867500e202ac04a86930802012401f875d0eca1db402f865f023e053c0aa9585028a057c077803b0682184430086dd0b0500ee81590b3239a45c40da82cf007502560d487d90e7e061a038c1c7028a012401f800b0396019c08b8119027201c429d873f0e721ccc0bc846b07761ed4248867f084202543b6805f0cbe08945978715165a2c6c5928b2b2402117204ac3d5015101c601f81390232045c0e3814500160254946809f00e2272491b818b02aa0544aa081492a163ea42ba831b282905263da814d06822ec48ca842f1ef501c69468103028a012401f800b0d12072c03383630e761cd409a817700e218b41d3811f05360c547e7867f01de05240bf8a8b13aa398c5c5417fa65a207c9a2817f14fe2e0c5ca9629171d05fe996882310120bac176817f054e2e1c0fc8a8282ff4cb440f93450f1a2e945408b8508d2143c10e937e829303bc58e8b2d163e2c8499688071c19027e08c800b012a4a3401f80490272045c0e381450396019c3ae87650eda528c02f865f02ee047c248867f08420b341128fcf013e2c9c59680ef029100ee073803a829b42cc8e691d7228646441319170828b012401f8eb90015001e00387d2826f001c0cd41358e761cd40c4412da04e07c476a91ab07961e6441840ab833e1cfc7974079827e0902024c04900f2177c31140798092071c01f800b00f2018c0c68333282a02ac3c28fce815701e400580ab2ade011a055c079009200fc0c681c70016018c19981870e6a1cec19683170396019c05582f30b92063c21c84df0b4a25ac23b90f90a8d02ae0e5804900f200fc0c681c70016018ca458187029e56141b1831701560b941dd81e4815718ec1dd885903ca278a03cc13f00f1023e0e384f503b101e603c800b0e6a1cec047876d0259023e03c817700161cd439d8119009202540e381cb00ce51ac0c4824108f2167c31e86410d22148c81c40798092002c12086eb14061ca2024c03f001614ec39f87390e6601e402480ab011e04b602f8240811f00fc005876d011e005ca3594150cf6146c762408f82f204640058843251a1db400587330e72071c01f81cb00ce08dc23c907f030a023c14c40ab809205e408c800b27e2045c39f803f0a761ce403c8733038e072c033832d066604dca0a811f082e124433f835304763ef421c84950c910126005873f007e14ec03c87b50a22071ca86886311da0c5cada804880f3204440294e302a2218c3779415048d)) (q (ReplayFast.packedGroup 6 0xdcc9e0402f81c6002c5c0802f0239038e0e58a7c81bf202c24640dd900a01c206cc38700160e12019c65900650256245809481a7006c311409f89060e8c0004095a596000203ec48d0001006e1a1801b015101d617b8115121a42e2038c0490481016e0c584d0809f1d944a08445062101361b186f480973a6c40640438c7a18e431d82232b19010622b89432d122a9a017c375113d009e50b90f4804b129caf584528037199c30a84588013495c87082731f3d001e92d9255085e3e82002c59f03f10006026817d0002001cab4919d000a472cb3687f0800b00040039569000a3b44027800922fa3b548d580512a6242ba004c13f0001001e027801b00010016027804d000205f400d84d90ce213f4aa8805b06c100060028805000a01348138009000e45f400084af09b246ac2678ed5005e08640258ed10f5604b43cb8231263e4472002ced5009a409c004800722fa000425784d9235601448578775000a46747688814800b00240038241046e16f402490af009a409c8be8001095e13648d58ed50b4207647c1960911e20012003c04d02fa001c1f9840c800f409c02790af00120864026919d004a001c96d87e3106a009c8e58761012a3b42013c009009205f4ad28021013d0096813804f02fa00948e595a505c2010c0204025a33a42bc17384c70edd006e03c80098012502403a84e7004e46740268009003600948e584c1238a559c77187f0804b1bac0ec84632b0a025c2fe401b809a01d426e8027001200c400980df004a006c07a80ff025e409c03880c527ee4674b0584c723960a741384075809a12bc03a80df003603e407a84e900e33b54813802f22de002437586f727c6472c038917d2c6a42bc4908a37223901d602684af00124e2c340956700fa0eac37b9409026100c62dd84d92aa20f4400d938b0ade1a04ab387e9075500260138009204e00c402191cb098e07ec8ce4043809a1b3c00983bb01b100c600491c7004e013476a803100e20b04021822d22f901c68138027239620144a74043804e00240188ed5238e46ac1f2804d0b4e04b42679545196900c676a91c723560f940289027215e16446cd917d00820b84327902702ce5694b054009a38e013476a8009215e1e0c018813f22fa03748ce804301a646ac1f280e505ba1b3498840419daa471c85785d30fc61ec401887831c6246aa004c13f27e6009c8be8071239601040ea91c7009a20148ce9133098200248e24071a7e6472c8e3858d0082013476a91ab0926133c4df938e804f042c4028027204e038c0858043238e42bc03a917d00e203961dd91ca80e316440268ed512061b343f087dd113a1e6c163862500e245ba071c027204e55a40854075804e01d2003d0af0206001c3274071908246aa013c04d1daa00bc01387c5009e42bc08180710c9e0444072916f16824c8c94e8301124101c603885a5021501c602780270f8a3b540178163022203948b7817512422d02013c04f10661f840268ed5215e009c8e5867900e216940b185d3238e1bac0d885fd0d3e004c0ec80972b0901c676a919d1186100c09b91c6804f42bc41987e11daa00bc02686510f064a7449086f710f64674013833b1da101368e18ed5009a472c335804f215e00c42cd8071204e193c07384bf01c61f6c3f187e110a61f1c44e84a1022646c4275815f0a4a1c742a191c481c701c4813804f215e01348e58ed5120619448be82190f064a7437b887b068501c609f804d009e03848e391cb215e166c76a917d01ba240c8ce87dd0f36189403840e1aad20d0a027c805068501368e180e1009a038c027902681c74fc41a1404d82d23b548578031009a24848be8103021e50248e381590fc61ec4718807183f646aa026c0e1238604fc81384bd01ce12e48ce91c50b4a5024ad28175238e4634038804d0e4642bc3c1894481c3050c070818f253a038c3c1418f827e409c038c04d00e103860a18ed522fa24840c782210dd64474070867b2abd038610c85a727561d340704143828605a681393f10215050e0a1810b02cf16944028163820642bc3ba82cf22fa05d48b74143a386039c76a802f02221f0c3e287ad0fc2050c8e390790ba6467440290ae828750240f0804b80963b5209bc1e11da1042e8ce80dd875e0d0a06cd19d012b1fc413a841c80eb04fc813400989b203d425684fd108245bc8e5917d00124474479867f06c101c60388805083901c616091c30b4e1bbc0ba95a50d4645bc8c6800b05962be4027c4bd100a4672026cf83020601c40b491c52b4a4632003d0af02060b84167916f012a09ba000c04f223a45bc162831701ca08640008241215e01242de8007233a1674aab84c7123e472a025ced1262a46aa003c04f223a0c5c00082410b7a01248578ed502061684b0481d90d92472c21e859b06763e0c00291aa80030864027911d046220148e38ed522de0b1407281032266467483c80d9097a582c8e591c30cf200041778007025a133cac187f0800f23cc26c95792b061142000d16f058a03948ce90790206582c06c91cb097a470c33c94eb231a130c017800102161f0c3d68831235609d47de4001805e0b14072816702c605a400087ab0f5e037440b82a9131e0caa000c0750002012c0268006809f45bc162831701ca08640fb82f1047e3b547a28237009200bc02781f50f56) (ReplayFast.packedGroup 6 0x9c08c803d25d615b428b825e807b009cb3c402f800647ac0044003804e002400181170232071c0f9856d007a04e4017403d800604640f9856d03964d9408b80670822105c1fe402f830611ac13f849100e5009e09f800906fa09fc01c800b0d4600240a98003038e072c03382510d5a0c3c01780f3004d00be14393db0449009e8c2892d0b1d002600181170232072c0339081027204fc005800900721a4c351867f004e3f3c16b8287005e26ec34588b8804f1a8c01380ef23090026004800b070d00260018139038e045c08c8009023e1244166800b027e420407e91771f9e03ba004c17702f2002c09f800301fa0024077830d241900260aa817702f2002c09f80030272420408b81192586023c2be966f109e0fdc0044003827e000c030800300da072c01e81950396019c08b8119038e02aa01ec03d0006072c03681170232019c04387ed246204ac02e848b0772113a02ec06712f2025201ec0790006072c036800b007a00e408b8119038e029c3f69231017a017440280b1084a11bc1f382d90ee502c60e580b108de39d2058cab1190e02c4644405d80da42ec11e805d050102f603380ab81a219fc04a40a7800600e476293c700da002cabe81c7010e05dc106823e810f000c01c81c70272002cb37807304fe01e60368003001600f401c8017070e500c124881100f100f60018039007a021c273800b022e04640e58067188231445518c2117e230b4622878d038a11eca558d8b186e312c33f815506c1021e00180618272139c05e403d80da045c08c8139014e00f40938377054608f4285808e807b018401e8087014e000c38e803900da045c0e381cb00ce1e4c13593c7015615ac2ba957d121502ae3c980ab2cde034a055c7930156034e3a886f881571e4c16d93f10452008c38d81550419029e030803d0396021c31d80ab28b1021e2b2945880c3000c2738139007a1c7401c806d084a021c3f693f1014e018405ec96f01a5029e07190f8810f1c74001803901fa00f408b811906ee48c4030c71d075214a43bf81cb00c215942ab887d11460dac54a851917d101861b58c1c807b01b411f806d00c204bc6134003801604c40958137000604e40698133028600f4613808708123cb2043c1c50f0e07dc08b81190396019c190811b035219fc02c80bd010e035ca11852906de18740c98a9506c6314a043c145014e021c6174145838a508c294836f109a18740c9887706c61bec3aa93452a0e4dfc5f4411b827204640e381cb00ce0d841c7849f02aa081460283f7086500f60a1800b02661e1c095813901a604dc0fb81170232072c0338c51023619fc01e838f040a05120a1c00b0266000c09881cb0d4631f40a18ab1190e0c9c07489b71ded050e482845b155504ce098800b113e31ec6428c8b06ea4fa202ec1c700ba1262001c00b000604c43518c7d230900f6095813901a604dc098800b022e04640e381cb00ce19fc068838f093e593c14886a318fa00f49084003826e07dc098800b022e04640e5806702b207fc10282090cfe000c099878d02360c9c645413398a20c9c64d411b986e2a8c5f880878ffa502a001c1cb00ce04dc0ac82050d5a04641048087022e19fc24c81ff025604c400586a30206000c08d878d0266227c0a1842d038a252c1ba8c8d28b1050e390871f274104ce0e58067022e046410282090cfe07fc0818327038a04cc0a18c2e826707141938103039604cc06b8143a84614a421684cc826707dca8e933110ee4d14a0580a702862e0a08dc131184e04c408d400382661a8c03682190206072c3c6800301ae07140af40d795360c9c55c40038d46040c0e1815f014e000c390871f0ab6220c4149610800717dc7dd8fe31d0e162c29680511eee3f7c6ee8183198a3e9406b83a9066e000a0afd4230a523f1c20984cc82b304c431a4143838e050c0bc8183061e126413f414586ce0c641938c648287508c4a6412b80da04aa09bc06d047d04c60368131025708fc030c56702560182098c06d025f090440290f880c3045c08c81cb00ce0184964867f02c1049e0e580670289034e0e58067024e1602036c06d0396019c08b81190cfe012496580d3000101b6036836081a70124237406d801601b402481cb02ee055408c93f702f2034c447848d018d034e7d1924480db04640aa815302ee05e402493f7022e27740e583a906b61e34036820b07ee155c43b886d089e312c610948f091e12d2036c35b075201b4289852906b901b609f89dd05aa139449682b7049100d62d196370371008623794090092008422b831700da27bc76e402180361bdc0628021006a26440979409004200d432c830725de0684069412f852603b201ad6371f9d0086b1b8fcf00361bdc06289910335006eb1b831708de5024024801b00421ed4492864b08ae01b47528edd1d9e3b7c76682e31d621c843ef889b0c56104c3048ed30f723af2010c6f708de0124ab38659004258dc062813f04e200d200dc01b281a120a036c0150a8e275c03689a4803711bc32c83072812188c0a0801a825b04fc1ac403f8eba00fa08ec04904d1045600f82b082270cb40ed411183ae171a087c56b09c1042e4ad81ac81ff06a423f40f98b3e0efa061c1bb018503d61f5850481cb075c0e440e38ace008a04ec01d151e0274535402f96fa00bc5688b75113e))) (q (q (ReplayFast.packedGroup 6 0x209c3de809b20b103561b189b0814b02ac01480e90156005401480c906c6034440f934515562fdc052827d048604840c540d3809257e4ab7930e81930a0c06440d1872a0e4c0e08aae81930344082801501924b0c54281c1015600a45df958b103e4d145c480a5009208643258007214e16447bd87450fba1e6c2f185e50b5a0a3a064c0c901a304347bd80151211032600596010f723dec8ca841b2315030e0748c86815701244f5407d8396250c03e4007a4b63e84055925b0106001c1f992c524a502ae2169246811f422c49884e880c7303c53c403f813200fa022d11f03820c5cac58821115a207c9a28823116e20243c3832d05de28145008b63184e0dd42999375073a023c37d87550c0e1bfc37e858b18ce17442b48803008a077c10f822b17764dfc0618bf72ba22c1a022c2ed05d2041c15740298c6a0c5c4ce802901560124a4493dc8053018c2cc8029008a029418b86350252161405e8b0b064e2bd2022c039133900a603182850b3218d44ce864b13fe0c5c1d98029009253b4a358fcb1e0a04a405e8071037e18640f48203008900a602494ed1f9607dca358f052bf2573c0d280a5050a044c0949611103e4d14147828b0c5a090c05e807112d609fc0f48389022a0acc088802902b60ffc24140ab97f20c9c5f54063802a040201cc457034900ae02491fe803f000c031401b809208fa006c0c90662006c006803904c90036006801b01a2032419993650a8a1b8c3778331073e00ac1b6958706fe03b415b82b9035e007c2be857e801b00343c9801b01a2032419886e10c7602c200dc1cb00ce032406980ab00361e4c068865e81571b7437485a5034e08a4b37957d0b0d00962cd80aa80370344064833326ca0cc40e584e7027e11bc00d80d71d32159c96595030049034e06880c906664d9419881cb0ebe1d9c06980d5027e0edc007834d0346035e00d8e9902ca2d9206ac6ef0191034e31d80b101a31bdc064d40903960324ab780de8193027c9fa87c9019207ec22940c9aade1fb2059d0ad04563b4a04bcea323b501d604192a6809721bc1c54045822a044201fc45f137900de01b8f91122e39e41f48f9705863e5201bd179085a3e6c90a82c312e500160e58045007e12340028036807f07642db857b0dd603142bb82712ade107201bc1d90b7a00fa004c049006e00243c8807527661684025866280eb002400a80670e5e0eac000863b154d012e02490fb1da100feab78022806f01cc37b80090f22198c31c81f90b420d0c004c03f0096502406680c50cb200540338791009203e421a80370046002404b814b04fd012e01f804b00e75024011404b807e0334062865900920084218833502520504025827d00e6530c241404b818a01249dd852f0026043a01fc04b004216f40ec9409019a005403380490cb2032403a80b3007e095c4e695a8807f0d2401f40b3809203349d985a3001619643c880151f9e1b1c18584a3088a200453386371ced01d60258021009203349d985a30b7a0764a04800b0cb21e4400a807514ce3e2c7be84291f0e120c068800b0e8602cc7bd40d186da034421f8a0a8097033402493b30b4616f40ec94090cb210c413e8283007e012c19a830901a500fe01f80d386da0792025c0cd00924ecc2d1828306c609f42de81d92812031432c8457090607941b680d1088610fc6db87d109d21b141b0858f12f6012a068c6d1029a1b142b340cd8cb2005403381b6819315dc2be856f0646559a063c2132195030e0dd8393104e1ef43e780990196030c06440c18006522a05ec003272502de0748bf68167125c387851c810f15140438ed88163120c3304085810a023422a40918e22009202fc4f31bb203da02cc1a92971014e2908976804b083c02c80248037082c000400580661bdc024801b11c6168c9b284ef000a002400a8067018a559c29786a10b76017c44280fb29c6000402980c707b62ac454b8487155d017e29785b9018a2384008804911c6168c004865b04fe024412f83550b69006e0028009002a019c024863d0dee006c32d80c5006623842d1852f002658c404885b904fe030444240338506002200dc6f70012006c2b980328037006c37b80090b7a00ce297828280374bbc0d48009071a4c64a529075000a36541d1805f0a8a143429089a2800b1e44005846100120cfc02495670036502432c80c5002a019c00280f9012e0a0c47080f10821006e00a8067030a12a2004c01b001212a4ab78032801358dc3da8049027e58dc00480b1002a147431b8ecc816358dc3da86f7001658dc18b8015027e0024050c89f14fe2e741d68b9280bf02dc05981a9014100ce058859f0f2200cc3998207046619641a140338066017c141812c80bf1e442cf86ed0e6a0242019c05f0cb202f43b28032817b0054033820301f2188a02fc8e1001e1e4400a80670092167c376889920ea52b40c2820300be19ec44240b180920e42055c5971e51029e27d80d4812b108c7f0408f8e06048a043cb11042d01e608481d080c30184005821080db072c100406180c2265c29a8b7280c3265c566405d8006218a022c6eb03b21de42dc85b7026900f643587bd09aa06640c880cc805f14e4949837b15f9009e41780548013011413784a48007009c001827d0011009e0018009022e04640e38027049a05dc1414027805e) (ReplayFast.packedGroup 6 0x47fc0018086802f001c00b8edc8017001c018800b1dba07ec00bd1b307ca005a005c01b0056001c005803b007a0f9420d91a8807b106c769403b83f600c200dc02b0062001c73b83e503f63dfa005c1a50062430c00d831708ae012432588052ade27a404f86170f261e44221803b0f72002c39389cb0d1a121201dc27d2b2a221c07640318152027c0d28049087e00f200dc01b0a0e01c200dc0710036069402481b30055009601289f4801f003c00c876880274f441018ab280170c5c1998068800f00c402486610026005c04190c3000e0fcc76d92c50e49001e01880d30092004c04188050cc2013c00580b10886013400380ed072e0e2a012c00b0cc2120c0bf814102760274497845880270124798801700260094944891107d20b0c0004025809255bc9fa907b0092201404a9109257e009495d83f3258a4ada012c2190429004e02492a51e62005c10c805912220f8494a88052ade4fd40289109012a4afc83d802505ce00ec03f83b709060ed43ed92c5002610dc2b7879710724adc258938b09d6133c1fd85630799016602481fb00e9013e024804f1fc2013c00b801b0092020c06e893523d20692027c049009e005c06e807524f20b0c488404f81ba012404184270002006c8f4803da1f2005a018c049142500be3c9805a805b06a4032400b80fa000e04f863b02e600bc001803d0a761a8c027800b0002198402f940900621e94226400b805e002c0b9803d009e05ec0e383350f76027c05d80b509d214ec351863b0c96115c221844700de0fd4053865b005a20141da856b0ada11ccad1825b044a03cc242404f805e002c0b9803d065a05ec076804f002e012404f863b0cc2197c0168443100a01dc050404f813e02d405d80b9009214ec1be81a5088e53b4047804f03ce062c225827c807b0874017400b805e000c00594e302aa14f2017c003031a000c0e380ad030e05b40a78151005e069402c827d045e079c01e88050006071c0c38411087e24fa02cc0a5015a00bc19680a3000605b4797827703160a540e3818700b207c4148809e80b3053c1bb824f008e027c0fd8058805f000c0e380ad030e053c060816d070602941b18317005e18f40678661066a503ca7e92ef0c06115c13b897f00de011c351806b018e2232035c10b07ee1c4a017c003038e061c060816d00d600bc10d857d013e18ec0a88059080e02aa017c09f00d60cc4001816d014a18ec017845308ae01bc4fa806b015a000c0e3816d014a00bc79780a3052206aa017c33100063cbc253802e80d7000c0e3818702a2030405283350f261b8c37784e700d618ec07f83f9015501ae0e3800302da03041468345013601aa056c0a301b102ae0fd8410814b012405180d906be000c0e3818702a23cbc060816d001601240518331018a559c44b871b04f2168cad192ef013e101c18480ad1add028e00181248143062c2408156813b00244b5409b8992033c0da40798e96027a016c66121f200b404f406f800a005c19a40318062493a00ac1cb0029018e0e58062807b00f44b0406983960282020c1cb0081019e01e806e80cb072c168405f83960672027c03d0cfd01160e589fc807f072c4eb403d8396019a01dd29103c500be19a94ed0629005e015807c802b0274194891c800b00141988015184e31e400a802f03962aac6428005062e2c1c0de88270f7a005c411880906e600ac5b1868f02120bb411595d8805f001400a802f066232140e58aab0e3a011463c402f8016321a002c03900560014364899d0f0e00ec00a81cb28d62aac15281c12b16209c40f87bd10322c1c017803f18e900be0e0863b01320d940cb802f190e1e44251818918ce1bec1b48146802f032c5834005807200ec00a8001005632145b18c27064a2c1c002807918f10016273946b095e31e400b87931f9604a4015813d000a1be49ee8ec527e6279441686db08e500163c985ed0bce19640668005281208cc9d2804f141900ee00a81cb0d762aac6428787007200ac35d899d0d8a1aac00a81c1013e562c21b8823104e2d8c5008a0518fe2c1c43388b70f7a0264065836500d201940cb8199014600ec0e886d5007a135c073957f112500ee0818171184d00e609480bc802b03a400a802b00020c5c4ce800b019a1aec4f2861928b1005600a812901d20c5c05e4015805610ec00a881b00720c9457a40398caa005600a8039014a000201cc02b16d200e41928c2c8073115c061402b8092198422b80ab005203a405585990052005455581c1073620844568823116e3214015800b190e00e42888c2706ea512201ccc87005602ac2cc8029002a2aac0e0839b10462024642803903ba012461394ed06ea1a3417682e902060a94797803b062a08bc188403b990e02bc642402b960e017c279805f0a2202ac2cc8029002a2aac0e0839b1046202401c81dd009200ac01d816f02d625ac61395491b21017e05585990052005455581c10736209c613837310e900e605580290092005401c802b0cc2115c04d886f00bd02be074885f0f9a1abc62d409b8072012401580710ff208ec04d80390092198422b802b015600a42a380e905060df4057409b84c21ed47e7838705260d3c07640398072026a052cab108ea321a04dc0ab0052005404d80e91555026e0558029016e005405580290192029406a836301a2)) (q (ReplayFast.packedGroup 5 0x2c04f94090b7a004431d800700124e04b1e80170bda00dc006c0070b1d0026005940900220054003800901de45ea004c007013e00440058009023a502422185bd0c760034a07808d002e168c01c886e801b002c04f811d281216f4008863b000e51448bd8019002e17b42d181cf0019005e0338914801b001c04f84570c7609f414186152c9a0d8cad1801b0055002e008800d00ba002c00e87910a89002e008800b100a003400393f52ade07f43a482bf01b617ac00b401d80160034ab78668801b0034005c011003a19844f48793001643e431a93ac8017115c005401d813e10fc330400d8022007400f801d03024fd4008800d296d00760088805035a027c1b180170c7625ac2a24017800e027c030806d000210fc00b8a2d00370184031945901322b3200bc06d017d004604f863b0022020400895cd000e0cd404f8001088610fc00b80ed01160ed4274856d0d86544200bc0150036005c00e8bbb0042000c133401d813e004400a801b002e000421f8935002a005c18b801c80430c5ca0d401b8036027c010844304fa0154075862280430044330401d8006007401f401b80221984008809f087e201422b802500dd00460f5865b28121bdc00d852f11c2081c00884ff0c45006e0f5809f0dee0314221843f004209f402a803b003600b4076401b83d6008413e801b0eca1bdc32d809f000e009c2598334803707ac019865b013e110c31d80f50312006c13e808d2c9a05041ec401b804207aa00bc04504a611d45dd4015800e098400b861f04c2005c00a801b2c6e198200dc63b04c2001c00b87eb002a008c00d86608053540c19d80e5273a270a00dc0310069005e00a86611f9e006c00a82610cce103c9bb80550892005a00dc01504c2001c0708fcf011a199c20793770f7207ec011804701c602443399300802b00547e780290f26006c13080070fd6008c02188fd06ae3ae40cf40318b7a4d2c2d1801100cd00a600a8261000e3f3c01a800704c2006c00a8fcf0fd6008c8f48949081600a200dc0151f9e005422b8261000e1facb1b81ef03da15b40088405087e102c049806e802b0054333826126ee01542218007002e20dc3f593ac802f05740764015802e199c130937700aa1c640ae844321da006c003831706c21dec1308014802f199c130957121da4ddc02a8719002e00ae73b8f7f003600a41ef83e51efa50247c4401b8756024a00bc26100aa199c9bb815d088603b47bc400ba1f20012003c03101ba07ec40280490056005c00580070432027cab793f5017624643a5899309d6006c1f28f7f215646d473287db10a60c74392803b8a0603b200dc00b0092) (q (ReplayFast.packedGroup 3 0x264f4800b0cc255bc9fa8457000e4d94a7687b5117e3f3c0fd80030ebe002404f8013001e021417a807b00ad003619e841b0165000e002800700064d940544003800a02240008003050609f400280070cc257e422b80b10c76024c4b5865f009601bc1c48149069e00bca3884a70a82014a005c0050151002600281fb00f1000600280a927ea07ec0008005090618ec1134001800a001c0008873013d00060008005004607ec02040058022002c039809f000a10fc00384a7001603843d484490022503ca56907500520152002c00b000e027c31d80110b7a0474a048457001200149c0963d002e17b400693ac8013) (ReplayFast.packedGroup 1 0xfa000418b8005000e000c00593652812198422b8009134a198404b800d145d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31541 : (runProg 6 (evenMask 217) (s31541,get4 s31541 0) p31541).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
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
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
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
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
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
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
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
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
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
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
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
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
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
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h38 h68 h70 h76 h88 h90 h96 h100 h102 h106 h108 h112 h118
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s31541 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3557,(R Z7051 u118 118),(R u1 Z3 1)⟩,⟨Z949,(R (R Z4573 u100 100) u112 112),Z7627,Z949⟩,⟨(R Z1918 u102 102),(R Z5491 u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2700,Z6535,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z212 1),Z3763,Z7173,(R u1 Z212 1)⟩,⟨(R (R Z1127 u70 70) u118 118),Z4786,(R Z7757 u118 118),(R (R Z1127 u70 70) u118 118)⟩,⟨Z2066,(R (R Z5779 u100 100) u112 112),Z2066,Z2066⟩,⟨(R u113 Z2955 113),(R (R Z6727 u68 68) u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z455,Z4028,(R Z7281 u118 118),Z455⟩,⟨Z1369,Z5125,Z1369,Z1369⟩,⟨Z2330,(R Z6075 u70 70),Z2330,Z2330⟩,⟨(R u63 Z3127 63),(R Z6838 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z713,(R Z4286 u106 106),(R (R Z7509 u24 24) u88 88),Z713⟩,⟨Z1536,Z5312,Z1536,Z1536⟩,⟨(R u113 Z2536 113),Z6256,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R (R (R Z6951 u24 24) u70 70) u88 88),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3615,(R (R Z7085 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z978,Z4640,Z7653,Z978⟩,⟨(R u38 Z1937 38),(R Z5531 u90 90),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u38 Z2765 38),(R Z6564 u118 118),(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨Z300,Z3827,Z7201,Z300⟩,⟨(R Z1180 u88 88),(R Z4824 u90 90),(R Z7806 u118 118),(R Z1180 u88 88)⟩,⟨Z2108,(R Z5960 u68 68),Z2108,Z2108⟩,⟨(R Z3013 u90 90),(R Z6747 u68 68),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4152 u100 100),(R (R (R Z7318 u24 24) u88 88) u118 118),(R u15 Z531 15)⟩,⟨(R u32 Z1401 32),Z5196,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u38 Z2356 38),Z6108,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3195,(R (R Z6867 u68 68) u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z744 79),Z4352,(R (R Z7527 u24 24) u88 88),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5339 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2570 113),(R (R Z6350 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3326,(R Z6989 u70 70),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3658,(R Z7105 u118 118),(R u65 Z69 65)⟩,⟨(R (R Z1022 u68 68) u88 88),(R Z4696 u112 112),Z7689,(R (R Z1022 u68 68) u88 88)⟩,⟨Z2006,(R (R Z5571 u90 90) u106 106),Z2006,Z2006⟩,⟨(R u127 Z2847 127),Z6619,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z354,Z3868,Z7218,Z354⟩,⟨Z1289,(R Z4898 u112 112),Z1289,Z1289⟩,⟨Z2153,(R Z6015 u68 68),Z2153,Z2153⟩,⟨(R u127 Z3061 127),(R Z6784 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z4196,(R (R Z7404 u24 24) u88 88),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1464,(R (R Z5228 u90 90) u106 106),Z1464,Z1464⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6163 u118 118),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R Z3224 u118 118),(R Z6890 u70 70),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4418 u90 90),(R (R Z7545 u24 24) u88 88),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1770,(R Z5381 u100 100),Z1770,Z1770⟩,⟨(R u113 Z2633 113),(R (R Z6380 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3412,(R Z7012 u70 70),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3713,Z7136,(R u65 Z130 65)⟩,⟨Z1076,Z4732,Z7733,Z1076⟩,⟨Z2035,(R Z5636 u106 106),Z2035,Z2035⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z6695 u118 118),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u1 Z408 1),Z3980,Z7244,(R u1 Z408 1)⟩,⟨Z1305,(R Z5081 u106 106),Z1305,Z1305⟩,⟨(R u108 Z2224 108),(R (R (R Z6048 u24 24) u70 70) u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3106,(R Z6810 u68 68),Z3106,Z3106⟩⟩,⟨⟨Z676,Z4244,(R Z7477 u118 118),Z676⟩,⟨Z1499,(R Z5271 u100 100),Z1499,Z1499⟩,⟨(R u49 Z2509 49),Z6204,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3251 127),(R Z6910 u70 70),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z887,Z4484,Z7567,Z887⟩,⟨Z1824,(R Z5414 u112 112),Z1824,Z1824⟩,⟨Z2669,Z6452,Z2669,Z2669⟩,⟨Z3493,(R (R Z7034 u70 70) u118 118),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3566,Z7062,(R u1 Z9 1)⟩,⟨Z953,(R Z4578 u100 100),Z7636,Z953⟩,⟨Z1923,(R Z5513 u90 90),Z1923,Z1923⟩,⟨(R u49 Z2707 49),Z6542,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3769,Z7180,(R u65 Z237 65)⟩,⟨Z1142,(R Z4792 u106 106),(R Z7766 u118 118),Z1142⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z5787 u100 100),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z2965,(R Z6731 u68 68),Z2965,Z2965⟩⟩,⟨⟨Z478,(R Z4036 u112 112),(R Z7290 u118 118),Z478⟩,⟨Z1376,(R Z5154 u100 100),Z1376,Z1376⟩,⟨Z2343,(R Z6086 u70 70),Z2343,Z2343⟩,⟨(R u127 Z3151 127),(R Z6844 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z720,(R Z4298 u112 112),(R (R Z7513 u24 24) u88 88),Z720⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5317 u100 100),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2541,Z6280,Z2541,Z2541⟩,⟨(R u63 Z3272 63),(R (R (R Z6956 u24 24) u70 70) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,(R (R Z7089 u24 24) u88 88),(R u65 Z34 65)⟩,⟨Z985,(R Z4656 u106 106),Z7666,Z985⟩,⟨(R u38 Z1941 38),(R (R Z5548 u90 90) u100 100),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u38 Z2773 38),Z6580,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u15 Z320 15),Z3832,(R (R Z7205 u24 24) u88 88),(R u15 Z320 15)⟩,⟨Z1256,(R (R Z4861 u100 100) u106 106),(R Z7821 u118 118),Z1256⟩,⟨Z2128,(R (R (R Z5974 u24 24) u68 68) u88 88),Z2128,Z2128⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6753 u68 68),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4168,Z7333,(R u79 (R u76 Z544 76) 79)⟩,⟨(R u32 Z1412 32),Z5202,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2360,Z6124,Z2360,Z2360⟩,⟨Z3199,(R Z6873 u68 68),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z748 79),(R Z4372 u90 90),(R (R Z7531 u24 24) u88 88),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5348 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2577 113),(R (R Z6358 u24 24) u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3341,(R Z6993 u70 70),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z88,Z3680,Z7109,Z88⟩,⟨Z1048,Z4706,Z7698,Z1048⟩,⟨Z2016,(R Z5579 u90 90),Z2016,Z2016⟩,⟨Z2855,(R Z6624 u118 118),Z2855,Z2855⟩⟩,⟨⟨(R Z374 u24 24),Z3880,Z7223,(R Z374 u24 24)⟩,⟨Z1293,(R Z5063 u100 100),Z1293,Z1293⟩,⟨(R Z2157 u44 44),(R Z6026 u68 68),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3071,(R (R (R Z6793 u24 24) u68 68) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z622 15),Z4204,(R (R Z7410 u24 24) u88 88),(R u15 Z622 15)⟩,⟨Z1478,(R Z5232 u90 90),Z1478,Z1478⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6176,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3228 u118 118),(R Z6897 u70 70),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4432 u100 100),(R (R (R Z7550 u24 24) u88 88) u118 118),(R u79 Z786 79)⟩,⟨Z1788,(R Z5398 u106 106),Z1788,Z1788⟩,⟨Z2645,(R (R (R Z6394 u24 24) u88 88) u118 118),Z2645,Z2645⟩,⟨Z3420,(R Z7016 u70 70),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z153,Z3721,Z7148,Z153⟩,⟨Z1084,(R Z4758 u100 100),(R Z7739 u118 118),Z1084⟩,⟨Z2039,(R Z5671 u100 100),Z2039,Z2039⟩,⟨Z2912,(R Z6704 u118 118),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z421 1),Z3988,Z7256,(R u1 Z421 1)⟩,⟨Z1310,Z5085,Z1310,Z1310⟩,⟨(R (R u108 (R (R Z2289 u100 100) u106 106) 108) u112 112),(R Z6056 u70 70),(R (R u108 (R (R Z2289 u100 100) u106 106) 108) u112 112),(R (R u108 (R (R Z2289 u100 100) u106 106) 108) u112 112)⟩,⟨Z3110,(R Z6818 u68 68),Z3110,Z3110⟩⟩,⟨⟨Z688,Z4250,(R (R Z7489 u24 24) u88 88),Z688⟩,⟨(R u32 Z1503 32),(R Z5276 u100 100),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2524 49),Z6219,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3255 127),(R (R (R Z6918 u24 24) u70 70) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z903,(R Z4500 u112 112),Z7587,Z903⟩,⟨Z1831,(R Z5419 u90 90),Z1831,Z1831⟩,⟨Z2680,Z6460,Z2680,Z2680⟩,⟨Z3500,Z7038,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3579,(R (R Z7068 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z965,(R Z4588 u100 100),Z7642,Z965⟩,⟨(R u38 Z1929 38),(R Z5520 u90 90),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2743 113),Z6548,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z249,Z3793,Z7187,Z249⟩,⟨(R Z1155 u31 31),(R Z4806 u106 106),(R Z7780 u118 118),(R Z1155 u31 31)⟩,⟨Z2084,(R (R Z5839 u106 106) u112 112),Z2084,Z2084⟩,⟨Z2984,(R Z6735 u68 68),Z2984,Z2984⟩⟩,⟨⟨(R Z483 u12 12),Z4044,Z7296,(R Z483 u12 12)⟩,⟨Z1390,(R Z5177 u106 106),Z1390,Z1390⟩,⟨Z2348,(R Z6092 u70 70),Z2348,Z2348⟩,⟨(R u127 Z3162 127),(R Z6849 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4306,(R (R Z7518 u24 24) u88 88),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5328 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2545 49),(R (R Z6296 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3292 127),(R Z6972 u70 70),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3635,(R (R Z7094 u24 24) u88 88),(R u1 Z38 1)⟩,⟨Z1000,(R Z4668 u106 106),Z7672,Z1000⟩,⟨(R u38 Z1945 38),(R (R Z5562 u90 90) u112 112),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u63 Z2815 63),(R Z6594 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3849,(R (R Z7209 u24 24) u88 88),(R u79 Z335 79)⟩,⟨Z1273,(R Z4867 u100 100),Z7831,Z1273⟩,⟨(R Z2134 u106 106),(R Z5988 u68 68),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3031 63),(R Z6761 u68 68),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4178,Z7376,(R u79 Z555 79)⟩,⟨(R u76 Z1430 76),Z5206,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2364,Z6136,Z2364,Z2364⟩,⟨Z3203,(R (R Z6881 u68 68) u118 118),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z752 79),(R Z4392 u90 90),(R (R Z7536 u24 24) u88 88),(R u79 Z752 79)⟩,⟨(R u38 Z1723 38),Z5358,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2597 49),(R (R Z6363 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3357,(R (R Z6999 u70 70) u118 118),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3686,Z7114,(R u1 Z92 1)⟩,⟨Z1057,(R Z4714 u112 112),Z7717,Z1057⟩,⟨Z2027,(R (R Z5583 u90 90) u112 112),Z2027,Z2027⟩,⟨Z2870,(R Z6647 u118 118),Z2870,Z2870⟩⟩,⟨⟨(R Z379 u24 24),Z3884,Z7227,(R Z379 u24 24)⟩,⟨Z1297,Z5071,Z1297,Z1297⟩,⟨Z2203,(R Z6032 u70 70),Z2203,Z2203⟩,⟨(R Z3094 u44 44),(R (R (R Z6797 u24 24) u68 68) u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z646 79),Z4224,Z7443,(R u79 Z646 79)⟩,⟨Z1482,(R Z5240 u106 106),Z1482,Z1482⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6186,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3234 63),(R Z6901 u70 70),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4456 u112 112),(R (R (R Z7555 u24 24) u88 88) u118 118),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1812 u100 100),(R Z5402 u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2656,(R (R Z6399 u24 24) u88 88),Z2656,Z2656⟩,⟨Z3458,(R Z7021 u70 70),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3738,Z7157,(R Z163 u12 12)⟩,⟨Z1094,(R Z4770 u90 90),(R Z7746 u118 118),Z1094⟩,⟨(R u38 Z2043 38),(R Z5704 u112 112),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u49 Z2929 49),(R (R Z6713 u68 68) u70 70),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z437 65),Z4000,Z7264,(R u65 Z437 65)⟩,⟨Z1343,(R Z5095 u106 106),Z1343,Z1343⟩,⟨Z2312,(R Z6063 u70 70),Z2312,Z2312⟩,⟨(R u108 Z3114 108),(R Z6825 u68 68),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z692,(R Z4258 u90 90),(R (R Z7497 u24 24) u88 88),Z692⟩,⟨(R u32 Z1511 32),(R Z5292 u106 106),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u113 Z2528 113),(R Z6228 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3259 127),(R Z6937 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z913,Z4510,Z7601,Z913⟩,⟨Z1871,(R Z5430 u90 90),Z1871,Z1871⟩,⟨Z2688,Z6492,Z2688,Z2688⟩,⟨Z3517,Z7042,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,Z7081,(R u65 Z24 65)⟩,⟨Z970,Z4632,Z7646,Z970⟩,⟨(R u38 Z1933 38),(R Z5526 u90 90),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u38 Z2756 38),Z6559,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u38 Z262 38),Z3810,Z7191,(R u38 Z262 38)⟩,⟨Z1174,(R Z4818 u90 90),Z7799,Z1174⟩,⟨Z2090,(R Z5865 u112 112),Z2090,Z2090⟩,⟨Z2990,(R Z6740 u68 68),Z2990,Z2990⟩⟩,⟨⟨(R u76 Z496 76),(R Z4136 u90 90),(R (R Z7310 u24 24) u88 88),(R u76 Z496 76)⟩,⟨(R u32 Z1395 32),Z5190,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2352,(R Z6098 u70 70),Z2352,Z2352⟩,⟨(R u127 Z3166 127),(R (R Z6861 u68 68) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4320,(R (R Z7522 u24 24) u88 88),(R u15 Z735 15)⟩,⟨(R u32 (R (R Z1630 u24 24) u31 31) 32),(R Z5334 u90 90),(R u32 (R (R Z1630 u24 24) u31 31) 32),(R u32 (R (R Z1630 u24 24) u31 31) 32)⟩,⟨(R u49 Z2549 49),Z6312,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3319,(R Z6979 u70 70),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,Z7099,(R u1 Z42 1)⟩,⟨(R Z1018 u88 88),(R Z4680 u112 112),(R Z7685 u118 118),(R Z1018 u88 88)⟩,⟨Z1978,(R (R Z5567 u90 90) u106 106),Z1978,Z1978⟩,⟨(R u127 Z2837 127),Z6603,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3861,(R (R Z7214 u24 24) u88 88),(R u79 Z344 79)⟩,⟨(R Z1283 u90 90),(R Z4887 u106 106),(R Z7842 u118 118),(R Z1283 u90 90)⟩,⟨Z2143,(R Z5996 u68 68),Z2143,Z2143⟩,⟨(R u127 Z3050 127),(R Z6772 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4188,(R Z7397 u118 118),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1452,(R Z5218 u112 112),Z1452,Z1452⟩,⟨(R u38 Z2368 38),Z6148,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3215,(R Z6886 u70 70),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4408 u90 90) u112 112),(R (R Z7540 u24 24) u88 88),(R u79 Z757 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5375 u100 100) u106 106),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2622 113),(R (R Z6370 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3392,(R (R Z7007 u70 70) u118 118),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3704,Z7120,(R u65 Z126 65)⟩,⟨Z1071,Z4724,Z7729,Z1071⟩,⟨(R u38 Z2031 38),(R (R Z5610 u100 100) u106 106),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z2891,(R Z6668 u118 118),Z2891,Z2891⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z3922,Z7235,(R (R Z403 u70 70) u88 88)⟩,⟨Z1301,Z5075,Z1301,Z1301⟩,⟨(R u108 Z2217 108),(R Z6040 u70 70),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3099,(R (R (R Z6802 u24 24) u68 68) u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z657 79),Z4236,(R Z7459 u118 118),(R u79 Z657 79)⟩,⟨Z1494,(R Z5251 u106 106),Z1494,Z1494⟩,⟨(R Z2476 u44 44),Z6195,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z6905 u70 70),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4464,(R (R Z7563 u24 24) u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1817,Z5410,Z1817,Z1817⟩,⟨Z2665,Z6416,Z2665,Z2665⟩,⟨Z3465,(R Z7026 u70 70),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3759,Z7169,(R Z167 u12 12)⟩,⟨(R (R Z1123 u70 70) u88 88),(R Z4780 u112 112),Z7751,(R (R Z1123 u70 70) u88 88)⟩,⟨Z2047,(R (R (R Z5770 u100 100) u106 106) u112 112),Z2047,Z2047⟩,⟨(R u113 Z2946 113),(R (R Z6719 u68 68) u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4012 u100 100),Z7275,(R u65 Z447 65)⟩,⟨(R Z1363 u31 31),(R (R Z5108 u90 90) u106 106),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2326,(R Z6068 u70 70),Z2326,Z2326⟩,⟨Z3119,(R Z6829 u68 68),Z3119,Z3119⟩⟩,⟨⟨Z704,Z4268,(R (R Z7502 u24 24) u88 88),Z704⟩,⟨(R u32 Z1515 32),(R Z5299 u112 112),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u113 Z2532 113),Z6244,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3264,(R (R (R Z6947 u24 24) u70 70) u88 88),Z3264,Z3264⟩⟩,⟨⟨Z922,(R (R Z4561 u100 100) u106 106),Z7611,Z922⟩,⟨(R u38 Z1880 38),(R Z5471 u100 100),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R Z2696 u100 100),Z6504,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3536,Z7046,Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3559,Z7052,(R u1 Z4 1)⟩,⟨Z950,(R (R Z4574 u100 100) u112 112),Z7631,Z950⟩,⟨(R Z1919 u102 102),(R Z5492 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2701 49),Z6536,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3764,(R (R Z7174 u24 24) u88 88),(R u1 Z213 1)⟩,⟨(R (R (R Z1128 u70 70) u88 88) u118 118),Z4787,Z7763,(R (R (R Z1128 u70 70) u88 88) u118 118)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R Z5783 u100 100) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R u113 Z2956 113),(R (R Z6728 u68 68) u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z459,Z4030,Z7282,Z459⟩,⟨Z1370,(R Z5128 u100 100),Z1370,Z1370⟩,⟨Z2339,(R Z6076 u70 70),Z2339,Z2339⟩,⟨(R u63 Z3128 63),(R Z6839 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z716,(R Z4288 u106 106),(R (R (R Z7510 u24 24) u88 88) u118 118),Z716⟩,⟨Z1546,(R Z5313 u90 90),Z1546,Z1546⟩,⟨(R u113 Z2537 113),Z6260,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3269 63),(R (R (R Z6952 u24 24) u70 70) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3616,(R (R Z7086 u24 24) u88 88),(R u65 Z30 65)⟩,⟨Z979,Z4644,(R Z7658 u118 118),Z979⟩,⟨(R u38 Z1938 38),(R (R Z5543 u90 90) u100 100),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u38 Z2767 38),Z6568,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u15 Z302 15),Z3829,(R (R Z7202 u24 24) u88 88),(R u15 Z302 15)⟩,⟨Z1181,(R Z4825 u90 90),Z7807,Z1181⟩,⟨Z2109,(R Z5962 u68 68),Z2109,Z2109⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6749 u68 68),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R Z536 u12 12),Z4158,(R (R Z7319 u24 24) u88 88),(R Z536 u12 12)⟩,⟨Z1403,(R Z5198 u100 100),Z1403,Z1403⟩,⟨(R u38 Z2357 38),(R (R Z6114 u24 24) u88 88),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3196,(R Z6868 u68 68),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z745 79),(R Z4356 u112 112),(R (R Z7528 u24 24) u88 88),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5342 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2571 113),(R (R Z6352 u24 24) u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3327,(R (R Z6990 u70 70) u118 118),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3661,Z7106,(R u65 Z70 65)⟩,⟨Z1023,Z4698,Z7690,Z1023⟩,⟨Z2007,(R (R Z5573 u90 90) u112 112),Z2007,Z2007⟩,⟨(R u127 Z2849 127),Z6620,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z357,Z3874,Z7219,Z357⟩,⟨Z1290,(R Z4900 u112 112),Z1290,Z1290⟩,⟨Z2154,(R Z6019 u68 68),Z2154,Z2154⟩,⟨(R u127 Z3062 127),(R Z6790 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),(R Z4198 u90 90),(R (R Z7407 u24 24) u88 88),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1465,(R Z5229 u90 90),Z1465,Z1465⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6164 u118 118),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R Z3225 u118 118),(R Z6892 u70 70),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4420 u90 90),(R (R Z7546 u24 24) u88 88),(R u15 Z767 15)⟩,⟨Z1774,(R Z5393 u112 112),Z1774,Z1774⟩,⟨(R u113 Z2634 113),(R (R Z6386 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3413,(R Z7013 u70 70),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3716,Z7137,(R Z139 u68 68)⟩,⟨Z1081,Z4751,Z7734,Z1081⟩,⟨Z2036,(R Z5648 u112 112),Z2036,Z2036⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6696 u118 118),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u1 Z411 1),Z3982,Z7245,(R u1 Z411 1)⟩,⟨Z1306,Z5082,Z1306,Z1306⟩,⟨Z2235,(R Z6051 u70 70),Z2235,Z2235⟩,⟨(R u108 Z3107 108),(R Z6812 u68 68),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z677,Z4246,(R Z7484 u118 118),Z677⟩,⟨Z1500,(R (R Z5273 u100 100) u112 112),Z1500,Z1500⟩,⟨(R u49 Z2514 49),Z6208,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3252 127),(R Z6914 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z888,(R Z4488 u106 106),Z7571,Z888⟩,⟨Z1825,Z5415,Z1825,Z1825⟩,⟨Z2670,Z6455,Z2670,Z2670⟩,⟨Z3495,(R Z7035 u70 70),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3572,Z7065,(R u1 Z12 1)⟩,⟨Z960,(R Z4580 u100 100),Z7637,Z960⟩,⟨(R u38 Z1925 38),(R (R Z5514 u90 90) u106 106),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u49 Z2719 49),Z6543,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3771,Z7181,(R u65 Z238 65)⟩,⟨(R (R Z1150 u24 24) u31 31),(R Z4795 u112 112),Z7767,(R (R Z1150 u24 24) u31 31)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z5788 u100 100),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨Z2977,(R Z6732 u68 68),Z2977,Z2977⟩⟩,⟨⟨(R Z480 u12 12),Z4038,Z7291,(R Z480 u12 12)⟩,⟨Z1382,(R Z5155 u100 100),Z1382,Z1382⟩,⟨Z2344,(R Z6087 u70 70),Z2344,Z2344⟩,⟨(R u127 Z3152 127),(R Z6845 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z721 u70 70),(R Z4300 u112 112),(R (R Z7514 u24 24) u88 88),(R Z721 u70 70)⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z5323 u112 112),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2542 49),(R Z6288 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R (R (R (R Z6957 u24 24) u70 70) u88 88) u118 118),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩,⟨⟨⟨Z35,Z3620,(R (R Z7091 u24 24) u88 88),Z35⟩,⟨Z986,(R (R Z4657 u106 106) u112 112),Z7667,Z986⟩,⟨(R u38 Z1942 38),(R (R Z5549 u90 90) u100 100),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2775,Z6587,Z2775,Z2775⟩⟩,⟨⟨(R u79 Z328 79),Z3842,(R (R Z7206 u24 24) u88 88),(R u79 Z328 79)⟩,⟨Z1259,(R (R Z4864 u100 100) u112 112),Z7822,Z1259⟩,⟨(R Z2130 u106 106),(R (R (R Z5976 u24 24) u68 68) u88 88),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3018,(R Z6756 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4170,Z7356,(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1418 u12 12),Z5203,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2361,Z6128,Z2361,Z2361⟩,⟨Z3200,(R Z6878 u68 68),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z749 79),(R Z4374 u90 90),(R (R Z7532 u24 24) u88 88),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5350,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2594,(R (R Z6359 u24 24) u88 88),Z2594,Z2594⟩,⟨Z3351,(R Z6994 u70 70),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3682,Z7110,(R u1 Z89 1)⟩,⟨Z1051,Z4708,Z7704,Z1051⟩,⟨Z2019,(R Z5580 u90 90),Z2019,Z2019⟩,⟨Z2859,Z6628,Z2859,Z2859⟩⟩,⟨⟨(R Z376 u24 24),Z3881,Z7224,(R Z376 u24 24)⟩,⟨Z1294,(R Z5066 u106 106),Z1294,Z1294⟩,⟨(R Z2159 u44 44),(R Z6027 u68 68),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3082,(R (R (R Z6794 u24 24) u68 68) u88 88),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z632 15),Z4208,Z7412,(R u15 Z632 15)⟩,⟨Z1479,(R Z5233 u90 90),Z1479,Z1479⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6178 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3229 u118 118),(R Z6898 u70 70),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4440,(R (R Z7551 u24 24) u88 88),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1789,(R (R Z5399 u106 106) u112 112),Z1789,Z1789⟩,⟨Z2647,(R (R (R Z6395 u24 24) u88 88) u118 118),Z2647,Z2647⟩,⟨Z3428,(R Z7018 u70 70),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z154,Z3722,(R Z7150 u118 118),Z154⟩,⟨Z1085,Z4766,Z7741,Z1085⟩,⟨Z2040,(R Z5692 u106 106),Z2040,Z2040⟩,⟨(R u49 Z2920 49),(R Z6710 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z424 1),(R Z3994 u90 90),Z7257,(R u1 Z424 1)⟩,⟨Z1311,Z5086,Z1311,Z1311⟩,⟨Z2295,(R Z6059 u70 70),Z2295,Z2295⟩,⟨(R u108 Z3111 108),(R Z6819 u68 68),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z689,Z4252,(R (R Z7490 u24 24) u88 88),Z689⟩,⟨(R u32 Z1504 32),(R Z5285 u106 106),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2525 113),Z6222,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3256 127),(R Z6931 u70 70),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z909,Z4502,Z7596,Z909⟩,⟨Z1834,(R (R Z5421 u90 90) u100 100),Z1834,Z1834⟩,⟨Z2682,Z6462,Z2682,Z2682⟩,⟨Z3501,(R (R Z7039 u24 24) u88 88),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3581,Z7069,(R u65 Z21 65)⟩,⟨Z966,(R Z4624 u106 106),Z7643,Z966⟩,⟨(R u38 Z1930 38),(R (R Z5522 u90 90) u100 100),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2744 113),Z6555,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u38 Z251 38),Z3794,(R (R Z7188 u24 24) u88 88),(R u38 Z251 38)⟩,⟨Z1167,(R Z4813 u90 90),Z7793,Z1167⟩,⟨Z2086,(R (R Z5843 u106 106) u112 112),Z2086,Z2086⟩,⟨Z2986,(R Z6736 u68 68),Z2986,Z2986⟩⟩,⟨⟨Z484,Z4046,(R (R Z7307 u24 24) u88 88),Z484⟩,⟨Z1392,(R Z5183 u112 112),Z1392,Z1392⟩,⟨Z2349,(R (R Z6094 u70 70) u118 118),Z2349,Z2349⟩,⟨(R u127 Z3163 127),(R Z6853 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4308,(R (R Z7519 u24 24) u88 88),(R u15 Z728 15)⟩,⟨(R u32 (R (R Z1627 u24 24) u31 31) 32),(R (R Z5330 u90 90) u100 100),(R u32 (R (R Z1627 u24 24) u31 31) 32),(R u32 (R (R Z1627 u24 24) u31 31) 32)⟩,⟨(R u49 Z2546 49),Z6308,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3295 127),(R Z6973 u70 70),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3637,Z7096,(R u1 Z39 1)⟩,⟨Z1005,(R Z4672 u106 106),Z7677,Z1005⟩,⟨(R u38 Z1946 38),(R Z5563 u90 90),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u63 Z2821 63),(R Z6595 u118 118),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3854,(R (R Z7211 u24 24) u88 88),(R u79 Z340 79)⟩,⟨Z1274,(R Z4879 u112 112),(R Z7838 u118 118),Z1274⟩,⟨Z2135,(R Z5992 u68 68),Z2135,Z2135⟩,⟨(R u63 Z3037 63),(R (R Z6762 u68 68) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4180,Z7380,(R u79 Z556 79)⟩,⟨(R u76 Z1440 76),Z5207,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u38 Z2365 38),Z6139,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3209,(R Z6882 u68 68),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4396 u90 90) u106 106),(R (R (R Z7537 u24 24) u88 88) u118 118),(R u79 Z753 79)⟩,⟨Z1736,(R Z5359 u112 112),Z1736,Z1736⟩,⟨(R u49 Z2598 49),(R (R Z6364 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3359,(R Z7000 u70 70),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3697,Z7115,(R u1 Z101 1)⟩,⟨Z1058,(R Z4716 u112 112),Z7720,Z1058⟩,⟨Z2028,(R Z5584 u90 90),Z2028,Z2028⟩,⟨Z2871,Z6650,Z2871,Z2871⟩⟩,⟨⟨(R (R (R Z400 u68 68) u70 70) u88 88),Z3885,Z7230,(R (R (R Z400 u68 68) u70 70) u88 88)⟩,⟨Z1298,Z5072,Z1298,Z1298⟩,⟨Z2204,(R Z6034 u70 70),Z2204,Z2204⟩,⟨(R Z3095 u44 44),(R (R (R Z6798 u24 24) u68 68) u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4226 u106 106),Z7444,(R u79 Z647 79)⟩,⟨Z1490,(R Z5243 u112 112),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6188,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3237 63),(R Z6902 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4458,(R (R Z7556 u24 24) u88 88),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1813 u100 100),(R Z5404 u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2657,(R (R Z6400 u24 24) u88 88),Z2657,Z2657⟩,⟨Z3460,(R Z7023 u70 70),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z164,Z3739,(R Z7161 u118 118),Z164⟩,⟨Z1095,(R Z4774 u100 100),Z7747,Z1095⟩,⟨(R u38 Z2044 38),(R (R Z5761 u100 100) u106 106),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u49 Z2932 49),(R (R Z6714 u68 68) u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4002,Z7269,(R u65 Z440 65)⟩,⟨Z1355,(R Z5103 u90 90),Z1355,Z1355⟩,⟨Z2313,(R Z6064 u70 70),Z2313,Z2313⟩,⟨Z3115,(R Z6826 u68 68),Z3115,Z3115⟩⟩,⟨⟨Z694,(R Z4260 u90 90),(R (R Z7498 u24 24) u88 88),Z694⟩,⟨(R u32 Z1512 32),(R (R Z5294 u106 106) u112 112),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u113 Z2529 113),Z6232,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3260 127),(R Z6939 u70 70),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z914 u90 90),Z4512,Z7604,(R Z914 u90 90)⟩,⟨(R u38 Z1873 38),(R Z5447 u106 106),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2691,Z6495,Z2691,Z2691⟩,⟨Z3521,Z7043,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R (R Z7082 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z972,(R Z4634 u112 112),Z7649,Z972⟩,⟨(R u38 Z1934 38),(R (R Z5528 u90 90) u112 112),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u38 Z2761 38),Z6560,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u38 Z263 38),Z3813,Z7193,(R u38 Z263 38)⟩,⟨(R Z1176 u88 88),(R (R Z4819 u90 90) u106 106),Z7800,(R Z1176 u88 88)⟩,⟨Z2104,(R Z5871 u112 112),Z2104,Z2104⟩,⟨Z2992,(R Z6742 u68 68),Z2992,Z2992⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4140,(R (R Z7311 u24 24) u88 88),(R (R Z510 u90 90) u106 106)⟩,⟨Z1396,Z5193,Z1396,Z1396⟩,⟨(R u38 Z2353 38),(R Z6099 u70 70),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3175,(R Z6862 u68 68),Z3175,Z3175⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4332 u100 100),(R (R Z7523 u24 24) u88 88),(R (R u15 Z741 15) u31 31)⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),(R Z5335 u90 90),(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩,⟨(R u49 Z2550 49),(R Z6342 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3320,(R (R Z6980 u70 70) u118 118),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3644,Z7100,(R u1 Z43 1)⟩,⟨(R (R Z1019 u68 68) u88 88),Z4684,Z7686,(R (R Z1019 u68 68) u88 88)⟩,⟨Z2001,(R (R (R Z5568 u90 90) u106 106) u112 112),Z2001,Z2001⟩,⟨(R u127 Z2840 127),Z6607,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3863,Z7215,(R u79 Z346 79)⟩,⟨(R Z1285 u90 90),(R Z4888 u106 106),(R Z7849 u118 118),(R Z1285 u90 90)⟩,⟨Z2144,(R Z5999 u68 68),Z2144,Z2144⟩,⟨(R u127 Z3051 127),(R Z6778 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4190,(R (R Z7399 u24 24) u88 88),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1453,(R Z5222 u90 90),Z1453,Z1453⟩,⟨Z2384,Z6155,Z2384,Z2384⟩,⟨Z3216,(R (R (R Z6887 u24 24) u70 70) u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z760 15),(R Z4412 u90 90),(R (R Z7542 u24 24) u88 88),(R u15 Z760 15)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5378 u100 100) u112 112),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2623 113),(R (R Z6372 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3395,(R Z7008 u70 70),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3706,Z7125,(R u65 Z127 65)⟩,⟨Z1072,Z4726,(R Z7730 u118 118),Z1072⟩,⟨(R u38 Z2032 38),(R (R Z5613 u100 100) u112 112),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2902,Z6672,Z2902,Z2902⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R Z3934 u100 100),(R Z7236 u118 118),(R (R Z404 u68 68) u88 88)⟩,⟨Z1302,Z5076,Z1302,Z1302⟩,⟨(R u108 Z2218 108),(R Z6042 u70 70),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3100 108),(R (R (R Z6803 u24 24) u68 68) u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4238 u112 112),Z7460,(R u79 Z659 79)⟩,⟨Z1495,(R Z5254 u112 112),Z1495,Z1495⟩,⟨(R Z2477 u44 44),Z6196,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3248 127),(R Z6906 u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4466,(R (R (R Z7564 u24 24) u88 88) u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1819,Z5411,Z1819,Z1819⟩,⟨Z2666,Z6428,Z2666,Z2666⟩,⟨Z3488,(R Z7031 u70 70),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3760,(R Z7170 u118 118),(R u1 Z195 1)⟩,⟨(R (R Z1124 u88 88) u118 118),Z4781,(R Z7752 u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2048,(R (R Z5772 u100 100) u106 106),Z2048,Z2048⟩,⟨(R u113 Z2947 113),(R (R Z6721 u68 68) u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4018,(R Z7276 u118 118),(R u65 Z449 65)⟩,⟨(R Z1364 u31 31),(R (R Z5111 u90 90) u112 112),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2327,(R Z6070 u70 70),Z2327,Z2327⟩,⟨Z3124,(R Z6830 u68 68),Z3124,Z3124⟩⟩,⟨⟨Z707,(R Z4274 u100 100),(R (R Z7503 u24 24) u88 88),Z707⟩,⟨(R u32 Z1516 32),(R Z5307 u112 112),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2533 113),Z6248,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3265 63),(R (R (R Z6948 u24 24) u70 70) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z940,(R (R Z4564 u100 100) u106 106),Z7612,Z940⟩,⟨Z1897,(R Z5481 u106 106),Z1897,Z1897⟩,⟨(R Z2697 u100 100),Z6512,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3538,Z7047,Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3560,(R (R Z7054 u24 24) u88 88),(R u1 Z5 1)⟩,⟨Z951,(R (R Z4575 u100 100) u112 112),(R Z7632 u118 118),Z951⟩,⟨(R Z1920 u102 102),(R Z5509 u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2705 49),Z6539,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3765,Z7175,(R u65 Z232 65)⟩,⟨Z1129,(R Z4789 u100 100),(R Z7764 u118 118),Z1129⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R Z5784 u100 100) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R u113 Z2958 113),(R (R (R Z6729 u68 68) u70 70) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z466,Z4032,Z7287,Z466⟩,⟨Z1371,Z5137,Z1371,Z1371⟩,⟨Z2341,(R Z6079 u70 70),Z2341,Z2341⟩,⟨(R u63 Z3137 63),(R Z6841 u68 68),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z718 u70 70),Z4290,(R (R Z7511 u24 24) u88 88),(R Z718 u70 70)⟩,⟨(R (R Z1547 u90 90) u96 96),Z5314,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2538 113),Z6268,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3270 63),(R (R (R Z6953 u24 24) u70 70) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3617,(R (R Z7087 u24 24) u88 88),(R u65 Z31 65)⟩,⟨Z980,Z4646,Z7659,Z980⟩,⟨(R u38 Z1939 38),(R (R (R Z5544 u90 90) u100 100) u106 106),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2768,Z6571,Z2768,Z2768⟩⟩,⟨⟨(R u15 Z308 15),Z3830,(R (R Z7203 u24 24) u88 88),(R u15 Z308 15)⟩,⟨Z1235,Z4836,(R Z7815 u118 118),Z1235⟩,⟨Z2122,(R Z5964 u68 68),Z2122,Z2122⟩,⟨(R (R Z3015 u90 90) u106 106),(R (R (R Z6750 u24 24) u68 68) u88 88),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4160,Z7321,(R u79 (R u76 Z539 76) 79)⟩,⟨(R u32 Z1405 32),Z5200,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2358,(R (R Z6116 u24 24) u88 88),Z2358,Z2358⟩,⟨Z3197,(R Z6870 u68 68),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z746 79),Z4360,(R (R (R Z7529 u24 24) u88 88) u118 118),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5344,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2575 113),(R (R Z6354 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3328,(R Z6991 u70 70),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3668,Z7107,(R u65 Z71 65)⟩,⟨Z1025,Z4700,Z7693,Z1025⟩,⟨Z2009,(R Z5576 u90 90),Z2009,Z2009⟩,⟨(R u127 Z2850 127),(R Z6622 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z364,Z3875,Z7220,Z364⟩,⟨Z1291,Z5057,Z1291,Z1291⟩,⟨Z2155,(R (R Z6022 u68 68) u118 118),Z2155,Z2155⟩,⟨(R u127 Z3063 127),(R (R Z6791 u68 68) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z618,(R Z4200 u90 90),(R (R Z7408 u24 24) u88 88),Z618⟩,⟨(R Z1470 u31 31),(R Z5230 u90 90),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),Z6168,(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨Z3226,(R Z6893 u70 70),Z3226,Z3226⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4424,(R (R Z7548 u24 24) u88 88),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1786,Z5395,Z1786,Z1786⟩,⟨(R u113 Z2635 113),(R (R Z6388 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3417,(R (R Z7014 u70 70) u118 118),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z147,Z3718,(R Z7143 u118 118),Z147⟩,⟨Z1082,Z4752,Z7737,Z1082⟩,⟨Z2037,Z5652,Z2037,Z2037⟩,⟨(R Z2910 u88 88),(R Z6702 u118 118),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u1 Z414 1),Z3984,Z7247,(R u1 Z414 1)⟩,⟨Z1307,Z5083,Z1307,Z1307⟩,⟨Z2241,(R Z6054 u70 70),Z2241,Z2241⟩,⟨Z3108,(R Z6814 u68 68),Z3108,Z3108⟩⟩,⟨⟨Z682,Z4247,Z7487,Z682⟩,⟨(R u32 Z1501 32),(R Z5274 u100 100),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u49 Z2515 49),Z6211,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3253 127),(R (R Z6915 u70 70) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z889,Z4496,Z7577,Z889⟩,⟨Z1828,Z5417,Z1828,Z1828⟩,⟨Z2671,Z6456,Z2671,Z2671⟩,⟨Z3496,(R (R Z7036 u70 70) u118 118),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R Z7066 u118 118),(R u1 Z18 1)⟩,⟨Z961,(R Z4582 u100 100),Z7639,Z961⟩,⟨(R u38 Z1927 38),(R (R Z5517 u90 90) u112 112),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2738 113),Z6544,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3773,Z7185,(R u65 Z239 65)⟩,⟨(R (R Z1153 u24 24) u31 31),Z4796,(R Z7768 u118 118),(R (R Z1153 u24 24) u31 31)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R Z5821 u106 106),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨Z2978,(R Z6733 u68 68),Z2978,Z2978⟩⟩,⟨⟨(R Z481 u12 12),Z4040,(R Z7292 u118 118),(R Z481 u12 12)⟩,⟨Z1388,(R Z5156 u100 100),Z1388,Z1388⟩,⟨Z2345,(R Z6090 u70 70),Z2345,Z2345⟩,⟨(R u127 Z3153 127),(R (R Z6846 u68 68) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z722 u70 70),Z4302,(R (R Z7515 u24 24) u88 88),(R Z722 u70 70)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5325,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2543 49),Z6292,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R (R (R Z6958 u24 24) u70 70) u88 88),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,(R (R Z7092 u24 24) u88 88),(R u1 Z36 1)⟩,⟨Z990,(R (R Z4660 u106 106) u112 112),Z7670,Z990⟩,⟨(R u38 Z1943 38),(R (R Z5550 u90 90) u100 100),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2806,Z6588,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z331 79),Z3847,(R (R Z7207 u24 24) u88 88),(R u79 Z331 79)⟩,⟨Z1260,(R Z4865 u100 100),(R Z7828 u118 118),Z1260⟩,⟨(R Z2131 u106 106),(R Z5982 u68 68),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3024 63),(R Z6757 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4172,Z7361,(R u79 Z550 79)⟩,⟨(R u76 Z1428 76),(R Z5204 u112 112),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u38 Z2362 38),Z6131,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3201,(R (R Z6879 u68 68) u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z750 79),(R Z4376 u90 90),(R (R Z7533 u24 24) u88 88),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5351,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2595 49),(R (R Z6360 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3352,(R Z6997 u70 70),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3683,Z7111,(R u1 Z90 1)⟩,⟨Z1052,(R Z4710 u112 112),Z7714,Z1052⟩,⟨Z2024,(R (R Z5581 u90 90) u112 112),Z2024,Z2024⟩,⟨Z2860,Z6631,Z2860,Z2860⟩⟩,⟨⟨(R Z377 u24 24),Z3882,(R Z7225 u118 118),(R Z377 u24 24)⟩,⟨Z1295,(R Z5069 u112 112),Z1295,Z1295⟩,⟨(R Z2162 u44 44),(R Z6028 u68 68),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3086,(R (R (R Z6795 u24 24) u68 68) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z634 15),(R Z4214 u100 100),Z7422,(R u15 Z634 15)⟩,⟨Z1480,(R Z5234 u90 90),Z1480,Z1480⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6180 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3232 63),(R (R Z6899 u70 70) u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4452,(R (R Z7553 u24 24) u88 88),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1791,(R Z5400 u106 106),Z1791,Z1791⟩,⟨Z2654,(R (R (R Z6396 u24 24) u88 88) u118 118),Z2654,Z2654⟩,⟨Z3452,(R Z7019 u70 70),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z160,Z3733,Z7151,Z160⟩,⟨Z1086,Z4767,Z7742,Z1086⟩,⟨(R u38 Z2041 38),(R Z5698 u112 112),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u49 Z2921 49),(R Z6711 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z426 1),(R Z3996 u90 90),Z7261,(R u1 Z426 1)⟩,⟨Z1314,Z5087,Z1314,Z1314⟩,⟨Z2300,(R Z6060 u70 70),Z2300,Z2300⟩,⟨Z3112,(R Z6820 u68 68),Z3112,Z3112⟩⟩,⟨⟨Z690,Z4254,(R (R Z7491 u24 24) u88 88),Z690⟩,⟨Z1506,(R Z5288 u112 112),Z1506,Z1506⟩,⟨(R u113 Z2526 113),(R Z6226 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3257 127),(R (R (R Z6932 u24 24) u70 70) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z911 u90 90),Z4504,Z7597,(R Z911 u90 90)⟩,⟨Z1837,(R (R Z5424 u90 90) u106 106),Z1837,Z1837⟩,⟨Z2684,Z6472,Z2684,Z2684⟩,⟨Z3505,Z7040,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3582,Z7079,(R u65 Z22 65)⟩,⟨Z967,Z4628,Z7644,Z967⟩,⟨(R u38 Z1931 38),(R Z5524 u90 90),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2745 113),Z6556,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u38 Z256 38),Z3799,Z7189,(R u38 Z256 38)⟩,⟨Z1168,(R Z4814 u90 90),(R Z7794 u118 118),Z1168⟩,⟨Z2087,(R (R Z5849 u106 106) u112 112),Z2087,Z2087⟩,⟨Z2987,(R Z6737 u68 68),Z2987,Z2987⟩⟩,⟨⟨(R Z485 u12 12),Z4126,(R (R Z7308 u24 24) u88 88),(R Z485 u12 12)⟩,⟨Z1393,Z5186,Z1393,Z1393⟩,⟨(R u38 Z2350 38),(R (R Z6095 u70 70) u118 118),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3164 127),(R (R Z6854 u68 68) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4310,(R (R (R Z7520 u24 24) u88 88) u118 118),(R u15 Z731 15)⟩,⟨(R u32 (R (R Z1628 u24 24) u31 31) 32),(R Z5332 u90 90),(R u32 (R (R Z1628 u24 24) u31 31) 32),(R u32 (R (R Z1628 u24 24) u31 31) 32)⟩,⟨(R u49 Z2547 49),Z6310,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3317,(R Z6974 u70 70),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3639,Z7097,(R u1 Z40 1)⟩,⟨Z1011,Z4676,Z7682,Z1011⟩,⟨(R u38 Z1950 38),(R Z5564 u90 90),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u63 Z2826 63),(R Z6596 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3858,(R (R Z7212 u24 24) u88 88),(R u79 Z341 79)⟩,⟨Z1280,(R Z4884 u106 106),Z7839,Z1280⟩,⟨Z2141,(R Z5994 u68 68),Z2141,Z2141⟩,⟨(R u127 Z3045 127),(R Z6763 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4184,Z7387,(R u79 Z557 79)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5208 u90 90),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u38 Z2366 38),Z6140,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3210,(R (R Z6883 u68 68) u118 118),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z754 79),(R Z4400 u90 90),(R (R Z7538 u24 24) u88 88),(R u79 Z754 79)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),Z5362,(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R u49 Z2610 49),(R (R Z6366 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3372,(R Z7005 u70 70),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3699,(R Z7116 u118 118),(R u1 Z103 1)⟩,⟨Z1064,(R Z4718 u112 112),Z7727,Z1064⟩,⟨Z2029,(R Z5586 u90 90),Z2029,Z2029⟩,⟨(R Z2883 u24 24),Z6663,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R (R Z401 u68 68) u70 70),Z3886,Z7231,(R (R Z401 u68 68) u70 70)⟩,⟨Z1299,Z5073,Z1299,Z1299⟩,⟨(R Z2212 u44 44),(R Z6035 u70 70),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3096 u44 44),(R (R (R Z6799 u24 24) u68 68) u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4228 u106 106),Z7450,(R u79 Z648 79)⟩,⟨Z1491,Z5245,Z1491,Z1491⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6192,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3238 63),(R (R (R Z6903 u24 24) u70 70) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4460,(R (R Z7561 u24 24) u88 88),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1814 u100 100),Z5406,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2661,Z6408,Z2661,Z2661⟩,⟨Z3463,(R Z7024 u70 70),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3756,Z7167,(R Z165 u12 12)⟩,⟨Z1096,Z4776,Z7748,Z1096⟩,⟨(R u38 Z2045 38),(R (R Z5764 u100 100) u112 112),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u113 Z2940 113),(R (R Z6716 u68 68) u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4004,(R Z7270 u118 118),(R u65 Z441 65)⟩,⟨Z1356,(R (R Z5105 u90 90) u100 100),Z1356,Z1356⟩,⟨Z2318,(R Z6066 u70 70),Z2318,Z2318⟩,⟨(R u108 Z3116 108),(R (R Z6827 u68 68) u118 118),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z695,Z4262,(R (R Z7500 u24 24) u88 88),Z695⟩,⟨(R u32 Z1513 32),(R Z5296 u106 106),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u113 Z2530 113),(R (R Z6238 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3261 127),(R Z6943 u70 70),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z915 u90 90),(R Z4558 u100 100),Z7606,(R Z915 u90 90)⟩,⟨(R u38 Z1874 38),(R (R Z5466 u100 100) u106 106),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R Z2694 u100 100),Z6496,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3524,Z7044,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R (R Z7083 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z973,(R Z4636 u112 112),(R Z7650 u118 118),Z973⟩,⟨(R u38 Z1935 38),(R Z5529 u90 90),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2762,(R Z6562 u118 118),Z2762,Z2762⟩⟩,⟨⟨(R u38 Z267 38),Z3823,Z7195,(R u38 Z267 38)⟩,⟨(R Z1177 u88 88),(R (R Z4822 u90 90) u112 112),(R Z7801 u118 118),(R Z1177 u88 88)⟩,⟨Z2105,(R (R Z5955 u68 68) u70 70),Z2105,Z2105⟩,⟨Z3002,(R Z6745 u68 68),Z3002,Z3002⟩⟩,⟨⟨Z512,Z4142,(R (R Z7313 u24 24) u88 88),Z512⟩,⟨Z1398,(R Z5194 u90 90),Z1398,Z1398⟩,⟨Z2354,(R Z6100 u70 70),Z2354,Z2354⟩,⟨Z3177,(R Z6863 u68 68),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z742 79),(R Z4344 u106 106),(R (R Z7524 u24 24) u88 88),(R u79 Z742 79)⟩,⟨Z1659,(R (R Z5336 u90 90) u112 112),Z1659,Z1659⟩,⟨(R u49 Z2551 49),(R Z6344 u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3324,(R Z6981 u70 70),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3647,Z7103,(R u1 Z44 1)⟩,⟨(R Z1020 u68 68),(R Z4693 u112 112),(R Z7687 u118 118),(R Z1020 u68 68)⟩,⟨Z2002,(R (R Z5569 u90 90) u106 106),Z2002,Z2002⟩,⟨(R u127 Z2841 127),Z6615,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z349,Z3864,Z7216,Z349⟩,⟨(R Z1286 u90 90),(R Z4894 u112 112),(R Z7851 u118 118),(R Z1286 u90 90)⟩,⟨Z2145,(R Z6000 u68 68),Z2145,Z2145⟩,⟨(R u127 Z3056 127),(R (R (R Z6779 u24 24) u68 68) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z4191,(R (R Z7400 u24 24) u88 88),(R u108 (R u76 Z604 76) 108)⟩,⟨Z1455,(R (R Z5225 u90 90) u100 100),Z1455,Z1455⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),Z6156,(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨Z3219,(R Z6888 u70 70),Z3219,Z3219⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4414 u90 90),(R (R Z7543 u24 24) u88 88),(R u32 (R u15 Z761 15) 32)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5379 u100 100),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2624 113),(R (R Z6376 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3397,(R Z7009 u70 70),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3708,(R Z7126 u118 118),(R u65 Z128 65)⟩,⟨Z1074,Z4728,Z7731,Z1074⟩,⟨(R u38 Z2033 38),(R Z5615 u100 100),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R Z2906 u118 118),Z6691,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u70 70) u88 88),(R Z3946 u106 106),Z7237,(R (R (R Z405 u68 68) u70 70) u88 88)⟩,⟨Z1303,(R Z5078 u100 100),Z1303,Z1303⟩,⟨(R u108 Z2219 108),(R Z6043 u70 70),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3101,(R (R (R (R Z6804 u24 24) u68 68) u88 88) u118 118),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z660 79),(R Z4240 u112 112),Z7467,(R u79 Z660 79)⟩,⟨Z1496,Z5257,Z1496,Z1496⟩,⟨Z2478,Z6200,Z2478,Z2478⟩,⟨(R u127 Z3249 127),(R Z6907 u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z864,(R Z4476 u100 100),(R (R Z7565 u24 24) u88 88),Z864⟩,⟨Z1821,(R Z5412 u112 112),Z1821,Z1821⟩,⟨Z2667,(R Z6444 u118 118),Z2667,Z2667⟩,⟨Z3489,(R (R Z7032 u70 70) u118 118),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3761,Z7171,(R u1 Z200 1)⟩,⟨(R (R (R Z1125 u70 70) u88 88) u118 118),Z4782,Z7753,(R (R (R Z1125 u70 70) u88 88) u118 118)⟩,⟨Z2049,(R (R Z5773 u100 100) u106 106),Z2049,Z2049⟩,⟨(R u113 Z2952 113),(R (R Z6722 u68 68) u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4020,Z7277,(R u65 Z450 65)⟩,⟨(R Z1366 u31 31),(R Z5113 u90 90),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2328,(R Z6071 u70 70),Z2328,Z2328⟩,⟨(R u63 Z3125 63),(R Z6832 u68 68),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z709,(R Z4276 u100 100),(R (R Z7505 u24 24) u88 88),Z709⟩,⟨Z1534,(R Z5308 u112 112),Z1534,Z1534⟩,⟨(R u113 Z2534 113),Z6252,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3266 63),(R (R (R Z6949 u24 24) u70 70) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z941,(R Z4568 u100 100),Z7617,Z941⟩,⟨Z1911,(R Z5488 u106 106),Z1911,Z1911⟩,⟨(R Z2698 u100 100),(R Z6528 u118 118),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3542,Z7049,Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3564,Z7058,(R u1 Z8 1)⟩,⟨Z952,(R (R Z4576 u100 100) u112 112),Z7633,Z952⟩,⟨(R Z1922 u102 102),(R (R Z5511 u90 90) u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2706 49),Z6540,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3767,Z7177,(R u65 Z233 65)⟩,⟨Z1141,Z4791,Z7765,Z1141⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R Z5785 u100 100) u112 112),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2961,(R (R Z6730 u68 68) u70 70),Z2961,Z2961⟩⟩,⟨⟨Z469,(R Z4034 u112 112),Z7289,Z469⟩,⟨Z1375,(R (R Z5153 u100 100) u112 112),Z1375,Z1375⟩,⟨Z2342,(R Z6080 u70 70),Z2342,Z2342⟩,⟨(R u63 Z3140 63),(R Z6842 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z719 u70 70),Z4294,(R (R Z7512 u24 24) u88 88),(R Z719 u70 70)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5315,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2540 113),Z6272,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R (R Z6955 u24 24) u70 70) u88 88),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3618,(R (R Z7088 u24 24) u88 88),(R u65 Z32 65)⟩,⟨Z984,Z4648,(R Z7665 u118 118),Z984⟩,⟨(R u38 Z1940 38),(R (R (R Z5547 u90 90) u100 100) u112 112),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u38 Z2769 38),Z6579,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u15 Z309 15),Z3831,(R (R Z7204 u24 24) u88 88),(R u15 Z309 15)⟩,⟨Z1236,(R Z4860 u100 100),(R Z7817 u118 118),Z1236⟩,⟨Z2125,(R Z5968 u68 68),Z2125,Z2125⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6751 u68 68),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4164 u106 106),Z7332,(R u79 (R u76 Z543 76) 79)⟩,⟨(R u32 Z1407 32),(R Z5201 u106 106),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u38 Z2359 38),Z6120,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3198,(R (R Z6872 u68 68) u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z747 79),Z4364,(R (R Z7530 u24 24) u88 88),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5345 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2576 113),(R (R Z6356 u24 24) u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3335,(R Z6992 u70 70),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3672,Z7108,(R (R Z87 u68 68) u70 70)⟩,⟨Z1046,Z4704,Z7694,Z1046⟩,⟨Z2010,(R (R Z5577 u90 90) u112 112),Z2010,Z2010⟩,⟨(R u127 Z2852 127),(R Z6623 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z366,Z3878,Z7221,Z366⟩,⟨Z1292,(R Z5059 u90 90),Z1292,Z1292⟩,⟨Z2156,(R (R Z6024 u68 68) u118 118),Z2156,Z2156⟩,⟨Z3068,(R Z6792 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z621 15),Z4202,(R (R (R Z7409 u24 24) u88 88) u118 118),(R u15 Z621 15)⟩,⟨(R Z1471 u31 31),(R (R Z5231 u90 90) u112 112),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2401,Z6172,Z2401,Z2401⟩,⟨(R Z3227 u118 118),(R Z6895 u70 70),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4430 u100 100),(R (R Z7549 u24 24) u88 88),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1787,(R Z5397 u106 106),Z1787,Z1787⟩,⟨(R u113 Z2636 113),(R (R Z6390 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3418,(R Z7015 u70 70),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z148,Z3719,Z7144,Z148⟩,⟨Z1083,(R Z4754 u90 90),Z7738,Z1083⟩,⟨Z2038,(R (R Z5668 u100 100) u112 112),Z2038,Z2038⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z6703 u118 118),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u1 Z415 1),Z3986,(R Z7255 u118 118),(R u1 Z415 1)⟩,⟨Z1308,(R Z5084 u112 112),Z1308,Z1308⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z6055 u70 70),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u108 Z3109 108),(R Z6817 u68 68),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z683,Z4248,(R Z7488 u118 118),Z683⟩,⟨(R u32 Z1502 32),(R Z5275 u100 100),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u49 Z2518 49),Z6212,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3254 127),(R Z6916 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z902,(R Z4498 u112 112),Z7581,Z902⟩,⟨Z1830,(R Z5418 u90 90),Z1830,Z1830⟩,⟨Z2678,Z6458,Z2678,Z2678⟩,⟨Z3498,Z7037,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3578,Z7067,(R u65 Z19 65)⟩,⟨Z964,(R Z4584 u100 100),Z7640,Z964⟩,⟨(R u38 Z1928 38),(R Z5519 u90 90),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2739 113),Z6547,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3774,(R Z7186 u118 118),(R Z244 u70 70)⟩,⟨(R (R Z1154 u24 24) u31 31),Z4797,Z7779,(R (R Z1154 u24 24) u31 31)⟩,⟨Z2083,(R Z5832 u112 112),Z2083,Z2083⟩,⟨Z2981,(R (R (R Z6734 u24 24) u68 68) u88 88),Z2981,Z2981⟩⟩,⟨⟨(R Z482 u12 12),Z4042,(R (R Z7293 u24 24) u88 88),(R Z482 u12 12)⟩,⟨Z1389,(R (R Z5174 u106 106) u112 112),Z1389,Z1389⟩,⟨Z2347,(R Z6091 u70 70),Z2347,Z2347⟩,⟨(R u127 Z3154 127),(R Z6847 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z723 u70 70),Z4304,(R (R Z7516 u24 24) u88 88),(R Z723 u70 70)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5327 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2544 49),(R (R Z6294 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3291 127),(R Z6970 u70 70),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,(R (R (R Z7093 u24 24) u88 88) u118 118),(R u1 Z37 1)⟩,⟨Z998,(R Z4664 u106 106),(R Z7671 u118 118),Z998⟩,⟨(R u38 Z1944 38),(R (R Z5559 u90 90) u106 106),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u63 Z2814 63),Z6591,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3848,(R (R Z7208 u24 24) u88 88),(R u79 Z334 79)⟩,⟨Z1261,(R Z4866 u100 100),(R Z7830 u118 118),Z1261⟩,⟨(R Z2133 u106 106),(R Z5984 u68 68),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3025 63),(R Z6760 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4176 u112 112),Z7369,(R u79 Z551 79)⟩,⟨Z1429,Z5205,Z1429,Z1429⟩,⟨(R u38 Z2363 38),Z6132,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3202,(R Z6880 u68 68),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4384 u90 90) u100 100),(R (R Z7535 u24 24) u88 88),(R u79 Z751 79)⟩,⟨Z1712,(R Z5356 u106 106),Z1712,Z1712⟩,⟨(R u49 Z2596 49),(R (R Z6362 u24 24) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3355,(R Z6998 u70 70),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3684,Z7112,(R u1 Z91 1)⟩,⟨Z1053,(R Z4712 u112 112),Z7715,Z1053⟩,⟨Z2025,(R (R Z5582 u90 90) u112 112),Z2025,Z2025⟩,⟨Z2865,Z6639,Z2865,Z2865⟩⟩,⟨⟨(R Z378 u24 24),Z3883,Z7226,(R Z378 u24 24)⟩,⟨Z1296,Z5070,Z1296,Z1296⟩,⟨Z2189,(R Z6031 u70 70),Z2189,Z2189⟩,⟨Z3093,(R (R (R Z6796 u24 24) u68 68) u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z645 79),(R Z4216 u100 100),Z7423,(R u79 Z645 79)⟩,⟨Z1481,(R Z5237 u100 100),Z1481,Z1481⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6184,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3233 63),(R Z6900 u70 70),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4454 u112 112),(R (R Z7554 u24 24) u88 88),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1809,(R Z5401 u106 106),Z1809,Z1809⟩,⟨Z2655,(R (R Z6398 u24 24) u88 88),Z2655,Z2655⟩,⟨Z3456,(R (R Z7020 u70 70) u118 118),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3735,(R Z7156 u118 118),(R Z162 u12 12)⟩,⟨Z1093,Z4768,Z7744,Z1093⟩,⟨(R u38 Z2042 38),Z5701,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u49 Z2926 49),(R Z6712 u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3998,(R Z7263 u118 118),(R u65 Z434 65)⟩,⟨Z1341,(R Z5088 u90 90),Z1341,Z1341⟩,⟨Z2304,(R Z6062 u70 70),Z2304,Z2304⟩,⟨(R u108 Z3113 108),(R Z6822 u68 68),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z691,Z4256,(R (R Z7494 u24 24) u88 88),Z691⟩,⟨Z1507,Z5289,Z1507,Z1507⟩,⟨(R u113 Z2527 113),(R Z6227 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3258 127),(R Z6936 u70 70),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z912 u90 90),Z4508,Z7599,(R Z912 u90 90)⟩,⟨(R Z1839 u44 44),(R Z5429 u90 90),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2686,(R Z6486 u118 118),Z2686,Z2686⟩,⟨Z3506,Z7041,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3585,(R Z7080 u118 118),(R u65 Z23 65)⟩,⟨Z969,Z4630,Z7645,Z969⟩,⟨(R u38 Z1932 38),(R (R Z5525 u90 90) u106 106),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R Z2750 u118 118),Z6558,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z261,Z3800,Z7190,Z261⟩,⟨Z1171,(R (R Z4816 u90 90) u100 100),Z7797,Z1171⟩,⟨Z2089,(R Z5853 u112 112),Z2089,Z2089⟩,⟨Z2989,(R Z6738 u68 68),Z2989,Z2989⟩⟩,⟨⟨(R u76 Z486 76),(R Z4134 u90 90),(R (R Z7309 u24 24) u88 88),(R u76 Z486 76)⟩,⟨Z1394,(R Z5189 u112 112),Z1394,Z1394⟩,⟨Z2351,(R (R Z6096 u70 70) u118 118),Z2351,Z2351⟩,⟨(R u127 Z3165 127),(R Z6855 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4312,(R (R Z7521 u24 24) u88 88),(R u15 Z732 15)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R (R Z5333 u90 90) u106 106),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u49 Z2548 49),Z6311,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3318,(R Z6975 u70 70),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,Z7098,(R u1 Z41 1)⟩,⟨(R (R Z1017 u68 68) u88 88),(R Z4678 u112 112),Z7684,(R (R Z1017 u68 68) u88 88)⟩,⟨Z1977,(R Z5565 u90 90),Z1977,Z1977⟩,⟨(R u127 Z2834 127),Z6600,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3860,(R (R (R Z7213 u24 24) u88 88) u118 118),(R u79 Z343 79)⟩,⟨(R Z1282 u90 90),(R (R Z4885 u106 106) u112 112),(R Z7840 u118 118),(R Z1282 u90 90)⟩,⟨Z2142,(R Z5995 u68 68),Z2142,Z2142⟩,⟨(R u127 Z3049 127),(R (R (R Z6765 u24 24) u68 68) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z594 76),Z4186,Z7396,(R u76 Z594 76)⟩,⟨Z1447,(R Z5215 u106 106),Z1447,Z1447⟩,⟨Z2367,Z6147,Z2367,Z2367⟩,⟨Z3213,(R Z6884 u70 70),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z755 79),(R Z4404 u90 90),(R (R Z7539 u24 24) u88 88),(R u79 Z755 79)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R Z5374 u100 100),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R u113 Z2621 113),(R (R Z6368 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3378,(R Z7006 u70 70),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3703,Z7117,(R u1 Z104 1)⟩,⟨Z1070,(R Z4720 u112 112),(R Z7728 u118 118),Z1070⟩,⟨Z2030,Z5596,Z2030,Z2030⟩,⟨(R Z2884 u24 24),(R Z6667 u118 118),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u70 70) u88 88),Z3906,Z7234,(R (R (R Z402 u68 68) u70 70) u88 88)⟩,⟨Z1300,(R Z5074 u90 90),Z1300,Z1300⟩,⟨(R Z2214 u44 44),(R Z6036 u70 70),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3097 u44 44),(R (R (R Z6800 u24 24) u68 68) u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z656 79),Z4232,Z7458,(R u79 Z656 79)⟩,⟨Z1492,(R Z5248 u100 100),Z1492,Z1492⟩,⟨(R Z2475 u44 44),Z6194,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3241 63),(R Z6904 u70 70),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4462,(R (R (R Z7562 u24 24) u88 88) u118 118),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1815 u100 100),(R Z5408 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2664,Z6412,Z2664,Z2664⟩,⟨Z3464,(R (R Z7025 u70 70) u118 118),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3758,(R Z7168 u118 118),(R Z166 u12 12)⟩,⟨Z1107,(R Z4777 u106 106),Z7750,Z1107⟩,⟨(R u38 Z2046 38),(R Z5765 u100 100),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u113 Z2943 113),(R (R (R (R Z6717 u24 24) u68 68) u70 70) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4010 u100 100),Z7271,(R u65 Z446 65)⟩,⟨Z1361,(R Z5107 u90 90),Z1361,Z1361⟩,⟨Z2319,(R Z6067 u70 70),Z2319,Z2319⟩,⟨(R u108 Z3117 108),(R Z6828 u68 68),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z703,Z4266,(R (R Z7501 u24 24) u88 88),Z703⟩,⟨(R u32 Z1514 32),(R Z5297 u106 106),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u113 Z2531 113),(R (R Z6240 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3263 127),(R Z6945 u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z917,(R Z4560 u100 100),Z7609,Z917⟩,⟨(R u38 Z1879 38),(R (R Z5469 u100 100) u112 112),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2695,Z6500,Z2695,Z2695⟩,⟨Z3525,Z7045,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,(R (R Z7084 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z974,Z4638,Z7651,Z974⟩,⟨(R u38 Z1936 38),(R Z5530 u90 90),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u38 Z2763 38),(R Z6563 u118 118),(R u38 Z2763 38),(R u38 Z2763 38)⟩⟩,⟨⟨Z268,Z3826,Z7199,Z268⟩,⟨(R Z1179 u88 88),(R Z4823 u90 90),Z7804,(R Z1179 u88 88)⟩,⟨Z2107,(R (R Z5956 u68 68) u70 70),Z2107,Z2107⟩,⟨(R Z3012 u106 106),(R (R Z6746 u68 68) u118 118),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z524 15),Z4144,(R (R Z7317 u24 24) u88 88),(R u15 Z524 15)⟩,⟨(R u32 Z1399 32),Z5195,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2355,Z6104,Z2355,Z2355⟩,⟨Z3194,(R Z6866 u68 68),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z743 79),Z4348,(R (R Z7525 u24 24) u88 88),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5338 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2569 113),Z6348,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3325,(R Z6988 u70 70),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3651,Z7104,(R u1 Z45 1)⟩,⟨(R (R Z1021 u68 68) u88 88),(R Z4694 u112 112),Z7688,(R (R Z1021 u68 68) u88 88)⟩,⟨Z2004,(R (R Z5570 u90 90) u106 106),Z2004,Z2004⟩,⟨(R u127 Z2846 127),Z6616,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z353,Z3866,Z7217,Z353⟩,⟨Z1287,Z4897,(R Z7852 u118 118),Z1287⟩,⟨Z2146,(R Z6007 u68 68),Z2146,Z2146⟩,⟨(R u127 Z3057 127),(R Z6783 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4192,(R (R Z7401 u24 24) u88 88),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1456,(R Z5227 u90 90),Z1456,Z1456⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),(R Z6162 u118 118),(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨Z3222,(R Z6889 u70 70),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z762 15),(R Z4416 u90 90),(R (R (R Z7544 u24 24) u88 88) u118 118),(R u15 Z762 15)⟩,⟨Z1765,(R Z5380 u100 100),Z1765,Z1765⟩,⟨(R u113 Z2632 113),(R (R Z6378 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3399,(R Z7010 u70 70),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3710,Z7127,(R u65 Z129 65)⟩,⟨Z1075,Z4730,(R Z7732 u118 118),Z1075⟩,⟨(R u38 Z2034 38),Z5630,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6694 u118 118),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨Z406,Z3978,Z7241,Z406⟩,⟨Z1304,Z5080,Z1304,Z1304⟩,⟨(R u108 Z2223 108),(R (R (R Z6046 u24 24) u70 70) u88 88),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3105 108),(R (R (R Z6805 u24 24) u68 68) u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z671,Z4242,(R Z7472 u118 118),Z671⟩,⟨Z1497,(R (R Z5270 u100 100) u106 106),Z1497,Z1497⟩,⟨(R Z2479 u44 44),Z6203,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3250 127),(R Z6908 u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z875,Z4482,(R (R (R Z7566 u24 24) u88 88) u118 118),Z875⟩,⟨Z1822,(R Z5413 u112 112),Z1822,Z1822⟩,⟨Z2668,Z6448,Z2668,Z2668⟩,⟨Z3491,(R Z7033 u70 70),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3762,(R Z7172 u118 118),(R u1 Z201 1)⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),(R Z4785 u90 90),Z7756,(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨Z2050,(R (R Z5775 u100 100) u112 112),Z2050,Z2050⟩,⟨(R u113 Z2953 113),(R (R Z6723 u68 68) u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4024 u106 106),Z7279,(R u65 Z452 65)⟩,⟨(R Z1367 u31 31),(R Z5114 u90 90),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2329,(R Z6072 u70 70),Z2329,Z2329⟩,⟨(R u63 Z3126 63),(R Z6836 u68 68),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z710,Z4282,(R (R Z7508 u24 24) u88 88),Z710⟩,⟨Z1535,(R Z5309 u112 112),Z1535,Z1535⟩,⟨(R u113 Z2535 113),Z6255,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3267 63),(R (R (R Z6950 u24 24) u70 70) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z948,(R Z4572 u100 100),Z7620,Z948⟩,⟨Z1913,(R (R Z5490 u106 106) u112 112),Z1913,Z1913⟩,⟨(R Z2699 u100 100),Z6532,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3553,Z7050,Z3553,Z3553⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31541 ok31541)
