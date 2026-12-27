import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s18903 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008918477186629660) (lf 90117) (lf 90117)) (node (lf 59927477723179) (lf 122608835657798) (lf 59927477723179) (lf 59927477723179)) (node (lf 135804250415303) (lf 801730898994544676) (lf 135804250415303) (lf 135804250415303)) (lf 3539291)) (node (node (lf 2885902347) (lf 112155286831148) (lf 2885902347) (lf 2885902347)) (node (lf 103916265447589) (lf 7305649318299359805448) (lf 103916265447589) (lf 103916265447589)) (node (lf 876647) (lf 846770195682263082) (lf 876647) (lf 876647)) (lf 107214463729704)) (node (node (lf 5838921751) (lf 123159127375944) (lf 5838921751) (lf 5838921751)) (node (lf 33539064504349) (lf 1098959680723648524) (lf 33539064504349) (lf 33539064504349)) (node (lf 135256306548920) (lf 945866985576218698) (lf 135256306548920) (lf 135256306548920)) (lf 702640708586242064)) (node (node (lf 4362346525) (lf 1004393987374891044) (lf 4362346525) (lf 4362346525)) (node (lf 113813212455051) (lf 6936741465019331723284) (lf 113813212455051) (lf 113813212455051)) (lf 3522841) (lf 123157382332440))) (node (node (node (lf 1597579) (lf 819754091852234792) (lf 1597579) (lf 1597579)) (node (lf 1425552) (lf 1004421477716131914) (lf 1425552) (lf 1425552)) (node (lf 1794139) (lf 8117414159328276348964) (lf 1794139) (lf 1794139)) (lf 3252619)) (node (node (lf 3154255887) (lf 1135024762163740716) (lf 3154255887) (lf 3154255887)) (node (lf 1499191) (lf 882803392626704392) (lf 1499191) (lf 1499191)) (node (lf 1925227) (lf 107764085784626) (lf 1925227) (lf 1925227)) (lf 98960543219756)) (node (node (lf 6107144219) (lf 122604673400840) (lf 6107144219) (lf 6107144219)) (node (lf 139100906021021) (lf 107763548373004) (lf 139100906021021) (lf 139100906021021)) (node (lf 68727732084845) (lf 1098999268511744092) (lf 68727732084845) (lf 68727732084845)) (lf 79169669398544)) (node (node (lf 1351717) (lf 1099000915631702052) (lf 1351717) (lf 1351717)) (node (lf 51132727140365) (lf 9002839851673342902292) (lf 51132727140365) (lf 51132727140365)) (lf 3260715) (lf 119852807815192))) (node (node (node (lf 882795696851320965) (lf 112155286896680) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 8929061900174174208146) (lf 1099000919121363032) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 6241869853) (lf 1098968476817162276) (lf 6241869853) (lf 6241869853)) (lf 918823943845543952)) (node (node (lf 87970662170760) (lf 1135006070465953844) (lf 87970662170760) (lf 87970662170760)) (node (lf 35737953558581) (lf 7969840191345168711688) (lf 35737953558581) (lf 35737953558581)) (node (lf 7852679219) (lf 945863686236028984) (lf 7852679219) (lf 7852679219)) (lf 138549404860460)) (node (node (lf 121506572230805) (lf 122606552645644) (lf 121506572230805) (lf 121506572230805)) (node (lf 96718788228421268288241696) (lf 103361341259788) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 974959) (lf 1008923973939544080)) (node (node (lf 56628540203047) (lf 105014769614890) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535523155985) (lf 107762072518676) (lf 44535523155985) (lf 44535523155985)) (lf 3391803) (lf 918820090991149084))) (node (node (node (lf 13745036271621) (lf 837768490630152236) (lf 13745036271621) (lf 13745036271621)) (node (lf 31339638464533) (lf 6051198663690790535176) (lf 31339638464533) (lf 31339638464533)) (node (lf 1135030266232520860) (lf 7453331373773036159014) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 15033720856)) (node (node (lf 1220629) (lf 112155286896704) (lf 1220629) (lf 1220629)) (node (lf 103916399648939) (lf 9002920909869565952008) (lf 103916399648939) (lf 103916399648939)) (node (lf 138554908754100) (lf 891816085681651772) (lf 138554908754100) (lf 138554908754100)) (lf 102265520652346)) (node (node (lf 1319063) (lf 1004396185324437524) (lf 1319063) (lf 1319063)) (node (lf 98531217821732469624815622) (lf 118754504278028) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 3178765) (lf 117653515862040)) (node (node (lf 32438747504683) (lf 105015709139000) (lf 32438747504683) (lf 32438747504683)) (node (lf 7852466259) (lf 7305658340891777351716) (lf 7852466259) (lf 7852466259)) (lf 3244363) (lf 810733699129049116)))) (node (node (node (node (lf 77978150488493595035746308) (lf 95660598984744) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403915789) (lf 118760410701912) (lf 59926403915789) (lf 59926403915789)) (node (lf 9076798002144061571270) (lf 7305739405685070168100) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3309923)) (node (node (lf 11476885643) (lf 15032909868) (lf 11476885643) (lf 11476885643)) (node (lf 134702591025317) (lf 9002749773083725561864) (lf 134702591025317) (lf 134702591025317)) (node (lf 1990891) (lf 107763548913706) (lf 1990891) (lf 1990891)) (lf 10939269160)) (node (node (lf 14429642887) (lf 123159932780616) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860061) (lf 846766893925957644) (lf 68723570860061) (lf 68723570860061)) (node (lf 8255135803) (lf 115461874925648) (lf 8255135803) (lf 8255135803)) (lf 918813493921251344)) (node (node (lf 10805813393) (lf 860290893927120932) (lf 10805813393) (lf 10805813393)) (node (lf 8634058124478226456770) (lf 6789203541226405904404) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 3490079) (lf 918834384642424856))) (node (node (node (lf 872488965) (lf 1135006070465789992) (lf 872488965) (lf 872488965)) (node (lf 32439284424723) (lf 118760074313808) (lf 32439284424723) (lf 32439284424723)) (node (lf 138003542139091) (lf 107763146031140) (lf 138003542139091) (lf 138003542139091)) (lf 3391869)) (node (node (lf 9731956871) (lf 1135002771931070510) (lf 9731956871) (lf 9731956871)) (node (lf 101717107957911) (lf 7305739390291907379208) (lf 101717107957911) (lf 101717107957911)) (node (lf 16846250187) (lf 1098976173398556722) (lf 16846250187) (lf 16846250187)) (lf 10939269164)) (node (node (lf 12550643867) (lf 860278797419986952) (lf 12550643867) (lf 12550643867)) (node (lf 1135011022429913244) (lf 93465736462348) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 114852675792889672658288700) (lf 9002956972751445442630) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 810727102059282448)) (node (node (lf 88255274378863047984037892) (lf 107764958674982) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 121509793849541) (lf 846758099175309332) (lf 121509793849541) (lf 121509793849541)) (lf 3359023) (lf 963882476215304216))) (node (node (node (lf 4765048839) (lf 927853678659469352) (lf 4765048839) (lf 4765048839)) (node (lf 31339638579237) (lf 134155384815724) (lf 31339638579237) (lf 31339638579237)) (node (lf 68725718491165) (lf 6789167522324991524902) (lf 68725718491165) (lf 68725718491165)) (lf 10939105304)) (node (node (lf 5570207763) (lf 1135030263480287284) (lf 5570207763) (lf 5570207763)) (node (lf 35737953558553) (lf 891820487486259208) (lf 35737953558553) (lf 35737953558553)) (node (lf 16443662547) (lf 7969885253729721565240) (lf 16443662547) (lf 16443662547)) (lf 107214061240366)) (node (node (lf 121508719763613) (lf 14966882316) (lf 121508719763613) (lf 121508719763613)) (node (lf 614467) (lf 115461874925580) (lf 614467) (lf 614467)) (lf 2056383) (lf 810733698323546136)) (node (node (lf 100617059360903) (lf 1098983323848310826) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728595) (lf 9002902902068126203924) (lf 1728595) (lf 1728595)) (lf 3375425) (lf 837755296490553372))) (node (node (node (lf 40134926082057) (lf 927840484519739436) (lf 40134926082057) (lf 40134926082057)) (node (lf 64325524299813) (lf 7305577260705321746440) (lf 64325524299813) (lf 64325524299813)) (node (lf 778327) (lf 972885282792341542) (lf 778327) (lf 778327)) (lf 85766403620892)) (node (node (lf 3557007381) (lf 138546787188800) (lf 3557007381) (lf 3557007381)) (node (lf 138001260109995) (lf 7969939270536971042824) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023667) (lf 103361341423676) (lf 2023667) (lf 2023667)) (lf 1135009371618508858)) (node (node (lf 1269911) (lf 107764958527508) (lf 1269911) (lf 1269911)) (node (lf 113263053914246) (lf 882795696850501652) (lf 113263053914246) (lf 113263053914246)) (lf 3326221) (lf 102258474057752)) (node (node (lf 90068884478223274941366282) (lf 1004421476508172344) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7852417045) (lf 6789167521225479897124) (lf 7852417045) (lf 7852417045)) (lf 3162451) (lf 837755297430192156)))) (node (node (node (node (lf 1335429) (lf 4295327784) (lf 1335429) (lf 1335429)) (node (lf 11142328850567594852390) (lf 14966882412) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 9076798001593970114710) (lf 8117396144929766834212) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3309933)) (node (node (lf 42333143965709) (lf 15032975404) (lf 42333143965709) (lf 42333143965709)) (node (lf 134702859460757) (lf 7969741112153366380552) (lf 134702859460757) (lf 134702859460757)) (node (lf 1990819) (lf 972870985248866346) (lf 1990819) (lf 1990819)) (lf 113262784528424)) (node (node (lf 48929945329673) (lf 1008923977966075980) (lf 48929945329673) (lf 48929945329673)) (node (lf 35738221912093) (lf 972867685371379724) (lf 35738221912093) (lf 35738221912093)) (node (lf 16980598971) (lf 134153572876368) (lf 16980598971) (lf 16980598971)) (lf 7526974222785304559632)) (node (node (lf 303139) (lf 1004411579561197604) (lf 303139) (lf 303139)) (node (lf 8634058124478159274122) (lf 801722102901522452) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3260709) (lf 1135009369000722456))) (node (node (node (lf 2483134469) (lf 123157516566568) (lf 2483134469) (lf 2483134469)) (node (lf 102816619602099) (lf 972892981051457618) (lf 102816619602099) (lf 102816619602099)) (node (lf 138003407855771) (lf 1098986072224727076) (lf 138003407855771) (lf 138003407855771)) (lf 3539327)) (node (node (lf 13892968591) (lf 837768491032854580) (lf 13892968591) (lf 13892968591)) (node (lf 100617327796375) (lf 7969822176946659196936) (lf 100617327796375) (lf 100617327796375)) (node (lf 68726792233005) (lf 7305757431078695960632) (lf 68726792233005) (lf 68726792233005)) (lf 112161125400620)) (node (node (lf 1286173) (lf 122608700948488) (lf 1286173) (lf 1286173)) (node (lf 516155) (lf 107764488011788) (lf 516155) (lf 516155)) (node (lf 139105000128732) (lf 8117540285406610391122) (lf 139105000128732) (lf 139105000128732)) (lf 918813493921579024)) (node (node (lf 11074289796) (lf 972882534013272102) (lf 11074289796) (lf 11074289796)) (node (lf 1695823) (lf 846758101054357524) (lf 1695823) (lf 1695823)) (lf 3506479) (lf 123159127375896))) (node (node (node (lf 13355786375) (lf 138553498501160) (lf 13355786375) (lf 13355786375)) (node (lf 33538661834773) (lf 765686706262343688) (lf 33538661834773) (lf 33538661834773)) (node (lf 139103053766861) (lf 6936777503711955402790) (lf 139103053766861) (lf 139103053766861)) (lf 100066497314840)) (node (node (lf 10403094675) (lf 963870381587365942) (lf 10403094675) (lf 10403094675)) (node (lf 31339638497305) (lf 972885280779075592) (lf 31339638497305) (lf 31339638497305)) (node (lf 16846315731) (lf 1098979471933440056) (lf 16846315731) (lf 16846315731)) (lf 819754099167117364)) (node (node (lf 990895282853224602) (lf 118760074313740) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1663171) (lf 134153572876300) (lf 1663171) (lf 1663171)) (lf 8658067521) (lf 918820090991050776)) (node (node (lf 100066766635142) (lf 972882534818578482) (lf 100066766635142) (lf 100066766635142)) (node (lf 120410953375891) (lf 8117513229723985657876) (lf 120410953375891) (lf 120410953375891)) (lf 3506497) (lf 927827290380140572))) (node (node (node (lf 79174032212100) (lf 100059853537324) (lf 79174032212100) (lf 79174032212100)) (node (lf 101716973740197) (lf 8117233999950018412552) (lf 101716973740197) (lf 101716973740197)) (node (lf 1827031) (lf 972868786225610790) (lf 1827031) (lf 1827031)) (lf 107212853215260)) (node (node (lf 98966516703378) (lf 123158993141824) (lf 98966516703378) (lf 98966516703378)) (node (lf 9224227824150620029082) (lf 972852293551194120) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16577880247) (lf 9002983988851651575868) (lf 16577880247) (lf 16577880247)) (lf 15033720896)) (node (node (lf 1237135) (lf 122605479264276) (lf 1237135) (lf 1237135)) (node (lf 44535120453641) (lf 9002749779680795328532) (lf 44535120453641) (lf 44535120453641)) (lf 3424531) (lf 117653515894808)) (node (node (lf 1053944579064422562) (lf 122608701374524) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7852498965) (lf 765702101975515172) (lf 7852498965) (lf 7852498965)) (lf 3359063) (lf 918820090991345692)))) (node (node (node (node (lf 1335431) (lf 117653515894824) (lf 1335431) (lf 1335431)) (node (lf 11745452175) (lf 1004423676470984774) (lf 11745452175) (lf 11745452175)) (node (lf 48934106505241) (lf 7453331372673524531236) (lf 48934106505241) (lf 48934106505241)) (lf 3178869)) (node (node (lf 81000834017453136398098442) (lf 123158993141804) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 9002857885867424759956) (lf 765686708812726280) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7315693605) (lf 882808893003497522) (lf 7315693605) (lf 7315693605)) (lf 15033983016)) (node (node (lf 84628054144109948558278664) (lf 1008926177123582030) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 68723570745373) (lf 972868784883023884) (lf 68723570745373) (lf 68723570745373)) (node (lf 16846250171) (lf 990910678431400024) (lf 16846250171) (lf 16846250171)) (lf 79169132494864)) (node (node (lf 1351843) (lf 972882533879054372) (lf 1351843) (lf 1351843)) (node (lf 44535388921869) (lf 7453313349478921994260) (lf 44535388921869) (lf 44535388921869)) (lf 3326247) (lf 15032909848))) (node (node (node (lf 13221568645) (lf 112155286831144) (lf 13221568645) (lf 13221568645)) (node (lf 133603213631667) (lf 990910678095855704) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956382669815962) (lf 9002902910864219226148) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 783715955024183312)) (node (node (lf 10035389081661512728588) (lf 927840484519837748) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 9076653869361651925142) (lf 882808890184925192) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7449927727) (lf 846777892263657528) (lf 7449927727) (lf 7449927727)) (lf 117660831105068)) (node (node (lf 51131384569869) (lf 1004421473286946824) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564855) (lf 101162317971468) (lf 1564855) (lf 1564855)) (node (lf 139104597278908) (lf 1098997064119713880) (lf 139104597278908) (lf 139104597278908)) (lf 123154966577168)) (node (node (lf 30239724216359) (lf 1098983323579875366) (lf 30239724216359) (lf 30239724216359)) (node (lf 999912930287337614) (lf 107762072289300) (lf 999912930287337614) (lf 999912930287337614)) (lf 3424567) (lf 85764860084252))) (node (node (node (lf 13355901063) (lf 95661806960684) (lf 13355901063) (lf 13355901063)) (node (lf 64324987412501) (lf 891787497707765768) (lf 64324987412501) (lf 64324987412501)) (node (lf 139103322218653) (lf 828753596270444582) (lf 139103322218653) (lf 139103322218653)) (lf 112161125400600)) (node (node (lf 14161207443) (lf 1135009369000771642) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 891787498379329544) (lf 1531963) (lf 1531963)) (node (lf 13724936101522781798452) (lf 909834889485434940) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 837769597188259894)) (node (node (lf 221207) (lf 1004392886789505044) (lf 221207) (lf 221207)) (node (lf 112163408068740) (lf 111056043720716) (lf 112163408068740) (lf 112163408068740)) (lf 3227907) (lf 100059182333976)) (node (node (lf 31338833158153) (lf 1004406083345154104) (lf 31338833158153) (lf 31338833158153)) (node (lf 1089988771729391762) (lf 6272640672762163413028) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 3293511) (lf 1134992876326191132))) (node (node (node (lf 9664798852) (lf 918836583665713196) (lf 9664798852) (lf 9664798852)) (node (lf 134702859460787) (lf 6567779555349635563528) (lf 134702859460787) (lf 134702859460787)) (node (lf 1013431976714764448) (lf 882806693443338282) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 10939105320)) (node (node (lf 1237015) (lf 927853678659469384) (lf 1237015) (lf 1237015)) (node (lf 35738222026805) (lf 828743699054886924) (lf 35738222026805) (lf 35738222026805)) (node (lf 2023609) (lf 972886384317235270) (lf 2023609) (lf 2023609)) (lf 112161125400648)) (node (node (lf 1826959) (lf 1004423673115541524) (lf 1826959) (lf 1826959)) (node (lf 50033081294923) (lf 7453232284685629177876) (lf 50033081294923) (lf 50033081294923)) (lf 3375385) (lf 98960341893144)) (node (node (lf 33538124898341) (lf 972882535489667132) (lf 33538124898341) (lf 33538124898341)) (node (lf 103367511432038939215151126) (lf 6789203550022498926628) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3391835) (lf 963856087936204828))))) (node (node (node (node (node (lf 155653) (lf 9298077833243826683932) (lf 155653) (lf 155653)) (node (lf 59926403964941) (lf 111063829307466) (lf 59926403964941) (lf 59926403964941)) (node (lf 119311441649815) (lf 9002812838871671652388) (lf 119311441649815) (lf 119311441649815)) (lf 3318163)) (node (node (lf 5033517067) (lf 113254932676652) (lf 5033517067) (lf 5033517067)) (node (lf 103916265447573) (lf 738665111048454152) (lf 103916265447573) (lf 103916265447573)) (node (lf 843811) (lf 891820489767960618) (lf 843811) (lf 843811)) (lf 100066497314856)) (node (node (lf 12282159251) (lf 1135020364117164104) (lf 12282159251) (lf 12282159251)) (node (lf 68723570860085) (lf 747687700647411724) (lf 68723570860085) (lf 68723570860085)) (node (lf 2056315) (lf 972888583340490826) (lf 2056315) (lf 2056315)) (lf 79167790186512)) (node (node (lf 2214797329) (lf 1004400584444756004) (lf 2214797329) (lf 2214797329)) (node (lf 129207314784459) (lf 882798995385434132) (lf 129207314784459) (lf 129207314784459)) (lf 3473693) (lf 1135006070465789976))) (node (node (node (lf 1335443) (lf 98960341893160) (lf 1335443) (lf 1335443)) (node (lf 1466419) (lf 1004423676739420234) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961242) (lf 846766897147379748) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3449251)) (node (node (lf 5301739535) (lf 138553498501164) (lf 5301739535) (lf 5301739535)) (node (lf 31339772796967) (lf 9002812823478508863496) (lf 31339772796967) (lf 31339772796967)) (node (lf 7315742795) (lf 1098986073164251186) (lf 7315742795) (lf 7315742795)) (lf 100066497314860)) (node (node (lf 3959644179) (lf 1004384089891045384) (lf 3959644179) (lf 3959644179)) (node (lf 139100905971869) (lf 891806189405683724) (lf 139100905971869) (lf 139100905971869)) (node (lf 70926889558125) (lf 134153572876396) (lf 70926889558125) (lf 70926889558125)) (lf 918813493921415184)) (node (node (lf 29140078370853) (lf 860280998456541222) (lf 29140078370853) (lf 29140078370853)) (node (lf 59928820162573) (lf 882808890990231572) (lf 59928820162573) (lf 59928820162573)) (lf 3309867) (lf 15032975384))) (node (node (node (lf 1105927) (lf 119852807815208) (lf 1105927) (lf 1105927)) (node (lf 8929061901273685835922) (lf 122610311331932) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718605853) (lf 8117540260117842952228) (lf 68725718605853) (lf 68725718605853)) (lf 123156242235408)) (node (node (lf 1204243) (lf 1008918478797242420) (lf 1204243) (lf 1204243)) (node (lf 31339772813353) (lf 8117414143935113560072) (lf 31339772813353) (lf 31339772813353)) (node (lf 7718199347) (lf 972885284000301112) (lf 7718199347) (lf 7718199347)) (lf 810743601377476654)) (node (node (lf 121508719730843) (lf 105014500835340) (lf 121508719730843) (lf 121508719730843)) (node (lf 11806492703664705601568) (lf 108864805060620) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 115457138689183988937637950) (lf 1008926172962832400)) (node (node (lf 56628540137479) (lf 972882534281707562) (lf 56628540137479) (lf 56628540137479)) (node (lf 44535523123217) (lf 1098986071150985236) (lf 44535523123217) (lf 44535523123217)) (lf 3506491) (lf 1134992876326158364))) (node (node (node (lf 22541666230281) (lf 98960341893164) (lf 22541666230281) (lf 22541666230281)) (node (lf 64325255864357) (lf 6789068426640514777096) (lf 64325255864357) (lf 64325255864357)) (node (lf 1135028616763637916) (lf 7969840207837843128358) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 15033983000)) (node (node (lf 29138736029715) (lf 117653516124224) (lf 29138736029715) (lf 29138736029715)) (node (lf 138001394393267) (lf 972852292208951304) (lf 138001394393267) (lf 138001394393267)) (node (lf 2023543) (lf 7969885255928744820796) (lf 2023543) (lf 2023543)) (lf 107214866481210)) (node (node (lf 1319055) (lf 1004400583371014164) (lf 1319055) (lf 1319055)) (node (lf 98531217821735768159698950) (lf 6567779561946705330196) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3195149) (lf 15032713240)) (node (node (lf 58827026571307) (lf 122607895183416) (lf 58827026571307) (lf 58827026571307)) (node (lf 5973368853) (lf 747687703466000420) (lf 5973368853) (lf 5973368853)) (lf 3457357) (lf 7527082315773431414812)))) (node (node (node (node (lf 1106053) (lf 98959536521256) (lf 1106053) (lf 1106053)) (node (lf 59927477723149) (lf 122610043617368) (lf 59927477723149) (lf 59927477723149)) (node (lf 8191327264458147414166) (lf 7453313358275015016484) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3342691)) (node (node (lf 13624369291) (lf 138546787123244) (lf 13624369291) (lf 13624369291)) (node (lf 134702591025301) (lf 6936723444023752441864) (lf 134702591025301) (lf 134702591025301)) (node (lf 1925315) (lf 1098986072627380266) (lf 1925315) (lf 1925315)) (lf 10939334696)) (node (node (lf 14429905047) (lf 1135026961187029064) (lf 14429905047) (lf 14429905047)) (node (lf 35738221977645) (lf 107763145670668) (lf 35738221977645) (lf 35738221977645)) (node (lf 16980599027) (lf 118760409858128) (lf 16980599027) (lf 16980599027)) (lf 1134986279256260624)) (node (node (lf 15100813469) (lf 1004406082002976804) (lf 15100813469) (lf 15100813469)) (node (lf 8043708269824413548682) (lf 6936777493816350752788) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3178789) (lf 123157516566552))) (node (node (node (lf 1409359877) (lf 100059853537320) (lf 1409359877) (lf 1409359877)) (node (lf 63225878470707) (lf 122610042732624) (lf 63225878470707) (lf 63225878470707)) (node (lf 138003542139083) (lf 945863684893851684) (lf 138003542139083) (lf 138003542139083)) (lf 3416479)) (node (node (lf 13892722831) (lf 6863008549512073887796) (lf 13892722831) (lf 13892722831)) (node (lf 135802102669491) (lf 7453313342881852227592) (lf 135802102669491) (lf 135802102669491)) (node (lf 16846250155) (lf 9003001997752602951730) (lf 16846250155) (lf 16846250155)) (lf 13086752812)) (node (node (lf 14698127515) (lf 1004393985495842824) (lf 14698127515) (lf 14698127515)) (node (lf 138551150198940) (lf 107764085309452) (lf 138551150198940) (lf 138551150198940)) (node (lf 114852675792889672121417788) (lf 972886378411655238) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 810727102596153360)) (node (node (lf 88255274414891845003001860) (lf 909832139229970470) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13758972100) (lf 7748479269057321205780) (lf 13758972100) (lf 13758972100)) (lf 3408175) (lf 981896874993221656))) (node (node (node (lf 9597689991) (lf 123158993141800) (lf 9597689991) (lf 9597689991)) (node (lf 31339638579221) (lf 666607512983797768) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709890977997) (lf 6936741474914936373286) (lf 123709890977997) (lf 123709890977997)) (lf 13086588952)) (node (node (lf 5570453523) (lf 100060390490166) (lf 5570453523) (lf 5570453523)) (node (lf 31339772715033) (lf 909834885995773960) (lf 31339772715033) (lf 31339772715033)) (node (lf 16443662515) (lf 891813888537444408) (lf 16443662515) (lf 16443662515)) (lf 981880387217866798)) (node (node (lf 121508719730837) (lf 122609103093772) (lf 121508719730837) (lf 121508719730837)) (node (lf 680003) (lf 118760409858060) (lf 680003) (lf 680003)) (lf 2023647) (lf 837755296490422296)) (node (node (lf 819750800901554310) (lf 1004403883919212594) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6107619411) (lf 909808495837659156) (lf 6107619411) (lf 6107619411)) (lf 3408193) (lf 85766202294300))) (node (node (node (lf 79790579942186610048679940) (lf 963869282075574316) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 64325524299797) (lf 7453151213295266594824) (lf 64325524299797) (lf 64325524299797)) (node (lf 778319) (lf 1098986072358944806) (lf 778319) (lf 778319)) (lf 783715955829489692)) (node (node (lf 83417800140907063963435012) (lf 927853678659469376) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 138001260044443) (lf 8117513223126915891208) (lf 138001260044443) (lf 138001260044443)) (node (lf 2023639) (lf 7969939299124273365052) (lf 2023639) (lf 2023639)) (lf 112163272884288)) (node (node (lf 1269903) (lf 122608701046804) (lf 1269903) (lf 1269903)) (node (lf 117661100425350) (lf 7305649324896429572116) (lf 117661100425350) (lf 117661100425350)) (lf 3375377) (lf 4295327768)) (node (node (lf 90068884532266470469812234) (lf 122607895412792) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7852499033) (lf 6936741473815424745508) (lf 7852499033) (lf 7852499033)) (lf 3375445) (lf 1008908581581832220)))) (node (node (node (node (lf 1597573) (lf 4832198696) (lf 1597573) (lf 1597573)) (node (lf 11142328850567594852366) (lf 134153573490804) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1777753) (lf 828752498637864996) (lf 1777753) (lf 1777753)) (lf 3342701)) (node (node (lf 42334217707533) (lf 138546787188780) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702322458773) (lf 747672312182259720) (lf 134702322458773) (lf 134702322458773)) (node (lf 1597603) (lf 6936804531906789441586) (lf 1597603) (lf 1597603)) (lf 117660831105064)) (node (node (lf 48932092846101) (lf 1008926176989364300) (lf 48932092846101) (lf 48932092846101)) (node (lf 68723839311917) (lf 90167201529868) (lf 68723839311917) (lf 68723839311917)) (node (lf 16846315739) (lf 972892981387001938) (lf 16846315739) (lf 16846315739)) (lf 1008892088101863440)) (node (node (lf 319523) (lf 105014366961700) (lf 319523) (lf 319523)) (node (lf 1679437) (lf 9002812830075578630164) (lf 1679437) (lf 1679437)) (lf 3309861) (lf 4832362520))) (node (node (node (lf 2483200005) (lf 102258876825640) (lf 2483200005) (lf 2483200005)) (node (lf 100617462112403) (lf 1004421478253002834) (lf 100617462112403) (lf 100617462112403)) (node (lf 138003407790235) (lf 891802891542118436) (lf 138003407790235) (lf 138003407790235)) (lf 107212047581200)) (node (node (lf 1187857) (lf 9297996781644673400884) (lf 1187857) (lf 1187857)) (node (lf 135801968320663) (lf 8117396129536604045320) (lf 135801968320663) (lf 135801968320663)) (node (lf 13429788191944845590572) (lf 7453331383668640809016) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 113260637044780)) (node (node (lf 33537050976269) (lf 1004413776705437704) (lf 33537050976269) (lf 33537050976269)) (node (lf 516151) (lf 101160438923276) (lf 516151) (lf 516151)) (node (lf 139105000128700) (lf 9002984000946279481426) (lf 139105000128700) (lf 139105000128700)) (lf 123154966511632)) (node (node (lf 98967120789636) (lf 990896932522786854) (lf 98967120789636) (lf 98967120789636)) (node (lf 44535523139655) (lf 9002857866071852417044) (lf 44535523139655) (lf 44535523139655)) (lf 3522863) (lf 123159664312344))) (node (node (node (lf 11208351879) (lf 810743593928343596) (lf 11208351879) (lf 11208351879)) (node (lf 64325524299827) (lf 828737101985054728) (lf 64325524299827) (lf 64325524299827)) (node (lf 121510733389981) (lf 9002812839971183280166) (lf 121510733389981) (lf 121510733389981)) (lf 10939269144)) (node (node (lf 12013707411) (lf 102259413745722) (lf 12013707411) (lf 12013707411)) (node (lf 35737953443865) (lf 990899679288590344) (lf 35737953443865) (lf 35737953443865)) (node (lf 16846315699) (lf 9002956965054864048184) (lf 16846315699) (lf 16846315699)) (lf 107214463893556)) (node (node (lf 990895282651873428) (lf 122610042732556) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1728707) (lf 108857020432396) (lf 1728707) (lf 1728707)) (lf 3162371) (lf 1134992876326060056)) (node (node (lf 31338833174565) (lf 1004421476105519154) (lf 31338833174565) (lf 31338833174565)) (node (lf 133605092909203) (lf 8117540251321749930004) (lf 133605092909203) (lf 133605092909203)) (lf 3522881) (lf 963856087935975452))) (node (node (node (lf 79174032212100) (lf 918834384642424876) (lf 79174032212100) (lf 79174032212100)) (node (lf 101716973740181) (lf 666607518889443336) (lf 101716973740181) (lf 101716973740181)) (node (lf 1827023) (lf 882803394908405802) (lf 1827023) (lf 1827023)) (lf 918823944650850332)) (node (node (lf 98966046916740) (lf 1135019264605519936) (lf 98966046916740) (lf 98966046916740)) (node (lf 9224227824150619963546) (lf 9002983960264349253640) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16577650871) (lf 990895279363031100) (lf 16577650871) (lf 16577650871)) (lf 15033983040)) (node (node (lf 1564823) (lf 1004418175557320724) (lf 1564823) (lf 1564823)) (node (lf 48933166964745) (lf 6789149498030877360148) (lf 48933166964745) (lf 48933166964745)) (lf 3178773) (lf 15032746008)) (node (node (lf 1053937981793255562) (lf 1004411581171810364) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12544308438262711205908) (lf 7748398213060121411620) (lf 12544308438262711205908) (lf 12544308438262711205908)) (lf 3408215) (lf 123155771818012)))) (node (node (node (node (lf 1597575) (lf 119852807585832) (lf 1597575) (lf 1597575)) (node (lf 11745419407) (lf 1099000917913403462) (lf 11745419407) (lf 11745419407)) (node (lf 5973286937) (lf 846766895268331556) (lf 5973286937) (lf 5973286937)) (lf 3228021)) (node (node (lf 81000834017453136196747268) (lf 1135019264605519916) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 9002839869819446395028) (lf 7969759126551875895304) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7852564517) (lf 9002857882564526833714) (lf 7852564517) (lf 7852564517)) (lf 95668450738220)) (node (node (lf 84628054252200188107210772) (lf 1135030265225117774) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 95509714816837451367415836) (lf 91266713174028) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16846119099) (lf 118760410021976) (lf 16846119099) (lf 16846119099)) (lf 918813493921382416)) (node (node (lf 1368227) (lf 1004421475165995044) (lf 1368227) (lf 1368227)) (node (lf 51132458688525) (lf 828743700665794580) (lf 51132458688525) (lf 51132458688525)) (lf 3424553) (lf 112155286896664))) (node (node (node (lf 11074183301) (lf 113254932676648) (lf 11074183301) (lf 11074183301)) (node (lf 6863008549520194945170) (lf 118760074477656) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1810525) (lf 7748542328248197529636) (lf 1810525) (lf 1810525)) (lf 837759150552727568)) (node (node (lf 10035389081661512728584) (lf 123157382430772) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 9076653869361651826838) (lf 7305757404690416893960) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7449731119) (lf 9002857885863061717048) (lf 7449731119) (lf 7449731119)) (lf 119857706909740)) (node (node (lf 85837127663781805736280084) (lf 1004423672310235144) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564847) (lf 107764756480012) (lf 1564847) (lf 1564847)) (lf 1056891) (lf 1134986279256653840)) (node (node (lf 25841275035655) (lf 1099000915765919782) (lf 25841275035655) (lf 25841275035655)) (node (lf 122059683872910) (lf 945863683820109844) (lf 122059683872910) (lf 122059683872910)) (lf 3473719) (lf 810733698323644444))) (node (node (node (lf 13356032135) (lf 918829986595848236) (lf 13356032135) (lf 13356032135)) (node (lf 33538930286629) (lf 74772159496200) (lf 33538930286629) (lf 33538930286629)) (node (lf 139103053652125) (lf 7969822193439333613606) (lf 139103053652125) (lf 139103053652125)) (lf 113262784528408)) (node (node (lf 12013756563) (lf 918836583665827898) (lf 12013756563) (lf 12013756563)) (node (lf 33539064487979) (lf 7748524298456525225992) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980549875) (lf 107764756643900) (lf 16980549875) (lf 16980549875)) (lf 100066497396790)) (node (node (lf 188431) (lf 860278798225293332) (lf 188431) (lf 188431)) (node (lf 1630279) (lf 118753162035212) (lf 1630279) (lf 1630279)) (lf 3293443) (lf 4295295000)) (node (node (lf 1333096278779019272) (lf 107764958822456) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1089990970752647314) (lf 6789149506826970382372) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 3342663) (lf 6641611578635998052380))) (node (node (node (lf 1138699) (lf 123157785034796) (lf 1138699) (lf 1138699)) (node (lf 99517816152213) (lf 6789140484234552836104) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709958095008) (lf 828755795293700138) (lf 123709958095008) (lf 123709958095008)) (lf 4496654376)) (node (node (lf 3691192343) (lf 123158993141832) (lf 3691192343) (lf 3691192343)) (node (lf 35738222026797) (lf 846758097832804364) (lf 35738222026797) (lf 35738222026797)) (node (lf 2007257) (lf 108864805371974) (lf 2007257) (lf 2007257)) (lf 117660831105096)) (node (node (lf 8191210140627507527822) (lf 105013293449236) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 99740291179273090748661770) (lf 747678907372978196) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3424537) (lf 98960878764056)) (node (node (lf 24741897609229) (lf 1004421476776607804) (lf 24741897609229) (lf 24741897609229)) (node (lf 103367511432038939215052822) (lf 6936777502612443775012) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3440987) (lf 1134992876326420508))))) (node (node (node (node (node (lf 90119) (lf 1008926173768138780) (lf 90119) (lf 90119)) (node (lf 33538124849165) (lf 115461875818578) (lf 33538124849165) (lf 33538124849165)) (node (lf 135804116164807) (lf 6936804524210208047140) (lf 135804116164807) (lf 135804116164807)) (lf 3514795)) (node (node (lf 11476787339) (lf 117653516058668) (lf 11476787339) (lf 11476787339)) (node (lf 134702859493557) (lf 7969732104954111623176) (lf 134702859493557) (lf 134702859493557)) (node (lf 876611) (lf 107763548684330) (lf 876611) (lf 876611)) (lf 107214597963816)) (node (node (lf 14429642899) (lf 123159664312392) (lf 14429642899) (lf 14429642899)) (node (lf 33539064438813) (lf 765702099425329164) (lf 33539064438813) (lf 33539064438813)) (node (lf 8389615707) (lf 111063828627530) (lf 8389615707) (lf 8389615707)) (lf 810727101253746704)) (node (node (lf 4362346521) (lf 860288694903832612) (lf 4362346521) (lf 4362346521)) (node (lf 129207314800843) (lf 7969759133148945661972) (lf 129207314800843) (lf 129207314800843)) (lf 3490077) (lf 100059853537304))) (node (node (node (lf 1597587) (lf 98960878764072) (lf 1597587) (lf 1597587)) (node (lf 32439284441139) (lf 1099000918181838922) (lf 32439284441139) (lf 32439284441139)) (node (lf 104576584825608357357895706) (lf 9002857874867945439268) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3187075)) (node (node (lf 5301985295) (lf 9297969756748374245422) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407757334) (lf 6936804508817045258248) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7315742763) (lf 9002902918560800620594) (lf 7315742763) (lf 7315742763)) (lf 100060054863916)) (node (node (lf 6107389979) (lf 860277697908342792) (lf 6107389979) (lf 6107389979)) (node (lf 103916332548252) (lf 93463857414156) (lf 103916332548252) (lf 103916332548252)) (node (lf 68727329366109) (lf 108858899562566) (lf 68727329366109) (lf 68727329366109)) (lf 927820693310373904)) (node (node (lf 88253503491431971867082756) (lf 860285396503117862) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 59929625468941) (lf 7305757411287486660628) (lf 59929625468941) (lf 59929625468941)) (lf 3375405) (lf 138546787188760))) (node (node (node (lf 2617319431) (lf 15032975400) (lf 2617319431) (lf 2617319431)) (node (lf 1482805) (lf 1099000919389798492) (lf 1482805) (lf 1482805)) (node (lf 6241755165) (lf 972867686713983012) (lf 6241755165) (lf 6241755165)) (lf 10939072536)) (node (node (lf 1812111379) (lf 9298077846437966217268) (lf 1812111379) (lf 1812111379)) (node (lf 31339772813337) (lf 846751503984590856) (lf 31339772813337) (lf 31339772813337)) (node (lf 16577896691) (lf 107764488437816) (lf 16577896691) (lf 16577896691)) (lf 837765199141748782)) (node (node (lf 103914654638229) (lf 122607894986764) (lf 103914654638229) (lf 103914654638229)) (node (lf 11806492703664705568800) (lf 111063828348940) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 2056439) (lf 1135030261064368144)) (node (node (lf 88859811084653856798556166) (lf 1004423674591936554) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388905489) (lf 7748524305053594992660) (lf 44535388905489) (lf 44535388905489)) (lf 3277117) (lf 783712100156801052))) (node (node (node (lf 40133852274697) (lf 98960878764076) (lf 40133852274697) (lf 40133852274697)) (node (lf 64325255864341) (lf 6936642379230459625480) (lf 64325255864341) (lf 64325255864341)) (node (lf 1826911) (lf 107763280248870) (lf 1826911) (lf 1826911)) (lf 85764860043292)) (node (node (lf 1946361877) (lf 119852807815232) (lf 1946361877) (lf 1946361877)) (node (lf 103916399583387) (lf 74774039101448) (lf 103916399583387) (lf 103916399583387)) (node (lf 7986798679) (lf 7748542341442337062972) (lf 7986798679) (lf 7986798679)) (lf 981886984287633466)) (node (node (lf 1564833) (lf 1004403881905946644) (lf 1564833) (lf 1564833)) (node (lf 117661570228418) (lf 6789140490831622602772) (lf 117661570228418) (lf 117661570228418)) (lf 3244301) (lf 98959536521240)) (node (node (lf 58827831894059) (lf 1004418177973239864) (lf 58827831894059) (lf 58827831894059)) (node (lf 7852499027) (lf 7969741127546529169444) (lf 7852499027) (lf 7852499027)) (lf 3359055) (lf 9297969746852769595420)))) (node (node (node (node (lf 1138821) (lf 100059182366760) (lf 1138821) (lf 1138821)) (node (lf 11068532865973856059404) (lf 122610312052828) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 9076798002144061571222) (lf 828752496758816804) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3178861)) (node (node (lf 13624500363) (lf 112155286896684) (lf 13624500363) (lf 13624500363)) (node (lf 103915996881045) (lf 7305658325498614562824) (lf 103915996881045) (lf 103915996881045)) (node (lf 1925283) (lf 891806191956049962) (lf 1925283) (lf 1925283)) (lf 13086818344)) (node (node (lf 963870385950048390) (lf 138553498501192) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35738221977629) (lf 891802890870751244) (lf 35738221977629) (lf 35738221977629)) (node (lf 16980599019) (lf 120959433146448) (lf 16980599019) (lf 16980599019)) (lf 702640709660016656)) (node (node (lf 15100813457) (lf 107764958658596) (lf 15100813457) (lf 15100813457)) (node (lf 8634004080183119200394) (lf 882803393432010772) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3195173) (lf 102258876825624))) (node (node (node (lf 2483101701) (lf 100060390408232) (lf 2483101701) (lf 2483101701)) (node (lf 92487031301390908245950482) (lf 122610311200848) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510733373595) (lf 972885282658123812) (lf 121510733373595) (lf 121510733373595)) (lf 3383707)) (node (node (lf 13892706443) (lf 819754092523339828) (lf 13892706443) (lf 13892706443)) (node (lf 101717107859607) (lf 828737103596027912) (lf 101717107859607) (lf 101717107859607)) (node (lf 15772246187) (lf 1098976173398786098) (lf 15772246187) (lf 15772246187)) (lf 10939334700)) (node (node (lf 14698373275) (lf 860288693024784392) (lf 14698373275) (lf 14698373275)) (node (lf 138551150149788) (lf 1098976173398310924) (lf 138551150149788) (lf 138551150149788)) (node (lf 139105067049149) (lf 9002983994349209714758) (lf 139105067049149) (lf 139105067049149)) (lf 1008905282241593360)) (node (node (lf 88255274414894044026257412) (lf 105014501179430) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14765629642) (lf 7969840197942238478356) (lf 14765629642) (lf 14765629642)) (lf 3440943) (lf 123158993141784))) (node (node (node (lf 10134560903) (lf 123159127375912) (lf 10134560903) (lf 10134560903)) (node (lf 64325255864371) (lf 738665108095467528) (lf 64325255864371) (lf 64325255864371)) (node (lf 139103322218715) (lf 7969759143044550311974) (lf 139103322218715) (lf 139103322218715)) (lf 95668450738200)) (node (node (lf 82814444134824463330082835) (lf 918834384642506806) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35737953542185) (lf 107761266982920) (lf 35737953542185) (lf 35737953542185)) (node (lf 16577880275) (lf 909828287046959160) (lf 16577880275) (lf 16577880275)) (lf 123156980588590)) (node (node (lf 846764701413228692) (lf 14965932044) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1614019) (lf 120959433146380) (lf 1614019) (lf 1614019)) (lf 2023615) (lf 85766202163224)) (node (node (lf 100067236438178) (lf 1004406082942500914) (lf 100067236438178) (lf 100067236438178)) (node (lf 50033618214931) (lf 1098959680724140052) (lf 50033618214931) (lf 50033618214931)) (lf 3440961) (lf 85766739165212))) (node (node (node (lf 79791760605864921497911300) (lf 123157382332460) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 64324987297813) (lf 666607517010395144) (lf 64324987297813) (lf 64324987297813)) (node (lf 1843423) (lf 972868784883367974) (lf 1843423) (lf 1843423)) (lf 837759151358033948)) (node (node (lf 810733704834072708) (lf 963882476215304256) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 7010609527555859234970) (lf 9002956938666584981512) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2023607) (lf 9002956967253887303740) (lf 2023607) (lf 2023607)) (lf 113262784528448)) (node (node (lf 1564827) (lf 1004411578487455764) (lf 1564827) (lf 1564827)) (node (lf 963883583311200390) (lf 7453223277486374420500) (lf 963883583311200390) (lf 963883583311200390)) (lf 3457297) (lf 4832198680)) (node (node (lf 129205167055019) (lf 1099000916973879352) (lf 129205167055019) (lf 129205167055019)) (node (lf 6241853461) (lf 882798996459175972) (lf 6241853461) (lf 6241853461)) (lf 3424597) (lf 9297996768450533867548)))) (node (node (node (node (lf 1138823) (lf 112155286667304) (lf 1138823) (lf 1138823)) (node (lf 11142328850567594819598) (lf 134155385471092) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5973401673) (lf 9002839860469435924516) (lf 5973401673) (lf 5973401673)) (lf 3285391)) (node (node (lf 80999653353768227677749252) (lf 927853678659469356) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 6936804533563976614036) (lf 6789167505832317108232) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 133056612024482) (lf 882806693980209202) (lf 133056612024482) (lf 133056612024482)) (lf 119859854393384)) (node (node (lf 48932092846089) (lf 1135030265090900044) (lf 48932092846089) (lf 48932092846089)) (node (lf 68723839311901) (lf 765703198936973324) (lf 68723839311901) (lf 68723839311901)) (node (lf 16846315707) (lf 990907379896516690) (lf 16846315707) (lf 16846315707)) (lf 79167790317584)) (node (node (lf 352291) (lf 122606553006116) (lf 352291) (lf 352291)) (node (lf 51132727140427) (lf 6936804515414115024916) (lf 51132727140427) (lf 51132727140427)) (lf 3326245) (lf 112155286831128))) (node (node (node (lf 10000343173) (lf 1135009369000722472) (lf 10000343173) (lf 10000343173)) (node (lf 133602945179827) (lf 1004423677276291154) (lf 133602945179827) (lf 133602945179827)) (node (lf 8191345281055680184474) (lf 7969885242734605287460) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 107212047712272)) (node (node (lf 44531361882121) (lf 98960878862388) (lf 44531361882121) (lf 44531361882121)) (node (lf 7010591510958326464662) (lf 828737105475076104) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 13429720636300764741676) (lf 846777890384609336) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 113262784528428)) (node (node (lf 51129237020685) (lf 122604673957896) (lf 51129237020685) (lf 51129237020685)) (node (lf 516143) (lf 972878680487821324) (lf 516143) (lf 516143)) (node (lf 1139548161054572732) (lf 9003002015344788996178) (lf 1139548161054572732) (lf 1139548161054572732)) (lf 918813493921644560)) (node (node (lf 98967120789636) (lf 1004423674323501094) (lf 98967120789636) (lf 98967120789636)) (node (lf 100949364644900102929432590) (lf 891820488291565588) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3162419) (lf 1135024762163740696))) (node (node (node (lf 13355835527) (lf 819750793317302316) (lf 13355835527) (lf 13355835527)) (node (lf 29140480991253) (lf 846751500762972168) (lf 29140480991253) (lf 29140480991253)) (node (lf 139103322218701) (lf 6936804525309719674918) (lf 139103322218701) (lf 139103322218701)) (lf 13086752792)) (node (node (lf 14161191059) (lf 918836583665762362) (lf 14161191059) (lf 14161191059)) (node (lf 12416639157) (lf 107761267212296) (lf 12416639157) (lf 12416639157)) (node (lf 16309182643) (lf 972878681830260792) (lf 16309182643) (lf 16309182643)) (lf 123157383241780)) (node (node (lf 990895282853224596) (lf 122610311200780) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 13691822274) (lf 972886377069330444) (lf 13691822274) (lf 13691822274)) (lf 3195139) (lf 2953117720)) (node (node (lf 22542605918217) (lf 1004423675128807474) (lf 22542605918217) (lf 22542605918217)) (node (lf 1089990970954113218) (lf 972858890620960788) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 3547567) (lf 981870486713892892))) (node (node (node (lf 9195012228) (lf 123157516566572) (lf 9195012228) (lf 9195012228)) (node (lf 103915996995749) (lf 9002677715489687502856) (lf 103915996995749) (lf 103915996995749)) (node (lf 123709890961569) (lf 9002812842170206535722) (lf 123709890961569) (lf 123709890961569)) (lf 123156242333724)) (node (node (lf 810733704834072708) (lf 123159127375936) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9224227823600260169882) (lf 9003001974662858768392) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2023669) (lf 108864805142598) (lf 2023669) (lf 2023669)) (lf 138549404860480)) (node (node (lf 1826967) (lf 972882532805312532) (lf 1826967) (lf 1826967)) (node (lf 48933703852041) (lf 6936723450620822208532) (lf 48933703852041) (lf 48933703852041)) (lf 3227925) (lf 138546786959384)) (node (node (lf 1053944578863022218) (lf 105015977574460) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1761367) (lf 7969759141945038684196) (lf 1761367) (lf 1761367)) (lf 3539287) (lf 1134992876326354972)))) (node (node (node (node (lf 1204363) (lf 15032746024) (lf 1204363) (lf 1204363)) (node (lf 855780147877691534) (lf 122609103142986) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15101272279) (lf 7748479277853414228004) (lf 15101272279) (lf 15101272279)) (lf 3277173)) (node (node (lf 81000834017453136398098436) (lf 123159127375916) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 9002857884217955877012) (lf 765686710691774472) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7986798663) (lf 909834888814346290) (lf 7986798663) (lf 7986798663)) (lf 95662008287276)) (node (node (lf 84628054252200188107210760) (lf 1135030266030424154) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 103916399665309) (lf 828755793682972684) (lf 103916399665309) (lf 103916399665309)) (node (lf 9298289549712696230074) (lf 1098997069488488536) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 123154966315024)) (node (node (lf 1400995) (lf 1004423674189283364) (lf 1400995) (lf 1400995)) (node (lf 59928551710733) (lf 8117396136133673811988) (lf 59928551710733) (lf 59928551710733)) (lf 3162411) (lf 113254932742168))) (node (node (node (lf 13221666949) (lf 15032909864) (lf 13221666949) (lf 13221666949)) (node (lf 8929061901273753084066) (lf 122610042896472) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 6241869901) (lf 972867685371740196) (lf 6241869901) (lf 6241869901)) (lf 107212047908880)) (node (node (lf 9731956873) (lf 1135006070465888308) (lf 9731956873) (lf 9731956873)) (node (lf 9076653868811560468630) (lf 7453331357280361742344) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990771) (lf 891820490707484728) (lf 1990771) (lf 1990771)) (lf 15033720876)) (node (node (lf 85837127663781805736280076) (lf 122604674187272) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806208975238779568160) (lf 103359462211596) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 1056887) (lf 1008918476381323280)) (node (node (lf 30239321546759) (lf 860290894329774122) (lf 30239321546759) (lf 30239321546759)) (node (lf 122059683840142) (lf 972885281584381972) (lf 122059683840142) (lf 122059683840142)) (lf 3522871) (lf 85766202261532))) (node (node (node (lf 1122313) (lf 123156979630124) (lf 1122313) (lf 1122313)) (node (lf 33538930286613) (lf 972852292208394248) (lf 33538930286613) (lf 33538930286613)) (node (lf 1135030266232520908) (lf 828753598149492774) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 117658683621400)) (node (node (lf 14161240211) (lf 1135009369000837178) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665754) (lf 7969885227341442498568) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16443662517) (lf 972885284268736572) (lf 16443662517) (lf 16443662517)) (lf 107214598111286)) (node (node (lf 86441664369572614215221262) (lf 1004393986301149204) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 47834058006599) (lf 120952453726220) (lf 47834058006599) (lf 47834058006599)) (lf 3350935) (lf 4832165912)) (node (node (lf 1333096278779002888) (lf 122608701341752) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 8929206034056095482002) (lf 6936723459416915230756) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3162443) (lf 6715425576528734748700))) (node (node (node (lf 2885787659) (lf 1135009369000722476) (lf 2885787659) (lf 2885787659)) (node (lf 134702322573477) (lf 6936714436824497684488) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709958062240) (lf 828755797172748330) (lf 123709958062240) (lf 123709958062240)) (lf 13086588968)) (node (node (lf 5838675991) (lf 1135019264605519944) (lf 5838675991) (lf 5838675991)) (node (lf 35738222026781) (lf 107762071797772) (lf 35738222026781) (lf 35738222026781)) (node (lf 2007225) (lf 1098987173883838534) (lf 2007225) (lf 2007225)) (lf 123159128072270)) (node (node (lf 2214830105) (lf 1099000914557960212) (lf 2214830105) (lf 2214830105)) (node (lf 99740291233316286277107722) (lf 9002758786880050085908) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 3473689) (lf 963869282075574296)) (node (node (lf 59926403964965) (lf 105015977803836) (lf 59926403964965) (lf 59926403964965)) (node (lf 119311441748167) (lf 882803394505752612) (lf 119311441748167) (lf 119311441748167)) (lf 3473755) (lf 7600977378459460927516))))) (node (node (node (node (node (lf 155659) (lf 1135030261869674524) (lf 155659) (lf 155659)) (node (lf 59927477723173) (lf 122609640964178) (lf 59927477723173) (lf 59927477723173)) (node (lf 135804116066455) (lf 882806693040685092) (lf 135804116066455) (lf 135804116066455)) (lf 3162467)) (node (node (lf 13624270987) (lf 119852807749676) (lf 13624270987) (lf 13624270987)) (node (lf 101716973625493) (lf 738665112927502344) (lf 101716973625493) (lf 101716973625493)) (node (lf 106994141370981130044981282) (lf 972885283060777002) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 107214866432040)) (node (node (lf 12282159239) (lf 1135024762163740744) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860077) (lf 828752495148040204) (lf 68723570860077) (lf 68723570860077)) (node (lf 8389615675) (lf 1098989372907094090) (lf 8389615675) (lf 8389615675)) (lf 79169669234704)) (node (node (lf 4362346513) (lf 1004403882979688484) (lf 4362346513) (lf 4362346513)) (node (lf 120410416439435) (lf 9002776801278559600660) (lf 120410416439435) (lf 120410416439435)) (lf 3359007) (lf 100060390408216))) (node (node (node (lf 7158066364012550996100) (lf 123157382332456) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 32439150206995) (lf 122609640030288) (lf 32439150206995) (lf 32439150206995)) (node (lf 121510733439179) (lf 891820489365307428) (lf 121510733439179) (lf 121510733439179)) (lf 3219847)) (node (node (lf 9731956875) (lf 918829986596061230) (lf 9731956875) (lf 9731956875)) (node (lf 101717107957927) (lf 882806691161636872) (lf 101717107957927) (lf 101717107957927)) (node (lf 7181262891) (lf 9002920932959310135346) (lf 7181262891) (lf 7181262891)) (lf 102265520603180)) (node (node (lf 10537361547) (lf 1004392885984198664) (lf 10537361547) (lf 10537361547)) (node (lf 138551150198964) (lf 972870983906312204) (lf 138551150198964) (lf 138551150198964)) (node (lf 68727329366077) (lf 7969939304621831503942) (lf 68727329366077) (lf 68727329366077)) (lf 123154966347792)) (node (node (lf 88255274414894044227608610) (lf 860288695038050342) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 100344827939109294114947084) (lf 7453331363877431509012) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 3457325) (lf 927853678659469336))) (node (node (node (lf 4764803079) (lf 138546787188776) (lf 4764803079) (lf 4764803079)) (node (lf 33538930286643) (lf 134153237332076) (lf 33538930286643) (lf 33538930286643)) (node (lf 8389369885) (lf 9002983975657512042532) (lf 8389369885) (lf 8389369885)) (lf 13086556184)) (node (node (lf 3422724115) (lf 1008919578308886580) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558569) (lf 9002857859474782650376) (lf 35737953558569) (lf 35737953558569)) (node (lf 16846332147) (lf 1098986073566904376) (lf 16846332147) (lf 16846332147)) (lf 95668450885678)) (node (node (lf 121506840682645) (lf 13154902028) (lf 121506840682645) (lf 121506840682645)) (node (lf 581699) (lf 13153992716) (lf 581699) (lf 581699)) (lf 2056415) (lf 85764859985944)) (node (node (lf 88859811120682653817520134) (lf 105014769844266) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12396576851988690042896) (lf 7969885233938512265236) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3350935) (lf 810733698323677212))) (node (node (node (lf 40134926016521) (lf 918833285130780716) (lf 40134926016521) (lf 40134926016521)) (node (lf 33538661720085) (lf 882786899952041992) (lf 33538661720085) (lf 33538661720085)) (node (lf 778331) (lf 945863685028069414) (lf 778331) (lf 778331)) (lf 89620667007004)) (node (node (lf 3556974613) (lf 15032975424) (lf 3556974613) (lf 3556974613)) (node (lf 138001394393259) (lf 1098953083654373384) (lf 138001394393259) (lf 138001394393259)) (node (lf 7986667575) (lf 972880879511273532) (lf 7986667575) (lf 7986667575)) (lf 123157785894970)) (node (node (lf 1826977) (lf 1004406080929234964) (lf 1826977) (lf 1826977)) (node (lf 963883583311200390) (lf 6936714443421567451156) (lf 963883583311200390) (lf 963883583311200390)) (lf 3293453) (lf 100059182366744)) (node (node (lf 90068884532267570048622626) (lf 972882535221231672) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 6241804309) (lf 747687705345048612) (lf 6241804309) (lf 6241804309)) (lf 3211601) (lf 837755296893321244)))) (node (node (node (node (lf 1204357) (lf 102258474057768) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 13154902124) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061472918) (lf 7969822192339821985828) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3244397)) (node (node (lf 24740957921293) (lf 113254932742188) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702859460773) (lf 747672310303211528) (lf 134702859460773) (lf 134702859460773)) (node (lf 1990851) (lf 93465736773674) (lf 1990851) (lf 1990851)) (lf 112161125400616)) (node (node (lf 31337759285257) (lf 1008919579919499340) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723839311925) (lf 90165322481676) (lf 68723839311925) (lf 68723839311925)) (node (lf 16980599003) (lf 13154222160) (lf 16980599003) (lf 16980599003)) (lf 702640711539064848)) (node (node (lf 123156108116112) (lf 122608701177892) (lf 123156108116112) (lf 123156108116112)) (node (lf 8634058123378647646346) (lf 7305712375291212873748) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 3227941) (lf 963872580610506776))) (node (node (node (lf 1409392645) (lf 918834384642424872) (lf 1409392645) (lf 1409392645)) (node (lf 92487031319405306755432466) (lf 134155384815696) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 138003407855819) (lf 107763146260516) (lf 138003407855819) (lf 138003407855819)) (lf 3408255)) (node (node (lf 13892706439) (lf 9297978767246163886132) (lf 13892706439) (lf 13892706439)) (node (lf 135802102669479) (lf 7748461248061741924360) (lf 135802102669479) (lf 135802102669479)) (node (lf 137454725709994) (lf 882808893406150712) (lf 137454725709994) (lf 137454725709994)) (lf 13086818348)) (node (node (lf 8043618171440365453450) (lf 1004403881100640264) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 532543) (lf 846777889042399244) (lf 532543) (lf 532543)) (node (lf 139104664395965) (lf 118754504278096) (lf 139104664395965) (lf 139104664395965)) (lf 79169669562384)) (node (node (lf 12080947362) (lf 945860936248999974) (lf 12080947362) (lf 12080947362)) (node (lf 14765629636) (lf 8117414150532183326740) (lf 14765629636) (lf 14765629636)) (lf 3457327) (lf 1135019264605519896))) (node (node (node (lf 11208302727) (lf 123159664312360) (lf 11208302727) (lf 11208302727)) (node (lf 33538661834789) (lf 747672307484426248) (lf 33538661834789) (lf 33538661834789)) (node (lf 123709890977949) (lf 765703203366191142) (lf 123709890977949) (lf 123709890977949)) (lf 98966985670680)) (node (node (lf 10134659219) (lf 918834384642572342) (lf 10134659219) (lf 10134659219)) (node (lf 35737953542169) (lf 945863683014803464) (lf 35737953542169) (lf 35737953542169)) (node (lf 16577880243) (lf 101162318168120) (lf 16577880243) (lf 16577880243)) (lf 1135002774548742190)) (node (node (lf 990879889489084564) (lf 122609640030220) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1630403) (lf 13154222092) (lf 1630403) (lf 1630403)) (lf 137455464071358) (lf 85766739034136)) (node (node (lf 95668720124038) (lf 107764958773298) (lf 95668720124038) (lf 95668720124038)) (node (lf 102158438020456222074355730) (lf 7969939277134040809492) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 3473729) (lf 918820090991181852))) (node (node (node (lf 79174032212100) (lf 837769590141796396) (lf 79174032212100) (lf 79174032212100)) (node (lf 103916265447603) (lf 7969660047360073564168) (lf 103916265447603) (lf 103916265447603)) (node (lf 1827035) (lf 1098969576328790054) (lf 1827035) (lf 1827035)) (lf 89620667170844)) (node (node (lf 85771907383428) (lf 981896874993221696) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227824150620029098) (lf 8117540244724680163336) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16577880279) (lf 972880880853516348) (lf 16577880279) (lf 16577880279)) (lf 119859854393408)) (node (node (lf 1826971) (lf 1004413777510744084) (lf 1826971) (lf 1826971)) (node (lf 48933703852103) (lf 738671708118220820) (lf 48933703852103) (lf 48933703852103)) (lf 3490065) (lf 112155286667288)) (node (node (lf 837765199679471754) (lf 107764958855228) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7852466197) (lf 7305676355290286866468) (lf 7852466197) (lf 7852466197)) (lf 3539285) (lf 85766739329052)))) (node (node (node (node (lf 1204359) (lf 113254932512808) (lf 1204359) (lf 1204359)) (node (lf 11745452199) (lf 122608834707526) (lf 11745452199) (lf 11745452199)) (node (lf 5973401625) (lf 7305757420083579682852) (lf 5973401625) (lf 5973401625)) (lf 3482023)) (node (node (lf 81000834017446539126980612) (lf 963882476215304236) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9002857885867424759972) (lf 882798994580127752) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7852630117) (lf 9002839868166017318962) (lf 7852630117) (lf 7852630117)) (lf 15033720872)) (node (node (lf 84626873552489231146975240) (lf 1008923978100293710) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723570810909) (lf 828753594659684364) (lf 68723570810909) (lf 68723570810909)) (node (lf 16846250203) (lf 1098993770953605202) (lf 16846250203) (lf 16846250203)) (lf 810727101253877776)) (node (node (lf 417827) (lf 1004418176631062564) (lf 417827) (lf 417827)) (node (lf 59928820162635) (lf 882806691966943252) (lf 59928820162635) (lf 59928820162635)) (lf 3211559) (lf 117653516058648))) (node (node (node (lf 11074084997) (lf 4832362536) (lf 11074084997) (lf 11074084997)) (node (lf 102816619585683) (lf 1099000918718709842) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956933029609626) (lf 891802893421166628) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 89619861700624)) (node (node (lf 10035172900632860393480) (lf 918833285130879028) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 9076653869361651925158) (lf 9002839845076273135624) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 110016824868412175078228012) (lf 8117414170323392626744) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 117658683621420)) (node (node (lf 51131384569877) (lf 1004418174752014344) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564859) (lf 990893079265738764) (lf 1564859) (lf 1564859)) (node (lf 139104999932092) (lf 9003002018643323879512) (lf 139104999932092) (lf 139104999932092)) (lf 981863889644355600)) (node (node (lf 1368103) (lf 105014501408806) (lf 1368103) (lf 1368103)) (node (lf 122059683872966) (lf 909834886801080340) (lf 122059683872966) (lf 122059683872966)) (lf 3227955) (lf 138553498501144))) (node (node (node (lf 11208417415) (lf 837765192095219756) (lf 11208417415) (lf 11208417415)) (node (lf 64324987412517) (lf 107761266425864) (lf 64324987412517) (lf 64324987412517)) (node (lf 123709890863261) (lf 882806693174902822) (lf 123709890863261) (lf 123709890863261)) (lf 13086818328)) (node (node (lf 12013723795) (lf 123157785083962) (lf 12013723795) (lf 12013723795)) (node (lf 12416630964) (lf 1098986070345678856) (lf 12416630964) (lf 12416630964)) (node (lf 2007157) (lf 891820490975920188) (lf 2007157) (lf 2007157)) (lf 1135006070465912884)) (node (node (lf 270363) (lf 134155384815628) (lf 270363) (lf 270363)) (node (lf 13222035588) (lf 108858899480588) (lf 13222035588) (lf 13222035588)) (lf 3219847) (lf 98959536488472)) (node (node (lf 31338833174537) (lf 1099000916571226162) (lf 31338833174537) (lf 31338833174537)) (node (lf 981902380672499858) (lf 1098959680724369428) (lf 981902380672499858) (lf 981902380672499858)) (lf 3211591) (lf 123155771654172))) (node (node (node (lf 9664798854) (lf 102258876825644) (lf 9664798854) (lf 9664798854)) (node (lf 103915996995733) (lf 6272631650169745866760) (lf 103915996995733) (lf 103915996995733)) (node (lf 123709958095064) (lf 6936804527508742930474) (lf 123709958095064) (lf 123709958095064)) (lf 1134996726765027356)) (node (node (lf 98966516703364) (lf 123159664312384) (lf 98966516703364) (lf 98966516703364)) (node (lf 1548349) (lf 1098953083654602760) (lf 1548349) (lf 1548349)) (node (lf 2023641) (lf 945864786552963142) (lf 2023641) (lf 2023641)) (lf 138551552344128)) (node (node (lf 1564815) (lf 1004421474092253204) (lf 1564815) (lf 1564815)) (node (lf 1663051) (lf 882796796362145812) (lf 1663051) (lf 1663051)) (lf 3293461) (lf 819754091852234776)) (node (node (lf 8633913991695749628042) (lf 1004418178241675324) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48934106587207) (lf 765702103854563364) (lf 48934106587207) (lf 48934106587207)) (lf 3359067) (lf 918820090991411228)))) (node (node (node (node (lf 1335435) (lf 138546786959400) (lf 1335435) (lf 1335435)) (node (lf 1433745) (lf 972888583004946506) (lf 1433745) (lf 1433745)) (node (lf 15034163414) (lf 7969840206738331500580) (lf 15034163414) (lf 15034163414)) (lf 3309941)) (node (node (lf 1171471) (lf 123159664312364) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424645268) (lf 6789203534629336137736) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6912794663) (lf 107764085555250) (lf 6912794663) (lf 6912794663)) (lf 98966985670700)) (node (node (lf 3959660571) (lf 122610311200831) (lf 3959660571) (lf 3959660571)) (node (lf 139100906021045) (lf 846770192460890124) (lf 139100906021045) (lf 139100906021045)) (node (lf 2072701) (lf 120959433277532) (lf 2072701) (lf 2072701)) (lf 810727101253910544)) (node (node (lf 1466531) (lf 122606553235492) (lf 1466531) (lf 1466531)) (node (lf 59929625501773) (lf 828743702544842772) (lf 59929625501773) (lf 59929625501773)) (lf 3244331) (lf 117653516124184))) (node (node (node (lf 13221798021) (lf 138546787123240) (lf 13221798021) (lf 13221798021)) (node (lf 8929043885775664726162) (lf 1098997069152944216) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8389369947) (lf 90167201890340) (lf 8389369947) (lf 8389369947)) (lf 107212047974416)) (node (node (lf 10805715081) (lf 123157382496308) (lf 10805715081) (lf 10805715081)) (node (lf 1515577) (lf 846751502105542664) (lf 1515577) (lf 1515577)) (node (lf 7852679251) (lf 107764488208440) (lf 7852679251) (lf 7852679251)) (lf 15033983020)) (node (node (lf 103914386186389) (lf 1099000913752653832) (lf 103914386186389) (lf 103914386186389)) (node (lf 11806492703664705601592) (lf 972880879511109644) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 1056879) (lf 1008919575892967440)) (node (node (lf 30239724199943) (lf 107764958707754) (lf 30239724199943) (lf 30239724199943)) (node (lf 44535523156041) (lf 990899680093896724) (lf 44535523156041) (lf 44535523156041)) (lf 3359035) (lf 85766739132444))) (node (node (node (lf 13745036271623) (lf 819754091852234796) (lf 13745036271623) (lf 13745036271623)) (node (lf 64325524332597) (lf 74774038544392) (lf 64325524332597) (lf 64325524332597)) (node (lf 1008927827197264028) (lf 882808892198191142) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 117660831105048)) (node (node (lf 14161436819) (lf 9298077849736501100602) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558541550600218) (lf 891787500258377736) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980549813) (lf 1098986073835339836) (lf 16980549813) (lf 16980549813)) (lf 123157517459510)) (node (node (lf 1319067) (lf 860280997248581652) (lf 1319067) (lf 1319067)) (node (lf 98530627489893313900199942) (lf 7248412684) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3211529) (lf 112155286634520)) (node (node (lf 1400875) (lf 1004413779926663224) (lf 1400875) (lf 1400875)) (node (lf 6241853523) (lf 882796797435887652) (lf 6241853523) (lf 6241853523)) (lf 3195211) (lf 6862999529118679597084))) (node (node (node (lf 5033271307) (lf 4832362540) (lf 5033271307) (lf 5033271307)) (node (lf 134702322573461) (lf 882795696045195272) (lf 134702322573461) (lf 134702322573461)) (node (lf 827459) (lf 7969840210036866383914) (lf 827459) (lf 827459)) (lf 107214061027368)) (node (node (lf 5838659603) (lf 963883575726948424) (lf 5838659603) (lf 5838659603)) (node (lf 68723839311931) (lf 972858889278226444) (lf 68723839311931) (lf 68723839311931)) (node (lf 1777849) (lf 111063828398154) (lf 1777849) (lf 1777849)) (lf 138553498820732)) (node (node (lf 2214830097) (lf 860278799299035172) (lf 2214830097) (lf 2214830097)) (node (lf 129206509478091) (lf 6789167512429386874900) (lf 129206509478091) (lf 129206509478091)) (lf 3490073) (lf 981883680853491736)) (node (node (lf 33538124898317) (lf 1099000917242314812) (lf 33538124898317) (lf 33538124898317)) (node (lf 135804250415315) (lf 7305712384087305895972) (lf 135804250415315) (lf 135804250415315)) (lf 3490139) (lf 7896125283639350624284))))))
set_option maxRecDepth 524288 in
private def p18903 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35aa2ffc3511ad906960c881a4868b0cbc1a24213866a084a0f3c19503cd07ae0ca81ea83d306540f445d5830e3502152c3330549071e0c981c6838b064c0e24215866a08521bdc34906f5084619a8210835706440d541a78322069a0d6c191035908be0cb822e86830cbc1a0433f865e0cfa19ec32f06790d7e1a3835e86c70d1c1b143cf86960f3a212c4670849174e2ea85d28b7b17542de45b38baa16ca2c0c5d50b010576302815c8b0b18142c245c78c0a17fa2b7c6050add15fe302857e8b2b171c2ca45698b8e15a2004c6030011159e30185668b5f185c2d745a78c2e169a066c623019917b631185ec8c1318ac31445f98c5617e22e0c62b0b81156e316855a8bef18b42fb45f18c5a17c22f2c62d0bc916fe31685be8c0f185430e45c58c2a17122f0c6210bc1159631085648bcf189c2f344878c4a121a2a9c6250aa517a631285e88a8718c42a145898c5e150a243c607090d161e30584868ae31824243415d8b1205722adc58702b903362b880cc8013156c00445598ab200222aac5550011154e2a9800886630ebc1c742dd86620b7216fc33105bd108e233842287f311a41fc43fb88d20fea1dac46b07690df61a4837c9b6f06746df4daf866e36da1abc34d06ad36960cd8da49b570d346d54dad833a36ba6cfc3371b3d36a61a98da89aeb13546ba4d5b8932356a6b3c3311acd01261a38048843b0cec10e41af833206ba0f7c19d03dd07ce0ce81f283e306740f84355869a0d521c8c35107210e2e1a8838a87130d441c443b988e60ee21dbc473076d0ef623983bc856f0ce415b42bb86720aea15ec33905790f561a983d485eb0cdc17a42ef866e0bba176c33705d907460cd81d083eb06740fa4d3d833a34f211dc19f047508fe0cf823e87bb0d4c1ee43d786a60f5a0e5c19b03950dae1a7836a882311c4208440f88e2103a206c47108190ad619c82b485730ce415c4243833e090a11ec19f047909060cf824083ef06740fb4369869e0da21b2c34f06c90d9e1a78366871b0d441c6438f86a20e3a1edc35307b510262388408881711c4205447988da11e221cc46f087110d62378434886f11bc21b412786a2049a23bc46d08ed11ee236847a86db0d3c1b64da386a6368a6c9c19d1b25124e2498dac836706640d945dd88e217726a9c3391aa535260cd8d489b8700f42eb4dc1829601e22bdc6230af52dde5bb8c6a8b37188c2cd45b98c4616e2633cc6718d536fe10c808503e50db602d836c9777004c0d848cb8036073a416c82d07c20fbc5dd482d9a260fa45de478791961e1c3ae82c910591e1e169878691971e4c46582cb106d0f661a983d896ef31a41f78b7698cf319c1f48b769b7b06640d8800b03a136ee0c082fd023e04ea6dcc1250a120f2c2114db78a220bba1abc03906ad36d610b81f09b672f0c68e83e31a2d36c62a2853087b3135406f83d89b5f0d4425684949b5b006c0e842f1866e0bc21acc3a906b136ae01f83589b5303541ed4da78026006c0374da5809e07426d1c46f08e20f52116c197045936861a980d507b1367e28882f09b3b0d4c1ec47878f0e0b1c3c94d9b8d22196c16986ec9b3300d403a41cd833607326cbc0a104290bce19b82f29b2b04a40a84d93895a02340fa4d9195ea2cd60ca807d03d52bfe57f811502222be257fcb35021e2bfa6c7c4a5032a01f46c481eb15eb16742b041b3807e06ca2bbc6030aed2bb601f81b095d72bac1f883e715d92bae57583e915e93636074813a9b1715441a04d7983320a4c6bc4d8980fa35726c3c4970a4e12da6c2c499094a065403e8d5b03d2360e2ce858a9b03142c2a74d7f89f2153a6bec21d010e02c41c645b58c4a16d26bdc199050e35e601d81b298af02ac0604bdf98ae07640eb8bde98af315c0ea8c069aef35dc24d84991a4535de6178497186135d606f83dc9ae70a9c69f45a98c5a16a26b8c16502ee0302285c50d0a1612520e7c19b039d34fe0cd8d3e9adf343c6b58cfe9adb12a41c68389003e144c24a4d6b873a2d1a1ddc47301620eea6b4cd0f074a2d1a6b3c509024a0b720aac3370a32153a0a9c15302be05521b0c2d305962332024c49f00920d826b2c1a900db01b42c6c58d0abf189c2af4d638a22153a6b0c60f0b1d357e29283a5096d357601483a3016a025a6adc191006208240d64d59894612d26abc19104d207e40d64d55894a080c25a460f8c42183a6a9c4f302160ae26a8c2091669353e010800d06ad353624d826d03591776279810b081903de2ee86250ac103c627a854e80f303dc00780f080ef01e4005807688fb11b423e4d4b89ee153a068c35101a13526156805703a10346256808d0719033e06880cf02f5325e0cf827f192d166623983ba8abb15742cc45d98c0617626a3c6250bb9178e30b85e28baf0d341ac459d8c4a16722abc5570bad35161a683568b6f12dc2ee86250c19165e3138596836306640d8459f8b6e18842cf41b5833206d22b6c6170ad9350e0c4814e8207041c08180269a83028405d43a78962024c1d34d3f80b607421a1c32f068534f6042821903ed325e06984cb047d049e093812b071d06a60c881a89927325c6498d3d184a092464d4c97992e097c123825b180534f6126826317f5324e6498c97992e094c1348bf8992f30541278c96992730146498257197534ee1e283bf0e7d) (ReplayFast.packedGroup 6 0x1172729c46d08e2107a728cd97140d393e4da836d14313936236846f0882244a725c4cb01a609fc1204e3788da059c0b7846f1b8638da315c2030c55392623784731c8f023425683909c8b0ea47204e438a5e1182720c46f08e60e2c00685d69c7f11c42378d7481e7034c0794e3d899613826e8c0a51ba138ee23684710f651d06236847308e21d044824dcb9b9614a271cc2a705ad365e238846f1b2d368e2648da29c6f053422f4d9781aa0f5a6bac3531ae92bde01b81b095d70a346a0478d862a0c243c6452b8aa214142954ae180b60daa54ec15f1b2d162616c81f485bb16242e082dc94d707ec54e4a69807200fc1e48355072629a45358a8907c62bac57983a915ee2b84104849914e2356c13084ff156d29c6251892894d70fa4534c355072600e401f803d0016298453a849b14e20ea45368a7314d608242518e371c520ec41d9836914d138de6a3860d096929c601e803914ea0f945384e3584d208140d64e33895a0e3a718c217039d38be1d180b5013938b603f839d012d38ae275841e9723095c5c84e2980fe128c7144b35894a080c59a4597854e07422aac5970aa938a61ce837a81bb13cc06e45b780fe128c1ce85b706f5389e018802d14ad3776065824f045e06b42da858a90c315dc0e984ff13b5161e0c08ddc838315dc0c98337067607040df85870aa6128403d81f68f8f0cdc430886305fa1f1a709c007045d3846437885790ae06e440748ab82620c923eec337067222ac45682fd0fb9380619b8339099609f411e427b866e0ce413d8dea9373129425a41e58382079424344b3894a12ca4dbc209035118ae252862a834f24a40d349b3801635124d8c07d00fe26fc4bf8a02935f032c2a949ad866e0ce44d4c0d3048520867008820934f08ec00b81ca934b0cdc19c8a131c22273a4d1c07d012d25fe19b833b128712b404681f68aef250c2bb495b8016175a253c4a706f516362c681a8801300242c947399a7624041e0873892870ce419d81cc8aef15dc4d4491780a201d22bbc9170aee370c4ad49179362384c4bf8917048a0e4c4db89430932268c6ad89298b1e183c25a45778aee26e41f889a7136515de4d28e1312fe00cc48b8245135a269c4d989a906ae24a42c98577135e03aa712c05106d526ae04184a706f9269e4d385930ace26c44d589a89c4701fc6ae4e2180fe026a4d3c9b11c2625fc0198917048a06b424c89b6925324a4709897f122e09144d88df703b213f44d34e09884e1172702c5910c0e13624d8ce131c1225fa4d7c135128526b64d684fb136126b60888e05125126ae71083a9128626dc4d689ab06ae01fc6ae8928934b032406389af1c3e2692710c3551351387e19b83391c3b037c26a82429c1700f46a249a3894a382c4d14e1b8c1e12ca70ccdfd012d16ce21384628a8716cc2a14e1783de00340d84e15807606c2709caed13513846265823c9c1f0bf44594e0d80fa026a705c3370676128425181f7011a26aa703c2db094a2cd26fec5650b1d1f960a681330fbf1f843ef82ff0fc937ee1fe836a922f37ec4d289171bf937ee703897f067237ec6fec3391bfa381c4bf885f1c1326dc10489429c0f06cc4d44e0586ae26a26fec33905ae37f470089a69c0713246d44e019c020b1c16587789c031d5c16488229bff0ce416b4dfd922e269419c8dfd12fe37ee1248dfa9bfb245c4d283391bfa26e41268dfa9bfb245c4d283391af2256c1258dfb85ae269a48bc337067208f411d8deb0996003c4ad81b5137209b44bf43d386d20f4a3a0c7410786245a1e9c3d30821133e26984ce9bf32e6c668826d181937de01981a49beb021c1d54d7d9afa0d126f9c11f0a0e0b7223cc18b08f137c60c6847c8467139c08082a48207040c0138233057117de55a8111173d0376085841081b3037406c817a8bdf04a418e814c8bd70fcc2f585ef0bee160421181590231173e19b812902f5169e05883bc8b4b00f4079420d83c20bec10685a50b4e16a42e782130a7e0d0a6cfc1291b3d363609084411b19071e02281c69bdf019408e4ded895607d26f5c0d3047537a6085840e8b7b16f42a1443586a60d4421a4de7819e03ca6f2c0350096009a6f1c0390bad378601a80f29bbf115423d4ddd868604f46edc5850ba108de0e48237004d0b7e08f830905bd37660bd82b10439375e04d8dd5896e374e2b48612899f133c2a74dd18976084a6e7c50f089a14da6dac3151b690b7e28382de9b9b1544295c3430a56372e30485ca9b9311546b54dc78a120de42124341868215fc08e4dc582060aea6dfc51b08712c961048b248b072c9c1048c908173160c05c404f809e073a0abc15705bd36e607e811c9b6b15441a14db380ce02ea6cbc16b0181363e09084430a0a10926b0c2091ab6358425b415b8316115c23d411782b6045a6c5c12d0a3610da6c4c0e50275361608c85810c0135f62b785d09adb11646b44d6b831a11ea6b4c18b08f515fe2bf85d09abf0f2c2114d57897608522c1c56d0b0535360c5847c9a8300ec0da404b809601340bd482d814602ea318c0df09aa0902317c3511af918b64168db28c57125c6af46299ad23432313c4671b7118961018d8e8c4714342a74621833636d21acc35106b1187619a8d96865f0cbc6c546178412361230ac2031b11182e0198d4c8c0b126c6ab4603872e)) (q (ReplayFast.packedGroup 6 0x1abc0134ed586ca0dac02a8598871312a41c44631821624642ee8e8b0c61002600481a49d27143c7494e9d89e23a721e9c4ef07a526de24c89b69d2313cc7484d9f8642367a769c20317913a862398d7e9bb30cec6ec4d6f85a62202682cc6903a630b258fcd6f0c07180c58f4c8f998a32fc1d18b3096bf08245f44b45801e005c03a45af94ee16ba592cb25191e2d7c0fd8c3e96172d1459081fd16152c160ed859b0b9929de5828a76963f2d3c1cc8d04960b082c1008207160929de53b8b0903fa2c7a53bc20914ed2bd675085dc8a6b137c29a457f823a15fc19e41ab83562bd2766cecd17d9323e5928c8e9da3315455281d518093b3e20b884e9d9b2fa41018b06964b3b340fe8b249d9b2c3c1018bf098bb08145944bf591020b1c439478b85a60b1c3c5482f8ebe20e4164882e95272a4c6098bf5150d2a4e62e8bf503a62a4a62ecab503aa31725fac1d903ae2f9a5f6cc13167207ec63e4a6b841229aa53bc20304162faa528ca7714a129ae0ea8a6a835706ac5fa8203162129de101820914ed2d16101820917d9180e30183a316892bd66488b6103f631123f9c61515ea07a23f5c7eb0fe53b2e034811c894f03946dd40838106129a69ac3e307da34d25e8c3ef07d60f845e84ebd95a22b5c66fc3ef14cd337666e8cdf07de2e8a2d1cebd0b453b1e7638b969d930a7c153829c9d8f331c1f48cc098db31740fe8c4898b7299c56b83e9159d30ae6158b6907d230c2036c1d500d91636022858c98b32ac460781d518b5241648284170f45102620d840896830bf45a04b1595c630f40ea8c6c951f2a3c58a4be391c20b4c3cd4a8f97c62a3c5414be383ae07645f14b1598b230340ea8aac951f074c5474a5194a207f45264a6b83fa2c522c1ca5f14d62a1a0d5c1fd0b0501b60228499005a01b40d54ec38946358275fc4bf09b1135626a8ebe9bab00cc5334295852a14bc14d48d7894a080c03e8dd5012d1fce46b87f2952b2a540fe8a7a91af235c18288889683047c2c345af968232040fd8c2281b303641eb42a5830a1982108c2a50b5e08423f5cec30fd60bec3eb4ec589be1402761c31105fa21ea760c16102e203026c4c455075d16ee1bc8b588607111c6c4430186020c0c3fa45af8b5e16ea75fc0df07b539c6226853082bf057c23d47339ce21cca61aca8506e230d275ec567012d1ec63d187b1077e1eb23f4c2ff0fd10cce23483329d7702ac1dc4d65805a359275cc13500013ade67c8d0a91a303f407d88d09d6b0be4186830f0fd93ace02a83689d6302240bd4d399a72098c62248f591ea23c41df88e69d43042c75082bc9d5f11646b54eab9d5615e2756c01506d10136026810c9b1b0c346c64eab8242156a441c88311020de4443415981ca061418a8447065e17342e8857b0b0a0562754c16108191ae61a9834f01ba1ae2083c2b9056e041c0e74ea7883a2462752c129063a08c417847718336067c15b415982b2046a204c4150ee10426206840902120da2751c353069e1022750c19f06a6135424a4e9f8c92192c24a46bf8d7a1afc24a4e9d846a0ae274dc05905790416207810508110d0607e83409d33224444e83bf11310cce28383329d2f0b840f84c0187860f1444a4b9182160af2080c10107f116f65c88c4116de096460043338666139c2de8232820b04141ed4e9582d20af25c7c57f0cbd2dae5c78b6a9d27113421b4e9182160aea70dce1b0b1d3a3e2fc85ca800300c40008dfd035130e6170829a82b3056409d4bff80ae07421a0c18506812dae61c8b6b04b22ffa318c631057929fe6168c2906ea29fa746c12d05e93a2e02d81ce88070164201836a9d13003400a80749d0f0b3c4084e85902e204c1ae8818813b0d741fd409981ce046a000c09d0002026243ec7d905fa21f2741c811103e0bfc4074e81913621e417f88809cff06240a64833907e0c1c4194e4d80a20da2717c01503e51636016858c834f12640d34ddd89863772538c39714e108de0cf82369bff00a4717462f867618ba4dbc031136d358e19b8d6285170a2c6ff4e078402381a6e3c1251b8d07a610181e8888b11147264df3861237ca6dac1811b69182e0c8860a9cfb02ac1de4e7b9cf639f437482fd0ced39f617f83150cd939ee37086f5061219ba73cc327065a39de09482f483d301f425281e89ceb109c1c74de980a2366248cc4f31bd124262278d688e8724243a183c3123139ce1308265151133e6568837119f134ee0b48161029d0f4e00b810507a5243e02a817a8e7b34ec39e83c3121d39c647a83c311cd1ede486841b0f6d02a60c480a902f5329616a81cc979312944944a999532296c572861715052e465c8825504da32a25c8cb9117992e3e5c7825704aa2f225c7cb8f04da32922c6c1d50b1a01aa3f0c4cf0481197e0c2811a8cbb197432f849481d31f8407480e50ef11f863a680e70fc139be0c48c569ccf0f8c1f78e67142939b6260822c9cd709b412c89829cd3290c1d18a2c9ccf368c5034e65851e06ba731ce631306099c4e64e6384aa09444c54e61801e351272fc21705e539560a684608b1311c42398e54845f16d40cb8487045e12842c44e5d9cba092412d89cc9cbb276412789ca9cb7007400680ee9cb3091403c4e5782960a0c03c4e43829611b42378e429cab26041b689909c6f11b42378e370a5e) (ReplayFast.packedGroup 6 0x64c26080c7090e154c0e18e6c8a1309b412b89751bd62742261c4cf0485086e10d81ce8973126c71a449d89460e5c25b44658aa204842218586884b07bc0428eb0879b10a41ea41bd893206f21cfc4890482041a16ec4d501b90a2e1d0839f169d032e06584c283f32c4c0fc8b2884ef082c5834225844a226c17f8878844b0c4c17d88de834306843ab8ca304aa2f0a0dfcd0b07462d2a0dec2091b7d06ee0ce8542834b13b415c40c99616322461781fb169d0026190898d067210941e681a5128e26c401881bd12d200244e789a504da032442f40098aee0ce412a81bb0012217a0dec321131a251c01889b1079a06942128577066e0ce46f589cf0376002442f82570492284c14589da8013064c1148225037206fc350800883770ce419d8853044a21520d2c947048a0c844c681a51ab6283a0d2c33b034a273c190898d066e163c30781bb018e25a40de89bf03e2283c25082dd093212d20dec339037a06944e78425064226342bb82db13de0a0c4ed81e583a620320ddc58b0642263401889b1067206f4352833b10aa15dc0c98553037620320dec1a5139e09142128321131a15dc19d82290546276c0f289ef05060a144b48947142600cc4d8860b0b1606f434e822b837219ea0dec57703260cec2a981bf037a20220f2c425045608a4190898d066e0cec16d89bf1b2607c45018a0f128e12841a482dd0932356c0188d610b16165417f81c110b106961228425064226342bb8193066e0ce419d8e1d128e2814018834b08ca25a41398277135a09fc4ed89ef097a122450981d303e2126c0d289bf0b16164430384b9093a079442c44b9848a0ce4438849d85fe1362232c339048a03244068339066e3874502832108ca2632064c339066e38745028321131a0324232c86107c62822064c339066e3874502834b064226342bb8947006226c40648193067606942c58553037e2022212c4250aee0cdc19d83cd10ad109619b833910de0f364a38321131a0824507432182ee059419d84b304410bce017813301350b7619b8d9314060e744a340cf819e37820cac4a5096d030e50680c315da267207fc19500fa154a066c47108e60d92061ca0d08e6030c49d8ee31c9a28640668a2d144611b423983b311390336061893b12aa00c47718de3072600e42398e4d14320d1c0c8846d08de0ddc72489c5148628b403e8499094a2f246ad89b90c1a18442ce856703d6025c04d80b3023e1d040398743008614242a984251c7e089c07f83cd019a17ea091c3b306de0fdc47f40c392aa030c522849b0642288c0918ee3006206a42c985671c92271452186151459048e72489c500fa3aac24d82f300623b8c0c8891f08e2119423981d5136a0db450c83471dce1cfc1c98ee9012e290c5168561094a235c76986250fe6048c24385270a4614846ad82270972127416e473f9c92271423784730716290c00a81cf041e1fcc51643218186291424d895508e211cc19081d5136a0db450c805d12aa05e4236816708e63b9c51680c107661cfa190c07f06920bcc0188ee3032206a42c58593141a154c2b38e3f12f23b9c04b83931b85030e06182f388e211cc02280471c9d030e4aa8e6912aa151c0b78321144639244e2807d141a368c51a834b1dd2030c71f80cb05e625e2190c955069201fc5068ee91c7e3baa179c9d5007a392c265827f01ea0bcc19084e09dd300c477181910ab215947744eeb9c1625e2774c0971dcf02d45164ee5852201e2771ca430412255271fc0c9018e38fa755c4c1097e38fe4ea8e3f146917e621f86268be717e42f9411b9d56046a770c44d08ed3b7e6a28edd80160da26f6cded07793b6e096851b05e11326169884e898b272426484c51d5305cc2064e9389d6153a719c4eb021137de23e84eb1d51101e20384949bdf13ac2064ded82e2104221cc16b087136fe5388d5a922f04b46df415f889a057c74945138a26145c24a44ef89de125201bc037122d179e2f385de9b67052c13b80788247167404081eb0246154a261c4c304591ce639c88fa9b330ce4276854e9b07023471949e980b60da23abc9e904da095c5c647178e2e01943ab4d7d8ef6018c3954d579b0606b25fec73b00c61e92382c06900ce1c12523c2e71bd927a65b4825917f908f6267823c899b1efc031874e81c71344266854e80d701ac0718df693cf0a040d747358f361cd403188409393131c262854e8a23144417a49c7830e0f0c6d949c1814a355a4bfc9e913ce05ea4bdc4e90929257e1ad83fa8177061c05d40f79c5a03dc71440bb9afa02ea35fc1831bdd143629e8344870f0e1c1dc44b395ee030204ace6f012a049e22d8357075d02560558e7d1cde01441a7859908e63abc0598e25012a366409384eb01e2188c6c0850f080f007c1c74127831212cc203814f024e14c2259ce7f0a66049e2868126880f14b40a1854f080e05ea04acaf71bc6147c098854912fe263435f85310a66052c1918947012a27044e4895f138e0e8c136820910cd02564a3803103f601f404a85690ace184c2c9897b1aee12ca4bdc97b0c16291a35fc97f02e6153427d84db081a3b6c1c286be9db72d141ed46bf928e1afc10481fb138d3b66275840e9daf12241ed801706d1150e0cd821c88f3115c23c436780aa0d9a235c1870685085623583350976150c10a46ad8d5a))) (q (q (ReplayFast.packedGroup 6 0x4c32586b90cfa1ad403a86af00d2040205cc34f06a60374009801b00ea2eec73e80710042122c1a6821f03e6232c05c835117be1a321a8c34d03ee2f7c22441f780e20d341a78cbc82bf0194554410186ba2aa205cca951569024e273810080e3024c038848f09160d3c5dd86470cc61f1c0af865d0cb60d7405c81d700ce076431985bb17c102e6049848b00e2123c33187c70cba057c32d835d0026006c03a834d069e2b22049c65700e301c434682d3017101c60498071074e1f1c1a880210916087c0fb80b905a61a1c224867f0bf2078433e409381720b4c34c40718442006c0098071069e1d5c04982c905a6366c36986350d1a0f0c1ae806515b1160e52885828bf30d341a78c8286a302e416482d30d0a02e416782d30d020d4405c82d305b21bac2fc4351869e0d4c06e80b905a60d4448b80b30d220ec434a86931b4e1a34224806507962b6a348c0b9059e0b4c16c86910bf21a02348c7570d211bae10f86348dc713b415d411b88ce039408d45f991961a1c11885fc8be7348c683839d16a1167e08085f30bf108b62cf822c82030f2c08046d3869e0d4c34980dd0d09085627381b904291aae18a84648d4b1a9420b84150cad1a9620987db091e122c32e841b0df51a8628285510a5119c6047858680e7087c039465582de153a31ec209183d17f615f82b789da0ada2f1c12905d916ee10f88ca89271a9435044498d260d7434841b5869a0d3c75b81b5069a2b44346849319860764224449385aa1a341a6849318d20754224cbbb185906d61a686d3036a30b434681a30d5d06d600981b4886b151428043a7869e0d4475d4177882618b205cc5bb01721baa0afc34f06a20eda049c21f012505460bb8150827b0abc0e840b9869a0d4458f40938eae1bb431e835106a616ec37583c101721b8c48b86ef06f2024c1a88b5881731bcc31e87570dda16ec37583c10172057c37b40b981721bcc31e87570dda16ec37583c11ad219c4048844916b902e6379863d0eae1bb42dd86eb027a1bdc32a80b8827b18f437583c102bd02e621d87570dda0f0405183a70ce2024405c813c874f10ec3ab86ed078210d437783791b8e17f42f183a70d5504f6048813c8fb713ac751409381261aaa2ddc34d06a20eaa0afc6eb0c7a0d446b6815f0ce21bbc04885ba886b113c21a47c789d610747514655830619523abc34f06a202c41dc4743869e0d441dc4435825610d23a0c23103491cfe27681068e0713441ea46d798720a7a352c31503811a860e08eb51c1d1a7634e826902a11a7634e8b7104a62d8a34ec25104d6300a33dc54f085e07922fdc4eb1c4906863ab81a0858b0b3c162882a8a8713cc57a40df8642037c2ee44db89b61252291c31711b1142666083e1198d12e65e183eb177d121e03f8096885b115423b41eb85b6384c0f540ab815616621bec41d1be10d661ac837d0e2a01a4381437d80ce01943aa435990261c84031876c864313cc5c841a1834230c213dc42709a904be216812e84570e8c0e18c9e8453023425681f283cb038c1ed41c387260d520d9c42707b505de12b826904da2e2a0a8c15104aa099c64d41519766093c5c9413d823e0c2409e409b92a228ec0a889c300fa0c844cc8209045200c40bb85930ace026c1d18a2882ef0c844cc8a3b0aee05cc0bb816502da06cc4db8a3f03a613f44bf415194760c844cc8209006212640f2822902a227e40e183370676250c50f832700fe0e7428f8dd6845305444fc81c3066e22aa0d9c1b31ab5079619b833b094a128c4e18943143d06ce0e18337067214220a8c16502da0bdc0a88975029a06cc09989508367070c0d987dd0aee0cec3ed81b90f7506ce0d9815112ea099c12889991c0227420e0c7df1d6a0c043f341b382a225d451f826b0366152417b8532836705444ba82f703860cdc0b2816d0fca25420a8c1c3001205440d9899882a30cdc0e183391bd62744004803d0382370c1c9815114720d6451d8951143e1264018837c82a310ec19b81c3067237ac4e8824f05ee05940b681e502a21f1a0e0ca3f09360cdc0e183391bd62744260824f05ee152419d8a3b0a66254429388b3006212e429086d7115e2294114858b0b2a07044e141c38386274470f8a31045628e4243897504fe09ea243c22b1472070c4e88e1f07ce28c213dc3e5147d08ae0e189d10a9a08ac13d89f904de140213dc951147608ac51f81c313a2387c51882450012149c24b83e912ea00f413d89991b860d641c98ec3143d08ae0e189d1048a002419b8339099638044a882431332003c1ac8a3b0456287a0e1c1c3064226620e1c245066e0cec0e189c3128628ec50f8951045706f451441c3838627e40f28577066e0ce419d82db1c2107961038a3a838715dc0b9817702ca05b4291899903860a0c4bf82a303a628ec243820912a1070e51d89510a4626644ba8033048a15dc19b833b1ab6082424c858b0456270c4a181f103de287c250807b069207940e18285147d08ae2918999048a25446ad858b0b6a12641048975018e00cc2bb807d0c2e12940f28285147e070c1158e6c83cb26642bb817302ee05940b6833912fe0a8c0f245238a9a0a3c14085008a43381c127859d0b16356a1bec07f0416128c1278d5b1ac2162c2c98d470ace0df404d84210612380c6ee8a30890f0ce440641c38b6a) (ReplayFast.packedGroup 6 0x1cf439c433f8146271a181c2d50e810c0626883cc85f310746fb42a582fa0c0a106c3ef1a69077617c830082af06046c6407382ae06640ce807302b605fe1aa80c8823f0064008807480e7055c0c4811f0046007c0cf819b0dfe1bc40bf85cd0b92166c2d4820d0dfa37444e081e103721b9c36f8073063a151436a82bd059a068c760805d03b9083600c801100ea315a0bfc02305ee154415241578026124424680110d7a056c48486b10bae101c58f411f803e047c2278eaf02ae078435e4157889e3abc0cf8d9f0dcd047e00f820f0442067c6cf802306463abc04a86d500460bdc00f86e70de21bf41668dd10b5616a42e085c9054a0cf429d81568047008c28a817e804705fc00f811f004635b40cf819d1b5e1b9c0f0820c82ff047c0bf802285df372435e422b84562caa106c199033a29dc177417f9ada1af205bc063016d047e08f866f02fe047c28a866682ff067c0ce80231b5e122a08fc013067e008c248848d0022047c6e4820d0d6211946b585d7089a101c35d80ab02fe1aca106c023033e06746d7819914ee0e3400f819d03c20c14640417f86f2336208fc17f033e06740118daf0c6e047c31d417f8a0e067c0ce80231b5e06640bf85af0d4d05fe2dd85870a0e08340908467003e05fc05083350b46156c0ae859f0b9216c42e186a308d60cf46b3853f054618722d1c19f0336179435183210b4516ee19f85bb0bc5179607d86488bc7008c0cf819d1b5e373c37245bb8b0e083419f80231b9e1aea2d1c6b701fa1922106c17f003e02840cc819d011e29dc106459f803e028419a819f0336156c2e485fd0679161e0cf819d004636bc370811f0d51141e28382fd060a1aa2283c19f033a008c6d7848b0dc111960cf819d004636bc24586a8867f1af40cf819d004636bc19f838d8dc2122c28a433f823e19d2177c199033a31745fb411f8332067418285ae8047047c1778023033e06741898319071a178c33742ef8046067c0ce86f5023e0bec18886e90bc619da08fc5150047113c01182ef067e04c473d86c10d521a9c35e85511b6a0604283811f1ad617442e5843b089616142e386090a5204ec35d83e908450cfe011866702b61af2011c33f00460ddc22786b10d7602ac1bc86b2889f007c1078220867f1aa401182ef0d821a9c358855105fe0cfc1ca8399072e2d0467986bd089e199a19fcce9073a2cf2011c6bd067e0bbc35486c10cce1a9c17f819f0336007c33c846503721a8c19086b700261244011848d02b624241ed84070d760f2c672446580261244246819b18c2056c4848406854b0a941a1433f8d7a1b0417781311cf6007c107819f03321aa435385511b6a141c2e885c90b9616142df86091be608846b5843b1b7614a4070825909ae0a7434f42ef8d82067c0ce82ed0252199c17783150d510bbe00f833f05de06e433c433f8b0e1a8a177c19b03322f740cf8c51033a312c176812905de140c01082d90d5219e435d8667058e110c0c08465067e14ac01882570936355c59a4587833e066c0ce82ef05da151474a4515833206742d7451183ae2f9216fc2d500df067c0cd82b6803f01bc00f869680df0b7c10f801f0c86007c03786bd0cc2018c224448f8a220c92037c2df043e01ba039c19f033a39da00fc2df003e01ca245c48b0cce0bf4353448b85f60c443364449833206742c1438d8d521bd418386e08377112c1c8401f8376007c246819b033a004410e816308f6112c1c88d45075501be00c801100dd01ce16f81bb00e6123400f838d0022175c58f43b582e208721d3c2ff08d501ce16f821f05be1be432080190332067400880730d1e1ac40338582837702c40dd435389ce167a16fc2df0d3606640ce80110bae032216fc2df0d9a00446a28d8885bf112436783b50cd60cac010869b0d8e0d4c2a886cb0242110c3388639091612440118199033a0f6c6da82df0a5617442e58203041216143048bf302760fa41d3448b8d8e0614326444982b61b3216fc3530d8e154423286cb00421b1416f86cc876b06741a9869b033216ba1a9c69b0d8e0bec189830b0d8a1b3c1a986c2874f110c3504021825a00821a9c19f033a0c7c6d742df8726060417e83430b9216fc2e88585023e02cc6e486cf0a0e0b7c1a985871b9a36ec10181e900fa00bc2d143539b92111c3674351802636021a7c35d0bca17c41da854101390d361fe8ae0822f060c08b80b6867f15446e5833e83ef040475b41f3861e200a0dac0130a2a146424a410182022b241b78acc82030dcc1ba8cf481bb0f8468a40b987d60f7c68b40718882111c48e4025861222f2010c19f033a146c17a401b9812302c1d98c0c8027008400d801300ea1a940da8071069a13fc553402181720374080802103ee01c41a68371197d008600d81d1043e01c401280210916004c34686dd0d9206e45dd86ad03e6057e6368bda82031a9402e810081bb037432384490cad02e605c80130d4a006c03a810189fe06d206ec0dd0c7e018c34640dd80d2019431a40b98172040437188cb0eae369c1a7835301ba057c1d3835100d211260338632874f0e9c32b41019b4e0d3c1a980dd00e2123c24581710e86057c1d3865d0c66196c32b806702010e9e1a8806900c618fa1a8c071069a2a9a0afcda700e20d3c32386350d1a11240af40b981720d3c73e80710036)) (q (ReplayFast.packedGroup 6 0x142c0d78e628a170db412c824702f205d40b3816f0a1627b46d189e50a2b13ec289c3e312fd142e1b689e701c2088c285436d8446091c1b6839512ca279c285c4fd073512564f68d7b13410e5603880c3029639621b6c24713b2259c1b684951af6262a1b6c24709fa2762123c24705df09140d74247872a0bbc27d82470a150bbe1ca824705de0b3416880710186390c27d895313f628f4105876a848f01c406183951b460bbc15f817508e2152c23985130a5614542a1825b048e390c4fb82bb07ee0db44f94543872a368c28982ef0a561454130847108e615fc1b6897307ee25b2295c47303ae074c4cb892707ee39344c8451385de0b3416884710f2d0e56122855b072a034c6f085128a2b265c1fb85888a27156c1ca80d305de091403880c30a26268412f898b029603d401e898e8a27098c0ec893e85df091403880c305de156c28989a104be37044c5451385de156c1ca80d3048a098c12d89ff00e2030c0a580f5099700f450a43958a2614544eb42ef89f601c406182bf048a05d42a583950572132c17780e10a5614bc27042ef8a8601c40618da308e20bbc4cd899712b2162472183f71316267c4a0820b10310bbe2388473057e152c0ba839505760db415c84cb048a096c27080710186368c12284710a5e14ac4fd89f313ee0fdc1778078872b150c6d1847108e6091c2bf836d1b4a0e544bb897312da248c1fb81150ec10e562a182470afe369415f8da308e209844cd89970b120e541fb87608aff257413089808a870afc12280710186150c295855b0a5e15fc13082491c7a258a2bfc2bf0a8614ac03880c30ab614bc1228959049638f44c1455b8ab6268413289588ab70984131897c8a870afc2a58175036e0aec1238e0b131e098c50a4247857e01c40618c971c8639744c18247131514fe05a87008a6b16d4065452b8a5614d44b2825b12cd14d6130826713b114ae4c3895904ba262a151c2a30195145613189828a27093412489a0887b05e40ba816702de10f2285c99b04c225da076c03501d9125624a89ff049e275a283c37306de24d2277c939125624dc26dc3f70091125612b8269139911162378471073635d41d08972887f12543fd443d92fe24e4087897687bf35e44c343a589fa0e544b2811512450e560888113125d01c61d28071072a10ec2a38537087a0f9c1ef84fb1dca25da21ec3a51b46281c1d28da300e20e5421e8547087614dc7728972887b0e941ca8da306ae24dc513894f02f211b40b38135016a030438943a580e210ec2a3853080e30e54236846f00e20e9421f8806874b11bc236807110090e561d283950876382c1d743a58876059c0b7814e872b10f41ca846d08de0e94489443d887a10ec1ca854708da2264478844511860c8c29a444588da1eb40c2847112220c2c07343a5887e24521d0ca3704da265a1cdc39b12fa256412b8962873739ac4eb825513410e561d283a107360e544a643a1943a0e844a543a59c8228441d28948887b11b42378445100210f4402444d889a35aa262c46b0a0112563f487ee89231e343a582ff0e99123620d87ac88d7137403744678a863a2c48c445184da2e22224c4eb0a01110e2cc83b702c611f420e836a8043008433c440782da05940a7412b88a604ac6a143dd8ee6105c44f405980b2243a17acc2504b22fea013c0af004d0bbe6b6884e85bf11bc22880f11b62153a11bce8b077627a2119c0210d11039e07382cf082e03f45c7833c8027004c26d419f8026101a0c0c0130a25057e00984ee82af004c4bd413b80263712081c0130205047e009823681ef004c6f240738026142a013c013004d01be0098494805f134421483dc8043007c107822102be0044248848d00420b2c74f4021802201bc08f80b30042057c2bb802305ee007c354807302ae199c0c0833d0b9a17242dc85a90466270435b86b308e202ac017850f1d2500be0098491091a0bbc203402180460bdc00f831d063e008433386c10d761aa40c08db508861aac29581210ba217242c285c70b5204ec6c789c1005e03da08fc15f0022008c17b801f041e1a7c16182210d5201cc19286670042060435d833d023e17420afc011033e066c351815f098a0ada0afc01105be1a8a0abc02300e60caa08fc58502ad01be00f81b900221a8c08f84c500dd047e008819b033e007c0dc86a3056e004400f81b905aa1a8a008c011098a01bc00f819b033a141c23581a318da06e436840199606080c5ec4011803e083c1108019002206e408f841305be37c436f411f8332067427f81aa802300440cc819b033a2f645f38203160500660088199033600645ed806f08ce057c16986508033007c00881b90032047c233865105a611aa08fc01f041e067c0cd819d05e9006600f81b9041e0884008819f0336006415a811f1d81006600f8199033a119c36c865103c20b4c5f440118032004428a8075089114560cd819d03aa29ac62781fb1635131600f820f098a0882283c5070ca20b44368450785960b0c32744c580e6008c0cf819b05ae0c9419684ed057a05d46b1448b830a15fa235c199033a3b3217ac2b5020e05a42a282f482bf007c0cc819b033a06e4163815e88cf007c0cc819b033a1b6c32981b90596057a232c16d0ca90fae0c38344874f15441d340dd87d603721e6c2f70d390e3623884c486f3) (q (ReplayFast.packedGroup 6 0x14b4076454780a6074212ccc1517f209645b2454381da13bc0e8453f855e03b2295c799082e23da28ace2b03ca18b2289c4c314e6044c578450b95fe292c0898a5c8a0f2bfc5294475829211d40c744f18b4e391a1f6c3ef07da3482277c4f100dd136e25480ec821b007408642e585ca0362267c4d30a39132e66d8ab906e2335a25fc02300e612fa264c24f0531130e08a810f17a912fe26f8532873311b45b7437b9832121c03f839906f5127e08680d8893732ec1368b94892b055c098448798320ecc60b447384ca3092238cd91134511be0c08390888b1114393446d84c20994620444591220f0c44e443d8062121a1cdc54d0a010d761ae884e81ff268c07f856086bb21141ae884c847f05e411f41fb873610f45ab81fb191910f60fe820916450e462548390886310c42324439837215441638437960a0d12212c91b07861d121efc181086d03360c080cc87730cdc0da80ec874b081c1d0c20516c10e6e5868c3704062fba1cacb6b06de16f21b6c71d0786213217ac3931be23a620a8c15105ea2d9a1afc3850a2e10e41dc43519b5a0eaa151c24d05450bbe02b805301b1022604480d880e301c408a811116c901c653d811314c101660388058847b01c411e429380e219ea0f2c07103c909fe0388de684a701c46a5425180e21092127c0710985033e03880ce848f01c43f040e380e2038a0f1c071139107160388d98815301c4054417b80e2358a0bcc071099d05d603885ce81ef01c407b416f80e23762025c0710095059e038862282ab01c46bf413180e20d42078c07101e103d6038815481db01c42a740d980e205ea066c07101b1030e7678762812f055c280400780e201641b44003800e000c04b4071819a01c203dcd5b00623862038c0711ca6282a038c1e3019a13ec076896b019a282c03880c31b46281c239807b1c9a28041fb8e4313e213f44ee80710186390c2a3847102de03d40e2879704fe137c17887b505fe1e3a07ac46d08e2132447b40ed819a13ec7338a0a819b0d5c03dc07b1262248403d80cd01da01c406180f51c6e24f449a81bd075224ca07ace5302cd01ee729854b00f60afc2808179019a03b403880c301ea38dc1d484fb147a28844a981bd145503d60bc84fb1415033603d80f5124e394c4cd81150262091c066899107ee38ea0b3c07b057e059a098c0f51ca6266c03d82bf02ea0f8c4cb407b826213fc1278a0b145624e407a899b005a03b403880c308de11cc1288953016a094c5108e4907520e2c0d58a3d00f6025c6fe8d5a84a703b40de8a3c84a3254c1d18a3c849f04c40bc824f09fa24fa127c24f07de248a127cd9707c224da123c9971b2e25620f1ca151cce0f84728896a82f305e42368471120905e61b98375019a285a0bac54b1b461402098c0f5130e27740768071018639144ef89eb128a06f44f140f581ea04c42a58e530a01059e2a58500826303d40bc817502ce05bc6d1813113ca078c14984fb0a2625920f1c13101ea05e40ba816702de13ec4bf81c51af20e92098c4fb03c604c46d180f51466091c6bc843c848f03b4238846f0efe0f2c3be41e3826203d414984fb087a25dc49c828f13f6059c0bc816f029a254c0608a2b026614fa098c071018611b40b3816f08de04c408a8d79038a0a3c26f8e54838b03b42368780826335e46d1893707c6248a07acaed035e35ec27f828908e211bc31683d7001e06c2076c2470262279c1b6825301ea0e5422280ed07c22682076c39501da0334129896d04da286a076c2530262091403880c301da370422240ed81ea03b42838131048a01c40618dc1038a03d426d825101da0e841fb8253048e0e6c1ef82ef03c60ecc1af8043008e093a0f1c24700e2030c237847303c609b44ae896f092a165a0f1c25300e2030c237847303c6289424ac01507520e2a1efc253142a09b44b542ef85de25c2127c59709dd078e1298247049e275c2cb89ba838b04c412280710186370407a83a101da094c1cd81c507c625f20e2c131048e0914136849b097e248c0e28e3912b90716023802d0bb616542ae85d903220d1c24f81d50ae207140d484a1041e078c74b8960874303d4128825313420f844cb40f58262093c12280710186274c1ef89770296034c07a803d141503b6098824f048a01c406183a1092a274c4bb80d3029603b224ac3a104a60e5422283e112f90e561ca813087430f7c129825107c60e82177c25305dd0f7e1298a4104da266a177ca2f04da2652098c13104a713f4123413185de093c12282531342275c4ff826712fa034c24a89571bc224fc1ef84cb01ea04c450a8dc314920e4c5178499016a000224ac20512ad0f7e12982ef134227fc133897d049e275c12382450a8e05bc0ea83df13750db627f824684a7091c1b6825309fe27ea129c3e104a50db6177826906da263a1efc2a7039a397c6f5436d84d209ac4ac824f1306034c12285a484a70bbc1288997146e09a44fb42518792368c6cb8444848f091c122825113da094c4ec826904d6261c6a0896484a7091c12889ed05de261c136839512c90946123846f08e2093c4e58d7513ca09444b2816f02f205d40b3851484a3091c0bc817508da11c40b3816f1af227ac4c38945041213ec1ee897e849f091c1b6825304a2093c24a84fd07be259224ac49512f90db6111824506da) (ReplayFast.packedGroup 6 0x87c27f84f9080e37c41938a9d1d8235c47378007081e0afc16a81b9863a06e20bbc35709fe0ccc5a280bd017e0044010821f1be20eac1d78229093e052c15484eb09fa05dc04d82930c5905de0bb80090525127e203832a8553050c1ee809b01b2012c15482d5064e06d473c43339bc60ccc22ec32b00220084203c4f907710cce27f8df1168a0afc0088021043e13e41dc832705060b541998e7d0372042476c817305262c7c44c43339be2393471280ab066637bc1498e09080d0cce0b98d3b01da10ac22e41b990ba227425d88a31112217440e889f10ea21ec2a881b90665122e3b7889701fa1dbc245888088c3073c00a846e87ef0f6431643c7953a350a1d2c763107a0b244184397872e16f445d848b0f010e5e3d8848b11e9012e025849e847313cc0858d530ee201bc74e8239064d0e060e78a9d05dd0d761c080aa8663055c1dc43058046004c2994083872e020a0fcc5af03f207fc1028bf685772c441d28b3e84672c741008b2e83e316ec6198c3d06e62a0a054cabb06de2b02043ca9106de2a32041c3b3078e179c041406d87de30c200dc32d065609bc2ad4011843e07c47608d710466004403681af0362002c006800f0076073c043801b09f613dc27f825307720aec237824f1cde162414c401b810e006c0368aed03620034005803b035e087c0e78233002207c454e8d711d8237c405489e702aa12fc73f818109520786230833081531b8c3c3863a810f006c0368aed0362002c10f81cf046600440f88ec107562c7c18388a71082021c27b84ff07720aec46d88cf03c206e462440879be223ea036c2330022006c10f806d06ba01b431b8233002207c46b8801b010d01b6119801103e22a746b88ec10036087c03684f709fe0c142ec80a90f0e073c371406d8c6e18cc2f18e0b003607ec0f88583164a08cc0088a9d1ae23b0410f80b31be206ac1fb84f9077204c418280a91cfe073c1938901048a0ecc3d1811116f22f2c0368b6c87ef18dc31981f11d823b6400d81ab1be207ec2c18b250466004410f85d9022a1e1c48088450f3e13b40e28107076607641fb81811aea30ea31bc233002207c46b8801b1cde0c1427684f90f0e1762319c233002207c454e8d711d82006c1b48365015213ac18245e3846600440f88d71003639f42f184f709fe094c18285d903120304053846f060d178e0f8801b1cfa08cc0088d71043e37c42f1835d010f13e40aa830508de062404380c086bb0d742ec45e387562c7c47d423383e235c4760801b043e08cc0cc8aed035e06c4005800f0076073c2bf84fb09ee13fc12983b90576060412782990b1239bc1b485c103ca16922e0cd0f190a080c5a3457f83ee0da41b580ab09d637bc07683b90262134421784a90a3908ce0f88d711d82006c10f8b250b060dc41ba81fb019206ac74584f709fe1b8c2ec80191dbe39bc18282330c8a0b243414305877204c42c483050b5d0046008868a86bb1e1c0e284a909dd0c1e1d58b1f04232f8c42041f180362bdc1ab80c88037087c0ce81df045202ac183801b15da06bc57b8e1707562c7c7608d7107720c0c2bf84e309d607dc3cd88f91082229c4678be311a2084200dc21f033a006c27c83b903e212ac07681db9ae20d5c004401b843e08a4055830703b63b046b8857f1be23b641ae859b039a1e1c42289010c66006a2cdc19d038a12ac277435d8b360d742b8c5711a560dd456f457186de15c21aecccf187e349457281d906b9166e2cd85bb041217045aa837514b117061b783710bc516ee61a837506de2a022cdc6370b360dcc541820914b5166e619820916a515fe0ce84f704a60ee425581f0860f06742dd836509d60ee20edc2291c9a0d5c1d58b1f03b60c1c47c884117c615fc2fc43079c9a067468783070a9b33ec1b78d1a83b708a458f83ab1c9a01740ef85c111f221044538dd10b5a166c5f1801b03b617f40dc854d038a233a2e0c5c10c7e19041048b4b06de2d0a320cc2d06de309a31fcc2904122d1a2e0c19d060f13dc1dc8e8903dd0c1618285c10fce0c1c3fa463b998a2cc41018c788c6331ec5998203199d119e279846701ea18c200cc5d90b0607640eb8019152513be19c806f09de05e4083457f8afe332a31ccaf103b231121d0ccef0742311231bcc3d1a5e08245ad463595ca076461f46338c662a4c0ea8209162d18ce5298a7b04122ad2311c205167117f61038209165d17e66068b330412333a108c1b909760842128c1ef021a0942170c33705c203c40aa829a8bcb179410581ff18f9179665c820318ed0bae19c810b09e6036417580ec86430c844f489188bc72a142edc20914b917665f685d904062d7a2eccb0703fa2c722e7ccd51aa2303a2e1c27505020ae22e0c2fb06261fb218cc4910ea50c4611288d5060e23ca182c31106320c1446c45bb9d5a07ba2dcc1e302f20a722d8c4d3052d11b63d287930e9e1aac3d04399873211b41318bcc8b5705e4037450b89de0ae2283c50b0a0d169662d837119fa2ed41f48cf68b470ee4193459f875e112c7234597880a03b22cac4af00dd16261dc81310655161e118832a819b0334076457f876633322b8c37115e1157668d8ad506ea343a172c2e504a11536255854c8ab7146c746454f87560ebc1c18460821b0054086454d85ce07c22a5c0e31b39016602c836a8a5b))))) (q (q (q (ReplayFast.packedGroup 6 0x1d4129846f075604aa03dc57703a6262203accdb0c82074c62f4051800e016457b8caf168a00440108e4d1c4a17ec02880ab06fa0ee403a803500f613ec14f823b192621b203dc501071a01bc254837f01e22fd44fe807b13e902f602c8007002221fc3b682d3195d02a643f82d30ed902665328b7503aa2d9a03dc3a3167501660038011043e13fc27c8df100b201ec16b8467010e0d944488099013f02a41ba837119c5021e0e283390022008410f80ab1cfa12a42d5828480f7016427f8df1000e004403d8891010e2bb40d88edd0995021e008821f09fe37c403d8891194a016400380b3010e3b7c0f880990ae202a424c837500d216346314099957e339c1b98ce0810f016427f80070012132c0aa8011004206041b48365002e0794719407b80b213e427f80ab1cfa01ec0d88d711d82002c007836b0526103203dc011004202ac003805909fa01ec6b88155095201bc2698e0b053901ee00880211cfa02ac00384bf00b213fc6f8800902aa0604254807b06ba39bc0f0407b830212a40cf838f09a200547608def06d5016627f8df10022008420384f909fa0afc10f805d017e013c57b8e89168a016416b8467067207147128247030239f415e839106ae03e40b483ab163e03dc1cb888d072a219a02cc21f002200842038e8903de2bdc27f8df109f213f400380b3048a0b5444880591cfa0d5c66d8b3b1d32153432082f5075601ec237807d137a055202ccb451c4a014403a8035053a093c70e8ea8800f001c0088811013e202c3aa82cf030a0cf42e485a9010e05cc02c809901f203ec371880c8133202c1678185067a17342bd8098810f004410f81071011016600884131be22072025c48f0659001e04f8173035e012c003804d8aee03040eb81d31249001e04f80110042001c27681310b45001e025809f035e05cc0088021043e0734547804d000e01cc6e484950262094c19984eb11220d9402c4007813e06bc0b9804b151e01340088021065a0c9c0c48e6f02b604a41dc80071c562244275805983e2021c1c283dc809b0044010804d00e6125409880f104a636c46f88e99025a025422f404d802200841968327031204a40da83b904a613ac6f8805905c9012e04f81730022008410f8b45009613b427783b9073d012e025804d066e0c9c0938324809b2d1405e80bf0022008409780731b9204c407882df06ae033c28a404b835e004402583370aee0c9c1928eaf012a3a644f081d31325012e5a280bd017e0044010812f00e6125409884eb0096013419280f1028636c2097c32d064e04a41dc84eb009504ae58f8bf4820f06dc74589c11cfa205a060c577125a07544c240a797be2a9a04fc1730022008410f809f0672071427684ef0a2e041c2c484a904f202ac21a8413014e3b7c1aa815b05ba107a053c3ab03120ce405383811d821b8a053c05d009e2c7c748881511021dbc169848a813f05cc0088021013e0c7c19180730182029c0ed8252814f137c008802100e614c428f8245043e3b141cd815709d6029c6a283a9001a07bc25740c1813e0044010807302e6030412983550011030626f8011004201cc2988323063e147c1228ec50736055c275812b014f12846f8821f0022224405380c082572bb42eb8dc3001e093c14a40c1802207dc2ae836b001606c453f8d771c4e386c0d640a7817e02f47448b4504a2012c09784ae813f05cc0088021043e04ac6f8818d083a13ec27b83b90656056c4848355037203046b88e6f013e029c129838b0a062c7c40a885b113622044398895112e154410a41b99ad6056c1aa814b052104ae0b98011004204ac27b83b9065606e4008802109ee0ee427d83c715da0d5c6a28e0b053635c420743c78312004401084f7077213ec1d583af0296114c1488e6f018235c4053839104a50a4657b8b45052106e60088021025613dc1dc832b09f6087c0e6817303720d5444c881d078e127c73e8e99151e06c47608d71163e003c1498410893f06240088e6f1d323acc2598a8e878f004457b8b450522052c6f4862905cb39f474c42918536002412741b9883e04ae0b982e50372004401084eb0a020ee414884dd08d60cac0958333020a3b5c08441b985ca087c0e68173002200840dc832b06620ccc1b283c688bb20443aa82c910190f766648c591d09021e0f8881d151e0dd41b7808703a62aa21e3c89107ba153c576835703e220741c28c5886670dfc05541b985ca0c740c4821f039a05cc008802111220f7404d82510666399423580f1095202ac1d5836506ae07c40dc881d070b07640e98a90866700440108501086a055c257837f06ca0ccc1ab83a91a8a00f41e3433383120ebc0fb8143017a2d1402542e582e6004401082e509d6140423583551132002407684a9163d0b9610f817300220cca096c3850155013610f80bf017a17ec7448b451cfa013402582e5025a0e2c257440f801e093a199c1cd06aa226444883dd1986207419981bf0ab90cce57b8d0482ef22143b587cb110e05f407283cb0bd505ce27f840f02e605da142ce8b1d360daa0b9cdf10022008419982d7050a13e403985890a6205cc04d845d07ba3b647268d7088bb02ac22e83a9001111760b28df1015639f462b81731c4a37bc213845e881f05dc191801100420b5c199c339055313b4098417788ba06240bb80110042) (ReplayFast.packedGroup 6 0x17941198b3884d309dc1348623182509e610b81cc84ef09a42fe82768207144c2fb40ef9cb603bc00b810303a106fe1078220837706ec0df4189831209e43bc82c70eed09e616982cb115909be3b280630e3d078e1c2828a80e313d40f1404d80e22074038886d00e209bc003835915620134154426f801201c6137882700e209bc15d876284df01c413782790f0109be03882d1059a1e6203ac29515c101c603881af0b9d01c603a829100e101d61378071908a22fc3d181af034601d403881a3035e239c1858dc118090a562ee8d3f17fe102a137c1af052a068c15a41e38262078c270407584de01d4026c1af000e113c02684c700e61382026c4f5009a03b214ac41b0f0101d61378007052a13d4227809b00ea026c27084c701d90aee167883c856b0af453d42a995e6098c1328a851a8229ba137c26f05522ac40d78c0f19aa001c6a88358855309bc0d784350a62001c15a82bb05820b0c395877b1182018c15442c38e0a2adc5598ab50a4a232215ac35905690b0621a85310576068c60a8a7b1822304c2928bfd057b0dd460642bb908a10d429887630e3a214403282a8856b228c154cab71566149455a4295908a0a4620d876284df09bc0038435035e14c414888270c720a540ec8705188e310c29288c0852b2bbc57985250f060b4c45e4291886a14c41378007031a06bc69c829103460b445428c471886149438580670f490a4621a839b01da13b41d2428b8a222a1213cc2d3117509be21a8501038a13ac09741b9893630120c6c1b902eb06340ba4269965e30141048cb884cf16641bc4231867608860038220844b0ebc1d5842b0721087e003807683e70e840f982ba842b167c1d541f98516347c1d18b4c83b7076c23141f3841618f20f8ca7703f107be6888257193d077e0ef88b70fc60c5446241e187c22d220a8c3cd02a1077e0ef88f3062e1fc20efc30d03e5077648884170f59050e6c183ba823705a408d40d78292050c06c40b381ae02ca0edc18101d906fe3ac82c10eb506ee16882c4836739d424481b28373218c3b282d31015067e26d838e831b0b44166876a83130b4416682c30f0905ee1c881c482eb3a1c3aa4173838a0742096c12d0451059e6ce862c829b1dbc6b78814820713b408140118022117209dcd2307de2f02097c52b0f16030a096c5a701a10046008887105961daa095c29f0b0e0a6a094c0e7075d049e18a88d2812b0254417411d82ca053208dc1610299041e003844e82071dc408140fb84ce09a45d040f7837e346a07ac0f507da12e207acd191a3a0fc45de40e783760eaa06dc007089e1652067c3991bf103060c08462812b0d8404a40bf8a16066c15a40bd81c61032009c49500260e6a059c0db01b101ee169849100f502ae7168dd31ab102960ab84c4812b1e54163878880f70b4c03d8790804b0094458409383ba148a043c2fd11b9020e039853280f70bf418c407582ce004a028c07302a900ee14d831f048500d6171826f048d004616982c70ecd00263b9841b1121001e00880090eaa00440048007103e00d419c80210551001e01a80110012204410f8809000e0bdc187831505fe202c3dc880f031204a475282310a361464176881b1b6e077c11482eb0bde36540ba80ab1032038470a843b01f2205c1e584171ba216b42bd85ed0cbe0fcc15f84d7052d00d60048011101a087c40483351022001c3aa8185059203ec01a8d6b1be2104c01d881f089a116440d87b905fa046c072880f014a197c40b857902f639f42f884010126206201dcdf10826063407d8011001220441648185000e0c3c18a855105fe202c3dc8345101e17342bd803b0cbd00d600480111039002600382f7002200840418df10826025400880350106222c6f884131ad6001c008802109ee10741dc888510ee0c243e5815b12120d5444383cb06a600244388253010e0c042ff88831a0100d60418df10826001c17b8011004202540418df10826001c008802109ee10741dc807b05a60614059803500ea01a407e8050816700440038021010637c427b83b900f60b4c27f815b06aa323c11240838022020c444409580e614cc27d809b01e1020e00382f70022008404180b3012a0bdc0398533060a13d407a87ea81670b4c16684bf0ec902560418095000e0bdc008802100e614dc299845b09fa03c474c89e08107001c0088021043e020c0c2885d1122228c03482ff087221ec43a81b50389020e008877280f71dd417f876880eb1f4c18a88a080a304742bd85cd068a154443e403b81c217ba01ac893062a1f32003c011006a204400380210eaa061440e8d6b1be2107421d84f710320ee4073880f101612fc40f8551068617442c285c70c4e206c48484a70f7100d601a8007043e00ec5768051009e01664d981ce809f013c0ec81d717b9014601a8059000e0044010821f016632d46028aa51972075462a81cd1d1607142cd8e7d1962118463b8371010632ca01dc03500b2001c0088021043e01440d781b11ae23b04005800f0076073c3718caf015215fc27d84f705320ee41274051995e02a42658e8b17be013e53e81d3151500d61ab8b451d122bdc10f804f00b2001c0088021017a32bc03d805109da04ec74882b7077200d4712824700ea13ec14f4051800e2bdc02c80bd195e01ec744821f009e004401080511cfa)) (q (ReplayFast.packedGroup 6 0x3ee0dc80fb182a09ac5b241c984c2096c1318bb2825704ac56941c187763a2c1db41bb87c60fbc67641a797a634dc1f48d30804f009c1de418f83de30a20c4c337047505de02a862c828f0f54316412781c605da049c2a7134d021e21f8087024e0b64184843e804b00940e084930125009624980250381009e05680268283051c0a080d882ef36a4214859701b905d66148c6503aa2b320b9ce05035905be58480b5183503760718da0817302e406e4087810e23a2095cacf07ca2b5a05cc0b9025602e468e40dd9a320374690416798622b5c0ea8c6a825f169c69f810282570f94689412398422d9c09a8b08822b13dc003844f07720caa044c11510950216042808881cf0f1439340bd801213dc05e8123000e113c1dc8231044203b4073812b025e364c254862e8257001c227812a817b002427b8007089e048c20e84fb046203b40c08703017a385476340bd800e113c00484f7046203b40c08123083a1c0c09883b909f608840918007191e039c05e8167065635a40a58ec682cf09a41ac8aa481cf0eac6c984a902060ebc10a80e71bea08720afc3ff052503de17480f6825f0eac0c74123801213dc003844f046203b4110812302570adc371817902d205840b8806f095605ba091c007089e002427b823102620ee427d8123002606bc193823d192609a443641238442002427b823101da001c22783b909f6048c097812b036200345238103044a11bc0c7412b801204bc00884f7000e113c1188131077213ec07681230656088409580c9012a364c58f412f89f6001c22784f7077208c407681230442323c09781b1001a291c081822506f218c444c412f991e13dc003844f046204c41dc84fb01da048c1958221025622642ec85f91b260864133412b800e113c27b83b909f60ebc1d5814b1b26136c20f829b020601bc1e9824e824700840d88e15001e1322010c5b10041029625280a4822b0f1438e411386da2112078c0b50e2902f61888e8081670adc00940a980de057c05e40a5893224a40d6409f87d22aba03dcab704da298a02ac0e307a901360268263049a29e2026caa304922a2201dcc95180e095c6634021852e26a414f401f86d60d9402a837f0b31004e0c481bb1041002600f83550012007c110820f08f20e4c5768013004208c4003847706b211f4216843b08960ea46a281611c160eec005800f06d20794205804d002206340ba81c5060604ac052850309560cac26b84a1153200ec2b885bb013e10240d3807b02ed01365588aad15562aa40918aae807702a4409401f803e004c0108231000e00ec008814d031a13b458f84db014900ee0098359154d007e00482210026001c1ac847d02c22a9c008818d0dc607240b3401380262bb4118800908fa3534110816102c6007c059842d06a9007e0f88269042e03c401d86e31c1606ec14f88208027013411880131cca2bac0d88501001e13ac2a5862c8027002423e816302c211dc6a6804d0442083c00f8231016601cc0e28ee1085a14bc0098131091213ac1ea8113012a2c7c25680c8822714242e740b38442083c00f832d0656029418181ed043a04540598112809b013470a81af044208c4004847d02c2058c0978501053213ac1fb412f841e007c097827d034a36f20b3c221041e007c23e83ab02c6029425484ad02e60872026c00902ce0884107801f046211f40b081f104d2085c02686e3095a063e58f809482cf0884107801f046207c41d584ad009903de255851c813727a404d40f1833a03c42358070809b02940ab80710a0100ee0e982688013002401d802102ce01340c78aed014a207407b81d7039f0ef42d38053039d075e02d8173095208da0c7c00706b22b420b3c03b000e0d642228ae2828b169c11040098076002209fcc7b0c2e2cca097c46b01e2087207bc1e318b1026e74883648077001c227803b01360134052811501ee2bb40d581f301e212ac70581c505c20a6c730824e822b030c0d5813f1b7a0a3c21a81c481ef0134003844f014a00ec04d80f7036238540058cc3022a07dc1b584eb0a0203c4147813e822b059c097811503ae05143ae4167800e113c05284891b5a0c1a07bc0f70912330c0d581e306a2212a0a2caff0986043c1018b84827f04fc0a28c9103fe33ba0a2c20b040631fa09fcb2716c2080459f412f95e229741018a9a822b313463882031631040e058821c8187085c110403b809a001c22780a5018613d408a8d79051e2bb401d823109b60eac0818b1f091a1e6a08ac007089e0134061803b014a08c40788583164a04541ba87a2818714042758435038a04bc01d40b39a7e09e40fd8b2506de1e1a01dc04d046200ec059828f000e113c05280f1046502ce57685010362385427484eb001e059a01dc007089e013401d8231014a03c42ec403b84d2140427580c309d210d40e2804d073600ec3db80b3009a030c01d829b027e0c74121800f1a8a0fda09fc32b0dae1762059c0c3016617645498dad09620774077ce0b075502ce0e8800b01de04fc0a282ee8077001c191831f031e0a2c14d803b002e02cc0e8801904320942145c0070bb236b41288279151e382c1dd83ab06f1044e0e681ed0bb1040e08a81130206141c1058a6484ef38c410b8e2e83a72a4c02781d3041629340eb8b0283a7074c0ec8209149d03c625580f08467) (ReplayFast.packedGroup 6 0x356c01180051701008e0238347016a2ec41d1828f16ce000c4db81d9172a356c122805d0132082401884a50c4a1fcc07582d9041e024c5c54005842e073415384fd02a1000e2c9856717622ea430a8b81051e2d9c1048d5d000a12645388ba7074602d40018dff0b1617a45d1802304be35945d68371174a36b425e89b317460dac6fd83f517560f3c220835507522eba011c28f16ce008c0ec8b9509f20ee46c9413780ba0022099c2d3026d04963c183150e91046e76a83b681ff0ea40d940eb88e2089c07f408b800e071a034c3fd06c900fe39a806700d21c2201bc1af0057022c6d5803f005600dc1f784ff1a3500fe01f8245050e0a2401b808b024a05dc01583ef09fe2d2c2938133041608ec07583ef01ea18b4681816d190d03ae1ce811a805713fc0458289005636ac68e402b806e05ac0cc8177024a022c1408271051236ac088802b048a031c5a88133041603ac2b985750b3a15947038c8b0552341c2f98e208333022c1448dab1a4505de140803f05120a1c148416b95ee05ac0458dab15a905ae0458dab15ee0a0455c812501162bdc01b824502d605dc2938dab14ae04cc105823b07e22a5c569816d0392046c565417781162bdc1448dab15ad05ae1448af7050e00fc62d412581162bdc13881251b562a82092c08b1b5600dc015816b04e20a24019808b050232640928133165505b62138d8282d709c40458dab194104962938497165608ac1058125023631cc1548c9c807f00fc04585d6823b2b0c1d48abc8237082c251807f1b0e374c179408b95da022c16a8199080e0eac6c98d3f0442074c0978eb281172bb457b828104e20a241438199011613fc0b681f7097e0ebc0b5811b023a114c76c817682db06d4178416b810e3372045c16b01160eaa0b5c16d02d60ef4112815483f709ac10683f107ce34ca0f5c4cd0e1d00de143803715da2f0201bc287006e09f20cacd9304523b6c278403795ee0a1c01b8aed14cd00de14a803705120a1c07882930a4e0a2c24b8271048a07ac5768bb9016a0e8c0ca808d09b20e8c30c861f0c36159c307800303f612dc240822e8553360c76d8d9283d70a1c13881ea852b0a2414380f104e213040f5caed171900de143828901e20a4c2938aed0516125c57e8bb7177216dc24e83b30c222ed42b38e23006e299a0cacb8d1706149c24b84a5032a18342ce85b5098207aa149c281050e0a3a148c4ff19b90a2e143828105160a3e5768ba285170a1c105827d95da2bf20f6ca4d03da2a1a0d9c5d7001a003c0d942798542072a124c34b0491020622080808437014c10d40ad815a0e1a01ac5490069057e0af854a8107008c04140db80de0e0c06d423d8a1e39c2027c04f1da104de11e883f10520c343e14135826e04d459b8133173909ae10681a684cf2bb414d40f1978609ac5eb826714ea001c5808aed16e208240788bcc84d7099c53a826b16fa07545b88aed178509ae1338a750442083c10b8b87179a2f5c3f98b0084d3094c0aa800884cf0d5c5e1425f816a0dd46b2425d883a3b6212dc72d0786231a0a7c16b02c6053a128c1710572151a0ebcae102060d9c0eb4249832e26ba11fcaf70179074e10e8220832313dc1dc4189956e095c54f410d83a63a0a042c10d010905f6155818880d703f40be8441010203946c2405f8266017a019cca31c1608fc651819107260924629804504a2300c0ea8b93195201ac6538b2d195a02d4104803280d70e4c1248c5304a2300c0ea806b195106461aa8ca280d70ea45968cad195602d424c82091d7100ce1a48033032201fc21e85610ac6159c2a9855f0b2601aa124cb2d049208fe11f8aa2849332b4124822084a32bb46514249841e32a43f980c318e9090e57680bc847f0d5c651423d847a0c5c18a8822847b1eec18787bc8477381c16d85a10b8a0c6a109c19f003a079208ec16d023902fe05f81d10179051e082814683c3316c61581d518cd071e03b80bc82bb019438d41259c1a374c0ca40c583c22d2a00fc007089e038c03784db080a0dac00f895a813b001c22784f900a2168a040c1211abd017e3a3805f0fad018627d820080bf08f43e281250fa603f43e580070e1a08fc02f823b0f9a019435f85790afa15ec2f8856d0b9a0fec04e85d507d60d6c3e883c50aa20ef43e787d902c6377a02fc23f047a1f1409287d3000e1c340508185066a03f423486690cca14f42a084e509ce0fac2e685d10b9215ec0ae85a90c3a084c0408417030a03f432f8db9018a017c03180610aaa071a11fc2d30f7108f6003870d0f96061409287d301fa1ee416987cd08321afc2bc857d0af617c42b685cd067e0d143e8853d12be169a11dc125082e1f4a0b2c0fd08323b2a092c667000e1c3420e84eb08fa11dc17c81650f9610ec1e480ed0a0610a43ea83b90f92049421181310c021f642e983a68467028c416834f0ad5086604681f0842b291c076420180ee00220f0c1e116a107fe1e8846281ef05e407b80ec83f7121423f84b683e70f8456741e38116078c23241ef85ba354a0f6c20b14f9078e219838e83bb0dac0fb41d795c208720e9c2fb062620d20e4cad515960e7452b4189831208fa0dcca6915d104e66788ceb07d22eb209bc135027204dc57c4135972a32dc09a8b2e8287050c08140fb81f607240dc847316cd06e612f825d16e1))) (q (q (ReplayFast.packedGroup 6 0x22029c1cb00a604d20d9c1b501d5023e04788928317001c22784068243062c20e847c806708c401982630241068e282806a803305c400c419b9b6a3a3c6c741998226094c0d1844480bf082c02f418982b601e2032c41900c9061611581e281b7041c06d406b882e01aa090c24d04ca2d8a019c0f10066092c118408981122112060ce2515c202f2045c121011502ee05d8d7d1049022e6da83151bb60a92040c7ad0f2a196404584f701021eac0c080ec8117001c32c808b00a20802045c355000e00fc3cd875f0e121e540c386590f5e15440c28345086e17440db856f01160cfc3d3819908ee353406041858aa20afc0088095014613b418a8db5088e14042e580ed09ae182428185288103001c01f80770ebe1c240c38659083a13fc3d48355017a06dc13487af0aa2141421b8011014602047478db482f709640f68209040a2b120b8cd4f148d059656881f315ad05762558154827704ec68d4151876e0de20a6c421135504de00781e4826b3a2c1de410d890e306a07cc1031d6503360f782371d21015e09b8ab106ae330a01dc10d00ae35240b881610336074408582b3026a00ec57680cd09f63b1a01dc1350806104c02b81d10562042c6a48007021a00ec07c8e31039e13ec14d85d906b21d9438f886b10ca21a40c18232826b001c6a48200821b015c0e8810b0566087c6a4800909f6382c70a82b1054238c401d817102c2066c0668d770bb204347138c06821b301c0d6858b192a14d46604071831229ea01dc05703a20ac41228d4900e200ec0d782308077091402b807103a20ac46a4817102c235040ff803d007501c60cd8070807f1cd401f815d0ebd03de27b819e81771c1438b40b3865607c2055c0ed05c606ca052c1fd0149017608688331d0500065cd8af90002298c1ab8b9680032e7c0598b65041212640558b9907462e5c05a80bb16fe08a46c9805d042e2dcc0ea8001102a0ea409a405d80ba0b9c07540bb973e02cc5b28499074618542b486131aa902ce5768b9681572e7c5cb80ab15da2d92055c3a3016a00a424c8209015501ee27d800880c301840a8807a80c329ec7398a60805f061c0c1876a8023058c003844f077200440d78007089e03b40c0802f01760c9c0f8818c805f03b405d82bf01ee12ac31080b280230afc05d800702c6113c0768181002200bc030820109f6053415882991c2a0a5a0a6c2bf000e080427d80bb02c6113c0768181002200bc030821b077201dc74e806f095208dc0f7814d053e107c0a08d68829b2bb41d58b1f0422053418884ca80c30adc37180f702e2074a017c011000e113c0b180ed030202ec15f8221005e0adc37180f7076900be15f8007040213ec008844f02c603b40c080770176030c0b2809b00c207bc14681b10b862bb4123800d001e06140bd802f163e08440a685a50b810596061821b044216640e7822b0472075a030c007040213ec2278181013607bc03081a5053605840a5847b083d0186061821b0442083c122800700ee113c11a82b100de035c2548d69075a0de4010cb2506b22a62008c0110042030c0e88dbd001635140644021800e058c15f8021040213ec03b80bd0486382c730822e8043001c0308007089e0ee4076802115da36f411f4163800e01dc2a280ea8177001c22780bb026213b400940bb864612fa032c0fd0306019411940a9885e084a051c8010ea2001c38887f700ca098440180a90ffa0f0c05187c10fe2154416980ba815309c43fb875108fa05840b187f10b320ef41ad86730f820b4c0b287ff09d608ac05442718ea2001c38887f700ca060c209841d0ffe03f411987fd09fe0d54045826b95c2073a057c599015e110a130c67304c209a603981f684670f0c11942618fee1d4420d80070e22019433987f10f8201dc16980511561097e27f80bc830b34ec20184570309096e12d8a5b06de296212dc37506e62d4a12cca5f149a081c52a4109821210340b88598833f03b40c0819e84ab00b46ea422f85360c740e4415f82be08bc0f283df07fe10c20a8c26102a1094e12d88be849f0c4c39942479a76170c0a9418588a606120ddc7a505a623a209cc003037604e20c2c1ef083d05960c280fd02ca10642bc857b0be2173428683fa832b06540f841fb88aa091c27d8476834f069c0fd8bd101e1091e6e4844f08aa01cc298423184b208c40788255006508c612b8450834f07ec0d380f107ca2f3a042c2310109007e118801e813b08c404e42138462084a10ac231042903de11880f6847708c429f40dd84620372093c231024d0506118814082bf08c40af40a9846202a202ac23100a901c61188070845f08c42a541db8462076a0cfc231033d035e11880d6845708c426d405184620142113c2310b710836118852c819b08c406641e5846207920ffc23104fd07de1188252839308c412741b38462091a071c23101c506661188ea082f308c40bc415584620552098c231026103b611880ec81b308c406c4177920a106c20a87b282db08c42a1416b8e3220dc1e1883a82a3098c07840eb846209a204cc79500c620e2049c00706f1008e0ff840c800b0a74015829880072e8c57d800306ae2992001cba9046201741478bb116ce000c4db809903b22e546a48ba3000a2e9411b8ae109fe007c6f74005851e2d9c5d88003136e07645ca805d0132) (ReplayFast.packedGroup 6 0x26604c807680a734fc029408f94ae0e8c56a407989fe01e2041c7a5108e018c047407989ee087c70580bd09f6035404183ab045601bc0a380d702f2086c70a80e700f20cac14b408381aa382c27b821f017a13ec0958db30106043c10d80e6825713dc10f8e0b017a09440a3810f01cf00ec0a040d59c16039c10f84fb075e00fc09580d5027d039e58f839309fe323c0088e5b01ed011e0738898800f001c023406d800e01b2052c0070149021600380848177001c05d414b800e0662083c00702a1025e083809681ef041c07b4147820e09a209fc10702bd04f6083819e8277001c1294131800e05aa091c10702d904760038732822f001c0f54113820e0642013c107004d039e00380e68223001c089403f800e00fa087c10703b501460838050821b041c19840f5800e11d2078c0070889035e08383b881a7001c1ac40cf820e0602065c10702ad01be083806e818f041c09840a7800e1ca2050c0070e35024e00387248123001c397408f800e1cea03fc0070e4101de003873080e7001c391406982060882024c3f10001000e55c800315da29f2001cab9158a078c5638049157e370c0f18ac7000609b4034404994aa082455f84991c16000c3058a7100920472034c00314aa06f455e8049158601761d4835480930fc40f18ac6808f1cec4868047030e211c0dd83450ba215bc2e6857b0f4a018c0ad87fb01ca023c08b4047830e211c0dd83450ba215bc3d28063000e01dc010810711fa24341e08903086e06dc01a87fb012202844548143030203aa01acd4d06aa097a014c029183e0d5c53e80350052307c1ab8a7d1c1605bc0018111008b001c383403586ea306a014c355072613ec6128e0b00060d5c53e8c2300520ea46108153024614e4292875309fe043c60240299c16000c1ab8a7d0052307427d83e9184900a66118c1909462c240148e29076201a41bd8c1a805301145848c1900fe308c01485df1a8e17842ab860d006a031c5fd83d907ea0ff460b84fb1a8a30940058497008e2f7402483711835011e6118b091c6235545f54045808a011c5ee834d182d00d660c83490ab2064c0cb848317ba2fec1a683d9182e0fd408683628063024c010402d800e113c0ae806e80430884053820f000e113c0f1821f036603ac018803500e6060402e80cb057e00b459287151022203c40f881b030e0cbc2e485bf1ace088c2de8020805b032c0168007089e087c0d98d4f03dd032e0168031043e001c22781b301d601cc02e81e3019605c40bd8cb48197087c0f18035019e083c010c0070041030e39f81cc814f2bb401640a5810a093c2224085884a2432036c70f0e5e1cec0cd873680a7169c029405b80b601b45e283ef1a5101b61f183e101e1016e5e38d2d07d2349a011c21f010a2ddc01184f9014d008e0368ebd04aa04ec31680f500b635cc69f813d1a920684718821b000e03b421481e50046027466e820703d9008e31680f50602001c036813b1d92083406b8023072602941ac82091641029e31680f501c603b42148146810b06dc05381d5010a13fc10f8ad119be059a042c1b70109029e60384ff00db01b46164085843e029a012c329004a000a03ec0850429012e27681e30a01010e0b482b10536012a018c031006b382c0164031805a2bb401683570442083c0168043151e085c0f180cf006200d454c81d9027d00c60188a8f006a125c10b820f17e22c3c0f4859d0c1a070c6aa404380862dbc0f18c4109fe0fbc61e4043844201f402181e309fe2c5406181d507de2b9a061c3ef18dd01f610b81e3041e001c592835914da2b9c1368a988063078c018404394da2dbc0ea8b7a806b18d4667403198822b9c0ec8cd0805b00b410f8031017900b60168c85033a0634614815d1a1e09dc2038d93168e087c1d58b1f041205d440a4031805a030c642402d9a1e00b410f8acc805b2d1c0c68c29005a010c01881fd09322cd42ce858b0352356c0ec81e3197e34440c7860501a6336c01a815480872ee401884a5031a30a40fe81e31a22182c2c5859d037e079a018cb470062078c688403185b207d45dc8043193e034c018827302fa090426980ec8063010c64f81f517720634614803103fa126465f8263035a162c2c8858f1a8e181c307862b1a1a36cc66d85271d7e0534684404383ea2ee403e818d185200c40fe849904ae14840d6861719b6162c2c7820f0b6a183c3158d0d1cae32fc0a58d0904920a8c065804304f231920a5c18d1852095c2908cdb03ea2ee401881fd093206b42c7860f0c5634340a5803103fa126412b81ad0b1e183c26084a502e6147c25a83930b662c7a0b9c49902e5053613d84d519fe2c7c0a641f5831a30a413681bf0c2d063601b81e31a1e2d1c110818d040632140618af70485063665f8d1103ea336c5758bb904ca343c0c68275193e1304063820f168e06c457b800b0486030c0e88c85054208b40f441f59a1e32fc5a38e151772004402f406d80da2da20f9c05700020f8c1f78cd283df05740fa41ed84de202a0f1c4fd09f604d20e5c22b075502860c180a0838f0054112403b802200ea07cc22101f2074a0b1c00702c502de0038355038d028605080b68153177415780a904750226003808882f70afc5768e0b053e03ec05d817b031906d64d981d082f72bb40bd4163889e058c0984135843e)) (q (ReplayFast.packedGroup 6 0x5540678051031613e4141800e8003002c002821f0006000400d8009006e03ac04e8021044a0eac10c80f080170014001800100422bb409a800b001a00440f880f080230554067801b005a391c0778226801b000c0028aed026a002c16a8155019e01440c584f9000e38cc141800d001f0084000822101e20cac007814900fa05dc0d5400f80360eb40a78e4704390036002813500160b540da400b80060014000802115da04d4028818b023a021409d830f02960c9c0144005843e000c0a384ff03ee00140008021022202f412180a501e20064027400589ee035c27f814700060004002802100b2085c57680f1001600442ec400b80022bb405980f0800b07dc06784f701ae13fc27d8147000a087c00180010036002c26780c3042e008411283ab00f203c40068015036202fc0e881950076010a005c4f70396006a003c01b01c601bc005800709ee072a005c00701c601bc00d81f709563514007803c800f04d4071800509f213fc0aa80cf020a0f52002c00306d20d9400b84eb01da033c0f289e906ca087c7198edf04bd000e0028155019e001c0018145000a001c27f84f90016042476a400b803613fc0f183a91c16069a003c14500360eac1bf806f01c600140c58d9309fe01d407c40058036087c003814703ee044c0678005075602f41bf81cf00a6133c20181a4800b001c0fb80cf00060012003c01b03c6112404b837f0235001600d8d45001e2bb40fb80cf022613dc03c814703c6087c0108001083e37b42018005034a03341bf84ce800b07241338033002602ec013400180360004057837f00de04340718d9305f209ac0344003826e3512000c001002a002c003801b09ee35141d5822b02510006003801b0002000c0ad81fb0229000e27f84f7003601e427d821f03f60a7c0028aed07560ebc05e822b0896048c08984ce8003001c27f807909f6000c0d780008007006c0ad81fb02260ca2000c01b043e00840ad81fb01f602ec0128001000604cc0924007800e006c010801f0016008c1b8800f08ee112c10f801d06d207741eb8e0b03c6016a00fc007043e007c010801d06ca351467c40238036087c00f8a5d000e11dc225801d03c6077402a80391a89001e00d84770896087c00f802102b607ec011801d06ca001c3a780450f3a1e4c3d287a108da066c05a83b315b9001e00d84770896056c0fd8007012223a447187ef11ca018c0d14007803611dc225821f02b607ec169805709fa001c08b87fb0ff22bc457985510a4e0d02003c1590106001c483890b0a7601aa011c1310eba1efc423808b1085007e00f801b082611dc225821f0042056c0fd801d00aa078c01183ab02ca03141bb80b500d9008e2098e0b03c6008c025878703e5008e00d84131c16078c0ad81fb0316021c1958138803f006c010836f06ea104c23b844b043e00741b2810104b6078c6a2805514d22b6a00ec01b08fa058423b844b04ba0be41b48ed7001600546a281288037006c00e84f902aa13fc0638d4d003d006e010801d0036008c03c802f09f2041c76a8127021100be0118dc3003600c42cc8021020e00bc0118079003a35ec27e80b901c610146d480ed1b16145c69e80c9008d00be0118079003a13f406e80b88047007401b8355043e008400e84fd0036041c04482371daa0afc01183fd03c10076010801b043e02dc0e0803f06aa180a00dc21f003a0104017801b006a2b84010841d008d00d60e78034805f007409a401f88ee033c231401d806a012401082bf043e006c06982210b4e007c047881500e600740b1802f1136154421b81b7009a040a00fc5d7003e002c17c836a8093008400d8047808e224201ac01b004200d4446807f0782223a020c355017900fe01f801d0102009c169821110920f0c050401b803600dc10f801b0092002200dc04109fa01740f8805f0062006c1c481548037242411e801a80bf017402081f10442087c2c180210b4e04bc058810303ae0ab4279818501b2017c1aa80f503f200fa02fc05d00820884081812f0b4e02a40eb405d808201360c58d928083087c004807902fe0234068812d1b2608a41aa80bd00820304029811f1aa501260d8800d01ed00f603883da806b300403983bf0125009e553807b1c16009c55b80491565000601a80011c162a9a01ac003004e038455a8a5302a6017a013c07b004e2a9c01e803500ba0914079804c80bb00d453d8a53154e2ad40de805d1555009e5298027006b2bb4553402780022adc5538ab514f601840de8aab01fe027a00ec08111c201dc0b188f100ce23b403288eb043e046c13580350146025427184e701da04f411580d7119a033c267800d003a050c1428026812b01dc0b188f300ce23b403288eb083203f441c8063030602542c080e502310256033811b06ee23b42fa860107f60fe46c7835b079223bc1af80ad019604f2033c21f00ee238441c80670132025427988f11d4e10740b180a7013627a419082d501be077c0558002814f10740858def038a038c03784a9015d026609088f0812b0254040841b11c102564788099012a0354053821f005610745428af10bb62202053c0a711e1035604a88f105ae029e20e8056804b22ec05388b500420f141e188b7117207ec0ad818901d202bc012837f021901ee27e807a807300e40dc4071819e036a026c04d00e1) (q (ReplayFast.packedGroup 1 0x14005813502aa000416a8007038e0742003c003000a002c09a80010056055400d8007044a00446fa81d2800f000c00380051c6604d400082d50056) (ReplayFast.packedGroup 0 0x30036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18903 : (runProg 6 (evenMask 217) (s18903,get4 s18903 0) p18903).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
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
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h34 h42 h48 h70 h76 h84 h86 h88 h96 h104 h106 h114 h116 h120 h124
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u120 (R u116 Z2678 116) 120) 124)
  have u100 := (R u124 (R u120 (R u116 Z2690 116) 120) 124)
  have u56 := (R u120 Z2859 120)
  have u119 := (R u120 (R u116 (R u88 Z2892 88) 116) 120)
  have u118 := (R u120 (R u116 (R u88 Z2898 88) 116) 120)
  have u128 := (R u120 (R u116 (R u88 Z2903 88) 116) 120)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s18903 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5161 u48 48),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1085,(R Z6536 u34 34),Z1085,Z1085⟩,⟨Z2223,(R Z7220 u104 104),Z2223,Z2223⟩,Z3741⟩,⟨⟨(R u1 Z211 1),(R (R Z5364 u86 86) u96 96),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1325,Z6755,Z1325,Z1325⟩,⟨(R u49 Z2514 49),(R Z7442 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R Z4200 u84 84)⟩,⟨⟨(R u15 Z531 15),(R (R Z5764 u48 48) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1506,(R Z6900 u70 70),Z1506,Z1506⟩,⟨(R (R u124 Z3120 124) u128 128),(R Z7742 u34 34),(R (R u124 Z3120 124) u128 128),(R (R u124 Z3120 124) u128 128)⟩,(R Z4733 u76 76)⟩,⟨⟨(R u15 Z761 15),Z6172,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1901,Z7071,Z1901,Z1901⟩,Z3439,(R (R Z4975 u48 48) u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5222 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),Z6612,(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2295,Z7244,Z2295,Z2295⟩,Z3854⟩,⟨⟨(R u15 Z308 15),(R Z5407 u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1341,(R Z6808 u34 34),Z1341,Z1341⟩,⟨Z2700,(R (R Z7595 u34 34) u118 118),Z2700,Z2700⟩,(R Z4259 u86 86)⟩,⟨⟨(R u15 Z622 15),(R Z5956 u70 70),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1536,(R (R Z6936 u34 34) u70 70),Z1536,Z1536⟩,⟨Z3182,(R Z7765 u34 34),Z3182,Z3182⟩,(R (R Z4789 u86 86) u100 100)⟩,⟨⟨Z864,Z6232,Z864,Z864⟩,⟨Z1939,Z7117,Z1939,Z1939⟩,Z3522,(R (R Z5016 u76 76) u100 100)⟩⟩,⟨⟨⟨(R Z87 u70 70),(R (R Z5268 u84 84) u100 100),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1286,Z6688,Z1286,Z1286⟩,⟨(R u42 Z2355 42),(R Z7277 u104 104),(R u42 Z2355 42),(R u42 Z2355 42)⟩,Z4014⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z5550 u100 100),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1395,Z6834,Z1395,Z1395⟩,⟨(R u49 Z2921 49),(R Z7646 u34 34),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4310 u86 86)⟩,⟨⟨Z704,(R Z6036 u70 70),Z704,Z704⟩,⟨Z1629,(R (R Z6990 u70 70) u118 118),Z1629,Z1629⟩,(R u63 Z3241 63),(R Z4890 u48 48)⟩,⟨⟨Z935,(R Z6322 u104 104),Z935,Z935⟩,⟨Z2034,(R (R Z7135 u34 34) u118 118),Z2034,Z2034⟩,Z3591,(R Z5064 u84 84)⟩⟩,⟨⟨⟨Z152,(R Z5328 u86 86),Z152,Z152⟩,⟨Z1302,Z6731,Z1302,Z1302⟩,⟨(R Z2397 u106 106),Z7345,(R Z2397 u106 106),(R Z2397 u106 106)⟩,(R (R Z4106 u48 48) u76 76)⟩,⟨⟨Z459,(R (R Z5708 u96 96) u100 100),Z459,Z459⟩,⟨Z1478,Z6862,Z1478,Z1478⟩,⟨(R (R Z3016 u106 106) u114 114),(R Z7698 u104 104),(R (R Z3016 u106 106) u114 114),(R (R Z3016 u106 106) u114 114)⟩,(R Z4470 u96 96)⟩,⟨⟨(R u79 Z743 79),Z6112,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1789,(R (R Z7029 u70 70) u118 118),Z1789,Z1789⟩,Z3372,(R (R Z4931 u76 76) u84 84)⟩,⟨⟨Z1025,(R Z6466 u104 104),Z1025,Z1025⟩,⟨(R u42 Z2139 42),Z7179,(R u42 Z2139 42),(R u42 Z2139 42)⟩,Z3665,(R Z5104 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5193 u84 84) u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1095,(R Z6550 u34 34),Z1095,Z1095⟩,⟨Z2236,Z7229,Z2236,Z2236⟩,Z3773⟩,⟨⟨(R u65 Z237 65),(R (R (R Z5369 u48 48) u86 86) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1329,Z6763,Z1329,Z1329⟩,⟨(R u113 Z2534 113),(R (R Z7451 u34 34) u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R (R Z4210 u84 84) u96 96)⟩,⟨⟨(R u79 Z556 79),(R (R Z5779 u48 48) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1510,(R Z6906 u70 70),Z1510,Z1510⟩,⟨(R u63 Z3140 63),(R (R Z7748 u34 34) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4742 u76 76)⟩,⟨⟨(R u79 Z786 79),Z6190,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1918,Z7095,Z1918,Z1918⟩,Z3465,(R Z4982 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5234 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1247,(R Z6634 u104 104),Z1247,Z1247⟩,⟨Z2327,(R (R Z7250 u34 34) u104 104),Z2327,Z2327⟩,Z3874⟩,⟨⟨(R u79 Z331 79),(R Z5472 u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1370,Z6820,Z1370,Z1370⟩,⟨(R u113 Z2743 113),(R Z7617 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,(R (R Z4270 u86 86) u96 96)⟩,⟨⟨(R u79 Z647 79),Z5966,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1549 u96 96),(R (R Z6944 u70 70) u118 118),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨Z3200,Z7786,Z3200,Z3200⟩,(R Z4815 u96 96)⟩,⟨⟨Z887,(R Z6254 u34 34),Z887,Z887⟩,⟨Z1955,(R Z7121 u104 104),Z1955,Z1955⟩,Z3536,(R Z5023 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5277 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1290,(R Z6712 u118 118),Z1290,Z1290⟩,⟨Z2368,Z7295,Z2368,Z2368⟩,(R (R Z4058 u76 76) u86 86)⟩,⟨⟨(R u1 Z415 1),(R Z5583 u48 48),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1400,(R Z6839 u34 34),Z1400,Z1400⟩,⟨(R u113 Z2946 113),Z7655,(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z4332 u100 100)⟩,⟨⟨Z713,(R (R Z6064 u34 34) u70 70),Z713,Z713⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6995 u34 34) u70 70),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z3256 127),(R Z4907 u76 76)⟩,⟨⟨Z960,Z6346,Z960,Z960⟩,⟨Z2083,Z7144,Z2083,Z2083⟩,Z3614,(R Z5076 u86 86)⟩⟩,⟨⟨⟨Z161,(R Z5332 u86 86),Z161,Z161⟩,⟨Z1306,Z6739,Z1306,Z1306⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7357 u34 34),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R Z4127 u86 86)⟩,⟨⟨(R u42 Z478 42),(R (R Z5716 u96 96) u100 100),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1491,Z6869,Z1491,Z1491⟩,⟨(R u127 (R u124 Z3045 124) 127),(R (R Z7716 u104 104) u118 118),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩,Z4510⟩,⟨⟨(R u79 Z747 79),(R Z6130 u34 34),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z7043 u34 34),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,Z3380,(R (R Z4940 u76 76) u86 86)⟩,⟨⟨Z1046,Z6476,Z1046,Z1046⟩,⟨(R u42 Z2146 42),Z7190,(R u42 Z2146 42),(R u42 Z2146 42)⟩,Z3697,(R Z5128 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5197 u84 84) u86 86) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1151 u24 24),(R (R Z6564 u34 34) u118 118),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2241,Z7234,Z2241,Z2241⟩,Z3816⟩,⟨⟨Z262,(R (R (R Z5378 u48 48) u86 86) u100 100),Z262,Z262⟩,⟨Z1333,Z6774,Z1333,Z1333⟩,⟨(R u113 Z2538 113),(R Z7481 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R Z4224 u84 84)⟩,⟨⟨Z580,(R Z5803 u48 48),Z580,Z580⟩,⟨Z1514,(R Z6912 u70 70),Z1514,Z1514⟩,⟨(R u127 Z3154 127),(R (R Z7753 u34 34) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4759⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6200,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1923,(R Z7100 u104 104),Z1923,Z1923⟩,Z3493,(R Z5001 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5243 u48 48) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1262,Z6654,Z1262,Z1262⟩,⟨Z2340,(R Z7256 u34 34),Z2340,Z2340⟩,Z3886⟩,⟨⟨(R u79 Z346 79),(R Z5521 u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1381,Z6824,Z1381,Z1381⟩,⟨Z2773,Z7634,Z2773,Z2773⟩,(R Z4278 u86 86)⟩,⟨⟨Z671,(R Z5992 u34 34),Z671,Z671⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6972 u34 34) u70 70),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z3224 u118 118) u128 128),Z7833,(R (R Z3224 u118 118) u128 128),(R (R Z3224 u118 118) u128 128)⟩,(R Z4850 u96 96)⟩,⟨⟨(R (R (R Z913 u84 84) u86 86) u114 114),Z6274,(R (R (R Z913 u84 84) u86 86) u114 114),(R (R (R Z913 u84 84) u86 86) u114 114)⟩,⟨Z1977,(R Z7126 u118 118),Z1977,Z1977⟩,Z3542,(R (R Z5032 u48 48) u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5309 u48 48) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1294,(R Z6716 u70 70),Z1294,Z1294⟩,⟨Z2382,Z7321,Z2382,Z2382⟩,(R Z4070 u76 76)⟩,⟨⟨(R u65 Z437 65),(R Z5611 u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1408,(R Z6843 u34 34),Z1408,Z1408⟩,⟨(R u113 Z2955 113),(R Z7672 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4370⟩,⟨⟨(R Z721 u70 70),(R Z6082 u70 70),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7000 u34 34) u70 70),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u63 Z3268 63),(R Z4912 u76 76)⟩,⟨⟨(R (R Z967 u84 84) u115 115),Z6430,(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨Z2122,Z7159,Z2122,Z2122⟩,Z3618,(R Z5080 u86 86)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z5341 u86 86) u96 96),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1316,Z6744,Z1316,Z1316⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7390 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R Z4148 u96 96)⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z5721 u48 48) u96 96),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1496,(R Z6876 u118 118),Z1496,Z1496⟩,⟨(R u127 Z3057 127),Z7726,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4538 u48 48) u96 96)⟩,⟨⟨(R u79 Z751 79),(R Z6144 u104 104),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1825,Z7052,Z1825,Z1825⟩,Z3405,(R (R Z4946 u76 76) u86 86)⟩,⟨⟨(R Z1071 u86 86),(R Z6496 u34 34),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u42 Z2155 42),(R Z7195 u104 104),(R u42 Z2155 42),(R u42 Z2155 42)⟩,Z3716,(R Z5139 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5202 u84 84) u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1158 88),Z6588,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2251,Z7240,Z2251,Z2251⟩,Z3842⟩,⟨⟨Z271,(R (R Z5386 u48 48) u86 86),Z271,Z271⟩,⟨Z1337,(R Z6786 u104 104),Z1337,Z1337⟩,⟨(R u49 Z2548 49),(R Z7578 u34 34),(R u49 Z2548 49),(R u49 Z2548 49)⟩,(R (R Z4240 u48 48) u84 84)⟩,⟨⟨Z587,(R Z5828 u48 48),Z587,Z587⟩,⟨Z1520,(R Z6927 u70 70),Z1520,Z1520⟩,⟨(R u127 Z3165 127),(R Z7759 u34 34),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R (R Z4773 u84 84) u96 96)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z6214,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1928,Z7110,Z1928,Z1928⟩,Z3506,(R (R (R Z5008 u48 48) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5259 u84 84) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1274,Z6674,Z1274,Z1274⟩,⟨Z2347,Z7264,Z2347,Z2347⟩,Z3990⟩,⟨⟨(R Z377 u24 24),(R Z5534 u96 96),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1390,(R Z6829 u34 34),Z1390,Z1390⟩,⟨(R u63 Z2824 63),(R Z7641 u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩,(R Z4292 u86 86)⟩,⟨⟨Z691,Z6012,Z691,Z691⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6980 u70 70) u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z3229 u118 118) u128 128),(R Z7848 u118 118),(R (R Z3229 u118 118) u128 128),(R (R Z3229 u118 118) u128 128)⟩,(R (R Z4864 u48 48) u100 100)⟩,⟨⟨Z922,Z6290,Z922,Z922⟩,⟨(R Z2025 u104 104),(R (R Z7130 u34 34) u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3575,(R (R Z5057 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5316 u86 86) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1298,(R Z6722 u70 70),Z1298,Z1298⟩,⟨Z2390,(R Z7336 u104 104),Z2390,Z2390⟩,(R Z4086 u76 76)⟩,⟨⟨(R u65 Z447 65),(R Z5662 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1447,(R Z6849 u104 104),Z1447,Z1447⟩,⟨(R Z2987 u60 60),(R Z7689 u34 34),(R Z2987 u60 60),(R Z2987 u60 60)⟩,Z4422⟩,⟨⟨(R u15 Z731 15),Z6104,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1763 u106 106) u114 114),(R (R Z7009 u70 70) u104 104),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,Z3321,(R (R Z4924 u76 76) u84 84)⟩,⟨⟨Z984,Z6452,Z984,Z984⟩,⟨(R Z2133 u106 106),Z7173,(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3649,(R Z5087 u86 86)⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z5354 u86 86),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1321,Z6751,Z1321,Z1321⟩,⟨(R Z2503 u128 128),(R Z7424 u34 34),(R Z2503 u128 128),(R Z2503 u128 128)⟩,(R (R Z4190 u84 84) u86 86)⟩,⟨⟨Z512,(R Z5753 u100 100),Z512,Z512⟩,⟨Z1501,(R Z6889 u70 70),Z1501,Z1501⟩,⟨(R u124 (R u116 Z3106 116) 124),(R Z7736 u34 34),(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩,(R Z4554 u100 100)⟩,⟨⟨(R u79 Z755 79),Z6156,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1873,Z7060,Z1873,Z1873⟩,Z3432,(R (R Z4968 u76 76) u96 96)⟩,⟨⟨Z1081,Z6514,Z1081,Z1081⟩,⟨Z2212,Z7215,Z2212,Z2212⟩,Z3735,(R Z5151 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5164,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1086,(R Z6538 u34 34),Z1086,Z1086⟩,⟨Z2224,Z7226,Z2224,Z2224⟩,Z3756⟩,⟨⟨(R u1 Z213 1),(R (R Z5365 u86 86) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1326,(R Z6757 u104 104),Z1326,Z1326⟩,⟨(R u49 Z2517 49),(R Z7444 u34 34),(R u49 Z2517 49),(R u49 Z2517 49)⟩,(R Z4202 u84 84)⟩,⟨⟨(R u79 Z550 79),(R Z5767 u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1507,(R Z6901 u70 70),Z1507,Z1507⟩,⟨Z3124,(R Z7743 u34 34),Z3124,Z3124⟩,(R (R Z4735 u76 76) u86 86)⟩,⟨⟨(R u15 Z763 15),Z6184,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1905,(R Z7072 u34 34),Z1905,Z1905⟩,Z3455,(R Z4978 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5224 u84 84) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1235,Z6616,Z1235,Z1235⟩,⟨Z2318,(R Z7246 u118 118),Z2318,Z2318⟩,Z3861⟩,⟨⟨(R u15 Z309 15),(R (R Z5414 u48 48) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1343,Z6817,Z1343,Z1343⟩,⟨(R u49 Z2706 49),(R Z7596 u34 34),(R u49 Z2706 49),(R u49 Z2706 49)⟩,(R Z4262 u86 86)⟩,⟨⟨(R u15 Z630 15),Z5960,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1545,(R Z6937 u70 70),Z1545,Z1545⟩,⟨Z3188,(R (R Z7768 u34 34) u118 118),Z3188,Z3188⟩,(R Z4790 u86 86)⟩,⟨⟨Z875,Z6234,Z875,Z875⟩,⟨Z1940,(R Z7118 u34 34),Z1940,Z1940⟩,Z3524,(R (R (R Z5017 u48 48) u76 76) u100 100)⟩⟩,⟨⟨⟨Z88,(R (R Z5272 u84 84) u100 100),Z88,Z88⟩,⟨Z1287,(R Z6696 u118 118),Z1287,Z1287⟩,⟨Z2358,Z7283,Z2358,Z2358⟩,(R Z4034 u48 48)⟩,⟨⟨Z406,(R Z5555 u48 48),Z406,Z406⟩,⟨Z1396,Z6835,Z1396,Z1396⟩,⟨(R u49 Z2932 49),(R Z7647 u34 34),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4314⟩,⟨⟨Z707,(R Z6038 u70 70),Z707,Z707⟩,⟨(R Z1630 u24 24),(R (R Z6992 u34 34) u70 70),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u63 Z3247 63),(R Z4894 u48 48)⟩,⟨⟨Z937,Z6330,Z937,Z937⟩,⟨Z2037,(R Z7136 u34 34),Z2037,Z2037⟩,Z3595,(R Z5072 u84 84)⟩⟩,⟨⟨⟨Z158,(R (R Z5329 u86 86) u96 96),Z158,Z158⟩,⟨Z1303,Z6736,Z1303,Z1303⟩,⟨(R Z2399 u106 106),Z7348,(R Z2399 u106 106),(R Z2399 u106 106)⟩,(R (R Z4108 u48 48) u76 76)⟩,⟨⟨Z462,(R (R Z5711 u96 96) u100 100),Z462,Z462⟩,⟨Z1480,(R Z6864 u104 104),Z1480,Z1480⟩,⟨Z3018,Z7700,Z3018,Z3018⟩,(R Z4472 u96 96)⟩,⟨⟨(R u79 Z744 79),Z6120,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1791,Z7040,Z1791,Z1791⟩,Z3373,(R (R (R Z4933 u48 48) u76 76) u84 84)⟩,⟨⟨Z1027,(R Z6468 u104 104),Z1027,Z1027⟩,⟨(R u42 Z2140 42),(R Z7181 u104 104),(R u42 Z2140 42),(R u42 Z2140 42)⟩,Z3675,Z5106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5194 u84 84) u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1096,(R Z6552 u34 34),Z1096,Z1096⟩,⟨Z2237,Z7230,Z2237,Z2237⟩,Z3774⟩,⟨⟨(R u65 Z238 65),(R (R Z5372 u86 86) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1330,Z6768,Z1330,Z1330⟩,⟨(R u113 Z2535 113),(R Z7452 u34 34),(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R (R Z4214 u84 84) u100 100)⟩,⟨⟨(R u79 Z557 79),(R Z5782 u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1511,(R (R Z6907 u34 34) u70 70),Z1511,Z1511⟩,⟨(R u127 Z3151 127),(R (R Z7749 u34 34) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4750 u76 76)⟩,⟨⟨(R u79 Z788 79),Z6192,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1919,Z7096,Z1919,Z1919⟩,Z3488,(R (R Z4987 u48 48) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5236 u84 84) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1248,(R Z6636 u104 104),Z1248,Z1248⟩,⟨Z2329,(R Z7251 u34 34),Z2329,Z2329⟩,Z3875⟩,⟨⟨(R u79 Z335 79),Z5509,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1371,Z6821,Z1371,Z1371⟩,⟨(R u113 Z2744 113),Z7629,(R u113 Z2744 113),(R u113 Z2744 113)⟩,(R (R Z4272 u86 86) u96 96)⟩,⟨⟨(R u79 Z648 79),Z5968,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z6961 u34 34) u70 70),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨Z3201,(R Z7789 u118 118),Z3201,Z3201⟩,(R Z4816 u100 100)⟩,⟨⟨Z888,Z6262,Z888,Z888⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),Z7122,(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,Z3538,(R Z5024 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5281 u48 48) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1291,(R Z6713 u70 70),Z1291,Z1291⟩,⟨Z2376,Z7296,Z2376,Z2376⟩,(R (R Z4060 u76 76) u86 86)⟩,⟨⟨(R u1 Z426 1),(R (R Z5598 u96 96) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1402,(R Z6840 u34 34),Z1402,Z1402⟩,⟨(R u113 Z2947 113),(R Z7658 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4350⟩,⟨⟨Z716,(R Z6072 u70 70),Z716,Z716⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6996 u34 34) u70 70),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z3258 127),(R Z4909 u76 76)⟩,⟨⟨(R Z964 u84 84),Z6404,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u42 Z2084 42),(R Z7150 u118 118),(R u42 Z2084 42),(R u42 Z2084 42)⟩,Z3615,(R (R Z5077 u86 86) u96 96)⟩⟩,⟨⟨⟨Z162,(R Z5334 u86 86),Z162,Z162⟩,⟨Z1307,Z6740,Z1307,Z1307⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7361 u34 34),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z4130⟩,⟨⟨Z480,(R Z5717 u96 96),Z480,Z480⟩,⟨Z1493,Z6870,Z1493,Z1493⟩,⟨(R u127 (R u124 Z3050 124) 127),Z7718,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩,(R Z4520 u96 96)⟩,⟨⟨(R u79 Z748 79),(R Z6132 u34 34),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1815 u100 100) u115 115),Z7044,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,Z3392,(R (R (R Z4941 u76 76) u86 86) u96 96)⟩,⟨⟨Z1048,(R Z6488 u118 118),Z1048,Z1048⟩,⟨(R u42 Z2148 42),Z7191,(R u42 Z2148 42),(R u42 Z2148 42)⟩,Z3707,(R Z5134 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5198 u84 84) u86 86) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1153 u24 24),(R Z6566 u34 34),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2242,(R Z7236 u118 118),Z2242,Z2242⟩,Z3817⟩,⟨⟨Z263,(R (R Z5381 u86 86) u100 100),Z263,Z263⟩,⟨Z1334,(R Z6777 u118 118),Z1334,Z1334⟩,⟨(R u113 Z2539 113),Z7567,(R u113 Z2539 113),(R u113 Z2539 113)⟩,(R Z4232 u84 84)⟩,⟨⟨Z581,(R Z5807 u48 48),Z581,Z581⟩,⟨Z1515,(R (R Z6915 u70 70) u118 118),Z1515,Z1515⟩,⟨(R u127 Z3162 127),(R Z7754 u34 34),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4764 u48 48)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6206 u104 104),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1924,Z7106,Z1924,Z1924⟩,Z3495,(R (R (R Z5002 u76 76) u96 96) u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5247 u84 84) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1264,Z6656,Z1264,Z1264⟩,⟨Z2341,(R Z7258 u104 104),Z2341,Z2341⟩,(R Z3976 u76 76)⟩,⟨⟨Z353,Z5531,Z353,Z353⟩,⟨Z1387,Z6825,Z1387,Z1387⟩,⟨(R Z2775 u56 56),Z7635,(R Z2775 u56 56),(R Z2775 u56 56)⟩,(R Z4282 u86 86)⟩,⟨⟨Z688,Z6000,Z688,Z688⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6975 u70 70) u104 104),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z3225 u118 118) u128 128),Z7836,(R (R Z3225 u118 118) u128 128),(R (R Z3225 u118 118) u128 128)⟩,(R (R Z4855 u48 48) u96 96)⟩,⟨⟨(R (R Z914 u84 84) u114 114),Z6278,(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨Z1978,Z7127,Z1978,Z1978⟩,Z3543,(R (R Z5043 u48 48) u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5313 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1295,(R Z6719 u70 70),Z1295,Z1295⟩,⟨Z2383,Z7331,Z2383,Z2383⟩,(R (R Z4078 u76 76) u96 96)⟩,⟨⟨(R u65 Z440 65),(R (R Z5653 u96 96) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1411,(R Z6844 u34 34),Z1411,Z1411⟩,⟨(R u113 Z2956 113),Z7677,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4384 u100 100)⟩,⟨⟨(R Z722 u70 70),(R Z6084 u70 70),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7002 u70 70) u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z3317,(R Z4920 u76 76)⟩,⟨⟨Z972,Z6432,Z972,Z972⟩,⟨Z2125,Z7163,Z2125,Z2125⟩,Z3619,(R Z5082 u86 86)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z5343 u86 86),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1317,(R Z6746 u118 118),Z1317,Z1317⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7413 u34 34),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z4154⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z5724 u96 96),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1497,Z6877,Z1497,Z1497⟩,⟨(R u127 Z3063 127),(R Z7728 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4540 u48 48) u96 96)⟩,⟨⟨(R u79 Z752 79),Z6148,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1827,Z7056,Z1827,Z1827⟩,Z3412,(R (R (R Z4948 u48 48) u76 76) u86 86)⟩,⟨⟨(R Z1072 u86 86),Z6500,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u42 Z2159 42),Z7196,(R u42 Z2159 42),(R u42 Z2159 42)⟩,Z3718,(R (R Z5144 u48 48) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5203 u84 84) u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1161 88),Z6600,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u42 Z2257 42),(R Z7241 u104 104),(R u42 Z2257 42),(R u42 Z2257 42)⟩,Z3845⟩,⟨⟨Z272,(R Z5389 u86 86),Z272,Z272⟩,⟨Z1338,Z6788,Z1338,Z1338⟩,⟨(R u49 Z2550 49),Z7587,(R u49 Z2550 49),(R u49 Z2550 49)⟩,(R Z4254 u86 86)⟩,⟨⟨Z588,(R Z5834 u48 48),Z588,Z588⟩,⟨Z1525,(R (R Z6930 u70 70) u118 118),Z1525,Z1525⟩,⟨(R u127 Z3166 127),(R (R Z7761 u34 34) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4775 u84 84)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6216,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1933,(R Z7111 u104 104),Z1933,Z1933⟩,Z3510,(R (R Z5012 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5260 u84 84) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1282,(R Z6682 u118 118),Z1282,Z1282⟩,⟨Z2348,Z7266,Z2348,Z2348⟩,Z4002⟩,⟨⟨(R Z378 u24 24),(R (R Z5538 u48 48) u96 96),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1392,Z6830,Z1392,Z1392⟩,⟨(R u63 Z2826 63),Z7642,(R u63 Z2826 63),(R u63 Z2826 63)⟩,(R Z4294 u86 86)⟩,⟨⟨Z694,Z6016,Z694,Z694⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6982 u34 34) u70 70),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u63 Z3232 63),(R Z4867 u100 100)⟩,⟨⟨Z923,Z6292,Z923,Z923⟩,⟨(R (R Z2027 u104 104) u119 119),(R Z7131 u34 34),(R (R Z2027 u104 104) u119 119),(R (R Z2027 u104 104) u119 119)⟩,Z3577,(R Z5059 u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5318 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1299,(R (R Z6724 u70 70) u104 104),Z1299,Z1299⟩,⟨Z2394,Z7338,Z2394,Z2394⟩,(R Z4092 u76 76)⟩,⟨⟨(R u65 Z449 65),(R Z5663 u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1452,Z6850,Z1452,Z1452⟩,⟨(R u124 Z2992 124),(R (R Z7690 u34 34) u104 104),(R u124 Z2992 124),(R u124 Z2992 124)⟩,(R Z4426 u96 96)⟩,⟨⟨(R u15 Z735 15),Z6106,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1765,(R (R Z7017 u70 70) u104 104),Z1765,Z1765⟩,Z3325,(R (R (R Z4926 u76 76) u84 84) u96 96)⟩,⟨⟨(R (R Z995 u24 24) u52 52),(R Z6454 u34 34),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨(R Z2134 u106 106),Z7176,(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3651,Z5088⟩⟩,⟨⟨⟨Z194,(R (R Z5359 u48 48) u86 86),Z194,Z194⟩,⟨Z1322,Z6752,Z1322,Z1322⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z7427 u104 104),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,(R (R Z4191 u84 84) u86 86)⟩,⟨⟨(R u15 Z518 15),(R (R Z5757 u48 48) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1502,(R Z6890 u70 70),Z1502,Z1502⟩,⟨(R u124 (R u116 Z3111 116) 124),(R (R Z7739 u34 34) u118 118),(R u124 (R u116 Z3111 116) 124),(R u124 (R u116 Z3111 116) 124)⟩,(R Z4568 u100 100)⟩,⟨⟨(R u79 Z757 79),(R Z6162 u118 118),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1894,(R Z7061 u104 104),Z1894,Z1894⟩,Z3434,(R (R Z4969 u76 76) u100 100)⟩,⟨⟨Z1082,Z6516,Z1082,Z1082⟩,⟨Z2214,Z7216,Z2214,Z2214⟩,Z3737,(R Z5156 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5183 u48 48),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1093,(R Z6546 u34 34),Z1093,Z1093⟩,⟨Z2229,Z7227,Z2229,Z2229⟩,Z3763⟩,⟨⟨(R u65 Z232 65),(R (R Z5367 u86 86) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1327,Z6759,Z1327,Z1327⟩,⟨(R u49 Z2519 49),(R (R Z7446 u34 34) u104 104),(R u49 Z2519 49),(R u49 Z2519 49)⟩,(R Z4204 u84 84)⟩,⟨⟨(R u79 Z551 79),(R (R Z5775 u48 48) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1508,(R Z6902 u70 70),Z1508,Z1508⟩,⟨(R u63 Z3127 63),(R (R Z7746 u34 34) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4737 u76 76)⟩,⟨⟨(R u15 Z764 15),Z6186,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1911,Z7077,Z1911,Z1911⟩,Z3456,(R (R Z4980 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5225 u84 84) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1236,Z6628,Z1236,Z1236⟩,⟨Z2319,Z7247,Z2319,Z2319⟩,Z3866⟩,⟨⟨(R u15 Z320 15),Z5430,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1366,Z6818,Z1366,Z1366⟩,⟨(R u49 Z2707 49),Z7604,(R u49 Z2707 49),(R u49 Z2707 49)⟩,(R Z4263 u86 86)⟩,⟨⟨(R u15 Z634 15),Z5962,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R Z6939 u70 70) u104 104),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨Z3194,(R (R Z7780 u104 104) u118 118),Z3194,Z3194⟩,(R Z4791 u86 86)⟩,⟨⟨Z885,Z6242,Z885,Z885⟩,⟨Z1944,Z7119,Z1944,Z1944⟩,Z3527,(R (R Z5020 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5273 u48 48) u84 84) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1288,Z6700,Z1288,Z1288⟩,⟨(R u42 Z2366 42),(R Z7285 u118 118),(R u42 Z2366 42),(R u42 Z2366 42)⟩,(R (R Z4054 u76 76) u84 84)⟩,⟨⟨(R u1 Z411 1),Z5558,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1397,(R Z6837 u118 118),Z1397,Z1397⟩,⟨(R u113 Z2940 113),(R (R Z7650 u34 34) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z4322⟩,⟨⟨Z709,(R Z6056 u70 70),Z709,Z709⟩,⟨(R Z1631 u24 24),(R (R Z6993 u34 34) u70 70),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u127 Z3253 127),(R Z4900 u48 48)⟩,⟨⟨Z940,Z6336,Z940,Z940⟩,⟨Z2043,Z7139,Z2043,Z2043⟩,Z3602,(R Z5073 u86 86)⟩⟩,⟨⟨⟨Z159,(R (R Z5330 u86 86) u100 100),Z159,Z159⟩,⟨Z1304,Z6737,Z1304,Z1304⟩,⟨Z2401,(R (R Z7355 u34 34) u104 104),Z2401,Z2401⟩,(R Z4125 u86 86)⟩,⟨⟨(R u42 Z472 42),(R (R Z5712 u96 96) u100 100),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1481,(R (R Z6867 u104 104) u118 118),Z1481,Z1481⟩,⟨(R u63 Z3035 63),Z7706,(R u63 Z3035 63),(R u63 Z3035 63)⟩,Z4494⟩,⟨⟨(R u79 Z745 79),Z6124,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1812 u100 100) u115 115),Z7041,(R (R Z1812 u100 100) u115 115),(R (R Z1812 u100 100) u115 115)⟩,Z3375,(R (R Z4938 u76 76) u86 86)⟩,⟨⟨Z1038,Z6472,Z1038,Z1038⟩,⟨(R u42 Z2142 42),Z7183,(R u42 Z2142 42),(R u42 Z2142 42)⟩,Z3680,Z5114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5195 u84 84) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1100 u24 24),(R Z6556 u34 34),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2238,(R Z7231 u104 104),Z2238,Z2238⟩,Z3810⟩,⟨⟨(R u65 Z239 65),(R (R Z5373 u86 86) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1331,Z6770,Z1331,Z1331⟩,⟨(R u113 Z2536 113),(R Z7459 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R (R Z4216 u84 84) u100 100)⟩,⟨⟨(R Z562 u76 76),(R (R Z5785 u48 48) u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1512,(R Z6908 u70 70),Z1512,Z1512⟩,⟨(R u127 Z3152 127),(R (R Z7750 u34 34) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4752 u86 86)⟩,⟨⟨(R u79 Z793 79),(R Z6194 u34 34),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1920,(R Z7097 u34 34),Z1920,Z1920⟩,Z3489,(R (R Z4991 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5237 u84 84) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1259,(R Z6640 u104 104),Z1259,Z1259⟩,⟨Z2330,(R Z7252 u34 34),Z2330,Z2330⟩,Z3881⟩,⟨⟨(R u79 Z341 79),(R Z5510 u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1375,(R Z6822 u104 104),Z1375,Z1375⟩,⟨(R u113 Z2745 113),(R Z7632 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,(R (R Z4274 u86 86) u100 100)⟩,⟨⟨(R u79 Z660 79),Z5982,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z6970 u70 70),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨Z3213,Z7790,Z3213,Z3213⟩,(R Z4822 u48 48)⟩,⟨⟨Z889,(R Z6266 u104 104),Z889,Z889⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),Z7123,(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,Z3539,(R (R Z5025 u48 48) u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5288 u48 48) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1292,(R Z6714 u70 70),Z1292,Z1292⟩,⟨Z2377,Z7302,Z2377,Z2377⟩,(R Z4062 u76 76)⟩,⟨⟨Z429,(R Z5599 u96 96),Z429,Z429⟩,⟨Z1405,(R (R Z6841 u34 34) u104 104),Z1405,Z1405⟩,⟨(R u113 Z2952 113),(R Z7665 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4354 u48 48)⟩,⟨⟨(R Z718 u70 70),(R (R Z6076 u70 70) u104 104),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6997 u34 34) u70 70),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u127 Z3259 127),(R (R Z4910 u76 76) u96 96)⟩,⟨⟨(R (R Z965 u84 84) u115 115),Z6408,(R (R Z965 u84 84) u115 115),(R (R Z965 u84 84) u115 115)⟩,⟨Z2096,(R Z7157 u104 104),Z2096,Z2096⟩,Z3616,(R (R Z5078 u86 86) u100 100)⟩⟩,⟨⟨⟨Z164,(R (R Z5336 u48 48) u86 86),Z164,Z164⟩,⟨Z1308,(R Z6741 u104 104),Z1308,Z1308⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7378 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z4142⟩,⟨⟨(R Z506 u76 76),(R Z5719 u96 96),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1494,Z6873,Z1494,Z1494⟩,⟨(R u127 (R u124 Z3051 124) 127),Z7722,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩,(R Z4524 u96 96)⟩,⟨⟨(R u79 Z749 79),Z6136,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1817 u115 115),Z7045,(R Z1817 u115 115),(R Z1817 u115 115)⟩,Z3395,(R (R (R Z4942 u76 76) u86 86) u100 100)⟩,⟨⟨Z1064,Z6492,Z1064,Z1064⟩,⟨(R u42 Z2149 42),(R Z7192 u34 34),(R u42 Z2149 42),(R u42 Z2149 42)⟩,Z3710,Z5137⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5199 u84 84) u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1154 u24 24),(R Z6568 u34 34),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u42 Z2244 42),Z7237,(R u42 Z2244 42),(R u42 Z2244 42)⟩,Z3823⟩,⟨⟨Z268,(R Z5382 u86 86),Z268,Z268⟩,⟨Z1335,Z6781,Z1335,Z1335⟩,⟨(R (R (R u113 Z2540 113) u114 114) u115 115),(R Z7568 u34 34),(R (R (R u113 Z2540 113) u114 114) u115 115),(R (R (R u113 Z2540 113) u114 114) u115 115)⟩,(R Z4236 u84 84)⟩,⟨⟨Z585,(R Z5813 u48 48),Z585,Z585⟩,⟨Z1516,(R Z6917 u70 70),Z1516,Z1516⟩,⟨(R u127 Z3163 127),(R Z7755 u34 34),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R (R Z4768 u84 84) u86 86)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6208 u104 104),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1926,Z7107,Z1926,Z1926⟩,Z3496,(R (R Z5003 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5257 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1265,Z6660,Z1265,Z1265⟩,⟨Z2343,Z7260,Z2343,Z2343⟩,(R Z3984 u84 84)⟩,⟨⟨Z366,(R (R Z5532 u96 96) u100 100),Z366,Z366⟩,⟨Z1388,(R Z6827 u118 118),Z1388,Z1388⟩,⟨(R Z2776 u56 56),(R Z7636 u104 104),(R Z2776 u56 56),(R Z2776 u56 56)⟩,(R Z4284 u86 86)⟩,⟨⟨Z689,(R Z6004 u104 104),Z689,Z689⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6977 u70 70),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z3226 u128 128),Z7839,(R Z3226 u128 128),(R Z3226 u128 128)⟩,(R Z4859 u100 100)⟩,⟨⟨(R (R Z915 u86 86) u114 114),Z6280,(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,⟨Z2002,(R Z7128 u34 34),Z2002,Z2002⟩,Z3553,(R Z5046 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5314 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1296,(R Z6720 u70 70),Z1296,Z1296⟩,⟨Z2388,Z7332,Z2388,Z2388⟩,(R (R Z4080 u76 76) u96 96)⟩,⟨⟨(R u65 Z441 65),(R Z5654 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u124 Z1424 124),(R (R Z6846 u34 34) u118 118),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u113 Z2958 113),(R Z7680 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4406 u48 48)⟩,⟨⟨(R Z723 u70 70),(R Z6088 u70 70),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R (R (R Z1759 u100 100) u106 106) u114 114),(R Z7004 u70 70),(R (R (R Z1759 u100 100) u106 106) u114 114),(R (R (R Z1759 u100 100) u106 106) u114 114)⟩,Z3319,(R (R (R Z4921 u76 76) u84 84) u86 86)⟩,⟨⟨Z973,Z6436,Z973,Z973⟩,⟨(R Z2130 u106 106),(R Z7165 u118 118),(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3620,(R Z5083 u86 86)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z5348 u48 48) u86 86),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1319,Z6747,Z1319,Z1319⟩,⟨Z2493,Z7422,Z2493,Z2493⟩,(R Z4174 u48 48)⟩,⟨⟨(R Z510 u106 106),(R (R Z5728 u48 48) u96 96),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1499,Z6880,Z1499,Z1499⟩,⟨(R u124 (R u116 Z3099 116) 124),(R (R Z7734 u34 34) u104 104),(R u124 (R u116 Z3099 116) 124),(R u124 (R u116 Z3099 116) 124)⟩,(R Z4550 u96 96)⟩,⟨⟨(R u79 Z753 79),Z6150,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1836,Z7057,Z1836,Z1836⟩,Z3415,(R (R Z4951 u76 76) u86 86)⟩,⟨⟨(R Z1074 u86 86),(R Z6506 u104 104),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2189,Z7197,Z2189,Z2189⟩,Z3724,(R Z5147 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5204 u48 48) u84 84) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1181 u119 119),(R Z6604 u104 104),(R Z1181 u119 119),(R Z1181 u119 119)⟩,⟨(R u124 Z2274 124),Z7242,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3847⟩,⟨⟨Z273,(R (R Z5393 u48 48) u86 86),Z273,Z273⟩,⟨Z1339,(R Z6791 u118 118),Z1339,Z1339⟩,⟨(R u49 Z2608 49),(R Z7589 u34 34),(R u49 Z2608 49),(R u49 Z2608 49)⟩,(R Z4255 u86 86)⟩,⟨⟨Z590,(R Z5865 u48 48),Z590,Z590⟩,⟨Z1532,(R Z6934 u70 70),Z1532,Z1532⟩,⟨Z3175,(R Z7762 u34 34),Z3175,Z3175⟩,(R (R Z4780 u48 48) u84 84)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6220,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1934,Z7114,Z1934,Z1934⟩,Z3517,(R (R Z5013 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5264 u48 48) u84 84) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1283,(R Z6684 u118 118),Z1283,Z1283⟩,⟨(R u42 Z2353 42),(R Z7273 u104 104),(R u42 Z2353 42),(R u42 Z2353 42)⟩,(R Z4008 u96 96)⟩,⟨⟨(R u88 Z385 88),(R Z5541 u96 96),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1393,Z6831,Z1393,Z1393⟩,⟨Z2912,(R Z7643 u34 34),Z2912,Z2912⟩,(R (R Z4298 u48 48) u86 86)⟩,⟨⟨Z695,(R Z6024 u118 118),Z695,Z695⟩,⟨(R Z1627 u24 24),(R (R Z6985 u70 70) u104 104),(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u63 Z3233 63),(R Z4872 u48 48)⟩,⟨⟨Z925,Z6306,Z925,Z925⟩,⟨(R (R Z2028 u104 104) u119 119),(R Z7132 u34 34),(R (R Z2028 u104 104) u119 119),(R (R Z2028 u104 104) u119 119)⟩,Z3579,(R (R Z5062 u84 84) u96 96)⟩⟩,⟨⟨⟨Z141,(R (R Z5323 u48 48) u86 86),Z141,Z141⟩,⟨Z1300,(R Z6726 u70 70),Z1300,Z1300⟩,⟨(R Z2395 u106 106),(R Z7341 u118 118),(R Z2395 u106 106),(R Z2395 u106 106)⟩,(R Z4098 u76 76)⟩,⟨⟨(R u65 Z450 65),(R Z5671 u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1470,Z6851,Z1470,Z1470⟩,⟨(R u124 Z2995 124),(R Z7692 u34 34),(R u124 Z2995 124),(R u124 Z2995 124)⟩,(R Z4432 u100 100)⟩,⟨⟨(R u15 Z741 15),Z6108,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1770,(R (R Z7018 u70 70) u104 104),Z1770,Z1770⟩,Z3328,(R (R (R Z4927 u76 76) u84 84) u100 100)⟩,⟨⟨(R (R Z996 u24 24) u52 52),(R Z6456 u34 34),(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨Z2135,Z7177,Z2135,Z2135⟩,Z3661,Z5102⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5362 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1323,Z6753,Z1323,Z1323⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z7432 u118 118),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,(R (R Z4192 u84 84) u86 86)⟩,⟨⟨(R u15 Z519 15),(R Z5760 u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1503,(R (R Z6891 u34 34) u70 70),Z1503,Z1503⟩,⟨(R u124 (R u116 Z3112 116) 124),(R Z7740 u34 34),(R u124 (R u116 Z3112 116) 124),(R u124 (R u116 Z3112 116) 124)⟩,(R Z4634 u48 48)⟩,⟨⟨(R u15 Z759 15),Z6168,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1896,Z7067,Z1896,Z1896⟩,Z3436,(R Z4973 u76 76)⟩,⟨⟨Z1083,(R Z6526 u118 118),Z1083,Z1083⟩,⟨Z2217,(R Z7217 u34 34),Z2217,Z2217⟩,Z3738,Z5157⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5189 u48 48),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1094,(R Z6548 u34 34),Z1094,Z1094⟩,⟨Z2235,(R Z7228 u34 34),Z2235,Z2235⟩,Z3765⟩,⟨⟨(R u65 Z233 65),(R (R Z5368 u86 86) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1328,(R Z6762 u118 118),Z1328,Z1328⟩,⟨(R u49 Z2524 49),(R Z7448 u34 34),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R Z4208 u84 84)⟩,⟨⟨(R u79 Z555 79),(R Z5778 u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1509,(R Z6905 u70 70),Z1509,Z1509⟩,⟨(R u63 Z3128 63),(R Z7747 u34 34),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z4741 u76 76) u100 100)⟩,⟨⟨(R u15 Z766 15),Z6188,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1912,Z7081,Z1912,Z1912⟩,Z3460,(R (R Z4981 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5231 u48 48) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1241,(R Z6632 u104 104),Z1241,Z1241⟩,⟨Z2326,(R Z7248 u34 34),Z2326,Z2326⟩,Z3868⟩,⟨⟨(R u79 Z328 79),(R Z5464 u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1369,(R Z6819 u34 34),Z1369,Z1369⟩,⟨(R u49 Z2719 49),Z7611,(R u49 Z2719 49),(R u49 Z2719 49)⟩,(R Z4266 u86 86)⟩,⟨⟨(R u79 Z646 79),Z5964,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z6941 u70 70),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z3195,Z7782,Z3195,Z3195⟩,(R (R Z4795 u48 48) u86 86)⟩,⟨⟨Z886,Z6246,Z886,Z886⟩,⟨Z1948,Z7120,Z1948,Z1948⟩,Z3531,(R Z5021 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5276 u84 84) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1289,(R Z6710 u118 118),Z1289,Z1289⟩,⟨(R u42 Z2367 42),Z7286,(R u42 Z2367 42),(R u42 Z2367 42)⟩,(R (R Z4056 u76 76) u84 84)⟩,⟨⟨(R u1 Z414 1),(R Z5562 u48 48),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1399,Z6838,Z1399,Z1399⟩,⟨(R u113 Z2943 113),(R Z7651 u34 34),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4326 u96 96)⟩,⟨⟨Z710,(R (R Z6062 u34 34) u70 70),Z710,Z710⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z6994 u34 34) u70 70) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z3255 127),(R (R Z4905 u76 76) u86 86)⟩,⟨⟨Z941,(R Z6342 u118 118),Z941,Z941⟩,⟨(R Z2053 u56 56),Z7140,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3613,(R Z5074 u86 86)⟩⟩,⟨⟨⟨Z160,(R Z5331 u86 86),Z160,Z160⟩,⟨Z1305,(R Z6738 u34 34),Z1305,Z1305⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7356 u34 34),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R Z4126 u86 86)⟩,⟨⟨(R u42 Z475 42),(R (R (R Z5713 u48 48) u96 96) u100 100),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1482,(R Z6868 u104 104),Z1482,Z1482⟩,⟨(R u63 Z3037 63),(R Z7713 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4498 u48 48)⟩,⟨⟨(R u79 Z746 79),Z6128,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1813 u100 100),Z7042,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z3378,(R (R Z4939 u76 76) u86 86)⟩,⟨⟨Z1045,Z6474,Z1045,Z1045⟩,⟨(R u42 Z2143 42),(R Z7186 u118 118),(R u42 Z2143 42),(R u42 Z2143 42)⟩,Z3690,(R Z5127 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5196 u84 84) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1129,(R (R Z6562 u34 34) u118 118),Z1129,Z1129⟩,⟨Z2240,Z7233,Z2240,Z2240⟩,Z3813⟩,⟨⟨Z261,(R (R Z5374 u86 86) u100 100),Z261,Z261⟩,⟨Z1332,(R Z6772 u104 104),Z1332,Z1332⟩,⟨(R u113 Z2537 113),(R (R Z7472 u104 104) u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R Z4218 u84 84)⟩,⟨⟨Z579,(R Z5792 u48 48),Z579,Z579⟩,⟨Z1513,(R (R Z6910 u70 70) u104 104),Z1513,Z1513⟩,⟨(R u127 Z3153 127),(R (R (R Z7752 u34 34) u104 104) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4758 u100 100)⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z6196 u34 34),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1922,Z7098,Z1922,Z1922⟩,Z3491,(R Z4996 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5238 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1260,(R Z6652 u104 104),Z1260,Z1260⟩,⟨Z2338,(R (R Z7255 u34 34) u118 118),Z2338,Z2338⟩,Z3882⟩,⟨⟨(R u79 Z344 79),Z5520,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1376,Z6823,Z1376,Z1376⟩,⟨(R (R Z2750 u118 118) u119 119),(R Z7633 u34 34),(R (R Z2750 u118 118) u119 119),(R (R Z2750 u118 118) u119 119)⟩,(R (R Z4276 u86 86) u100 100)⟩,⟨⟨Z669,Z5984,Z669,Z669⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6971 u70 70),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z3222,(R (R Z7825 u104 104) u118 118),Z3222,Z3222⟩,(R (R Z4849 u96 96) u100 100)⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u114 114),Z6270,(R (R (R Z912 u84 84) u86 86) u114 114),(R (R (R Z912 u84 84) u86 86) u114 114)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),Z7124,(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,Z3540,(R Z5028 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5299 u48 48) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1293,(R Z6715 u70 70),Z1293,Z1293⟩,⟨Z2378,(R Z7305 u118 118),Z2378,Z2378⟩,(R Z4066 u76 76)⟩,⟨⟨(R u65 Z434 65),(R Z5608 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1406,(R Z6842 u34 34),Z1406,Z1406⟩,⟨(R u113 Z2953 113),(R (R Z7671 u104 104) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4366⟩,⟨⟨(R Z719 u70 70),(R Z6080 u70 70),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z6999 u34 34) u70 70) u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R u127 (R Z3263 u119 119) 127) u128 128),(R (R Z4911 u76 76) u100 100)⟩,⟨⟨(R (R Z966 u84 84) u115 115),(R Z6410 u34 34),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨Z2109,Z7158,Z2109,Z2109⟩,Z3617,(R Z5079 u86 86)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5340 u86 86),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1315,Z6743,Z1315,Z1315⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7382 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R Z4146 u96 96)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5720 u96 96),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1495,Z6874,Z1495,Z1495⟩,⟨(R u127 Z3056 127),(R Z7725 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4536 u96 96)⟩,⟨⟨(R u79 Z750 79),Z6140,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1823,(R Z7046 u104 104),Z1823,Z1823⟩,Z3397,(R (R Z4943 u76 76) u86 86)⟩,⟨⟨(R Z1070 u86 86),(R Z6494 u34 34),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u42 Z2152 42),Z7193,(R u42 Z2152 42),(R u42 Z2152 42)⟩,Z3715,(R (R Z5138 u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5200 u84 84) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1156 88),(R Z6576 u104 104),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u42 Z2246 42),Z7239,(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3830⟩,⟨⟨Z270,(R Z5384 u86 86),Z270,Z270⟩,⟨Z1336,(R Z6783 u34 34),Z1336,Z1336⟩,⟨(R u49 Z2546 49),Z7577,(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R (R Z4238 u48 48) u84 84)⟩,⟨⟨Z586,(R Z5824 u48 48),Z586,Z586⟩,⟨Z1519,(R Z6920 u70 70),Z1519,Z1519⟩,⟨(R u127 Z3164 127),(R Z7758 u34 34),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4770 u84 84)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6212,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1927,(R Z7108 u34 34),Z1927,Z1927⟩,Z3500,(R (R Z5006 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5258 u84 84) u96 96) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1273,Z6672,Z1273,Z1273⟩,⟨Z2345,(R Z7263 u118 118),Z2345,Z2345⟩,(R Z3986 u86 86)⟩,⟨⟨(R Z374 u24 24),(R Z5533 u96 96),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1389,Z6828,Z1389,Z1389⟩,⟨Z2778,Z7639,Z2778,Z2778⟩,(R Z4290 u86 86)⟩,⟨⟨Z690,Z6008,Z690,Z690⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6978 u70 70),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z3227 u118 118) u128 128),Z7845,(R (R Z3227 u118 118) u128 128),(R (R Z3227 u118 118) u128 128)⟩,(R Z4863 u100 100)⟩,⟨⟨Z917,(R Z6286 u118 118),Z917,Z917⟩,⟨(R (R Z2024 u104 104) u119 119),(R Z7129 u34 34),(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,Z3557,(R (R Z5053 u48 48) u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5315 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1297,(R (R Z6721 u34 34) u70 70),Z1297,Z1297⟩,⟨Z2389,(R Z7333 u34 34),Z2389,Z2389⟩,(R (R Z4084 u76 76) u100 100)⟩,⟨⟨(R u65 Z446 65),(R (R Z5659 u48 48) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z6847 u34 34),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2965,(R Z7688 u34 34),Z2965,Z2965⟩,Z4419⟩,⟨⟨(R u15 Z726 15),(R Z6100 u70 70),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R Z7007 u70 70) u118 118),(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,Z3320,(R (R Z4923 u76 76) u84 84)⟩,⟨⟨Z978,Z6448,Z978,Z978⟩,⟨(R Z2131 u106 106),(R Z7172 u118 118),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3644,(R (R Z5084 u48 48) u86 86)⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R Z5352 u86 86) u96 96),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1320,Z6749,Z1320,Z1320⟩,⟨(R (R Z2501 u104 104) u128 128),Z7423,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z4186⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z5739 u48 48) u96 96),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1500,(R Z6883 u118 118),Z1500,Z1500⟩,⟨(R u124 (R u116 Z3105 116) 124),(R Z7735 u34 34),(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩,(R Z4552 u96 96)⟩,⟨⟨(R u79 Z754 79),Z6152,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1871,(R Z7058 u34 34),Z1871,Z1871⟩,Z3418,(R Z4966 u76 76)⟩,⟨⟨Z1075,Z6512,Z1075,Z1075⟩,⟨Z2191,(R Z7200 u118 118),Z2191,Z2191⟩,Z3733,(R Z5148 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5207 u84 84) u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u120 (R u88 Z1218 88) 120),Z6610,(R u120 (R u88 Z1218 88) 120),(R u120 (R u88 Z1218 88) 120)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),Z7243,(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,Z3848⟩,⟨⟨Z300,(R (R Z5404 u48 48) u86 86),Z300,Z300⟩,⟨Z1340,Z6806,Z1340,Z1340⟩,⟨(R u49 Z2610 49),(R (R Z7590 u34 34) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,(R Z4258 u86 86)⟩,⟨⟨(R u15 Z621 15),Z5938,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1533,(R Z6935 u70 70),Z1533,Z1533⟩,⟨Z3177,(R (R Z7764 u34 34) u118 118),Z3177,Z3177⟩,(R Z4785 u86 86)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6228 u118 118),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1938,(R Z7116 u118 118),Z1938,Z1938⟩,Z3521,(R (R Z5015 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5267 u84 84) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1285,Z6686,Z1285,Z1285⟩,⟨(R u42 Z2354 42),(R (R Z7276 u104 104) u118 118),(R u42 Z2354 42),(R u42 Z2354 42)⟩,(R Z4012 u100 100)⟩,⟨⟨(R u88 Z396 88),(R (R Z5547 u48 48) u100 100),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1394,(R Z6832 u104 104),Z1394,Z1394⟩,⟨(R u49 Z2920 49),(R (R Z7645 u34 34) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R (R Z4300 u48 48) u86 86)⟩,⟨⟨Z703,Z6028,Z703,Z703⟩,⟨(R Z1628 u24 24),(R Z6987 u70 70),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u63 Z3234 63),(R Z4879 u48 48)⟩,⟨⟨Z934,(R Z6310 u34 34),Z934,Z934⟩,⟨Z2031,(R Z7133 u34 34),Z2031,Z2031⟩,Z3589,(R (R Z5063 u84 84) u100 100)⟩⟩,⟨⟨⟨Z146,(R Z5327 u86 86),Z146,Z146⟩,⟨Z1301,(R (R Z6729 u70 70) u118 118),Z1301,Z1301⟩,⟨(R Z2396 u106 106),(R Z7343 u34 34),(R Z2396 u106 106),(R Z2396 u106 106)⟩,(R Z4100 u76 76)⟩,⟨⟨(R u65 Z452 65),Z5679,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1471,(R Z6854 u118 118),Z1471,Z1471⟩,⟨(R u124 Z3004 124),(R Z7696 u34 34),(R u124 Z3004 124),(R u124 Z3004 124)⟩,(R Z4454 u48 48)⟩,⟨⟨(R u79 Z742 79),Z6110,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1787,(R (R (R Z7020 u70 70) u104 104) u118 118),Z1787,Z1787⟩,Z3352,(R (R Z4928 u76 76) u84 84)⟩,⟨⟨Z1023,Z6464,Z1023,Z1023⟩,⟨(R u42 Z2137 42),(R Z7178 u34 34),(R u42 Z2137 42),(R u42 Z2137 42)⟩,Z3663,Z5103⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z5363 u86 86) u96 96) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1324,(R Z6754 u34 34),Z1324,Z1324⟩,⟨(R u49 Z2512 49),Z7439,(R u49 Z2512 49),(R u49 Z2512 49)⟩,(R Z4196 u84 84)⟩,⟨⟨(R u15 Z525 15),(R Z5762 u100 100),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1504,(R Z6896 u70 70),Z1504,Z1504⟩,⟨(R u124 (R u116 Z3117 116) 124),(R (R Z7741 u34 34) u104 104),(R u124 (R u116 Z3117 116) 124),(R u124 (R u116 Z3117 116) 124)⟩,(R Z4718 u48 48)⟩,⟨⟨(R u15 Z760 15),Z6170,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1900,Z7070,Z1900,Z1900⟩,Z3437,(R Z4974 u76 76)⟩,⟨⟨Z1084,Z6532,Z1084,Z1084⟩,⟨Z2218,Z7218,Z2218,Z2218⟩,Z3739,Z5159⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18903 ok18903)
