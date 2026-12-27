import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s31459 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 882795696850763796) (lf 57349)) (node (lf 11208532105) (lf 1116971880478375952) (lf 9003002015344788996178) (lf 11208532105)) (node (lf 1062970472097464460) (lf 13422460972) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 136355885498596) (lf 882782499154460684) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 13490004103) (lf 13087244312) (lf 765703207124287526) (lf 13490004103)) (node (lf 837769598262853778) (lf 5637373976) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 119311441748167) (lf 1116998268757737524) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852565098911132447113276) (lf 909832139498405930) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1543675923) (lf 117660831105076) (lf 1098993768806121554) (lf 1543675923)) (node (lf 7010609527555859234970) (lf 113263388508184) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942187) (lf 1080966172667183162) (lf 942187) (lf 942187)) (node (lf 3522841) (lf 5460866824533992112136) (lf 3522841) (lf 3522841))) (node (node (lf 14698111115) (lf 113263389204558) (lf 8117450199120411656248) (lf 14698111115)) (node (lf 125907840344261) (lf 1116998268757737500) (lf 125907840344261) (lf 125907840344261)) (node (lf 9224444023324234301610) (lf 981902380201885782) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3195211) (lf 6936642381429482881036) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335431) (lf 89619861569552) (lf 6789167512429386874900) (lf 1335431)) (node (lf 1053944579064422562) (lf 1116971880478572560) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 22549217296) (lf 8322187308) (lf 22549217296) (lf 22549217296)) (node (lf 16577880247) (lf 891794096455729172) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624369291) (lf 113262784528412) (lf 972870989006962730) (lf 13624369291)) (node (lf 93091568025198314593337364) (lf 136347495268376) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526426865689) (lf 113255335444532) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056439) (lf 1062954527768805432) (lf 2056439) (lf 2056439))) (node (node (lf 15944596496403) (lf 107214598537270) (lf 7969822193439333613606) (lf 15944596496403)) (node (lf 35738221977645) (lf 117656066375704) (lf 35738221977645) (lf 35738221977645)) (node (lf 8929278100447367282850) (lf 8043708263219759530048) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309863) (lf 9002677715489687502856) (lf 3309863) (lf 3309863))) (node (node (lf 270351) (lf 113262784905294) (lf 9003002001051137835064) (lf 270351)) (node (lf 127008023060679) (lf 963883575726948380) (lf 127008023060679) (lf 127008023060679)) (node (lf 131957302001868) (lf 1080981565829988436) (lf 131957302001868) (lf 131957302001868)) (node (lf 3391829) (lf 972867688861466636) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10000343173) (lf 963859940119330832) (lf 7305757411287486660628) (lf 10000343173)) (node (lf 11142328850567594819598) (lf 927851484065415184) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 981902380672499858) (lf 900825490267832366) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136905775325369) (lf 105015978262588) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 112159649513604) (lf 105564055535660) (lf 990893084097871928) (lf 112159649513604)) (node (lf 7010591510958326464662) (lf 5637570584) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003542139091) (lf 119855089664052) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249018049) (lf 909835982755938374) (lf 17249018049) (lf 17249018049))) (node (node (lf 10000416900) (lf 112163072270400) (lf 6789203553321033809962) (lf 10000416900)) (node (lf 516155) (lf 131948911886364) (lf 516155) (lf 516155)) (node (lf 7449944167) (lf 119860459274330) (lf 7449944167) (lf 7449944167)) (node (lf 3326259) (lf 6789167505832317108232) (lf 3326259) (lf 3326259))) (node (node (lf 1237135) (lf 1080983770423492698) (lf 9002956967253887303740) (lf 1237135)) (node (lf 972888033719779464) (lf 109962840096812) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8855513644349823500462) (lf 630578720997998600) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3539291) (lf 7453313345080875483148) (lf 3539291) (lf 3539291)))) (node (node (node (lf 10134560903) (lf 107214866432024) (lf 8707754996888236507156) (lf 10134560903)) (node (lf 1974465) (lf 79173159387152) (lf 1974465) (lf 1974465)) (node (lf 51133264076821) (lf 112162400288820) (lf 51133264076821) (lf 51133264076821)) (node (lf 8255135803) (lf 129755191214188) (lf 8255135803) (lf 8255135803))) (node (node (lf 7600842263877932630150) (lf 95668450787374) (lf 972885282658123844) (lf 7600842263877932630150)) (node (lf 12953526455) (lf 109964048203800) (lf 12953526455) (lf 12953526455)) (node (lf 1567320846287716380) (lf 1080973873946427446) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 3293449) (lf 115455701016658) (lf 3293449) (lf 3293449))) (node (node (lf 48929945329673) (lf 13691846819) (lf 9002839868166017318962) (lf 48929945329673)) (node (lf 12953526433) (lf 136347495333916) (lf 12953526433) (lf 12953526433)) (node (lf 1621361843598311524) (lf 1117010368754810966) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3506497) (lf 7748479262460251439112) (lf 3506497) (lf 3506497))) (node (node (lf 1351843) (lf 112159849906192) (lf 8707809066472044118084) (lf 1351843)) (node (lf 8634004080183119200394) (lf 1080963973643681836) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16443662515) (lf 945830694914506760) (lf 16443662515) (lf 16443662515)) (node (lf 3195245) (lf 7969876222341210996748) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 548869) (lf 3441021) (lf 972867689398337556) (lf 548869)) (node (lf 1515685) (lf 864770297587662864) (lf 1515685) (lf 1515685)) (node (lf 7449731147) (lf 136352864600108) (lf 7449731147) (lf 7449731147)) (node (lf 16443654372) (lf 972854491702034444) (lf 16443654372) (lf 16443654372))) (node (node (lf 1138699) (lf 95668450738204) (lf 891803996690890790) (lf 1138699)) (node (lf 8929061901273685835922) (lf 8321728536) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 119311441649815) (lf 13422460980) (lf 119311441649815) (lf 119311441649815)) (node (lf 1056879) (lf 1062954526829281322) (lf 1056879) (lf 1056879))) (node (node (lf 5570453523) (lf 131954482479156) (lf 120957285761116) (lf 5570453523)) (node (lf 9224227823600260169882) (lf 136353133035544) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990885) (lf 963880284305670208) (lf 1990885) (lf 1990885)) (node (lf 3473693) (lf 6789032397843495747592) (lf 3473693) (lf 3473693))) (node (node (lf 18143888187405) (lf 136353133387896) (lf 8707755016679445807160) (lf 18143888187405)) (node (lf 1026932878649893058) (lf 13422460956) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 68726792429613) (lf 136353133068408) (lf 68726792429613) (lf 68726792429613)) (node (lf 3490127) (lf 8117234002149041668108) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1597579) (lf 107212047810576) (lf 8707664924895688933396) (lf 1597579)) (node (lf 33538124898317) (lf 819734302656217104) (lf 33538124898317) (lf 33538124898317)) (node (lf 22549495824) (lf 131949717749804) (lf 22549495824) (lf 22549495824)) (node (lf 9150697582724241866934) (lf 972858889748545556) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 24740152582155) (lf 119857706909724) (lf 1098971778573565994) (lf 24740152582155)) (node (lf 30239992635415) (lf 112161863352344) (lf 30239992635415) (lf 30239992635415)) (node (lf 1549304248486494232) (lf 113258019799092) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 2023615) (lf 891820484734795844) (lf 2023615) (lf 2023615))) (node (node (lf 46732801155093) (lf 112163273785402) (lf 846767996390572070) (lf 46732801155093)) (node (lf 68723839311917) (lf 136347764326424) (lf 68723839311917) (lf 68723839311917)) (node (lf 7047258181) (lf 981890277923520576) (lf 7047258181) (lf 7047258181)) (node (lf 3375405) (lf 846766899026427912) (lf 3375405) (lf 3375405))) (node (node (lf 516123) (lf 131948912214051) (lf 7305793462074738245692) (lf 516123)) (node (lf 8486466157489772093634) (lf 117653516222492) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584211023) (lf 1117012562409111636) (lf 7584211023) (lf 7584211023)) (node (lf 3424599) (lf 1098968478428069900) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11074117765) (lf 1116982327450206224) (lf 846758100785922068) (lf 11074117765)) (node (lf 11745419407) (lf 1080973871396290576) (lf 11745419407) (lf 11745419407)) (node (lf 51133264076883) (lf 109962840735790) (lf 51133264076883) (lf 51133264076883)) (node (lf 141303956054201) (lf 108862657781830) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5301739535) (lf 13691805740) (lf 882808892064038972) (lf 5301739535)) (node (lf 9076653868811560468630) (lf 136347495333912) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126020867820241098) (lf 7084387493895012302902) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3187075) (lf 990900776048754758) (lf 3187075) (lf 3187075))) (node (node (lf 3691192343) (lf 105564055699520) (lf 7969822195638356869162) (lf 3691192343)) (node (lf 1564859) (lf 112161863352348) (lf 1564859) (lf 1564859)) (node (lf 6912794663) (lf 113263120121934) (lf 6912794663) (lf 6912794663)) (node (lf 3359031) (lf 9002812823478508863496) (lf 3359031) (lf 3359031))) (node (node (lf 1318945) (lf 1117024659922944112) (lf 9003002003250161090620) (lf 1318945)) (node (lf 12175328519692063694914) (lf 102258474123308) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584194665) (lf 90169081061384) (lf 7584194665) (lf 7584194665)) (node (lf 3318163) (lf 8707691942095406694412) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208417415) (lf 113260637044760) (lf 7969939277134040809492) (lf 11208417415)) (node (lf 1466419) (lf 9150666003643397701648) (lf 1466419) (lf 1466419)) (node (lf 64327672045637) (lf 864793387331960884) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846250171) (lf 860280998456541222) (lf 16846250171) (lf 16846250171))) (node (node (lf 1140973577) (lf 109964250431534) (lf 1098986072224727108) (lf 1140973577)) (node (lf 1531963) (lf 963875879145439256) (lf 1531963) (lf 1531963)) (node (lf 778327) (lf 9150512902146787754038) (lf 778327) (lf 778327)) (node (lf 3293453) (lf 990910671653404760) (lf 3293453) (lf 3293453))) (node (node (lf 84628054144109948558278664) (lf 13423108180) (lf 9002956961756329164850) (lf 84628054144109948558278664)) (node (lf 614467) (lf 100061195714588) (lf 614467) (lf 614467)) (node (lf 7315742795) (lf 119860190216282) (lf 7315742795) (lf 7315742795)) (node (lf 3195205) (lf 9002857859474782650376) (lf 3195205) (lf 3195205))) (node (node (lf 15369281669) (lf 1080943082922508304) (lf 9003002007648207601732) (lf 15369281669)) (node (lf 130305886871749) (lf 112162668757036) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846315699) (lf 105012488110088) (lf 16846315699) (lf 16846315699)) (node (lf 3482023) (lf 8117513225325939146764) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359103) (lf 1098968478964940820) (lf 77978150488493595035746308)) (node (lf 101166211170440) (lf 819734300642934800) (lf 101166211170440) (lf 101166211170440)) (node (lf 113813078204559) (lf 131955086458924) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121147447) (lf 1098955282677751820) (lf 8121147447) (lf 8121147447))) (node (node (lf 5033517067) (lf 107214597963804) (lf 1062940782531280934) (lf 5033517067)) (node (lf 33538661834773) (lf 102258474057752) (lf 33538661834773) (lf 33538661834773)) (node (lf 972895731106496662) (lf 13422788660) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1007711) (lf 882810542271004722) (lf 1007711) (lf 1007711))) (node (node (lf 14161191059) (lf 837769590745808950) (lf 134151425392744) (lf 14161191059)) (node (lf 35738222026781) (lf 981897974504865816) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990887) (lf 109964048695360) (lf 1990887) (lf 1990887)) (node (lf 3408159) (lf 9002641686692668473352) (lf 3408159) (lf 3408159))) (node (node (lf 51131384569869) (lf 113262784577614) (lf 7969939296925250109496) (lf 51131384569869)) (node (lf 1026932878448541828) (lf 13422788636) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13429788193594314358828) (lf 1117005965339295822) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3260753) (lf 765702106002046988) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1089541) (lf 878307490117713936) (lf 7453313349478921994260) (lf 1089541)) (node (lf 1351139265865949226) (lf 900825488254566416) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 50033483997203) (lf 95663149187118) (lf 50033483997203) (lf 50033483997203)) (node (lf 66528306077753) (lf 1062930883168428052) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9887580933094851559428) (lf 136352529055772) (lf 1062947379601047602) (lf 9887580933094851559428)) (node (lf 101717107957927) (lf 1080959575597105176) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885001) (lf 136347495596084) (lf 16711885001) (lf 16711885001)) (node (lf 8658067577) (lf 945863680263340100) (lf 8658067577) (lf 8658067577))) (node (node (lf 83418980840616371656237074) (lf 981886984287633466) (lf 7748515307749944885286) (lf 83418980840616371656237074)) (node (lf 68723570810909) (lf 102258474057756) (lf 68723570810909) (lf 68723570810909)) (node (lf 16443613413) (lf 8043744292016778559552) (lf 16443613413) (lf 16443613413)) (node (lf 3359023) (lf 945846090828759048) (lf 3359023) (lf 3359023))) (node (node (lf 86441664369572614215221262) (lf 136352529055828) (lf 8117450201319434911804) (lf 86441664369572614215221262)) (node (lf 8486466157489704943750) (lf 8322187292) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194343) (lf 8855419057754612645974) (lf 16175194343) (lf 16175194343)) (node (lf 3211609) (lf 8707610877302113878028) (lf 3211609) (lf 3211609)))) (node (node (node (lf 13221798021) (lf 107212048400400) (lf 7453367392674450538516) (lf 13221798021)) (node (lf 131403384971407) (lf 112159850397712) (lf 131403384971407) (lf 131403384971407)) (node (lf 51132995625029) (lf 981880382318870574) (lf 51132995625029) (lf 51132995625029)) (node (lf 1121531563521802424) (lf 115459727548498) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 9731956871) (lf 117658683621420) (lf 972880884611612732) (lf 9731956871)) (node (lf 66524279136309) (lf 109963377033240) (lf 66524279136309) (lf 66524279136309)) (node (lf 1126020317460381850) (lf 918839889314185270) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3252619) (lf 972888576562495562) (lf 3252619) (lf 3252619))) (node (node (lf 14429642899) (lf 981891934036115520) (lf 7231970447087142141994) (lf 14429642899)) (node (lf 11806208975238779568160) (lf 105557411659804) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16577781927) (lf 113263120449614) (lf 16577781927) (lf 16577781927)) (node (lf 3391803) (lf 7453313342881852227592) (lf 3391803) (lf 3391803))) (node (node (lf 2214797329) (lf 136350381604984) (lf 7969885260326791331908) (lf 2214797329)) (node (lf 99740291233317385788735498) (lf 5637570604) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17248952557) (lf 860288693024784392) (lf 17248952557) (lf 17248952557)) (node (lf 3309923) (lf 7453331359479384997900) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1122313) (lf 117660831105048) (lf 8117540251321749930004) (lf 1122313)) (node (lf 92484965266054652776169490) (lf 95660598853656) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 102762089264516544363790356) (lf 102262903357492) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 70926889492541) (lf 882796792805621798) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10035172900632860393480) (lf 95663149309998) (lf 1098987171736354886) (lf 10035172900632860393480)) (node (lf 94905178124558541550600218) (lf 13691846680) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 17181671640) (lf 900825491073138746) (lf 17181671640) (lf 17181671640)) (node (lf 3178773) (lf 120953259155548) (lf 3178773) (lf 3178773))) (node (node (lf 1946378259) (lf 119860190797914) (lf 7453331383668640809016) (lf 1946378259)) (node (lf 1663171) (lf 112162668757020) (lf 1663171) (lf 1663171)) (node (lf 16846266603) (lf 113263388557390) (lf 16846266603) (lf 16846266603)) (node (lf 3342661) (lf 9002956938666584981512) (lf 3342661) (lf 3342661))) (node (node (lf 10847144907794593103878) (lf 79168327090192) (lf 7748542346939895201862) (lf 10847144907794593103878)) (node (lf 130305886871693) (lf 112163071459372) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727597867093) (lf 1098953083654496264) (lf 68727597867093) (lf 68727597867093)) (node (lf 3309941) (lf 1062926485121990668) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1335429) (lf 3473791) (lf 7748380189865518874644) (lf 1335429)) (node (lf 90068884532266470469812234) (lf 79170474770448) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 130855776862350) (lf 117653516222508) (lf 130855776862350) (lf 130855776862350)) (node (lf 16712130791) (lf 860285395295158292) (lf 16712130791) (lf 16712130791))) (node (node (lf 13624254603) (lf 107215269134364) (lf 846770199440359466) (lf 13624254603)) (node (lf 64325524332597) (lf 5637505048) (lf 64325524332597) (lf 64325524332597)) (node (lf 1777753) (lf 119860458373172) (lf 1777753) (lf 1777753)) (node (lf 2105595) (lf 882810542673657912) (lf 2105595) (lf 2105595))) (node (node (lf 14161240211) (lf 927841589735833654) (lf 9002812839971183280166) (lf 14161240211)) (node (lf 68723570860085) (lf 131948912214040) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925315) (lf 1080976073640771648) (lf 1925315) (lf 1925315)) (node (lf 3522847) (lf 7231790284410349322248) (lf 3522847) (lf 3522847))) (node (node (lf 85837127663781805736280076) (lf 981897981551394894) (lf 8117540271112959230008) (lf 85837127663781805736280076)) (node (lf 12027736550504384708614) (lf 131955086458908) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 131957302051044) (lf 9150566958536455831630) (lf 131957302051044) (lf 131957302051044)) (node (lf 3195219) (lf 882795696313892876) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1409392645) (lf 927831143100301328) (lf 828743702276407316) (lf 1409392645)) (node (lf 25841409253391) (lf 8855301925681393827856) (lf 25841409253391) (lf 25841409253391)) (node (lf 102158438020456222074355730) (lf 7084369475098456277038) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 113643749955258445950812216) (lf 105014770303018) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 79174300680324) (lf 13086654508) (lf 891813892295540792) (lf 79174300680324)) (node (lf 100617327796375) (lf 105557411659800) (lf 100617327796375) (lf 100617327796375)) (node (lf 67626072694811) (lf 1117010363385823284) (lf 67626072694811) (lf 67626072694811)) (node (lf 8658034753) (lf 107759119622212) (lf 8658034753) (lf 8658034753))) (node (node (lf 10000416900) (lf 102265521143866) (lf 8707755006783841157158) (lf 10000416900)) (node (lf 12886450362) (lf 113254932512796) (lf 12886450362) (lf 12886450362)) (node (lf 16443547813) (lf 1116998269026631744) (lf 16443547813) (lf 16443547813)) (node (lf 3506479) (lf 1098968478159634440) (lf 3506479) (lf 3506479))) (node (node (lf 1564833) (lf 1080981571400237142) (lf 891816087292264508) (lf 1564833)) (node (lf 119310502109321) (lf 117656066375708) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943791) (lf 1117024657305698416) (lf 16040943791) (lf 16040943791)) (node (lf 3391835) (lf 6936777489418304241676) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2617319431) (lf 95668450738200) (lf 882786897804951572) (lf 2617319431)) (node (lf 1974447) (lf 7896134284241535614992) (lf 1974447) (lf 1974447)) (node (lf 46734814781461) (lf 1116988373421981742) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615723) (lf 120957285687388) (lf 8389615723) (lf 8389615723))) (node (node (lf 13892706443) (lf 136350381572140) (lf 1098981674178215996) (lf 13892706443)) (node (lf 35737953542169) (lf 1080963973643681816) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725718605853) (lf 9150449851752004452406) (lf 68725718605853) (lf 68725718605853)) (node (lf 3350935) (lf 1062960569982378058) (lf 3350935) (lf 3350935))) (node (node (lf 963870385950048390) (lf 1116999922857476160) (lf 9002956957358282653738) (lf 963870385950048390)) (node (lf 11806492703664705568800) (lf 5637570588) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66528037642341) (lf 136352864600148) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375425) (lf 8707691939896383438856) (lf 3375425) (lf 3375425))) (node (node (lf 1581217) (lf 79168327057424) (lf 9002920942854914785348) (lf 1581217)) (node (lf 129207314784459) (lf 837769590141796396) (lf 129207314784459) (lf 129207314784459)) (node (lf 7718199347) (lf 891817738707189768) (lf 7718199347) (lf 7718199347)) (node (lf 3260777) (lf 846753702739410956) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1188959098322862084) (lf 131948912074776) (lf 8707854076080038838292) (lf 1188959098322862084)) (node (lf 102816619585683) (lf 105557411463192) (lf 102816619585683) (lf 102816619585683)) (node (lf 48934106587207) (lf 105558753935412) (lf 48934106587207) (lf 48934106587207)) (node (lf 114852675792889672658419804) (lf 1098969576328912934) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10805715085) (lf 107214597963828) (lf 972892979239518290) (lf 10805715085)) (node (lf 103916399583387) (lf 119860189937688) (lf 103916399583387) (lf 103916399583387)) (node (lf 843877) (lf 109963645714490) (lf 843877) (lf 843877)) (node (lf 3326229) (lf 129749620686943) (lf 3326229) (lf 3326229))) (node (node (lf 6107389979) (lf 131954818703472) (lf 8707709980683172020280) (lf 6107389979)) (node (lf 1459212463387459588) (lf 927847081589604380) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16040943787) (lf 119860458373204) (lf 16040943787) (lf 16040943787)) (node (lf 3260743) (lf 738671712144621580) (lf 3260743) (lf 3260743))) (node (node (lf 12282290311) (lf 79170474573840) (lf 8117540285406610391122) (lf 12282290311)) (node (lf 130306960629901) (lf 1116998268757737516) (lf 130306960629901) (lf 130306960629901)) (node (lf 64328208916533) (lf 747674510333100044) (lf 64328208916533) (lf 64328208916533)) (node (lf 3449251) (lf 765702106538917908) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 90117) (lf 3375485) (lf 891802896105521172) (lf 90117)) (node (lf 1515687) (lf 79173158928400) (lf 1098993765584797778) (lf 1515687)) (node (lf 1062970472097415308) (lf 117661166649388) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 136355885498596) (lf 891789698409218060) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 13490004101) (lf 2953076764) (lf 828753601907589158) (lf 13490004101)) (node (lf 1089973376620322978) (lf 117653515763736) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 135804250415315) (lf 105561438289972) (lf 135804250415315) (lf 135804250415315)) (node (lf 114852675792886373586534460) (lf 972870984376451114) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1812111379) (lf 119857706909748) (lf 118758262505560) (lf 1812111379)) (node (lf 9224227824150620029098) (lf 13690896408) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106994141370981130044981282) (lf 112163609378880) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375389) (lf 738667313829609480) (lf 3375389) (lf 3375389))) (node (node (lf 14698373275) (lf 13691543636) (lf 882806689014251576) (lf 14698373275)) (node (lf 112713432342661) (lf 105561438289948) (lf 112713432342661) (lf 112713432342661)) (node (lf 1941613) (lf 1117010369023246422) (lf 1941613) (lf 1941613)) (node (lf 3244363) (lf 7231790286609372577804) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597575) (lf 107212047613968) (lf 6936741465019331723284) (lf 1597575)) (node (lf 1053937981793255562) (lf 79173159125008) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 184725470298128) (lf 1080981565829988396) (lf 184725470298128) (lf 184725470298128)) (node (lf 16577781975) (lf 909808494965243924) (lf 16577781975) (lf 16577781975))) (node (node (lf 13624500363) (lf 10939432988) (lf 990885387516477482) (lf 13624500363)) (node (lf 11363716799950966136852) (lf 8321859608) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1549304248486510676) (lf 963883575726948404) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 2056431) (lf 1098979471933562936) (lf 2056431) (lf 2056431))) (node (node (lf 46731190509587) (lf 864793393975787578) (lf 828753597881057318) (lf 46731190509587)) (node (lf 35738221977629) (lf 1080983764853276696) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876069) (lf 9150512907644345892928) (lf 1876069) (lf 1876069)) (node (lf 3326247) (lf 747687707224096776) (lf 3326247) (lf 3326247))) (node (node (lf 778273) (lf 117660831105108) (lf 1062950674377801784) (lf 778273)) (node (lf 118210990497927) (lf 981897974504865820) (lf 118210990497927) (lf 118210990497927)) (node (lf 1957999) (lf 1117010363385823316) (lf 1957999) (lf 1957999)) (node (lf 3424597) (lf 990882087370981388) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074084997) (lf 981874338628845584) (lf 7453331363877431509012) (lf 11074084997)) (node (lf 11745452199) (lf 109960827142160) (lf 11745452199) (lf 11745452199)) (node (lf 1089988771729391762) (lf 864786791604420654) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 141303956283609) (lf 107764958658628) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 112159850864772) (lf 107215269134380) (lf 101166076461112) (lf 112159850864772)) (node (lf 9076653869361651925158) (lf 117653515960344) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439131) (lf 1117024657037197364) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105585) (lf 945864786217418822) (lf 2105585) (lf 2105585))) (node (node (lf 1220740) (lf 112163273834560) (lf 6936777505910978658346) (lf 1220740)) (node (lf 516151) (lf 136347495268380) (lf 516151) (lf 516151)) (node (lf 7986815079) (lf 131955087179888) (lf 7986815079) (lf 7986815079)) (node (lf 3375413) (lf 8707628889501600137224) (lf 3375413) (lf 3375413))) (node (node (lf 1564823) (lf 1117012567442522202) (lf 972880880585080892) (lf 1564823)) (node (lf 118760746303624) (lf 95663149137964) (lf 118760746303624) (lf 118760746303624)) (node (lf 1974385) (lf 860268901815189512) (lf 1974385) (lf 1974385)) (node (lf 3195229) (lf 7969822179145682452492) (lf 3195229) (lf 3195229)))) (node (node (node (lf 13355786375) (lf 105564055535640) (lf 9002902902068126203924) (lf 13355786375)) (node (lf 1974417) (lf 8855401004873196158992) (lf 1974417) (lf 1974417)) (node (lf 64327403610181) (lf 1080963973643681844) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846315739) (lf 129753378816095) (lf 16846315739) (lf 16846315739))) (node (node (lf 1187857) (lf 107214061076526) (lf 990899681167638596) (lf 1187857)) (node (lf 16711622839) (lf 112163071459352) (lf 16711622839) (lf 16711622839)) (node (lf 14832853197) (lf 109963377606710) (lf 14832853197) (lf 14832853197)) (node (lf 3326217) (lf 1062964968028889170) (lf 3326217) (lf 3326217))) (node (node (lf 48932092846101) (lf 13691846851) (lf 846774593460338738) (lf 48932092846101)) (node (lf 9445602264933595545760) (lf 8321925148) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1621361844068098150) (lf 117661166960726) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3522881) (lf 8117414143935113560072) (lf 3522881) (lf 3522881))) (node (node (lf 1368227) (lf 79170474541072) (lf 9002956971651933814852) (lf 1368227)) (node (lf 8634058123378647646346) (lf 1116992771199516716) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16577880275) (lf 972882532000006152) (lf 16577880275) (lf 16577880275)) (node (lf 3244397) (lf 8707745985290935238668) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 90119) (lf 3473789) (lf 990882087907852308) (lf 90119)) (node (lf 1351817) (lf 109960826814480) (lf 1351817) (lf 1351817)) (node (lf 5302214671) (lf 13422788652) (lf 5302214671) (lf 5302214671)) (node (lf 16645005540) (lf 990868890211549196) (lf 16645005540) (lf 16645005540))) (node (node (lf 2885787659) (lf 10939170844) (lf 909818395200405542) (lf 2885787659)) (node (lf 33538930286643) (lf 95660598984728) (lf 33538930286643) (lf 33538930286643)) (node (lf 135804116164807) (lf 119860189937716) (lf 135804116164807) (lf 135804116164807)) (node (lf 1056863) (lf 1062942977796333610) (lf 1056863) (lf 1056863))) (node (node (lf 10134659219) (lf 10939760692) (lf 1062970469345230940) (lf 10134659219)) (node (lf 1548349) (lf 13691224088) (lf 1548349) (lf 1548349)) (node (lf 1876163) (lf 981894682815184960) (lf 1876163) (lf 1876163)) (node (lf 3490077) (lf 6936606350433440595976) (lf 3490077) (lf 3490077))) (node (node (lf 33537050976269) (lf 136353133650040) (lf 9002902921859335503928) (lf 33537050976269)) (node (lf 918844288368394372) (lf 119860189937692) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 13429788193594314408036) (lf 963883575726997582) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3178833) (lf 8707529812508821061644) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1335443) (lf 819744752043212816) (lf 9002812830075578630164) (lf 1335443)) (node (lf 59927477723179) (lf 9150404794865009737744) (lf 59927477723179) (lf 59927477723179)) (node (lf 1728595) (lf 136347764326444) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 990873288258060308) (lf 2039929) (lf 2039929))) (node (node (lf 24740957888523) (lf 119859854393372) (lf 828760198977355826) (lf 24740957888523)) (node (lf 65424633258023) (lf 927837185984806936) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564384969) (lf 117653516222516) (lf 14564384969) (lf 14564384969)) (node (lf 1958079) (lf 909834889686761540) (lf 1958079) (lf 1958079))) (node (node (lf 46731190509573) (lf 927848738104918074) (lf 8707709970787567370278) (lf 46731190509573)) (node (lf 68723839311901) (lf 95660598984732) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852630117) (lf 1080969471202066496) (lf 7852630117) (lf 7852630117)) (node (lf 3391789) (lf 882795696045457416) (lf 3391789) (lf 3391789))) (node (node (lf 778267) (lf 131952334995540) (lf 7453367414664683094076) (lf 778267)) (node (lf 7896134315035445444742) (lf 119852807913500) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584210991) (lf 1117024657037197396) (lf 7584210991) (lf 7584210991)) (node (lf 3490135) (lf 6789149493632830849036) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221601413) (lf 79173158985744) (lf 8707709960891962720276) (lf 13221601413)) (node (lf 16040452263) (lf 1117002668415320080) (lf 16040452263) (lf 16040452263)) (node (lf 48933972369477) (lf 112161863663662) (lf 48933972369477) (lf 48933972369477)) (node (lf 1153058410315284696) (lf 111063493541962) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 3154239495) (lf 113260637044780) (lf 891816091318796348) (lf 3154239495)) (node (lf 1515577) (lf 8321925144) (lf 1515577) (lf 1515577)) (node (lf 990912328639266970) (lf 9150422830154240180278) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195139) (lf 1062958370959122502) (lf 3195139) (lf 3195139))) (node (node (lf 5838675991) (lf 107215269298240) (lf 828755796904312874) (lf 5838675991)) (node (lf 1564855) (lf 95663149137948) (lf 1564855) (lf 1564855)) (node (lf 16040911047) (lf 963883583377424462) (lf 16040911047) (lf 16040911047)) (node (lf 3424567) (lf 6936804508817045258248) (lf 3424567) (lf 3424567))) (node (node (lf 2214830105) (lf 1117024662070427760) (lf 1062952873401057340) (lf 2214830105)) (node (lf 12175256455500754599946) (lf 105557411659820) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8657969261) (lf 860278797419986952) (lf 8657969261) (lf 8657969261)) (node (lf 3514795) (lf 9002839847275296391180) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355901063) (lf 113262784528408) (lf 8117513229723985657876) (lf 13355901063)) (node (lf 32439284441139) (lf 1080943083728535568) (lf 32439284441139) (lf 32439284441139)) (node (lf 51132995510293) (lf 109963645501492) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846119099) (lf 860285396503117862) (lf 16846119099) (lf 16846119099))) (node (node (lf 1140957193) (lf 112163273687086) (lf 972886382169751622) (lf 1140957193)) (node (lf 33539064487979) (lf 1080969471201902616) (lf 33539064487979) (lf 33539064487979)) (node (lf 778319) (lf 1080963973643927606) (lf 778319) (lf 778319)) (node (lf 3326221) (lf 118754235899992) (lf 3326221) (lf 3326221))) (node (node (lf 84628054252200188107210772) (lf 13423370324) (lf 1098976173398753330) (lf 84628054252200188107210772)) (node (lf 680003) (lf 1116992771199516700) (lf 680003) (lf 680003)) (node (lf 7315742763) (lf 1117024662405972080) (lf 7315742763) (lf 7315742763)) (node (lf 3227973) (lf 7748515291257270468616) (lf 3227973) (lf 3227973))) (node (node (lf 125355399856260) (lf 1116971880478343184) (lf 1062957271447568452) (lf 125355399856260)) (node (lf 112713566560397) (lf 102260219002924) (lf 112713566560397) (lf 112713566560397)) (node (lf 16309182643) (lf 74773770788872) (lf 16309182643) (lf 16309182643)) (node (lf 3539313) (lf 9002956940865608237068) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 6789149498030877360148) (lf 1106053)) (node (lf 1400875) (lf 864770297587728400) (lf 1400875) (lf 1400875)) (node (lf 130855776895174) (lf 136353133035564) (lf 130855776895174) (lf 130855776895174)) (node (lf 7986798679) (lf 105014367518740) (lf 7986798679) (lf 7986798679))) (node (node (lf 9597722763) (lf 102265520603164) (lf 1098969579550310438) (lf 9597722763)) (node (lf 64325524299827) (lf 105557411594264) (lf 64325524299827) (lf 64325524299827)) (node (lf 1108004270019068054) (lf 113263388508212) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 974959) (lf 105015306682418) (lf 974959) (lf 974959))) (node (node (lf 12013723795) (lf 864791194952532022) (lf 1099008062457282668) (lf 12013723795)) (node (lf 68723839311931) (lf 1080977167783411736) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892547) (lf 927853686309896256) (lf 1892547) (lf 1892547)) (node (lf 3440927) (lf 738671711876186120) (lf 3440927) (lf 3440927))) (node (node (lf 85835946946058649289785356) (lf 963883580894396494) (lf 8117513249515194957880) (lf 85835946946058649289785356)) (node (lf 1630279) (lf 113263388508188) (lf 1630279) (lf 1630279)) (node (lf 132507057873101) (lf 8043744299713359953998) (lf 132507057873101) (lf 132507057873101)) (node (lf 3293521) (lf 801730903021076492) (lf 3293521) (lf 3293521)))) (node (node (node (lf 872488965) (lf 109962102702096) (lf 7748461254658811691028) (lf 872488965)) (node (lf 11068532865973856059404) (lf 918839886764048400) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 102158438020456222141603906) (lf 1116988373152989230) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 66528305946681) (lf 1098959680724262932) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 9887652990688889487364) (lf 10939760668) (lf 1098976176620077106) (lf 9887652990688889487364)) (node (lf 101717107957911) (lf 95665833492504) (lf 101717107957911) (lf 101717107957911)) (node (lf 136354006221000) (lf 8322187316) (lf 136354006221000) (lf 136354006221000)) (node (lf 8658067569) (lf 972885278027612228) (lf 8658067569) (lf 8658067569))) (node (node (lf 83418980840614172431630340) (lf 981891933633462330) (lf 7969876236634862157862) (lf 83418980840614172431630340)) (node (lf 68723570745373) (lf 105557411594268) (lf 68723570745373) (lf 68723570745373)) (node (lf 15906676933) (lf 9150548936441364922432) (lf 15906676933) (lf 15906676933)) (node (lf 3408175) (lf 990882087102545928) (lf 3408175) (lf 3408175))) (node (node (lf 1319067) (lf 10939760724) (lf 882808888037507132) (lf 1319067)) (node (lf 119310502125765) (lf 981902372551442460) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175194319) (lf 9150566962934502342742) (lf 16175194319) (lf 16175194319)) (node (lf 3227993) (lf 9002758782482003574796) (lf 3227993) (lf 3227993)))) (node (node (node (lf 7231862348606289805445) (lf 10938974232) (lf 7748515297854340235284) (lf 7231862348606289805445)) (node (lf 8781505959233624260750) (lf 963882480107700240) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327672045651) (lf 1080959575597416494) (lf 64327672045651) (lf 64327672045651)) (node (lf 1153058410315055288) (lf 118760074936408) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 11745239183) (lf 119857706909740) (lf 990895283121127484) (lf 11745239183)) (node (lf 35737953558553) (lf 112162400288792) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810525) (lf 7600923349557583544374) (lf 1810525) (lf 1810525)) (node (lf 3285391) (lf 990902975072010314) (lf 3285391) (lf 3285391))) (node (node (lf 12282159239) (lf 1080969474624847936) (lf 8117414162626811232298) (lf 12282159239)) (node (lf 11806492703664705601592) (lf 13422198812) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15503777959) (lf 117661166649428) (lf 15503777959) (lf 15503777959)) (node (lf 3473723) (lf 7748461248061741924360) (lf 3473723) (lf 3473723))) (node (node (lf 4362346521) (lf 136352529088632) (lf 8117459212916736180292) (lf 4362346521)) (node (lf 120410416455883) (lf 131948911951916) (lf 120410416455883) (lf 120410416455883)) (node (lf 140753663541484) (lf 860290892048072712) (lf 140753663541484) (lf 140753663541484)) (node (lf 3178857) (lf 7748479264659274694668) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13745036271623) (lf 119859854393368) (lf 972858890352525332) (lf 13745036271623)) (node (lf 92487031319406406334308386) (lf 3489890328) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 102762974726248130400632852) (lf 109964048203828) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329366109) (lf 1062954526560845862) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 9731956877) (lf 107214061338670) (lf 111061681111114) (lf 9731956877)) (node (lf 103916399648939) (lf 113263120072728) (lf 103916399648939) (lf 103916399648939)) (node (lf 14765719712) (lf 918839889582620730) (lf 14765719712) (lf 14765719712)) (node (lf 3195157) (lf 1062970465587028060) (lf 3195157) (lf 3195157))) (node (node (lf 1946378251) (lf 131954818023459) (lf 7969840217733447778360) (lf 1946378251)) (node (lf 1728707) (lf 102262903357468) (lf 1728707) (lf 1728707)) (node (lf 15906726091) (lf 1117005970976735310) (lf 15906726091) (lf 15906726091)) (node (lf 3162439) (lf 9003001974662858768392) (lf 3162439) (lf 3162439))) (node (node (lf 10847144912192639614982) (lf 864770297587531792) (lf 7969939304621831503942) (lf 10847144912192639614982)) (node (lf 130306960629957) (lf 105558753935404) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727597867061) (lf 666609717040283660) (lf 68727597867061) (lf 68727597867061)) (node (lf 3252619) (lf 1098955282677825548) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597573) (lf 3506559) (lf 8707610881700160389140) (lf 1597573)) (node (lf 102816082649227) (lf 963849490866274320) (lf 102816082649227) (lf 102816082649227)) (node (lf 1071970524325265550) (lf 119852807913516) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16712130775) (lf 860288693830090772) (lf 16712130775) (lf 16712130775))) (node (node (lf 11476787339) (lf 13423370268) (lf 882798996459388970) (lf 11476787339)) (node (lf 64325255864341) (lf 117653515894808) (lf 64325255864341) (lf 64325255864341)) (node (lf 66526426882133) (lf 131955086458932) (lf 66526426882133) (lf 66526426882133)) (node (lf 2105591) (lf 882806688410271800) (lf 2105591) (lf 2105591))) (node (node (lf 14161436819) (lf 927848737836482614) (lf 6936804525309719674918) (lf 14161436819)) (node (lf 33539064438813) (lf 136347495596056) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925283) (lf 1117004870659801152) (lf 1925283) (lf 1925283)) (node (lf 3162407) (lf 7748299118475156291592) (lf 3162407) (lf 3162407))) (node (node (lf 85837127663780156267462668) (lf 1117005968225271886) (lf 972878681561825336) (lf 85837127663780156267462668)) (node (lf 118211393167559) (lf 136353133035548) (lf 118211393167559) (lf 118211393167559)) (node (lf 1080994218402152652) (lf 981897976786665550) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3227987) (lf 891802895568650252) (lf 3227987) (lf 3227987)))) (node (node (node (lf 4630618117) (lf 79170474631184) (lf 8707691946493453205524) (lf 4630618117)) (node (lf 61026049810471) (lf 9150449830861283524624) (lf 61026049810471) (lf 61026049810471)) (node (lf 133605361377491) (lf 819750795330633774) (lf 133605361377491) (lf 133605361377491)) (node (lf 113643749955258445145505848) (lf 93469494992938) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 918813498284261508) (lf 100066497314860) (lf 909828290805055544) (lf 918813498284261508)) (node (lf 135801968418983) (lf 13422198808) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357961242) (lf 117656066375732) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8657969217) (lf 1062957271447494724) (lf 8657969217) (lf 8657969217))) (node (node (lf 10000416900) (lf 107214866972730) (lf 9002956955159259398182) (lf 10000416900)) (node (lf 1548474) (lf 5637505052) (lf 1548474) (lf 1548474)) (node (lf 15369543845) (lf 113263389507662) (lf 15369543845) (lf 15369543845)) (node (lf 3162419) (lf 6789149491433807593480) (lf 3162419) (lf 3162419))) (node (node (lf 1269911) (lf 1117010368419266646) (lf 8707755018878469062716) (lf 1269911)) (node (lf 118760746303684) (lf 1080983764853276700) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040911055) (lf 107764958093380) (lf 16040911055) (lf 16040911055)) (node (lf 3440987) (lf 6936804511016068513804) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4764803079) (lf 10939170840) (lf 8707745989688981749780) (lf 4764803079)) (node (lf 16174817455) (lf 963849490866536464) (lf 16174817455) (lf 16174817455)) (node (lf 64327135158293) (lf 837769590141796404) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615707) (lf 12819136616) (lf 8389615707) (lf 8389615707))) (node (node (lf 11745222791) (lf 136352529055788) (lf 891820489365307460) (lf 11745222791)) (node (lf 66524816023605) (lf 1116992771199516696) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725718556701) (lf 864791192335286326) (lf 68725718556701) (lf 68725718556701)) (node (lf 3178761) (lf 1098989367538212938) (lf 3178761) (lf 3178761))) (node (node (lf 31337759301641) (lf 105564056027200) (lf 1062942977796407338) (lf 31337759301641)) (node (lf 12953559225) (lf 117653515960348) (lf 12953559225) (lf 12953559225)) (node (lf 13282196226605860044900) (lf 13422788692) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408193) (lf 9002839845076273135624) (lf 3408193) (lf 3408193))) (node (node (lf 319523) (lf 819734300642705424) (lf 7969939303522319876164) (lf 319523)) (node (lf 120410282221707) (lf 864791188308672556) (lf 120410282221707) (lf 120410282221707)) (node (lf 16577896691) (lf 891787499385962504) (lf 16577896691) (lf 16577896691)) (node (lf 3309929) (lf 8707709956493916209164) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1188963496369373188) (lf 136350381572120) (lf 9003001981259928535060) (lf 1188963496369373188)) (node (lf 133603213631667) (lf 13422002200) (lf 133603213631667) (lf 133603213631667)) (node (lf 65426780905495) (lf 963875879145439284) (lf 65426780905495) (lf 65426780905495)) (node (lf 114852675792889672658419772) (lf 860288695306485802) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10805715081) (lf 102265520603188) (lf 990907377749033042) (lf 10805715081)) (node (lf 138001394393259) (lf 131954818023448) (lf 138001394393259) (lf 138001394393259)) (node (lf 876645) (lf 109963646042170) (lf 876645) (lf 876645)) (node (lf 3375385) (lf 134153237332072) (lf 3375385) (lf 3375385))) (node (node (lf 12550627475) (lf 136352865214584) (lf 9002857885863061717048) (lf 12550627475)) (node (lf 1459221259480481796) (lf 105558753935388) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846250187) (lf 131955086458964) (lf 16846250187) (lf 16846250187)) (node (lf 3293511) (lf 6124985642184786214924) (lf 3293511) (lf 3293511))) (node (node (lf 15503646887) (lf 963849490866077712) (lf 972892975212986450) (lf 15503646887)) (node (lf 1062970472097464516) (lf 105561438289964) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 112434676557187077582389300) (lf 765688908842614796) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3506553) (lf 801730903557947412) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 155653) (lf 3391869) (lf 909817294615035924) (lf 155653)) (node (lf 1368201) (lf 79168327221264) (lf 9003002018643323879512) (lf 1368201)) (node (lf 1695823) (lf 119860189937708) (lf 1695823) (lf 1695823)) (node (lf 16645005554) (lf 909804096918732812) (lf 16645005554) (lf 16645005554))) (node (node (lf 13490069641) (lf 10939105308) (lf 846768000417103910) (lf 13490069641)) (node (lf 1089971177395601554) (lf 131948911755288) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 119311441748119) (lf 13691846708) (lf 119311441748119) (lf 119311441748119)) (node (lf 1056891) (lf 990885382885965866) (lf 1056891) (lf 1056891))) (node (node (lf 3422724115) (lf 119859854393396) (lf 1062968270321975384) (lf 3422724115)) (node (lf 9224227824150620029082) (lf 117661435084824) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892581) (lf 927851487286640704) (lf 1892581) (lf 1892581)) (node (lf 3391773) (lf 6124949611188743929864) (lf 3391773) (lf 3391773))) (node (node (lf 981886983751221386) (lf 13691805780) (lf 8707746009480191049784) (lf 981886983751221386)) (node (lf 125907571875973) (lf 13691846684) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129722712109) (lf 117661435396182) (lf 62129722712109) (lf 62129722712109)) (node (lf 3260747) (lf 7305577262904345001996) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1204363) (lf 89619861700624) (lf 7231925398996240449556) (lf 1204363)) (node (lf 1053944578863022218) (lf 7084369458605781860368) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 184725470298128) (lf 1080983764853276716) (lf 184725470298128) (lf 184725470298128)) (node (lf 16577781943) (lf 945837291984273428) (lf 16577781943) (lf 16577781943))) (node (node (lf 7453250302387237781643) (lf 13086916636) (lf 93469495066666) (lf 7453250302387237781643)) (node (lf 1499191) (lf 95661001654296) (lf 1499191) (lf 1499191)) (node (lf 1549287205854937112) (lf 981897974504865844) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 2056383) (lf 882810542942093372) (lf 2056383) (lf 2056383))) (node (node (lf 29139004497941) (lf 878307492936286266) (lf 8707691956389057855526) (lf 29139004497941)) (node (lf 68723839311925) (lf 1117024657037197336) (lf 68723839311925) (lf 68723839311925)) (node (lf 7315726437) (lf 927847084676726848) (lf 7315726437) (lf 7315726437)) (node (lf 3162411) (lf 765702105733611528) (lf 3162411) (lf 3162411))) (node (node (lf 221207) (lf 119857706909780) (lf 1098979471933636664) (lf 221207)) (node (lf 127008023109831) (lf 1080977167783411740) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211051) (lf 117656066375764) (lf 7584211051) (lf 7584211051)) (node (lf 3359063) (lf 90169349570572) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221568645) (lf 981891930814890000) (lf 7969840197942238478356) (lf 13221568645)) (node (lf 11745452175) (lf 963880281084444688) (lf 11745452175) (lf 11745452175)) (node (lf 1089990970752647314) (lf 109962840408110) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 141303956283577) (lf 107763146154052) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1171471) (lf 13423108140) (lf 1062950678135930936) (lf 1171471)) (node (lf 9076653869361651925142) (lf 119852807651352) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003542139083) (lf 131949717749812) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105537) (lf 945864779774967878) (lf 2105537) (lf 2105537))) (node (node (lf 1237015) (lf 927847087293972544) (lf 6936804527508742930474) (lf 1237015)) (node (lf 516143) (lf 8321859612) (lf 516143) (lf 516143)) (node (lf 7047274567) (lf 136353133691000) (lf 7047274567) (lf 7047274567)) (node (lf 3391797) (lf 6936777487219280986120) (lf 3391797) (lf 3391797))) (node (node (lf 1564815) (lf 119857707188314) (lf 9002983988851651575868) (lf 1564815)) (node (lf 118760746287240) (lf 1080959575597105196) (lf 118760746287240) (lf 118760746287240)) (node (lf 62129856946281) (lf 666607518017028104) (lf 62129856946281) (lf 62129856946281)) (node (lf 3244381) (lf 8117396131735627300876) (lf 3244381) (lf 3244381)))) (node (node (node (lf 11208351879) (lf 107215269134360) (lf 7748542319452104507412) (lf 11208351879)) (node (lf 16174817425) (lf 963849493416689680) (lf 16174817425) (lf 16174817425)) (node (lf 48933972254741) (lf 1116992771199516724) (lf 48933972254741) (lf 48933972254741)) (node (lf 16846315707) (lf 134153237725300) (lf 16846315707) (lf 16846315707))) (node (node (lf 9346855575561) (lf 878304193596047406) (lf 107763146227780) (lf 9346855575561)) (node (lf 16711688377) (lf 927847081589604376) (lf 16711688377) (lf 16711688377)) (node (lf 14832845004) (lf 963882482657837110) (lf 14832845004) (lf 14832845004)) (node (lf 3244301) (lf 1098993765584617535) (lf 3244301) (lf 3244301))) (node (node (lf 31338296188937) (lf 113263120769102) (lf 8707709977384637136946) (lf 31338296188937)) (node (lf 565315) (lf 864791188308672540) (lf 565315) (lf 565315)) (node (lf 1621361844068098148) (lf 1080983770759037018) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3547567) (lf 846751503716155400) (lf 3547567) (lf 3547567))) (node (node (lf 1400995) (lf 963849490866044944) (lf 8117540277710028996676) (lf 1400995)) (node (lf 8634058124478159274122) (lf 864793387331960876) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880243) (lf 972852292678778888) (lf 16577880243) (lf 16577880243)) (node (lf 3309933) (lf 9002893890470824935436) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 155655) (lf 3506557) (lf 90169886441492) (lf 155655)) (node (lf 12416491657) (lf 900815592649768976) (lf 12416491657) (lf 12416491657)) (node (lf 100949364644899552838074382) (lf 13690896428) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2023543) (lf 76972794044428) (lf 2023543) (lf 2023543))) (node (node (lf 5033271307) (lf 13086654492) (lf 972868789983707174) (lf 5033271307)) (node (lf 31339638579221) (lf 3490021400) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804116066455) (lf 131954818023476) (lf 135804116066455) (lf 135804116066455)) (node (lf 1007735) (lf 860288695843356722) (lf 1007735) (lf 1007735))) (node (node (lf 10403094675) (lf 13087244340) (lf 1098999266364260444) (lf 10403094675)) (node (lf 35738222026805) (lf 113255335444504) (lf 35738222026805) (lf 35738222026805)) (node (lf 1876131) (lf 1080973874617516096) (lf 1876131) (lf 1876131)) (node (lf 3522845) (lf 630578721601978376) (lf 3522845) (lf 3522845))) (node (node (lf 51129237020685) (lf 13691805820) (lf 7969903268128231079992) (lf 51129237020685)) (node (lf 8412634141899923931268) (lf 131954818023452) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13429734148749317144620) (lf 981897974504915022) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3211601) (lf 9002677717688710758412) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597587) (lf 837759150552727568) (lf 6936804515414115024916) (lf 1597587)) (node (lf 59926403964941) (lf 819734305340571664) (lf 59926403964941) (lf 59926403964941)) (node (lf 50033618231379) (lf 837765192095268910) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528440393817) (lf 105013293416468) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 24740957921293) (lf 131952334995484) (lf 846774597486870578) (lf 24740957921293)) (node (lf 93696104730989123407855638) (lf 95663149137944) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711885015) (lf 119852807913524) (lf 16711885015) (lf 16711885015)) (node (lf 1153058960071049406) (lf 909834883244310596) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 46732801187861) (lf 102265520816186) (lf 9002857875967457067046) (lf 46732801187861)) (node (lf 33538661785629) (lf 3490021404) (lf 33538661785629) (lf 33538661785629)) (node (lf 7315693637) (lf 1116998268757901376) (lf 7315693637) (lf 7315693637)) (node (lf 3457325) (lf 891802895300214792) (lf 3457325) (lf 3457325))) (node (node (lf 188431) (lf 131954482479188) (lf 7748515319844572790844) (lf 188431)) (node (lf 8486430125394151096454) (lf 131948912214044) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449731119) (lf 131949717749844) (lf 7449731119) (lf 7449731119)) (node (lf 3539287) (lf 6936723446222775697420) (lf 3539287) (lf 3539287)))) (node (node (node (lf 11074183301) (lf 89619862355984) (lf 9002857866071852417044) (lf 11074183301)) (node (lf 96218744414351) (lf 109960827469840) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327403610195) (lf 927837186387722286) (lf 64327403610195) (lf 64327403610195)) (node (lf 1153058410315284664) (lf 111061681037386) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5301985295) (lf 10939433004) (lf 909830489828311100) (lf 5301985295)) (node (lf 35737953558581) (lf 837769590141796376) (lf 35737953558581) (lf 35737953558581)) (node (lf 1126020867820241050) (lf 837769594571014198) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3219847) (lf 1098987168514957382) (lf 3219847) (lf 3219847))) (node (node (lf 5838921751) (lf 963877535526600768) (lf 8707691958588081111082) (lf 5838921751)) (node (lf 1564847) (lf 1080959575597105180) (lf 1564847) (lf 1564847)) (node (lf 16040911015) (lf 981897981886939214) (lf 16040911015) (lf 16040911015)) (node (lf 3522871) (lf 7231952413996934955016) (lf 3522871) (lf 3522871))) (node (node (lf 2214830097) (lf 131952335093872) (lf 1098981670956892220) (lf 2214830097)) (node (lf 12175328513094792527882) (lf 13422198828) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13577380161132323242088) (lf 860280996443275272) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3162467) (lf 7231970430594467725324) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13356032135) (lf 13086916632) (lf 945837292588253204) (lf 13356032135)) (node (lf 32439150206995) (lf 1116971880747565072) (lf 32439150206995) (lf 32439150206995)) (node (lf 64327672045589) (lf 112162668757044) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727732084845) (lf 860288695038050342) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 2214731789) (lf 95663149137955) (lf 108862657855558) (lf 2214731789)) (node (lf 32439015923739) (lf 1116998268757737496) (lf 32439015923739) (lf 32439015923739)) (node (lf 17248788697) (lf 100063880314934) (lf 17248788697) (lf 17248788697)) (node (lf 3457297) (lf 1062968266563772504) (lf 3457297) (lf 3457297))) (node (node (lf 84628054252200188107210760) (lf 117661167542358) (lf 7231970454783723536440) (lf 84628054252200188107210760)) (node (lf 1614019) (lf 864793387331960860) (lf 1614019) (lf 1614019)) (node (lf 7181262891) (lf 131954818121840) (lf 7181262891) (lf 7181262891)) (node (lf 3260741) (lf 9002893888271801679880) (lf 3260741) (lf 3260741))) (node (node (lf 1368103) (lf 79173158895632) (lf 1098986069003403332) (lf 1368103)) (node (lf 130306960629963) (lf 102262903357484) (lf 130306960629963) (lf 130306960629963)) (node (lf 2007157) (lf 1062954524547579912) (lf 2007157) (lf 2007157)) (node (lf 3195253) (lf 9002983962463372509196) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 1138821) (lf 3408255) (lf 6936723450620822208532) (lf 1138821)) (node (lf 32438747504683) (lf 109960826880016) (lf 32438747504683) (lf 32438747504683)) (node (lf 113813011087502) (lf 13691224108) (lf 113813011087502) (lf 113813011087502)) (node (lf 7986667575) (lf 90169886367764) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403029131) (lf 107214866432028) (lf 801734203166572586) (lf 10403029131)) (node (lf 64324987412501) (lf 13422133272) (lf 64324987412501) (lf 64324987412501)) (node (lf 1108004270018969750) (lf 13690896436) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 974943) (lf 1062954527366152242) (lf 974943) (lf 974943))) (node (node (lf 14161207443) (lf 878307492667850806) (lf 6789167522324991524902) (lf 14161207443)) (node (lf 33539064504365) (lf 1117005965339246616) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892515) (lf 112163071623232) (lf 1892515) (lf 1892515)) (node (lf 3473695) (lf 6789068426640514777096) (lf 3473695) (lf 3473695))) (node (node (lf 85837127537679366701088780) (lf 963883583041880142) (lf 8707809059874974351416) (lf 85837127537679366701088780)) (node (lf 12027736550504854511682) (lf 13690896412) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 132507057823949) (lf 9150548944137946316878) (lf 132507057823949) (lf 132507057823949)) (node (lf 3342673) (lf 828752500785348620) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1409359877) (lf 109964250185744) (lf 7969822183543728963604) (lf 1409359877)) (node (lf 1351139265865949196) (lf 864770298930003984) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 102158438002440724053245970) (lf 95665833541678) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66527500640313) (lf 91270471475238) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 112709673787531) (lf 13087244316) (lf 846777896021753912) (lf 112709673787531)) (node (lf 135802102669491) (lf 100059182432280) (lf 135802102669491) (lf 135802102669491)) (node (lf 1794139) (lf 981902372551442484) (lf 1794139) (lf 1794139)) (node (lf 8658067521) (lf 990899676537126980) (lf 8658067521) (lf 8658067521))) (node (node (lf 83418980840616371454885892) (lf 1080966176089964602) (lf 9002893904764476096550) (lf 83418980840616371454885892)) (node (lf 12886450362) (lf 13422133276) (lf 12886450362) (lf 12886450362)) (node (lf 15906676901) (lf 963875881695756352) (lf 15906676901) (lf 15906676901)) (node (lf 3440943) (lf 90169081135112) (lf 3440943) (lf 3440943))) (node (node (lf 1319063) (lf 13087244372) (lf 8707746011679214305340) (lf 1319063)) (node (lf 110514274869385) (lf 1080981565829988380) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194287) (lf 981902374833176662) (lf 16175194287) (lf 16175194287)) (node (lf 3277145) (lf 6789167508031340363788) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1105927) (lf 13086457880) (lf 7969876226739257507860) (lf 1105927)) (node (lf 1581231) (lf 981896878617214992) (lf 1581231) (lf 1581231)) (node (lf 51132995624981) (lf 1116988373153251374) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153058410180837560) (lf 118758262431832) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 13892722831) (lf 119859854393388) (lf 103365099716668) (lf 13892722831)) (node (lf 66524816023607) (lf 927841584031383576) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605909) (lf 864791189650931766) (lf 68725718605909) (lf 68725718605909)) (node (lf 3293443) (lf 111057654505546) (lf 3293443) (lf 3293443))) (node (node (lf 14429642887) (lf 1080971125838446656) (lf 846770195413827626) (lf 14429642887)) (node (lf 96718788228421268288241696) (lf 13690634268) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1108016365720617126) (lf 119860189937748) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3506491) (lf 7969822176946659196936) (lf 3506491) (lf 3506491))) (node (node (lf 4362346513) (lf 79166716444688) (lf 9002902928456405270596) (lf 4362346513)) (node (lf 129206509478091) (lf 136347495333932) (lf 129206509478091) (lf 129206509478091)) (node (lf 7852679251) (lf 882810539452432392) (lf 7852679251) (lf 7852679251)) (node (lf 3211625) (lf 7969840193544191967244) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13745036271621) (lf 131948911812632) (lf 8707836061681529323540) (lf 13745036271621)) (node (lf 92487031301390908245950482) (lf 100059182235672) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762974726248130400518164) (lf 112163071459380) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727329366077) (lf 1062940778773078054) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 88520417976457) (lf 95668451377198) (lf 1062960573740580938) (lf 88520417976457)) (node (lf 103916399648923) (lf 13422460952) (lf 103916399648923) (lf 103916399648923)) (node (lf 17181671584) (lf 864793388674187322) (lf 17181671584) (lf 17181671584)) (node (lf 3277077) (lf 1098999263142862940) (lf 3277077) (lf 3277077))) (node (node (lf 3959660571) (lf 131954818441328) (lf 8117414170323392626744) (lf 3959660571)) (node (lf 1613893) (lf 109964048203804) (lf 1613893) (lf 1613893)) (node (lf 15906726059) (lf 113263388885070) (lf 15906726059) (lf 15906726059)) (node (lf 3211591) (lf 1062924286098735112) (lf 3211591) (lf 3211591))) (node (node (lf 12282355879) (lf 109960826683408) (lf 9002956972751445442630) (lf 12282355879)) (node (lf 121509793800333) (lf 963875879145439276) (lf 121509793800333) (lf 121509793800333)) (node (lf 66528305913909) (lf 105014367453196) (lf 66528305913909) (lf 66528305913909)) (node (lf 3375481) (lf 9003074034455920082956) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1138823) (lf 3539327) (lf 9002758786880050085908) (lf 1138823)) (node (lf 129205167022219) (lf 981863889644191760) (lf 129205167022219) (lf 129205167022219)) (node (lf 7583948817) (lf 131948912214060) (lf 7583948817) (lf 7583948817)) (node (lf 16712130743) (lf 882810540257738772) (lf 16712130743) (lf 16712130743))) (node (node (lf 13624270987) (lf 13691805724) (lf 891806195714146346) (lf 13624270987)) (node (lf 64325524299797) (lf 119852807585816) (lf 64325524299797) (lf 64325524299797)) (node (lf 48934106603545) (lf 136353133035572) (lf 48934106603545) (lf 48934106603545)) (node (lf 2105583) (lf 891817741928415288) (lf 2105583) (lf 2105583))) (node (node (lf 7748434236364146507923) (lf 107214598209590) (lf 7231952430489609371686) (lf 7748434236364146507923)) (node (lf 68723570860077) (lf 8322187288) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990851) (lf 112163071950912) (lf 1990851) (lf 1990851)) (node (lf 3211559) (lf 8117233999950018412552) (lf 3211559) (lf 3211559))) (node (node (lf 85837127663781805736230924) (lf 1117005970372755534) (lf 8707836081472738623544) (lf 85837127663781805736230924)) (node (lf 127007486189767) (lf 13691224092) (lf 127007486189767) (lf 127007486189767)) (node (lf 131957302051020) (lf 1080977168588996686) (lf 131957302051020) (lf 131957302051020)) (node (lf 3277139) (lf 909817294078165004) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4630683653) (lf 89619862028304) (lf 9002839851673342902292) (lf 4630683653)) (node (lf 11142112669538808283150) (lf 864770301614358544) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 120410953375891) (lf 7084387489496965791790) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905775554777) (lf 105015307173938) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 918813498284261508) (lf 100060054863916) (lf 945857087824085048) (lf 918813498284261508)) (node (lf 135801968418967) (lf 13690634264) (lf 135801968418967) (lf 135801968418967)) (node (lf 104576584825608357357895706) (lf 1080983764853276724) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249018097) (lf 1098986074036666436) (lf 17249018097) (lf 17249018097))) (node (node (lf 1220754) (lf 109964049014848) (lf 1062940778773151782) (lf 1220754)) (node (lf 1573053) (lf 117653515894812) (lf 1573053) (lf 1573053)) (node (lf 1099008066820014244) (lf 13691846740) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3195187) (lf 6936723444023752441864) (lf 3195187) (lf 3195187))) (node (node (lf 1269903) (lf 117660831416406) (lf 909830485801779260) (lf 1269903)) (node (lf 972888033719779464) (lf 136347764326428) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040911023) (lf 134153237332063) (lf 16040911023) (lf 16040911023)) (node (lf 3473755) (lf 7231952416195958210572) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4765048839) (lf 100066497314840) (lf 9002893894868871446548) (lf 4765048839)) (node (lf 16174669969) (lf 981863889644453904) (lf 16174669969) (lf 16174669969)) (node (lf 51133264076869) (lf 864791188308672564) (lf 51133264076869) (lf 51133264076869)) (node (lf 8389615675) (lf 11006705759) (lf 8389615675) (lf 8389615675))) (node (node (lf 13892706439) (lf 10939760684) (lf 909834887874822212) (lf 13892706439)) (node (lf 66524279119897) (lf 100063880069144) (lf 66524279119897) (lf 66524279119897)) (node (lf 1567320846287716436) (lf 112163609296950) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 3211529) (lf 972892974609006674) (lf 3211529) (lf 3211529))) (node (node (lf 18143619751945) (lf 107215269625920) (lf 6936804531906789441586) (lf 18143619751945)) (node (lf 12953559201) (lf 119852807651356) (lf 12953559201) (lf 12953559201)) (node (lf 13282196226605860044900) (lf 981902379933450326) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440961) (lf 7231970428395444469768) (lf 3440961) (lf 3440961))) (node (node (lf 352291) (lf 864770297587499024) (lf 8117513256112264724548) (lf 352291)) (node (lf 129207314800843) (lf 109963377033260) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846332147) (lf 909801897895477256) (lf 16846332147) (lf 16846332147)) (node (lf 3342697) (lf 9002857861673805905932) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1188963496839159814) (lf 136352529055768) (lf 1062930883168501780) (lf 1188963496839159814)) (node (lf 133602945163411) (lf 13690437656) (lf 133602945163411) (lf 133602945163411)) (node (lf 103367511432038939215151126) (lf 981890277923356724) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 114852675792889672658288700) (lf 882810541734133802) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 720655664502898824) (lf 13423370292) (lf 115459727622226) (lf 720655664502898824)) (node (lf 102816351084699) (lf 136352864600088) (lf 102816351084699) (lf 102816351084699)) (node (lf 876647) (lf 963882482926272570) (lf 876647) (lf 876647)) (node (lf 3424537) (lf 134148204068959) (lf 3424537) (lf 3424537))) (node (node (lf 14698111123) (lf 13423108220) (lf 7748515317645549535288) (lf 14698111123)) (node (lf 11953940565910645915652) (lf 963875879145439260) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846250155) (lf 136353133035604) (lf 16846250155) (lf 16846250155)) (node (lf 3342663) (lf 6567707499954620760076) (lf 3342663) (lf 3342663))) (node (node (lf 8486322024707295297670) (lf 981863889643995152) (lf 8707836095766389784658) (lf 8486322024707295297670)) (node (lf 990904631520952460) (lf 13691846700) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 112434528969722038816768052) (lf 860288693293219852) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 3539321) (lf 828752501322219540) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 945846091634065428) (lf 286725)) (node (lf 12416508041) (lf 819734300642869264) (lf 1099008059235991656) (lf 12416508041)) (node (lf 5302214727) (lf 131954818023468) (lf 5302214727) (lf 5302214727)) (node (lf 136355885498596) (lf 945832893937762316) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 900799099506311300) (lf 4496654364) (lf 882796797436133414) (lf 900799099506311300)) (node (lf 1089973376418857106) (lf 136347495137304) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 135804250415303) (lf 113263120072756) (lf 135804250415303) (lf 135804250415303)) (node (lf 1056887) (lf 105014769811498) (lf 1056887) (lf 1056887))) (node (node (lf 5570207763) (lf 131952334995508) (lf 1098997067341004888) (lf 5570207763)) (node (lf 9224227824150619963546) (lf 131955086458904) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925349) (lf 109964048367680) (lf 1925349) (lf 1925349)) (node (lf 3440925) (lf 6567671468958578475016) (lf 3440925) (lf 3440925))) (node (node (lf 51129237069845) (lf 131955086876784) (lf 9002893914660080746552) (lf 51129237069845)) (node (lf 125907840311429) (lf 113263120072732) (lf 125907840311429) (lf 125907840311429)) (node (lf 68727060930605) (lf 1117024662674407536) (lf 68727060930605) (lf 68727060930605)) (node (lf 3293515) (lf 7748299120674179547148) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1335435) (lf 89619861766160) (lf 7748434233061047418900) (lf 1335435)) (node (lf 8633913991695749628042) (lf 900819990696345616) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 184725470298128) (lf 1117024657037197356) (lf 184725470298128) (lf 184725470298128)) (node (lf 16577650871) (lf 972858889278578708) (lf 16577650871) (lf 16577650871))) (node (node (lf 1155085) (lf 117660831105052) (lf 1062942981554536490) (lf 1155085)) (node (lf 31339772796967) (lf 837765192095219736) (lf 31339772796967) (lf 31339772796967)) (node (lf 1549304248486510616) (lf 1117005965339246644) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 2023663) (lf 105015977771068) (lf 2023663) (lf 2023663))) (node (node (lf 46731190542357) (lf 109964250529850) (lf 7231970444888118886438) (lf 46731190542357)) (node (lf 35738221912093) (lf 131949717749784) (lf 35738221912093) (lf 35738221912093)) (node (lf 7852597349) (lf 963875879145603136) (lf 7852597349) (lf 7852597349)) (node (lf 3309867) (lf 828752500516913160) (lf 3309867) (lf 3309867))) (node (node (lf 221199) (lf 119859854393428) (lf 9003074058645175894072) (lf 221199)) (node (lf 118211393151111) (lf 1117005965339246620) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584211047) (lf 1080983764853276756) (lf 7584211047) (lf 7584211047)) (node (lf 3408215) (lf 1062939681409040396) (lf 3408215) (lf 3408215)))) (node (node (node (lf 10000375941) (lf 1080953530431176720) (lf 8117414150532183326740) (lf 10000375941)) (node (lf 16040452267) (lf 981894679593959440) (lf 16040452267) (lf 16040452267)) (node (lf 8929206034056095482002) (lf 1080973873409556526) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905641107641) (lf 108864470286406) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3154255887) (lf 13423370284) (lf 1098979475154960440) (lf 3154255887)) (node (lf 9076653869361651826838) (lf 131948911951896) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003407855819) (lf 136347764326452) (lf 138003407855819) (lf 138003407855819)) (node (lf 3162371) (lf 972886377539240006) (lf 3162371) (lf 3162371))) (node (node (lf 1677910023) (lf 927848738507571264) (lf 7231952432688632627242) (lf 1677910023)) (node (lf 1581247) (lf 95661001654300) (lf 1581247) (lf 1581247)) (node (lf 7047274535) (lf 13691846780) (lf 7047274535) (lf 7047274535)) (node (lf 3424565) (lf 8707664918298619166728) (lf 3424565) (lf 3424565))) (node (node (lf 855771900466610318) (lf 119859854671962) (lf 990895279094595644) (lf 855771900466610318)) (node (lf 1663051) (lf 100059182432300) (lf 1663051) (lf 1663051)) (node (lf 7584211053) (lf 105014367420424) (lf 7584211053) (lf 7584211053)) (node (lf 3277149) (lf 828739304229896204) (lf 3277149) (lf 3277149)))) (node (node (node (lf 13355835527) (lf 13423370264) (lf 9002920916466635718676) (lf 13355835527)) (node (lf 131954281660560) (lf 981863891926204432) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327403610133) (lf 100063880069172) (lf 64327403610133) (lf 64327403610133)) (node (lf 16846250203) (lf 134151425392735) (lf 16846250203) (lf 16846250203))) (node (node (lf 1140973581) (lf 878307492130979886) (lf 1062957275205697604) (lf 1140973581)) (node (lf 136352328261814) (lf 105558753935384) (lf 136352328261814) (lf 136352328261814)) (node (lf 778331) (lf 1117004869988712502) (lf 778331) (lf 778331)) (node (lf 3260685) (lf 1098993765584724050) (lf 3260685) (lf 3260685))) (node (node (lf 48932092846089) (lf 113263121031246) (lf 9002893911361545863218) (lf 48932092846089)) (node (lf 581699) (lf 112162400288796) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 1117012567778066522) (lf 1925227) (lf 1925227)) (node (lf 3178821) (lf 8707709954294892953608) (lf 3178821) (lf 3178821))) (node (node (lf 1466531) (lf 981863889643962384) (lf 9002983993249698086980) (lf 1466531)) (node (lf 121509793849541) (lf 109963645501484) (lf 121509793849541) (lf 121509793849541)) (node (lf 16846315731) (lf 990866691188293640) (lf 16846315731) (lf 16846315731)) (node (lf 3285391) (lf 7969939272735994298380) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155659) (lf 3539325) (lf 1062939681945911316) (lf 155659)) (node (lf 1515657) (lf 783705505637187600) (lf 1515657) (lf 1515657)) (node (lf 131405532717255) (lf 117661435084844) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121147479) (lf 1062926485121916940) (lf 8121147479) (lf 8121147479))) (node (node (lf 2885902347) (lf 100066497314844) (lf 91270471811110) (lf 2885902347)) (node (lf 64325255864371) (lf 100059182366744) (lf 64325255864371) (lf 64325255864371)) (node (lf 1108004270019068102) (lf 136352864600116) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1007727) (lf 860290894866645042) (lf 1007727) (lf 1007727))) (node (node (lf 12013707411) (lf 837769597188259894) (lf 129753378816104) (lf 12013707411)) (node (lf 35738222026797) (lf 963883575726948376) (lf 35738222026797) (lf 35738222026797)) (node (lf 1925351) (lf 1117002671636545600) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 8707493781512778776584) (lf 3359007) (lf 3359007))) (node (node (lf 51131384569877) (lf 113260637093966) (lf 9002920936257845018680) (lf 51131384569877)) (node (lf 1026930679425286276) (lf 136352864600092) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13429788193594314407980) (lf 1080977167783460942) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3244369) (lf 747687707492532236) (lf 3244369) (lf 3244369)))) (node (node (node (lf 7158066364012550996100) (lf 864780748316999696) (lf 7231952420594004721684) (lf 7158066364012550996100)) (node (lf 59927477723149) (lf 900822189719633936) (lf 59927477723149) (lf 59927477723149)) (node (lf 47834460741651) (lf 112161863401518) (lf 47834460741651) (lf 47834460741651)) (node (lf 66528306077785) (lf 81370840555540) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 24740957888517) (lf 136350381572124) (lf 891810593760657458) (lf 24740957888517)) (node (lf 93696104730989123407757334) (lf 981880382318559256) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 136903762043081) (lf 131948912214068) (lf 136903762043081) (lf 136903762043081)) (node (lf 2105473) (lf 945863686705791044) (lf 2105473) (lf 2105473))) (node (node (lf 83418980732527781374738436) (lf 107214866645050) (lf 7305793449980110340134) (lf 83418980732527781374738436)) (node (lf 68723570810925) (lf 100059182366748) (lf 68723570810925) (lf 68723570810925)) (node (lf 7852564549) (lf 105561438453824) (lf 7852564549) (lf 7852564549)) (node (lf 3506477) (lf 909817293809729544) (lf 3506477) (lf 3506477))) (node (node (lf 778263) (lf 136350381572180) (lf 7969876248729490063420) (lf 778263)) (node (lf 8486466154191170060422) (lf 136347495596060) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194347) (lf 136347764326484) (lf 16175194347) (lf 16175194347)) (node (lf 3178841) (lf 747674510937079820) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13221666949) (lf 79173159247888) (lf 7305793440084505690132) (lf 13221666949)) (node (lf 131403384971431) (lf 927853683088670736) (lf 131403384971431) (lf 131403384971431)) (node (lf 48933972369429) (lf 963865983540953134) (lf 48933972369429) (lf 48933972369429)) (node (lf 9445854497302812229816) (lf 115461540053074) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 9731956875) (lf 13086916652) (lf 945859286847340604) (lf 9731956875)) (node (lf 31339772813337) (lf 864791188308672536) (lf 31339772813337) (lf 31339772813337)) (node (lf 1126020867820175514) (lf 900825490804703286) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3227907) (lf 945866978798223434) (lf 3227907) (lf 3227907))) (node (node (lf 12282159251) (lf 981890282822516800) (lf 9002839863767970807850) (lf 12282159251)) (node (lf 1581121) (lf 102258474123292) (lf 1581121) (lf 1581121)) (node (lf 16577781959) (lf 1117005970708299854) (lf 16577781959) (lf 16577781959)) (node (lf 3359035) (lf 7305739390291907379208) (lf 3359035) (lf 3359035))) (node (node (lf 4362346525) (lf 131954482577520) (lf 9003074060844199149628) (lf 4362346525)) (node (lf 12175328519691862294538) (lf 13690634284) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194349) (lf 860285394489851912) (lf 16175194349) (lf 16175194349)) (node (lf 3195235) (lf 7305757406889440149516) (lf 3195235) (lf 3195235)))) (node (node (node (lf 7305658333200028598407) (lf 117658683621400) (lf 9002956945263654748180) (lf 7305658333200028598407)) (node (lf 63225878437907) (lf 2953019416) (lf 63225878437907) (lf 63225878437907)) (node (lf 64327135043605) (lf 1116994970222805044) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727732019261) (lf 860290894061338662) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 2214731785) (lf 95668451049518) (lf 1062958374717325382) (lf 2214731785)) (node (lf 94905178124558541550665754) (lf 105561438289944) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832836769) (lf 9150666024534118629430) (lf 14832836769) (lf 14832836769)) (node (lf 3490065) (lf 1098997064119607384) (lf 3490065) (lf 3490065))) (node (node (lf 1269787) (lf 119860190535770) (lf 7305757431078695960632) (lf 1269787)) (node (lf 1630403) (lf 109963645501468) (lf 1630403) (lf 1630403)) (node (lf 16040960235) (lf 136352864632952) (lf 16040960235) (lf 16040960235)) (node (lf 3293509) (lf 8117513223126915891208) (lf 3293509) (lf 3293509))) (node (node (lf 56628540203047) (lf 79167790219280) (lf 9003074065242245660740) (lf 56628540203047)) (node (lf 121509793849485) (lf 109964048203820) (lf 121509793849485) (lf 121509793849485)) (node (lf 68727597867123) (lf 1062924286098661384) (lf 68727597867123) (lf 68727597867123)) (node (lf 3277173) (lf 9003001976861882023948) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1204357) (lf 3441023) (lf 7231871355800711905300) (lf 1204357)) (node (lf 25841543503883) (lf 112159850135568) (lf 25841543503883) (lf 25841543503883)) (node (lf 130855776895118) (lf 113255335444524) (lf 130855776895118) (lf 130855776895118)) (node (lf 16712130803) (lf 860278798225293332) (lf 16712130803) (lf 16712130803))) (node (node (lf 11476770955) (lf 105564055535644) (lf 828755800930844714) (lf 11476770955)) (node (lf 33538930286613) (lf 13690568728) (lf 33538930286613) (lf 33538930286613)) (node (lf 1108003719927611542) (lf 117661435084852) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 115457138689183988937637950) (lf 860290895269298232) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12013756563) (lf 109964250497078) (lf 6936741474914936373286) (lf 12013756563)) (node (lf 33539064504349) (lf 119852807913496) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990891) (lf 963882483328925760) (lf 1990891) (lf 1990891)) (node (lf 3490079) (lf 6936642379230459625480) (lf 3490079) (lf 3490079))) (node (node (lf 85837127663781805736280084) (lf 981897979403911246) (lf 9002956965054864048184) (lf 85837127663781805736280084)) (node (lf 12027736546106338197510) (lf 117661435084828) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1080994218402152652) (lf 963883578277150798) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3162451) (lf 846766899294863372) (lf 3162451) (lf 3162451)))) (node (node (node (lf 4630585349) (lf 112161125957648) (lf 8117396136133673811988) (lf 4630585349)) (node (lf 1433647) (lf 7896071233846752313360) (lf 1433647) (lf 1433647)) (node (lf 102158438020455122562727954) (lf 6863008546213539004462) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 113643749955258445950943320) (lf 105014501867558) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 112709673787525) (lf 10939170860) (lf 882806693040783416) (lf 112709673787525)) (node (lf 101717107859607) (lf 102258474123288) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398278219) (lf 1080981565829988404) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658034801) (lf 107764958167108) (lf 8658034801) (lf 8658034801))) (node (node (lf 83418980840616371656237060) (lf 1116994973108994106) (lf 8117459196424061763622) (lf 83418980840616371656237060)) (node (lf 12886450362) (lf 13690568732) (lf 12886450362) (lf 12886450362)) (node (lf 16443547845) (lf 9150666030031676768320) (lf 16443547845) (lf 16443547845)) (node (lf 3457327) (lf 1062939681140604936) (lf 3457327) (lf 3457327))) (node (node (lf 1319055) (lf 981902379597906006) (lf 9002893916859104002108) (lf 1319055)) (node (lf 119310502125705) (lf 1117010363385823260) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943823) (lf 1117010363654537302) (lf 16040943823) (lf 16040943823)) (node (lf 3359067) (lf 6936741460621285212172) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1543577607) (lf 10939105304) (lf 8117450179329202356244) (lf 1543577607)) (node (lf 1433745) (lf 1117004867438575632) (lf 1433745) (lf 1433745)) (node (lf 64327135158341) (lf 95665833803822) (lf 64327135158341) (lf 64327135158341)) (node (lf 2056315) (lf 120959098191964) (lf 2056315) (lf 2056315))) (node (node (lf 11745222795) (lf 131952334995500) (lf 1062952877159186492) (lf 11745222795)) (node (lf 66524279136281) (lf 100061195714584) (lf 66524279136281) (lf 66524279136281)) (node (lf 51133398294557) (lf 8855301946572114755638) (lf 51133398294557) (lf 51133398294557)) (node (lf 3318163) (lf 1062960575552520266) (lf 3318163) (lf 3318163))) (node (node (lf 14429905047) (lf 1116998271643877440) (lf 8707709972986590625834) (lf 14429905047)) (node (lf 11806492703664705601568) (lf 113254932578332) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66528037642343) (lf 131954818023508) (lf 66528037642343) (lf 66528037642343)) (node (lf 3350935) (lf 828737105206640648) (lf 3350935) (lf 3350935))) (node (node (lf 1319057) (lf 79167790186512) (lf 7748542345840383574084) (lf 1319057)) (node (lf 113813212455051) (lf 8321925164) (lf 113813212455051) (lf 113813212455051)) (node (lf 7852679219) (lf 882780300131205128) (lf 7852679219) (lf 7852679219)) (node (lf 3228009) (lf 8117414146134136815628) (lf 3228009) (lf 3228009)))) (node (node (node (lf 9739988966106397196292) (lf 131952334995480) (lf 9002983966861419020308) (lf 9739988966106397196292)) (node (lf 92487031319405306755432466) (lf 102258473926680) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1761367) (lf 927847081589604404) (lf 1761367) (lf 1761367)) (node (lf 68727329235005) (lf 1098983323579875366) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 9731940489) (lf 107214061666350) (lf 1098989370759610442) (lf 9731940489)) (node (lf 138001394393267) (lf 117661166649368) (lf 138001394393267) (lf 138001394393267)) (node (lf 17181638816) (lf 864793391358541882) (lf 17181638816) (lf 17181638816)) (node (lf 3293461) (lf 129755190755432) (lf 3293461) (lf 3293461))) (node (node (lf 6107144219) (lf 131954818023491) (lf 846777891995222072) (lf 6107144219)) (node (lf 1459221260487139394) (lf 112163071459356) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16040943819) (lf 117661435084884) (lf 16040943819) (lf 16040943819)) (node (lf 3227975) (lf 9003074032256896827400) (lf 3227975) (lf 3227975))) (node (node (lf 15503581351) (lf 112159849938960) (lf 9002956974950468698186) (lf 15503581351)) (node (lf 130305886822541) (lf 1080969471201902636) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727329169461) (lf 90169349496844) (lf 68727329169461) (lf 68727329169461)) (node (lf 3424633) (lf 747687708029403156) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1204359) (lf 89619861536784) (lf 6567806583544469602324) (lf 1204359)) (node (lf 837765199679471754) (lf 1080943082922737680) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 22549495886) (lf 136347495596076) (lf 22549495886) (lf 22549495886)) (node (lf 16577880279) (lf 882786897200971796) (lf 16577880279) (lf 16577880279))) (node (node (lf 11476885643) (lf 113260637044764) (lf 945849391242690602) (lf 11476885643)) (node (lf 11363716799950966136882) (lf 131948911886360) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 66526426882073) (lf 13691224116) (lf 66526426882073) (lf 66526426882073)) (node (lf 2105535) (lf 105015709335608) (lf 2105535) (lf 2105535))) (node (node (lf 1220629) (lf 100066497888310) (lf 7305739406784581795878) (lf 1220629)) (node (lf 68723570860061) (lf 981902372551442456) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990819) (lf 7896134310629814681664) (lf 1990819) (lf 1990819)) (node (lf 3260711) (lf 8707529810309797806088) (lf 3260711) (lf 3260711))) (node (node (lf 270363) (lf 113260637421646) (lf 9002983986652628320312) (lf 270363)) (node (lf 113812943986823) (lf 113255335444508) (lf 113812943986823) (lf 113812943986823)) (node (lf 130307833233612) (lf 981902372551442516) (lf 130307833233612) (lf 130307833233612)) (node (lf 3375445) (lf 945846091097194508) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9463472261) (lf 107212048072720) (lf 7231970434992514236436) (lf 9463472261)) (node (lf 11142328850567594852366) (lf 112163608985616) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1089990970954113218) (lf 837765193840148526) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136905775554745) (lf 105015709827128) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 112159850864778) (lf 102265520603180) (lf 972878685588357176) (lf 112159850864778)) (node (lf 135801968320663) (lf 113254932578328) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510733439179) (lf 1117012562409111604) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105593) (lf 1098986069003329604) (lf 2105593) (lf 2105593))) (node (node (lf 10000416900) (lf 109964250579008) (lf 9003074048749571244070) (lf 10000416900)) (node (lf 532543) (lf 119852807585820) (lf 532543) (lf 532543)) (node (lf 1892455) (lf 117661436018774) (lf 1892455) (lf 1892455)) (node (lf 3277107) (lf 8707610875103090622472) (lf 3277107) (lf 3277107))) (node (node (lf 1564827) (lf 1080983768276009050) (lf 945859282820808764) (lf 1564827)) (node (lf 110514207752328) (lf 819750793317302316) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040714415) (lf 860264503768612872) (lf 16040714415) (lf 16040714415)) (node (lf 3490139) (lf 7305739392490930634764) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9597689991) (lf 102265520603160) (lf 7748524305053594992660) (lf 9597689991)) (node (lf 1581201) (lf 1116971880478834704) (lf 1581201) (lf 1581201)) (node (lf 64327672078421) (lf 109963377033268) (lf 64327672078421) (lf 64327672078421)) (node (lf 8255266875) (lf 129753378816063) (lf 8255266875) (lf 8255266875))) (node (node (lf 13892968591) (lf 13087244332) (lf 945863684893851716) (lf 13892968591)) (node (lf 66524816023577) (lf 1080966172666970136) (lf 66524816023577) (lf 66524816023577)) (node (lf 1567303803656110108) (lf 963880283634581558) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 3227913) (lf 990907373118521426) (lf 3227913) (lf 3227913))) (node (node (lf 31337759285257) (lf 13691846691) (lf 7969822200036403380274) (lf 31337759285257)) (node (lf 17248559293) (lf 131948911951900) (lf 17248559293) (lf 17248559293)) (node (lf 1621357445551800420) (lf 1080981571735781462) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3473729) (lf 7305757404690416893960) (lf 3473729) (lf 3473729))) (node (node (lf 417827) (lf 109960826650640) (lf 945863680867319876) (lf 417827)) (node (lf 129207314768011) (lf 100061195714604) (lf 129207314768011) (lf 129207314768011)) (node (lf 16443662547) (lf 945860934235734024) (lf 16443662547) (lf 16443662547)) (node (lf 3178861) (lf 7748515293456293724172) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1188963496839159812) (lf 10939760664) (lf 1098959680724336660) (lf 1188963496839159812)) (node (lf 133603213598867) (lf 113254932381720) (lf 133603213598867) (lf 133603213598867)) (node (lf 103367511432038939215052822) (lf 1080969471201902644) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 114852675792889672121417788) (lf 882798991828877354) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1204243) (lf 13691543604) (lf 1062964971787092050) (lf 1204243)) (node (lf 138001260109995) (lf 13422788632) (lf 138001260109995) (lf 138001260109995)) (node (lf 942183) (lf 112162669297722) (lf 942183) (lf 942183)) (node (lf 3490073) (lf 1099008059235991647) (lf 3490073) (lf 3490073))) (node (node (lf 12550627467) (lf 13423370364) (lf 7969876246530466807864) (lf 12550627467)) (node (lf 11953940565910645915652) (lf 1080969471201902620) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15772246187) (lf 13691224148) (lf 15772246187) (lf 15772246187)) (node (lf 3162443) (lf 6789068428839538032652) (lf 3162443) (lf 3162443))) (node (node (lf 1368229) (lf 1080943082922541072) (lf 9002984000946279481426) (lf 1368229)) (node (lf 1062962225558880396) (lf 113263120072748) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 112434676543674628493180980) (lf 882810539720867852) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 3187075) (lf 846766899831734292) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p31459 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32c237ec7f90df94af67d59125045a4452388c71103613dce7b9837c8f571f2c3d5474b8ff21d2a95dc5fd06fa1dbc3f85135a02e44d295cc2450136088a915c6f70fe115462a8864ca26314cc915505580da154c1d840db81b6035c017437d86ca0df280cd019089a119c2319052a033406422d845720a94066834846f23b5110e1b98442a02f405c80c846f2261405e22d8457202d4ade22d91dca3bf11bc22d91de8e1b1d9438652b5832e08bc0ca52b382f2198421684ba871f01141c752b18b6216bc29047f78ff21fda957c73b0ecd4ab683d91e908b24802221c5eb088544ee31183a1092944d680e913b08b244d28e0d04d238211648db44438236110a955c0470b2149460259250860b0d24182439187ce0e42954c05107214a9e08884448a9b15442a686ac84eb077c13a52a586e6044422152a386e6110a950c54500b6158494fc07b253b1f6c370c7c90dc147568ea840723b14a6e0638240860f0d2418352998afe028c11252978d6217cc33e41eb83c214e40f552958a5215821bcc36506f14a4e36184f6a52328fc5c280ad17f9319654389eb015a2a8262ec52906f92ad65678ab52522317416f8c64a5230b4c16b8c80956b2b3c5648ab505aa2ae2947c6a10d32194a393c6b30cf908661b4856d0e4e07740488218a51b0784946476f8f921dba37bc7c90ded4a3602481eaa51714c43014f738ee21be63ab86f89edf3dbc23684551ee13dbe7b7845b1ee54a0e0968196a503035420b527f868e1b140ec8362a4fb1b1427a52738b560d14063823ea4e31ad41aa526b86ca14b41bd526981164a22933c6c524cd1cee3ff873aa4cf076427b526581aa03f2156c3430559498e3668768a4bf00dc1bd525d86de019c06f83b084fb00bc90a827d0589495e3ac873190261cc2924c1b9038a03f2382c8070e09030e2bb85c0817f02fc00a80c2a47b02641f0519f81be48f23f1c09907c51f561a486690b5e1ab2392c3490cd61ab238dc5eb02360a1236ec5db0a42186430346d18a9201741cc46cd90021b72364c10f241919568cd90bf24b23d5429d917f24921c948c683690a4614d48ce837b0ed61b443f185690caa1c6c2c546558a4649ac8cf92591eaa4924392918d0a6a467429d917f06d20dec3b386c90f9a1da436687d524c6076c2a3927f0bde1582328c6550d36194238dd25d0a6a467492c8f550a7645fc9248725231a0da4291837b0ece1b243e6871b24d6467c286850903fe495c890855700b207cc93f82a50bae49f4940525d83b6498a92bc52324b23d549248725231a0da429d917f06f61da436687d524ca1582924c03724e51c96392836524e51c96939926b233e148c93487690ed61b3436887d50fc61c948cc90bf0a6a467433985c9248b49142c54725a4d6467c92b925924d21da4366878d0ece1b243cb83750e4a12d425f9249232240d42ea843701fe49741e28d3ca4bb0fb429e925b809a0502392c72524b23d54285850707c60f941f683ef080a46747e180eb0b92108a92bc46f08d2115c81a91992322044492d4725a4d6467c938917f24ae49743b386c90f9a1c94938917f06ca02647e180a32292497c0ee8089004a49ac8cf856b2506499c8af5289806603ac05952878ee61d9a942c20b0a794a0e286850904320ba4143525b8a16142422b925aa5030a148af527f86d215a4281527d8baa175c8c8811b22bd49ee2e492798ad2163217cc2f9038d49de3b592758fe61f8a07ac0f5017149ce8bf92718a7642fa2ffc6750bfd49be2a2926d8b92157a935c539217d49a6291837aa4cf160c0ef85230bda175c29e850324cb151c931c1ff2241498631381570589497e116925da33a14d485f525ba32212fc222477f8efe1ffc3b35259841642fa92bc36506fe40d492ac025002a04ea1bfc52f007a11bc1bf52538a3a1424928c3f50721493e22d81070269493631381570925492625a84bf23220dac2ea8107086d1bd63f386f48ff7012c1c641438dfe1f2c3fd413d8286005c09e4591812e02e22c7c371249113ee2c884fb0b1d492e9208138a49315fc05183e0a48f19a4181524589fa157a921c0970486088a920c10d0216071a91fc561246748cc38d523d8b7e105a912c5bf08351c8e11590a287170db41c540098012000c91246d98db21c8a91dc7210ef71f243bd52398ffe1dfa91bc36d07211dce3648772800f001c000854703e148d63b992338ffe1f4a90fc36d243d48c601281408f3b1dd43c046d38da61e72917c009000248b62a28396a4570fcc1c852298ac2489e36687d48e7f1b4c39f47758d9a1dd2912c5690799488e1b6838e8e4f0f3436b8726a4431dfc3ff87de8e3b200438e521f8a6e0e423c3c10f02811b5e36b8786a43b1adc31c521b8ffe1c6a90cc1e103d5485e2a385608ddb04440a045a18fd21bb20aac15102aa00ba2cec5a10a0e167290ac153029e00ba66cc3d3082d2b6e3a7881310050d5e19f83568c1702b407846058c1614243024acf95b6336416e82d1159d336656d8cd9059e2bb256dc2db059a0b6456d521383c6093410f521188d211448cb42b185620b9a907d20f2422484c86c520fa41e0a6414590b2a4270a3c8565211a16a483e8638293215501a60328069038d48260259208a41b011c0a0520ba41648340198f78a41b3c4c905c03500723c0a904c3eb0721) (ReplayFast.packedGroup 6 0x331e37e870e99874c0c33e4cbf808e02e2653c1bd099d32760598c818dd61dc2637c5611867489c3b44bd5a62e0d625b0c04b22612b261a4933694434714822846f235d1eee64e8b610f7632045648a2103ae13d4663832b0d86330c35781cf2566095c5ea8c330b0e4c8c5b087bb1902073c5648a2103ae13d466392f50eb21cc434c92df0cba196c6378cbf25c6060c6538307019a084c99a52bf808a0e2a564cac9193932e62bf841695932d843dd8c81039e331c195934a9443331c65c8b610f7632040e792f50ec21c2c1958ac92566288405392bf0339288651092df1fae02b45ea4cb996c21eec64081cf25ea1d6c3f787610e161d5c35a832b25e63272658c39f08291eee12f8b610f762882647c70503311eee0e692df193a323c0ec927f0d8a499c27a84e30596126425584d3198e32fc6588ac91972049c963814b26121eea9aac041027d4d4e28385170c0d4c1e111821f0afe4c1a9a8c2630b394d3e021934d8a6a48629a5d2f50d6a1d843ad87570e161fbc9795349873e10629a3c6a30ba54d1636281d926870fe427a534186ae066499fc70b0ec14cf603883bea65b05d418f932ca67705240b653398c3e1ab299bc665060a17962f286aca66b16b411f5333809a486297ac32b25e94cc63518306a65f05d4996c65d05e14cae36184f4a65315d411053278a6e488a992c6b526470d5c33f93218fde1d6a98fc21505e14c7691387e0a637012c1c5531986aa4c5e37f816ca62b485416352df96c20c2c19e825f04aa0d7c1ae8a21186607341a280c724ce13d464e8c8f095648b42718ac9197232fc96f84e9029605dc98253138cd61342988c12702d54c3e30a814d08fd4c36284828484ff19940bd827f06114c2e38d8308a6131bf40b553078306133a982c7050e214c0e386880ea60305e433082f0a5ff09e416052fd8b6a174a97dc53307114be69688356a5ef052c0b652f58d6a0d5a979c4d309c632fc65881770cb612ec0cb845b0cf94bc62a983aea5df06f407e52ed82ee1364975c65b09794ba63ab880ca5cf075c27a52e587ae0292971c3d325c3060c33584cea5bf138c65f8cb102ee4b760938196a5b70e6c20c92d98d4e125296bc1690e021f0296ac1cf25a71aec1ab52d18dde1d82967c357259b08d4396875ea597026406047eb8ec61faa964c6c70ecd1bfe37f8760a58f05dc32d92c5885a12ea959c4db19614a6e2d68240a4e31b4c3b652698cb612ea92fc7ef1021490e1d883be80c3026c051841680bf017c03081c6a45b134c27a4c5d83621f4240ec52f2575206e2d985d290330e6c24a48179e26116c79c4813823617ac14348078e5608c2402c013003e0502400c67d0a5619fa13ec34b04f9182e0e6860a8fff139c95947f9806e317210cc09104310e461b883908fe70d1494d47e9867e49c23e5c36524bd1f2611692688f7f0d9c91640f5807e03d23b2c1e5248509c60ef827086b30cfc1ac423f868a08fa1e8c36907a10e561b3839487330d9c1cc42af86860aba0f9c1db03e507c60ed81f084830d14120423d868a08f21e6c369079909de0ef827684e7077c1394355867e0d521a9c33f06a50d4619f835086f70d941bd437786ca0dda21ac36b08690e5e1b3839688670dac219443986d610e225ec4e709791c4e3b287128ec71d943b1474d8eca1d32380c7650e0106c63e581b08e171f2c38547898f961e223abc7cb0f7d1bbe3e586ee8dff1f2c37f46eb8eae1baa371c7570dc51d063ab874080231f2400847938f921e4a374c7c90dd11cde3f487368e5b1fa439647a38ff21e8a3a3c7f90e8d1ea63fc87a88fdf201c40247b9900e1ee23d0c8070f411d4640387508e8b201c3a2472b900e1caa3e6c8130f991b5640986d48f6f204c3db47a590261e923a7c8130e9d1d2640987488fcf1f9c3f747c78fce1f1a3dac7e70f691f163f987c48f1f1fcc3c747838fe61e0a372c7f30dc91ec640087b08f1b20043c647198ffe1c62363c7ff0d8d1e5e3ff87968d2f206434b4815903a1a5a408c8150d2d1f4640d86968f9f205c34b47cd90221a5a281c7cf0a051c663e685028e2f1f4428141b18e2e06c238ac71503611c4e38c81b08e1f1c4c0d846d58e1e06c2008c6d500211b3e36780108d971b2c00846c78d8e0042961c04f246d0bbe1a082ee85e30d0417844bb89ce12ea23ec4e908f911fe274847e881b13ac20643cb86d20f2a1e7c369079d0f261b483c8886f0dac21b52b983ca4ae2898c36d22610e3e1b6838ea4a30db492852a986da4aa2953c373254d1f8e1b887e286ff0d941bf523d86e248f2368c3670da1494e02592528ff70db43fd52478692491a129c34d04a5087e0f2821e84470794111422183ca0882904c37124110e361b6838c87130db41c443e586e20f92161c34b05850b1e1a582c685930d2c164443f86e610fa184c34906110c0e1a4830286030d2418041fd83c607f2112c1e50449484e04d92128503079c140428583ce0a12223c373088d11061b98440875f0dbc1d742c186960b02162c34b05890a260f382888507079c141428783ce0a1a113c1e5044d0ec61b783b0875b0dbc1d643a986de0ea21d5c36f07550f861b883e087c70dc41f1444586e611121b1c34706c533662d98cd8a0ab0dbc82a529983ca4a6238dc1e70e3549861a59260a583013c90f52bf824e)) (q (ReplayFast.packedGroup 6 0x37d2103ce81040d002620380090f3a48ba103d3db1c9600041038ab727a2396c72393ef1c864fd49fb53fb8f061f5a9f8d3f1006e00cc6ff53f19baa00ec6df4e4b9c964fc41038ab727a24f8c7408e5b1c8e390c71c82051b8e016c9fa4e4b956e07fc72553f98a8a157a725ce4b1bea398472d8ab727a2391c9fc8e39045a15ac98e53f9a7c62ada98ec5250a8a17242af931d0b19392e55b8e4b1d024fde9f18e389d0307fc55b4e4b956e07fc9f88207156e4f4472d8e471c8637d41f4808b1c96101c2b683cd0f021dd43df805b1d014fd61f583f71c9639842b4840701221efc9f9c79d07994fc655b93f103fe396a9f8c529156e4f44102837b0ed2489c3b886e30ece1dcc0ff8e471b8e377e02d85451bbd281e1698a06a7df00dc6e353ed8116023473e82271d554fae01b837d24c601e2103cab703fe081a70dc1051c354fa601b87710ed21b8c913807b05ae4a529f3c2d705be2f6a9f2c50f0b3d4f8e1a4834b069a4f3611093cd043d293e72d85291c85081e5278207156d1c3e3a5870ea7c3489c2ae53df8b8616729edc205156d4e5e0a593711d87050c0b54de38ae648f21e0c5170b3d081e6f18ec327be4f849e89397040e4f6c3238dc71c26394c1e0816115754e5e6f18ec327a2081471f83bf272d4f861a58347156a4f829efce5b06960d1c73293df0f7618c49f0c2e71c7d4f7e34f86a9040619329eec05b00f53b0e7618e3d27be399414993dca7bf3b0c71e93db1c260a449eed3ad1c814f6e298834b069a1824288880503f93b5e02d815f00f53b0e1a4834b069a0a0c1408511003e07f274ec34906963af49dc8e909bc7378c72d4e898ede1f2a6f1cde31d0308146e34de380e24f44355869f1cc2174c1df85c91a85377e3df8079083a157a113c349069a15fc05182269bb31eac3e84a4f956e4f441a5834d149e141429185070a1214ec29b853303fa015400e801f1cca0d241a582891c7a391c72d83670bae077c1a4834d044e15146ef87730e3237643df8e89080a15a41f08e809bbf1f4c2af85c91cc137662a283670ee61c643df856d0ad610141f08ed6949f2adc5278de30d524f440e18499092a0d2c1a692370026005c027804503fa370c6ec85112546377c23c844f1aed378e5278ab71d3a378a37bc6f702693a761c483b92552371a70cc56d0799378e1028de299fb2c24672ce9d19cd295601a8e12949f2adc9e886ab038a0d2c1a68419149e48dc009801503fa143c1f04a4f956e4f440e286ab0832339423b80710d4a06fc1a5834d255248dc0098017009607f49248511254637d42688e4b149e3b0c0758a51085a2952672cce500e22adc9e886ab038a0d2c1a68347255248dc1c48013002a012c0fe84192492143c1f08df51c9633f42578203156a386274ec2d305ae346a70cc1c50d56106474e8a4f81d6101c5274cfd81d6294a672cce52552394a672cab706920d2c1a68ce5246e004c00b81fd0a220a22672c34b0d522adc9e881c3092a33941a48cfd160a058491b804f1c3209ac64b4435873213fc21a53d989d603340d853d78eea1b2a9eac9db05aa27729e9c16115f94f461a5834d279f154c03681fca79b143c00e81fca7970ed41c753c98ede0dea9e3c54507294f1625f87e2a78712049e0c063075d4efe29b9250a77b0fdc91b53bb8bbe1802994c349069648ae08d85eb0511165e2b985969cef01141c64e6f809648da736c2d715dd39ae1fb838c9cd334dc16b8cd69c6f0d241a693aa97c72fe41698be29c2f0d241a693289b9704cc91585fc956f39a470b93ad1cde39ac71b8349068e082c1048dcb1cda057c55c8ab7061e2a32735c34906960a741488e771cd64ee62f082829ce714d49464e69a7720d2c1a493171cd638dc026834d068e48642838535044239cc73483351cee0d2473782930cea0bac63853b99c6e4ede02681eaa76b0d2c1a393b38c8e0b9a9d8c5df0c114ebe5a88b4f06262d8a9d6c349068e0cd29d5c097043d4ea629983f307114e9e2a2805b07314e9629b838ea747151494a53a1869a0d1c133539f89024a929cec0410dd94e6e29b939987720e3a9cbc34b068e317e62f8abb05a631ca9cac69f0d5219329bbc49f26ed4e4e3a487588bcb17a42f253918cba19fa9c7c6c325cd4e3634d8494a7171b1c3788132a71306ec2685387829611fa9c2c09d01260ffa9c1c059006e01ec9318378a7030e4c1df537f830619ac266464f8d7e193a9bec0cf01a200ba968c60b25a20d6293ec1d924f94dee31282c8a6f3075c27b532f8666085499753778296183c23e42af85ae052430882aea6eb161c341537382ae125a9b8c60f0c714dbe08c8115038d1c9e32d84d50e4d4db60e983250d6a0b641aa534981ba16cc9a4536b83ea094a65cc2230b6e32e29b4c5bf01be1062972c0d925c94c06187821526014d9e027813ea6cb0bc41ab93638ea21d6a637c0970e511d7e637837a8e5315d41114689842a0c3c11987290e5a1cc43af823f0d120d5a9b0c5e10c0d4a0e0bb84d725054d7e01f80b8a6bb01640f9535b8afa08929acc1250396065a9abc65b0cfd4d2e0208086a66f053c1605317821e0a02984c15709294bce1b983710995411610a9273208a0bc2971c3db0302133a959c3d325654b7e2fb812d20f54ace34c869d099e06f420b51afa6060662822c7510e65) (ReplayFast.packedGroup 6 0x1e2a3855f0fa61f6c90d876f000e0deaa52d28906f5528e082946ca9431fd431c549f813e088a127c24f04411d7e294875ea5a307549685397893e4e5a13ec51d04f94dd63599374a5bf136c96f549d81ee4d7aa4dc5310b31520e01d837ca4df1494937527b8a4a49ea9ecc34527b14b1e26b92c682a7054ca4152f5839e4bd23fcc3650ff15266a4c949b12720c44459549b86260cac44954999246256c18f8896a92f424c7fb846f210d525629487caa927012c1f592caa92314bc1be548f897e0f8aa46c3d701b21052984c62726110ab630882aca9170a6c79c548980d60eaaa43c57707c9521603381c6a90707e416354818a8e07c2a3fc5e5050d51f606a81c690e3074c0b5486f90de21c4290547b839e07540e989d4a8f31f143cd5477950e04a45d75473a8e651d463c812515cd51d60968127157151ce53c8b5102522deaa38c5b70a414ace27183d3256613d40d981b7099e1a8c20b546f812e0892954c53b255151b62eb8274a8d711246cf546985e60b12a33c531286951969b894638f4a1fd2a30c53125161bd628b8598886f12dc21b86f49daf00d476b545f8a760144a24545d8ed6516e93a858aa8b3486c36d545780b2158491981f0a8ab025c11154538aea1d92a28c6e30ef939ae299804b1cd5513e0259222a89b30cc1bb544b8fa6156aa24c3b324454c36087930d2665511e0b586ff06a94a561318598986730cc94a54458bea36b2a21c407285d4f869f087688fbf101c3ef9239280549b6292926ca88314ec999543f975e02b452f543d8a8e157aa1dc35b067950e62ba8224a86f178463854319bb24dda914d43101611fb691487eca86b15d42cc5433821e0a1aa18d41900f150be02e8549072d4ef6025853327791b3e367878328054f9628293e4a85b0fcca15c533258550a62888284a84f028c2bf83e4a84b007405c5423a64219eaa10c5392519507e1798334a83b1784304541b819a4cd23d8c7b10ed1506637286dea82f1aec1a95415a64219f2a09c5c30b315046087925aa81f04442204ddf8ee21b8c3b387731bbd503629a9332a817018c1d554098cd6060c18353238d6a196c99152f180da4bc2a03c6bd0ca54bbe1bb92899866157a740d36f2545257e0d992ee902f1afc97347e580ba07c237ac08d1d0110de28084368dcf1bd437347178a2e0892374c6bd0c961b5e35385d28b0b12c4949455d8c5e128a218c5750b3d077e121872881531b0c2e9407780960114028804f0a6e14cc1c383851a7a205c0098015006210c403b845b1f5101de0098015006210c422d9111020e141c1b5911317fa08b411790a921b2089411182e905e608dc12190b32126077c2ec854700b207c4390871f0dc2004439f80a904ee04a403b44fb811a02ca218d00d1e26141c29185051ef210c480790110a0e148c1b585d5200a0f8c1f084b509f608b411794071ff23ffc7fb82250446076c2a3805905d20bcc11b8ffb03e2042438f921b0e3a1cfc3e9850304ee16142fa855c89f710142ea85050dd213ec3ef86d70fc91ba620287d30fb61b5e3b987970dd2500480183af08ee4a2421c44fb8a46172427d85f10ac910c680790110baa10c491c86d70fbe15a41b5895f0e2e151c7fb927b280f08b47fc93d78486088a218c569011a0daca0183cf080a10b421883ad2006151402d839912be4f5aa02c54700b207c2a01c08d0ad20f32a00c54500b60e5a3cec5450f394fbe2a3935ca76b15142b053b38e3a1b2a944c00f25114eb605080a3060d4dce3139372a6830ea41d8806307894aee25f92a69ca71ae41aa8e4f949e18e271ed2f50daa1d6271bc3b7010d33d60e7934099ab0a9c7504ccda7b21f42638c5310c1131ae0b0807a98b715cc2cf4c2d86262f2a5f5c6470c09293e3b187fc83df17fc1a583471c7a390c6fa8ccd1c7e4eb45f58e1303de11bc2328e652766394a0f7ce410522390c1b2820706920d2c1a683471c6e38e41758c2d18b607bc1078a4f1cb6371c3fc8769244e0b9c315856097d717fc7218df5199a4eb47208e3f1c7a0d2c1a38c6b052639949da8e5318e22fac135830d19a92fae7218e41052639949da8e5318e239041a4834719ea0c845f54c71808e112c6384c6b9bea011c2ff8e3d18d617646384c6b86924eb472085ff1c7a390c6fa8ccd1c7e38dc71c82eb0696083c63593ef149e0d1c1e293b505ce399431592bb008e393a9e2c3ef27894ca635c86390ffa1d8c1ac53178d720d62666cdf5275a38f410382a706920d2c1a38e411c6e38e41758cc9199a0ca45ec4e9d82224832727c45718e31bb472747f185d62b3233bc6d90ee117fe74e87f11bea4ca41a4834b068e0a0498b828301fe178419a8e651c9e390c7098e41053a17fc73083c107f2395c33b818f16c51fc61a4834b05020a0c37bc0170a1248622ffc46f007a0d241a3829d0cea17fc6388c830fe20c4437b53ff8ece3bee90d81f09d3b3a74293852f1d6d3a7674e85291df53a761348e9c9df74ee477d53fd807e021c9fbc01d017902ee00b802501754fd600b802501814ee61a4834b27714f6e02c815f00ed17fe22d85d50bfd4f461a58349262d0f0628483c0a45f07b403882109d0312dc1e7479d80b61e72725c54500b61724723c079253a157a55bc7130f5a4dda3cec407072d081e55b8205040e392c7408dc70066))) (q (q (ReplayFast.packedGroup 6 0x78410855f983ae49922e6c6bb0b9957de05a80b7242957d60da81c101f957ce54a8127180157c60e981cf14f50ef61b7836d07792dae32d817709b212ea543cb6b05a62a1a177c1d3039e2a1a156c2ad034a0bbaaf7c4e509e94dc602e81f28287052c0a19370a5bb136c96e46cd893e1b32af6d13b0a4157ae1cd8496862f0c5c18c8b82a6070cc498155e983a6072c4f955d7abae00baaf3c1290bee11caaeed5dd15c1579608d8444aa135424af28a3b05ba2772af2c2d905b627aaa84c7bb14260b7c4ec53d5aa1213da515c03f010d289651593d505be0b5c5124a2b947627ac1698a2aabc717cc2fa8a60abc306cc27a55df8d721adc51c54c983960494a64406f873e01baaeec2dd18e5576e0da82c6abb313240c24a7594f20b5453a55d78d56546e089951a86ab1aec1aa55d58d720d52ae9c54b0761572e06a8414a8ef572ca3b4e4f8c1e393a734cad905aa2baa677ccef1cd15746250849f1aa5573e57a8af709362bf269bcd3718fd57362a583a883f3008400e801303f2485403755cbaa6e04b458d55518bea554458e47458e8a1d6a66fc14b0292337aab1c15304f92dce9f39562861b0c34191832516e51b360a586ccab930b7c16d8abaab8f14b4a5c55938a26564aae2c0950126071aae1c04b0171570608b82f5050156fe03383acab7b15e411155bb813e071aadcc54d03f956de009801d018156a616b95a8ab6b07940f3894f29da248aad9c2df2b65567eacf86faab671284acd5541824a072c35885f32a814c0e32d84d902ee4c0a985c37326fe271a983d37f260e4c2aad8c57904411eae3d587608db31b64a0255af8296183ca23c4a105ba511a761cec30c7556a635895a8ab5b04940948b68ab57161c64f55a98396128409385f12a81569e0e59310ab4b0ee41fd54db82921844a6d55a383ce0b22ad0c32325054d069a083ba97b70b3c5ed4a4f839e0cac3f48a4f2af1567e0bb86d4ab3b144428b85c0aa03072ca808354ab37049c0e9832b09b61fa4a80c75d0ec21bf43859500a607065c9819296aa8305243089540ab330b643dd5597836a124aacac1750da92fb65f68b2d06222f22a4fc303293e0c12727c2df26da17cc727554d89b65532ac9c5190b8156462589378ab1f06ec184558d88564ddaac5c56f0b3156260f181e70585561e2bc9454aa0354040b5558589424ddc23987a10f4d560e401867cab0313a4963865b2aff1ee4408557d8ade166aa38c5bb28e155ee5a0832b185155e635885f10c7155de16c86ccaaeb0cc4599557398122a542508c008d9b074c3665447825217d4aa046cd824a0c8ca234503806a140c3668078aae32fbc1698bdca7cf0dcc1b7848e97c74f9c5f1556f83ce0dcc2f58520aadb236446d8520aad70b54a5d5569853a441aab3d4bd151a559654c812d14dd558e0aa8494aac30c4c32e955f8be219f2aaec0e1038d556e2fb812d08e554be24a952f091d556604d8222aaaf4a8c26855559ade356c2fa8c90aaa736242fa8c9e968f04a40938b46aaa317c42f98ac0aa9f196c0bb954d8cfa4c0c0cb531982964c62aa5c5f70f75497e273925eaa9317cc2f88c30a4bf497c9ab55478ea21c429c0c071270154e63fb87ef0be654e2aa2d54505be0b6c546554595260b745e55543824e066aaa0cec30c7154fe2559292aa7b055c164553baa7a54ec5af553d824a049c65753978be24e5aa9dc129175952f6a9d94bd165954ee092812717a1514602d93a728a201e2a9cc67b0d1a18e23bdc77b0fc954de0929476aa6b06cc2665533885a11f2a98cd6b0942355a677c2df05a633baa97c151088954b60dd82c8aa570524156552980f21b2e36686caaa4f158402c94c6aa4b133c264817d2545548e37f8870aa43183c23f551fa0aa0efaa8ec05b298e4fe2663ccc702d5546e08b81c6aa2f0354a8b4143828605b2a8cc2d905a62f1aa8bc095013251f4a6f8414aa2b060c0bd8444aa2705b40a18638aa231f4c90d87e4aa1f055c163550d895a194aa85c01f010d1f962a487e4aa1306d424a5507836a13daa6ec11729b954160e7832b0fd1540e3dc875a833b05dc8d793568337066c0cf819caa0306940cb54ff95e2340c16f8d44a9fb343467082d315f553ee35c931893b753eca7e89d905a2276aa7ec2d705ba2842a7dca2b0f760b3c4f54d3795d60b7469b531983a64c62a7cc3f5071553de8789003052a42baa7ac095017153ce6bd85871afd53c62c38d1ca9df161c6a354ed83060c22931d26300fd53ae84894e980b252e2a73c547280a48ce919855ea9cb12c417353938d72074c9c954e38bea04a42509076a88b17cca2254e183060ceaa6fc06b09120ebaa6ec2f5050d536e37e874b0fee0ab40b582950c71536636d8078a9af48cc0f954d58c22052462e542580265092a61c04729851dee390877b0da1534e0928b34a9a3127c97b54b3802a52ca9c9c2af27260d52a67cc1f05be2fcaa66c2d5151d532e01a8f2aa99305ac0d28192a98f4a7403c54c597a230842f98c1ea98704e4a60c025017152fe0fa82c6a97b04a459d54bb8c2218eaa5cc03700f252de93187ca97cb2f945f6c325061a2fb25f2cbe506322feaa5acc1517d20c4c5f854b3803a021aa58c5f70bea30aaa57c037295b0164a0294aba8b201e2a54c03f0179207601e846f0bae2072a53c0630759) (ReplayFast.packedGroup 6 0x115c75f4edb9df214d472e4ecda73e395275fc37d24e210ca751cef31c1e3b649e28ee28867139c27485d5086539e627584212cf20dda733c5d509ce13a421c80ff020e38ce9068e1e89bb139c27485d508a61374a3c843289bb139c339845309b9388604c802e9be319cc26e477988de3a7471043a78f2e1eba07dcefd074e37c476d8ea32d263afc07d8e3309d2399c1dc83b51dde3b340b186351dce129c3da87789ccf5a4c75f83a71be20114b278e66874f3bf476d8ea301f638cc0af8035074e1e54371807b00b239e40ff8e669dff024c04c84169deb13ac273856907910e9eb498ebf09d6107c21085c901d60e9a773c4eb09d24f1a76dc2091ccd36f62408d529b3b02341e540fb9dfa5a4c75f80fb1db636743c584eb1b7a3bfc708c5c9083d36f6b498ebf01f63b6c6ce878b09d6139c2748533277a3844210808d01d60f2c6f8878127961dd49e38ecc9b630fdc05f4d9d89d6139c91c83c9079615a404683a79dfe4ef470840fbad263afc07d83e72552399a07dd6931d7e013c27584e71dea5a5477f80fb2c6a48dc2848efd0b92107c3c587731b3a3bbc1d38d79254e11247734d9d89d20ee41d98df1274e3b325d2c111005d03eeb4a80fb07a62e926c7c36d070257b25d2ceff1dea5a4c75f804f1dfa172427586ed0276043426686990d46174c5d28d8f09b636721d3c4f109e61a64376953481f73bd4b498ebf009e139c27480fb1dde13c4279869b0dda06d4773849328d503eeb498ebf07d6013c27584e709d203ec6c984ab2462594a07dd6951dfe5a4c75f8efd0b920fac27384e907ae03ecb4b8db081f75a5477f96931d7e3bf42e48e11009e0db46de84ab24465a642868df12d3a10441d3802f010e03ec920569d89ce5a1c6b2569b8d8613c2b4cc4e701d635949c78a469a77350c69d96978d86206ab4ad6931d7e013c29983e9246d5a4e7339693041637c2b49c2091dfa3a8ca4a93e903fe39e22ecc5d904e95a4631a8564ad1f00cc03c53e98a8e01643b393e924364d72b46c0510a764862030c5b300c21ca2b45c34b0c3a1ab2b41c06d2d055a2630d864cad0f1b0c2d984f5036e1062b42c06903f95a0e2a983acad0317cc604567f8c4612529adc2fb26b55556aaa954b191217cc6ac554b8be2552a2f1c5e70bc61ab2b3ec61f0d5a179c24b50fb88d2115c87d4d7f9afe32542f98d7cacf748d49fc4adb8a8e48ca178cadb05e159e63c7876aacef17742ed86acaceb073419980ad033159ce29c8608ace3196c26a8678acdf0ca41ab529b819a4a6ab36c1972cd71c143ad8350acd3186430b8520accf16ac3f956658c1e127c31d566387362064b30c1c10831597e0a5860f0d720d643ae86fd0f521fdc438937708b618e2a90c14b093e5482b2ec4ab07360f0a37fc6ff2c01596e1cd9368897316b41a284e70eba1d843ac87a927b21f3425c847c80ff009c1f1407d8c361252000c07f000201f2b2cc6bf096213c2b2bc57307c957361d495cd2cab153c3565653aca60f9428385732446100ab29c40107fa59462999222ac9f14ec911564d83c6094ab25cc8d142a592620e8c86ac8f49f4133564583aa0d5a97cc1d525f203c2b21c37106da1464285859907f559062ef843ea407480c8f6563f918e2f345f783251815231e4638c7306523242463c321065e3442462c8c5118e00bab1ec5050a1e1662b1dc22b21a930b61d483af00ce105a5e4cbc9185a2f5ab1cc5c70cf158de0e68333015a0672b1ac04f0715505619286b5282a4db29b2c5710b31068618782150d7616acb1a823f0342069c9b256358e661cc43a8875905e2067c96941378d7e13da098c137000a04c2b19ccaf14321074650563186de58c29edc03527b557a60e895e8aa570b5ca95424f8af2093aac8c6bf2b21543e313950eac63152c290562fac56435ab16c03f25970fbc96549c19f3208b484d49b99372270421689acac5758b4b154be997d22cdab16c22f04563e42b15d61b1f2d58a61cd9308ac4f0114898561182da1bfc1a854a78a96103ca53560fac22583c1148f9f08ae3ea2b12cfd308ae3f72b11c45b1fbd58867c782292101480e901845920fd5826b1096092021588622b846f200d5866b0c9104ac3f431484b822d1f2954060939500ac3b00cca55561b845a08bc84c5617ac2e3c0ab0cd0a1045a3e82b0bc22d1e4938660488e18ac2b113c2309200ac27119c22f844d20d5584684d82291f31583e854909b08ae427ab06c2291e4955f6299957cac17022c0c680b0a32f43ec805845b221940ce29791109ee340bc81e845720653db62968529221d3dae7b5846f08b2465a7b5d18708b645f278ccf6b1e323c6c22b8f209ed73dac23784591ee13dae7b6845b1ed5582622c9100a1bf437c800845b21d1533618894cc95ab0b5456a40c3881e030a931c7cb006e498aaebc1e72bad581e08393b2a273016c02c9138abcb17acaf24cf1880e43ca5f3cd3d15e212846a24b6f96de2dd45f7831b19e12f8e5f18a9296df2dbc193831117cd2dbe59a830f16dd53360ba8cf499a70b5c6694a8797c653345504a7594ea2a1ab02c7530e6e506ab01c5c921a92fa6188832717d129d616f8a74aba3006401380c0ab9f075c07e4d61ab9e57446ac849d1ac1415e835845720ad580635d8358abff0b5416f8ad2abfb074c0b455fb83c6)) (q (ReplayFast.packedGroup 6 0x13ac6e48e4901d63b9c210878f0eed35e6075842089c30f449548e6287a303ec29384e709d20f4473384e100764f1cb4e8ebf06f63bb476c8ee30ece35e43b98ef31dce12fc76584811b0113861e88e6701f6149c2708ebf006e37bc1058e6289c3383c2938ee3278e3bb4b16846f09c135e629393c709ce134c23483772a6a49c421d8d789d470f1c7718ef31d4612fc28b92a71daa38c2b4ec03b1b3a1dfc1bd535588c611bc22b9354a8fb173c35653df9c0e38347018dc10a2238249e1c3b727853be67028ef91d9d4d5628b85731d9e3b04768939f1c45399e07d8527278e010c27584e70b3e16742b385170ae6170c20f878b0f1a1dcc91c87691dce0f241bf83771d823b447118457273e3b3a1e8cebb07a23804021855d0f1648e46ce8c5b1d5915762ae8dbb81d6375c1058e448abb13ac210442789d6139c9aa43d1808613ac273859f0ace15cc2ba8ead1cfe02441e887810f1a13ac05f80e327be109a100c5b3250104560318dbb27861204288940b087e4a8c0be8017022a021c0eb947c8153151c1008e708087010c29d80fb1cce02a42ae85c92d32524c726569989d63bd420f96958f1a1e02922c41f0f1a1e4c3f087db24895a4e77a8e4caca71af42e955bf8d7a512e30d864aa78b3b9c76352bb89d60fac20f8ed10f1648e477a4ecd8eee1e3c20f4e518f261f6c2b2455d8a7614cc73144e19d3a38c2253c4e90ab902a6299853b0a1213ac2738e631bee172420f878b0f221dcc91c87b50f8e3b9c6ce8e491c9a02a42538d3b07ce396426e867309c237c4728818d08be3b3470a44a78a7613a41da83b31b92395431784a7094605842268e150dda394269dc4eb1a7502a6299850500260e141c383ad1a86103c05452858a8a3b9c31787732895496e20895be9ccf010c29d8e5c81770edc9a540438086594c05d804301f613ac75d925b1cce1e2c20f85c91d71399e28392390f2e3bd475693c51cce3ac292dc0431c02496c1ff853d1d7213ac75d85c9083e1e2c3ca86eb2436141c1058dd70f9239fc0518223046e090ca028e70a4b7010c75d80fb09d64a14210878b24723bd475687910f6a1e5437587970ee602ec284850709ce13a475c853d0b923b9c75492bb1d66529c6eb87c91cfe028ca478eb10baa10cc21c845b01fe496c70f54a7876e350ca5384ed0ba54aee274862f0946119c2268e1f25763ac2942c04301d64a146eb40bb80863ae402180bb01f559e6229846d1d624e7c70f40bb9d6a142405d8ebb2ca714d4722562daa6a12ac69e55ed8eea51e67738ea8a6ab02441e54edb81d64d546eb4e3b87e202f604c80bc817713ac2e484dd083e3ac43c587910ee61f1c7738df11d5211b422f8e1f273e3aca021c0fb0a12148c0218edb017638ec01e947908d24f1c1bb876724e21e5c21954798a12148c7798e2b1c224f1c3c5878d1dd21dcc3b48ee706ee3b2422b939f1dbd38ee05d85090a463afc71d837b24e31d9c3b487730f1a3b9c7088ef31dc63b2c2348eed090210fc87dc4eb09d254d41fd8eef87a6362a708c4eb1c2138ee27484630c5e3bbc1be40bb8a6a148c27584e724621d9c3b992391dce02ec1e383cb0112024427585230a6a48c43b387731dce4f1c28384e709d2395472490fb1c761204112822325c2467c6c9523186ee11a472c40bb8a6a392429193c70a6a51e47268e55017643ee87d92311ca102ee29185350a1213ac93884810f961da43c6842101c637dc1f880bb254554d62748d76a8f3148c9e3853509d613a4053803b1d7e0dec3b4878d084203ac72a8e5124e2120476983fd08d235da938c4810a121414274843f2546007c1d883af07a60edc6bb84691bcd3b6e02180fb0a12148c2758edb00764f1c75f837b0ece1da43b992390f1a3b9c6ce841f0b9251e429a8e511c9239349388e54a8f33b8c7658ed91dda49c625f8481087d3b6e07d85231db6115c918c4330da61db41bb4edb81f6010c93885090a0e148c27584e71db614d41fc8e51278a39349e38e5524623924773946b8eee1dcc3c187670796000c1bd523189d24e7c2408e1508de35da76dc0fb008649c426985090a4613ac27492311dce4f1c76d846f06fe1da43c6841f0b923b8c7768ecb090210fc2718d76a78f13a4231862f06ee3bbe3d884a29db7142429184eb1db60ddc3b4878d1ddd48c6283852309d6139c3bb87730f1e1e0c3b3841f06f6172400183cb1d453b6e28484eb1db63bbe20f85c91dc638c4776939f1d953b6e28485070a4613ac273878b0f1a48e43b4949506f6000c1e58edb1dde48c4767939f1d8148c62839230a4e3142429184eb1bee14d470785c9083e1e2c3c687730ed23b9c1bf837708c6115c7064047808e02ec09d5231a78a58b46f04ef99d3a388a6f5c4ab24cd367627584e71b39010e07d80431bd53b6e71193c51c4938367038df31c064e7c7044deb8a4637ac7068ef108d21f2c3b687c71be23b6a706c523006e3afc77085091c1a4a9c7178ed588de3bf2706c4eb09ce12fc76a87cb0ece1da491c878d1dea0f2c20f8ef9011a170c70683f90b39010e07d85231db6160c29e8043246211bc22b8e2f0dda3b82918c3770ece1db491c87970f8e3bd42198df11daa3b8477884bf1dfb13ac27384e91aaa36346cf839b09560eea777c46308d23ba476e92bb1da137c62738df09d7f) (q (ReplayFast.packedGroup 6 0x139c27483ef097e3602033c4570ef23b12001c0fb0a4e0f440ef80031d764f1c776811508d211bc22b8ef31c623b8c1e484811d963b9c3b980670ece3b641bd803b1d450f260888441097e3a741ff41158a4e3aec9e38eed06ee1d9c3b987971dce10cc7658ee30902045427190fa822b139c2748d9e80070f4400183f903be1b6408a8eb507e23ab407d84eb09ce157421385670a2e0f24b3c95ed0f01109e0ef83d10db2000c08a83f907e23ab402184268abb0f440ef80030db204541f883f9008603ec2ae8ead084f13ac6a68e7f084e1dec3c0455d87f20fc475684eb09ce159c28b857107921e143c086d30eea1e342198ee708423ac475480e3090210fc9718e4509bf012405c411587e20fe407d8527008613ac08a83771cf21d9c3b480e30ee61e5c3c68ee70866107c2e184df1d823b3c240859926ca145c21f92e30172012472644df89d603ec293811506ee1da43c6841f0b861d9c91c804309ce372208ac52708d211bc22b8ed31c563b7c0338ee71d924e7c2888517278635346f38e850f961dfc213406789d6139ca3540038db2077c07d852709d6139c03381150aba1bd426f8ee70eee1dcc3c1876706f6000c01d83cb1c091bd607d852708ae11bc24c84eb07261bd42e1841f0f1a1da41bd87cb00764f7a37ac0fb0a4e115c23780430efa5a7437a8e0c8efb03ec02193550b3115767008ead1b3a1e043c6855c822b077c03386d901f61df47008ead1b3a1e143c086d30eea1e342198d791d62375c08a94788efb019c36c80fb0a4e010c27584e706ee1d9c3b4877324721e5c3c68ee70866107c2e184df24e20ddc3b4878d0ece48e4274969d1c0e3b3c1db8dbc89bf380cb4e8ec080cf1b640ef83d101f6149c02184eb0ae6019c26f83770ed21dee3c6877a89bf03ec1e881df0db2019c2b9804309d613a4700877d1d52137c6eb8d790f161e5c2198eb109023bbc77e477d89d63b9c3be877689bf0fb475a84e70f1e3ac4219879b0f8a137c0c68e1f281a39123c7c3b709ce13a4240940b07a6367a033c3ed0f1e3ad42298eb108da387c0888e0109d613a43d984210f161dcc7738ea909024e7c220851107a64f0c52c81d701fa019c1d847b382223b6a08ac3b702291e3e29384eb08d211bc7058e2b00760dec3b387690ee61e347738def08423b24020806301c638da36cc1df07a203ec3c786d907da364c3d98eb308d23ba23d9c527278e117c75a46d98a4e1b649e38e011d5a36743c287810f6a1e342538d7908ce11346eb8e1f273a3ac23c7c52707f20fc43d993c71d6a117c3c780491c891ece29384eb09ce3acc7688ee908d23bf41bb92e10ece48e41e58427011250e4741478f8a4e13ac9e384a71d5a1ebc3d992390f1e109c2108e7f01c616426c9c1df01f6149c6c98eb31c1239e40758de5041639526c9c57301f6010c27584a70f661df63c7877ba826107a36cceb31c125a7476841df87a2010cb4f877b07ee0fcc1f481df1c123b446ce87810eea1e346bc8de527964f120efc04301f6364c0ef878b0ee648e43be8d9d1c1611b436c477da73213a47698ddd08da4e9c7118ec1009e51220efc0431b264e6407d8def08da077c3c087750db235e46e2804f24460ecc7738dda8db34e642748dc11be64e9c02794491c05077e9cc84eb09ce381c7028dc11be60f2c213804f011237ec91183b31c063b9c39481df0efa08dc36c8df89bdf382c6bc8de69b27010c07d93991b2610cc3cc879b0f1a1e0c6f78e079af236746ee4def89d637ba6c9c4eb09d2364c7038e751c063b9c3bb878f0f0637be20f85c32cb9364e9cc84e91b2636747678ddd1af21e2c3b993a71cea3b026c9d3990f0a1e043e3878d1af237846f3939909ce137c0c68dc5009e1bb26bcc4eb1af11dee6c98e0f0ef65a7c776804301f613ac27493991bde03ac210878b0ee61e5c9d384331d963b8c73ac3b31b79364eb4f8eed008613a40258d930f021dd49cc92231bde0ecc9d38eca9b270f441fa83eb2d3e3bb476c84271d1613ac27383c90ace353627584e709d251bca2a92e1233e364c2558d4c8ef75a7c77683d1008613ac27384e92d42383c02583eb24463b641d98ecb1dce1ddc3c183c9084e159c74587651cea515411b877aad43010cb4f8eed273237bc1e880fb09d603ac210878b0ee648e47738d9d1d963b641d983e724463bcc027846d1c615a7e1e8804301f613acb4f96a308be3bcc1fa83e71c1e3b646ce87810eea1e3477384212d423b2ab51c3d12d3e010c07d84eb094e1ebc3d9877324721e3c77384211d96038cb508e0f00960fac76c84270b223a2ab50c0eb279637bab4fc3f707e60fa402180fb09d65a7c22f8e0b1da636743c087750f1a3b9c2108ec901d64f2c6f3569f808603ec27584a70f5e1ecc3b992390f1e3b9c210841f0b8659746ce80eb1d824f2c6ee565d89d6139c938ce051b930f242b3859889c31afc27843d187a213840218045246d13861e884e12856372275fc78f0f6537de7748edf094e0e9e1d384329b930f442708dc91bee3afc97d80fb0d22068c274927124ce345c5cb8d8506564c92938c4eb073635c46ba85f11ae61afca254ed59c56119c7744ebf81f613ac27492fb1cce35dcb2e8d709ccf117c2368e289cc715cc2904df79b92010c1e183889b934aa49de8df725f60ecc02193992552) (ReplayFast.packedGroup 6 0x6dc0da807d09e2138c3bf8043130a260c25186f50d4e51c421d84928deb157435684170c3e0f74290411580fa0e7c1ef84f109c613ac6b8839f07be01f427884e30efe03ec275944b02290f7e3bf807d073e000c02180fb09d61a6c34c93e70ef21e643cd84f3036606d426784cd2276125421d83a30f661bd41ef81df0ef51ece4c7852107b235c23cdc07d0ef213ac2718d7100fa138c3bc86bf01f613ac08a4799873e1de400180fb09d61e643278d488f330e7c3bc8003008603ec2759223009e1dec6a44779873e1dfc3bc878f8d3a1a6cb3144a38a2214541d284a28ef3010c03e92b301f6000c1cf877f0d3a34f43bc841307360e24327477f80fa13ac274877f0f1e1afc6ca8795a566360a3c7c07d073e13c427184e91aee0e7c03e84f109c6499c3c781ab034613a468b8b97160a0cac97a933f25b91e46961877a8f1f0e7c03e84f109c61e162748d848eff03ec3bf85f100fa13ac2748d97256636123bcc7790de91dfe27584e91b1601f43bed2b32a691dee77584671c5d1de61e99237009e399c76a84bf0ef2119c22d8edc8ef338a42268e2482fb05f401743df887a10ec25f852107be00bc0278e671da91bd637a846308be113475a84bf1d611bd6759845708d23b7425f8ee88c9f1bd477544a3a8e2104c20c83dd038259fc29044278d46103c9c48492841b124424781c10d4e106203ec39f09ce13a403e80a98c9e36d203ec4a3073e000c02180fb041a01f438280a90736109a382c1370c36565a106c39f094603ec3828493091e06d409b84e70ef20e6c1064705873e13ac273869b0d4e13dc0db8705082e3632382c39f09461a6c27b81b509220dbc27886230c36187c021870501f501fe03f85208e0b139c3bc84e5134a1b4a251c4e709d2128c6da839f0946193e93384e909ce34c45d9832b0c9e1c143ad92f48c9f139c2748b1f0356068c96e8d9e89470e7c3bd9267000603ec27584e70356068c03e839b091634846c687791b361afc32784f116220b2c5d184d3024e0cacb36407da4ce13ac273877d036a06dc24a807d0d4e10646c68d211b322c445d181270942128a3bec13709ee1a6c34e84952cc21de23bdc0fb09ce35542738d690bee322a3bcc4eb09ce02a46c646f588c63ae236cc0852be91b4e1ea8520884f3b8422b845b084d199e20984150d4e070424b4433882610543518ca6874f060c989439f89d2199c1cf84b10db2354c1cf84b10006010c07d83a709de10ca1d3c667073e1afc1d384f509c603ec2fb84e9192d0e9e1cf84b10cce0dfa1cfc66701f6139c274839f0cce03ec27483a725661b4a1d3c4eb09d20e9a36cc4e91ac51b4e6c18d850be235da054c4eb09ce02a2333c0fb095612b4aaa466389c634f22aec6630cce148226ec5b3082d129e27484eb0962352a251c2df0d2a068c0d7868b1d8510e606a841888673bc4234846d084f3ae47178425809e488a1e8c5e3087d0e7e6d98d9f09ce13a41cf43a79b1636542f88d96873f17d465a4391a48248321bfc4e709d23572106cd551ad217c46b341df803200ac09d41159aea17c46b940a99b3217c46cd406789da1ab2001c39f07220dfc0ef80fb0006019c27384e9015238041068ead1c221e2c3cb81151d621754219843908b603fc719411589020452106c5c92d3102a61cf80fb0006019c2e484eb01523ab477a87810f1a36ec21240a9873e03ec00180670b9213ac20f87950f26391437587db0152375c3e48e7f0afe028c936854727ae39c2054c527015208342ad86311d350e7e1c8837f03be000c02183b30712488c1f380510b925a64726439187220e7c1bf81df0766010c91180511cb10e7e1bf81df0766000c2e480fb008613ac20f87910f8e37c42369223009e014470a439181f6000c0338eb501f6000c33985c90a4e13ac922437f81f6000c03385c909d60dfc1d38ea886ff000c2e484eb083e1e2c3b98ee72d1a39220efc0fb0006019c2e4804309d6077cb4c839f06fe0e441d3cecd1dcd0e467548ec107ce0e441c4804507850e7e2e484eb083e1e2c3c887730f8e3b9c6f8845f1d8d0dfe2938ee9250a3b220efc0fb0006019c2e484eb09d2077c1d3837f073e137476e862f08be107c75f84a2874f13a47598eb10c5e11341d384a286ff077c00185c9008603ec275969906fe3b7476883e7258638a422d843307921e621bfc0030b925a6402180fb06fe119c2268e251d9e0f9c961437f81f618bc00185c90a4e0dfc253439f9dd23b7c2268df683bf03ec00185c90a4e13ac0ef862f1ca2107a1bfc7b50fb215920efc1df01f6000c0338eb300860e7c704837f24a23ba21bfc0fb00061724275837f0f860f263c6841e873f077c07d800300ce3acc021839f279637921cfc0fb0006019c75985c9008635e4b4c8e550f223b4402887c706fe0e44774437f9cce37c20efc0fb0006019c759836f0b92010c27584e9009e044491b922327963794b4c841f25763b443ca8e091caa1bac3e480eb03c23a0c2bf80a3005e0e8c1cf822304ae2962033c5c90b06149c7089699278e1e2c3c687730ed23b9c1bf837724d61f2c22b803100764f7c77c83710132019c72a8ec71c5237940ef8edc80cf0ddc22b84690f96019c1e48edf1bc20fbca5343c981320dc41bb84690f960dfc2408115246238ac6f381df83c20444031802e822b))))) (q (q (q (ReplayFast.packedGroup 6 0x1ed681d845923091ece7b58f708f3f16ec9e0479b9afe552caa94799abca4dca3cac3b9257d1e464a18941005d17662ec95991611176616d82df1579042608485d88e831d043ee478595c633441678c748eff146c286859e8efb00ec1bd8c8101611dee1fe965708051de61178f948e932fa4194830f19fd1a5634a8be28e7f14b4294852f240d1c7e29490328deb112c2318fea871b0e3424d84a116410e366d2849f16390a860f2964c84e717cc150426f8d7a0b8c329426d9382439a113c0510a760e32008ce43040e1d24748820b04123adc6ea8e990a8e016415381f30e3e1cfc113801104e209cc08285d71c3a4edc75e40118022082474c87491d220a3ca108ebc844f00441038eb70a8e1d2474882091d320a9c1058dd500b207cc38f873f04da508475e828f28d900461038eb70a8e1d2474882091d320a9c1058dd500b207cc39086f503b60d2c6ff93f127da1de4136801106d222f47558215044e39f2136c2071d6e1d2474882091d3209b413781051c3a4edc75e86310a4e09d23bccdff27da082c9f882071d6e151c3a48e9104123a641538dd500b207cc39081db06921a7c1a586a9122200440828e1d276e3af4326863119951d263a482091d311bd6104820706920d2c1a683471d321bd43a48e91054e30e45df830f066a3a923a4c20706920d2c91585ff27724f4475793ed1d7a38741b5810708b600e414d8743041637523a1c1db00b2057c9c546f59d320d241a5834d068e30dc61e82d3154d1b9e1698a9e8d2b0d3c54342758a8e0a9c2b087d324361cec0f9800d04e91a460ee808b0d8d165e028964e82671b9c09944a7993a1f2a239c479274d0f7635a82db0fd21d74a9c875a855b0ab48158457204d0ab6237845922d10a7e2998596841b0b44135865d0be608343a1829e841b1d243a782ac835f10b42fb84d508e61ffc3db879e83471a1c342842d08fa12ec0c0c7b90f4d010eacf816a800708340018043095a129a001c003035e0f740c084e30345060629b84f309e206cc35f93bb0301068e0019267008617b434884eb0356068c345878487bb000c021869109d6139c0d581a30d1636349338d210bda0f746cd41afa4ce010c00185ed0d2213ac27381ab03461a2c0d78d211b3636341eecba307ba2c420d7d2670086000c2f6869109d606ac0d1868b0ef2142c2868531035e1dfc0d981b50d2a13c40c0869b0d321afc267877d087a1dec24a84030dea35246a88d051a9e56cc57946f5878a0e8c37a46958086000c2f6869109d606ac0d1868b0d291dfe0d7800324ce010c2f6869109d606ac0d1868b09e61a56271877a835f010c27581af0f2213ca0d7c003008613ac5c383c500e2499c5bc84e9174217b434a81a3035e1a2c0d98a7f0efe49343828a75174e544c2508b9e8eff13a402184eb174210f43bf879189c62e4a3bfc0030ef2010c2758b8707760f1403185310a1a142c27886991726133c37a84028efb499c02180030bda1a4427581ab03461a2c274877e8ef3499c02180030d2213ac0d581a30d1613a43bc87911a3e2e846cb8d8b0bda1df23c8c0030bb6177c2ee9267008617b434884eb0356068c34584930376133427187858ef62e4a3bcc68b034606ac27586910006010c93385ed0c021afc27884e30ef61de23bfcd8b1a3e365c3bec3dd161d1dee6898d7516020f746b84779808613ac5c94181899a1a64278417d830205f237ac03f1c4119ee054867a8da746bc33e464fabca49322dbc20f0789128e0eb84f287bf19f499095d48087010c35f820c8087010c1ef4427a5663552021c42709ee06d40db92db0086139c6aa92b31a79109e255804309ce3554959962c87bf010c27384e91b3e1df4021c0430c5608321bfc2d5149d04560c1866b060902a6407876306ad010e02184e709d20dfc1ef926709e202a4269804309d24acc3c28b050086000c2f686910356068c34584e9022a2df4a0a8b5a822b17b408a832b06662fd21efc4e709d212c43ca8db286ff010c1bf92b309d234fa1eec32b02290dfe021837e87a70fb462d439fa516174a021c043036e0e7c27b404380860e7e256820d8c0a000a08ac4db19864b7203fc537071101f610795f88087000c021807d0d4e01fc2ef9507092501fe35393e70b6e000ca97839b081e01fc29b9223003258c203fc00307a651c429c8531022a083203ec0430006105c20c807d07360e941cf807f0b06174c93384e715f2342c5c58d651ad2049c2e495b31c5e359c953870487a7139c4b7439f86e214dc911838900321b4a03fc371000613c410685310ae60fb403f420d9d763bb4232844b1c624a9c77140fb86e214c4731407dacee177c07d40438086105c1e98419073601f420c83a50736105c1ee83d306e2000c10689610a421bd407dc5db0386124a03ec0030a6e14c42e9807d01f63acc75c85c909e212fc57d87052a6103ee00185370a6201f469d85c909e23bac25f844b1dc101f675d8eed0896117477184bf1de5010e03e804301f6083625f84f08087000c03e85df0d4e4f9c2db85bb0086148207dc0030a7203ec08ad6930f021e347088e5c81f7000c29885370a463b6475d8eed08ca5a747188e9d1c1d01f635384270419010ea8386a710324acc4b0400381f6010c001839f00fa0f7c27884e3022a1e443274115822a0e7c1ef84f70372) (ReplayFast.packedGroup 6 0xc7c2f8867d1006203c3a7876325ea3664475932f11911b2e365807a9347183c4ced57f0ffd262e0e9960092f71ae416f950091b71c341b783730c1e18444d14899a46a4ed243ec40711311c3628e850b11b6262c45884e30c02270c386887d137522c69c78d9c8e1b26c44a8802d003604ec38684ab12f522661b6836f20c6115c827487d91b622c44d88dcb133a10b444c89cb024e21f24e5c36f06e20dcc832840720bd236e4c588b113a6236c1998db313a6138c4e18d951162272c285851906da0dc446d85990b0e0ffc053819d039621f26dac583264936ceb21898a91cb0d041a288e49047072c0e88822999b0dbc1b9860f1999367e0f6929a9b2b1acc35889ca9b1b13a427389b691870cfc1a288c29b034e3cb214d4d85be5412430c37106e6218248dc36f06e6246c9b9899488f70dbc1b9814b029211ea666c61108f525761b783730c1e18446dd49598b5a33323d8c32b138112a625487b106f125560628d8092a325444aa8867093a25aa4aac499122925464a88499122a25b24a8c49927ce1a6c1b783732a0e12420cbc1cf02ee065a4a5c65b0d6a19f2132c2652ab9250e19f83451b32238a473c0ad19e91cf668f8fe08e3b1c7439e8943217d1cf610783bc8e3b250c38e828d1132402238ec3bd0e7a239c38e894306de252c3e990eb2746440a4a5c36f06e6486c39d8751021247ca473c3bd054e1cf6102894a8e3b0ef41b6871d054e239a38ec36d06e6476c1b791d1077a042439e871d0ea2239a4a6c61d0585252e4a1908c928f3664479494384160ef249fc3a709c924960db84f6922b0db41b783ba91cf081489948c39b3223a2408d3e929290ef61de881106da0dcc44c8d4d12d52266016801b028109be30e826e90cb499c13348318a3a142c30448118a16006c90c47bda96e01ea3a8c54926e11c361b683732032479c83b845923fd11ee4909373137908661b783712b9506564ae88990e1a36644738345128606544ac8db50d6211ec10c87bd10221d4499788c28f7b139c27589512566251a10cc2190396219210cc70d06e60dc449283a712a205dc0ca89590d6236d46cc88e7068a11ec273881504321c4c3de894d2b02252a3dec36f06e64dcc48a814910c91c361b883730cba365223dcd9911ce0dbc1b885a30b5a104c4a342199b32239c1b78371018e03346e48830832b250c0ca89551b2e25344a5847b12a2086449f883088f71afc2718d8c843305dc27381cd1b32239c06385ab0d660d141b7837106e64b1c21695810f7a1ee438687110e6e0c7c23d9273083a47c41998218832b250c6cc88e7068a0db41b7837106e6372c4a3886509d603340e5893f1062367426984e31b3e25441ff894b02ee029c09381950e061edc36a92c7029236ca49fd591127d372e1b783711b093726ae58946912b225445a820d1121366612b8d9890e705241a1930526b1218643983a710c137161b88373124e0e9c4b84dc1921a24143598587066606726dec5872721366612a8d989b7722449b988a68e1b1f0438692dd10c936d61b783730c22183c6d9c91526e625326ccc2591b31367e4ae84e312a2196c44c81771296134c016836d0036160c1fc88c3066602b4b3a87030e161edc40684bb0d0204ec22d84571f053676014836d00360dc405c83fc9b3704b42fb954c9b3320c420d8947083a25526cbc61b095a4f9a20dc5bf08353656492865b074e254220dc36f06e2037c20d4d93a3f2479422b92048e47434c391910a9b1b57849794d8b86de0dc42d185a9083626426c2c5b3082536061b78371018e03246c04d8386de0dcc0a4814b134724749b989a29b03264491288f29aff09641114d798cb64b1c35885f10f6e560a6bac4af2b7d0a4e30782df26ee518c31c4291852240441498ffa85230a4414e90b286270c4c9c84d7383ae04da6aec56f0ae21ab26a9c3271405335ea9d8a85025a2b1a08dc11b24992b6656c8cd705a60b3c63f4d4da1c243e422c90089a97177c2224d3b8d4e1a743294d319eda439c29290e49a43440c318910699af2b1c1668aea94432884631cc63207e118c8264c6388ca119c8db4ad998c62b6416c8cd69a3f1bd47f384571fd9345e2be83049a270ddc2a3928899ff153c30d83b0999700ec1bd4cc387e2378a653c03d06f5327606a80cf07c132062978529234909de2eb8276800f14a40034c3d807630e62948547294930de861862f218d2b9e3ee8ae69867204c9304bf58b66574a03bc38b00ee0e225f4c6bf095a4de213ac5d7051e09d2098cf7302612f8e313953c977f30cca4a4819a34e20647e54bb3846e1f925d2c553040649840fe4ba3a53a15822bfc0a30afe088a5b6c5e308892c8629b8608963f12fc2224b17a39211bc8d8470f82921c3ca954b1186224b520cec4d903392c3e28385170c110c5e169933a861b4ebc186831716d92bce1fa92c28513179414445d58baa041c6e5448d891a0ec2553c1d701324a0434e86ab0b76545c9bc4a8799de2c9252cc0411749293e1a181490e25270635a817709b233d24b7c4b124cd1f763ee8b1b24ce12c457a47dd95322c7435887dd04be278c5408587083a2c0c58692b3128258dc58b494189a649f2488c52927d522f628285110c112066116914e841b0c6410647dd84c22c623ecc21f0f8f026cadd47c58c3a194a3e1c4c1087d)) (q (ReplayFast.packedGroup 6 0x13a434581b10e7200b40118029003616b411e468b82ea226a33ec1410cce068c165851d005a0a1c4a64667922e0b3c47e45ad842a23120d1c1410346142e25889148347068c169891703460b6416581410c3a23f423dc6bf0962194a18fc33f02ee38f20d1c2cb032a068c93f42ad8c3a0b1a0d1c2ad114a0dcc1b883a706de36640ca82ad063e4dcc6c6850b00364864014802d02720c2c0e585ad024a097c05c866702ee068c23d88f711be21441a280c7015a1b5438181928ccf211446a80ad1ef1068e0e5817709b24d643818d83034620fc4aa86d48b5b072c1b98371074e0dbc9b98d8d032a3664486890511c6250c45c890109b205dc0a5851304be20a2289c0c7260a59d218fc31f123a072c16788b904be09844148909015a370218fc88d059e2242156c2cb02820654360851d0a16182415683118c3a1932156c51d0a161824016801b02763664011836d0a260dcc14281fd226a0c4416782a7111a0ab4093902486231474016850b0c12006c09d8921112223e42fb812724324042021c4e700850bc601b87bc84cb098c4bc4043824e010a12ec42d08fa069493441a3867e0d144a34141834626d400188a512d60dcc1b88141125e0e9c4d381770cb61c3435888db130a25441b6836f10da360c0e5825d132209944798d9906560b7c99e94fa84cb0d144ac425d8396360c1b783710836105447980c5068a233a0d1c51d0a161804386826505e2068c2698667063e16b422c84e30cfa101c188868b0d6e1ac412e468b82821c341b783710d1626644db88612b96208cad789048d17147428585190a260dbc1b8842d137a2654453886f2b96208caa78331120119f622c802d00360dbc09d90628b5b1c342d682f106de199c28e850b0c020dcc8fa8265080e068c18f83110cf90c7e0a0837106e60c7a33ec373005a006c09d906f007a1c34358836f23ea101c77284d3028214641b6837109c61a2c32d867d09761edc40196710b0649ac1ff87670ee648e4a178e19226a1d948ac468b9156049c430467d8d62000c1b7837102ee196c450885512ba229c20993770b4637622d6c36f0cce1474285860106e647d4132840702821c341b8893b116a0e9c4e381770b59199e38685f1116a0dcc1b8814112760e9c4e3817705e211bc22b802d003616b409d89ca8b5b22d4001836f06e20c444d089bd0836572c20a88f710a203141a281cd110211ec55b41a385e214742858601005a0db400d83730b5a199c22881a28ccf00b400d8373240211ac09d906e8b5b00b400d837308d2115c237813b20d50bc6132851d0a161804386836d06de0dc41b982f10b5a199c33e85f1116a4c2c26b91dd23a610b4203880f137919f61b6837323d2478c25b88ab09b64c2a333c51d0a1618040a0870d06da24ec49985f109aa47a22d6c51d0a1618040a0870d06da0dbc1b88373074e10cc49d892b0be24752178c14106e20dcc178831f927e24a2178c51d0a161804386802d06da006c1b982f123c617c445a813b1102049c82942f186da1474285860105e20dc41b791d502821c34016801b09c60c442d6842d115604ec18f88608b5b0db428e802d0a161464289801b114e04ec437831f824e4172188c36f06e20dcc23b86671236268445095a910d50bc6132851d0a1618040a0870d005a006c1b7837106e617c422d893b074e271c21689bd0cce268409d887c84cb14742858601005a0db400d837106e609948eb91d908b604ec8284265805a006c1b8837304ca115c237813b20c9099628e850b0c0200b400d837106e6099216ac96d085a3712132d1f708b204ec83341af8c220b5431c41a382764ab20a0c1a3113a099438681a3114a17c428e850b0c020ba44a8802d06da006c1b783730282223418c889523824dcc19b88a710aa04a40d7927d09c622aa0cfc19f05e109960d188b484bb26846e589ce83471c341a0867d063e26d44c6817505d22544016802906de0dcc188825d0d161adc35c89cf1b3206546e588b111ee07644d084e3019a06144e381a3137a4dcc490888105ae11ec0e58127198d068e1a38951004600a40d1814504c90c461b883730cae19844e384e30991097638683410cfa0c7c4da898d199a0dbc1b8837304ba268420d8dcb256623dc4e786671b1a271c2d5899d13790976386867d063e26d44c68ccd02ea26b44e788b109c6271c2d688f71b320974188885111ce237a2d6c4eb02ea0d041b783730b5a033440a87d10eae1ffc4de9373124222040e58a4e935b13ac38683410cfa0c7c4da898d199a25441b783730b5220543e887010eae26b44288d8109c6271c3ff89bd26e6248444082d708f6569a4d6c4eb0e1a0c7c66683410b5205d40e680c918ba11ec440498d86e20dcc26984d7131a271a18fc37106e60c7c26984d909b6269c4c6d2f311d71324464c1b30d3213d218fc8c9063e21b2467c36f06e20dcc9598667082636342d18c5c863f232446d831f0e1a1ac432e81750682233c47588f3083636644c88d4d11ce13ac3ac883f0f9a034c6c5825d135923ae6c181cb02ea4cbc3aa870b27b259d44c88219107d232618f870d0cfa1474285860105d200b41b6801b06e617c409d91c10672142c014851906da006c1b882610b32097c05c83fe901f199c4d0467d8cfa19744c6467d8cfa263426d89848cfb1c344c689850d62) (ReplayFast.packedGroup 6 0x1a6432b878303c2009c00c80b90e1a58ac3ad87ef245a19fa106c1e703ca0c040b7820d02821e0c11c860303560a841a2802703c600644a78913112e139c26c823b105e02e402180ad0a263eb41548fb8847706ac0f381e5112e08e40a0894f09b2139c10689130606195c3c181e103c61f443f590850f0608e430181ab03ca08ec8ab858704c6254a11dc1ab05421e0c11c8603068a079c11d826312a61acc2c3867f22ca0aac40147eb83ce079418095d103660c0c34c93428fa31e0c30181e10a1a146c0f292952c5d1e0e11c860303560ca419988968473180c0d5895b04720c9c45942398c060a840f081e5047224e438ec215213108e60f081e521321c7416581ab12b6079c0f283011166073c1a8876102822714273820d123e05bc0d5895b1166073c48582a1068a00ac0f1801910fe04e40a48125036208e480a471d8c060a840d5895b03ce07943c1821512720504180820d138a05bc48f88b309ce073c48582cd0e3a1d841a847838356256c0f381e303ca445c8a19145054e247c28589d105be21fa3bfc90f0a1624da3a6c6570cb61974ada471d85420d140f381e303ca0b348ae911b228a0aa411c81b08e1b1ad4b2292f510411a5e35f84f48c0706ac46088dd0c06221497a87610e16073c45b8697117e0504469928311991a5e35a81e703c61a5c45d8be30a16234446c8857093e393a34bc1e703c209ac856460391820cac44242ab85561f32285c1e703c60b8c4a643638f06386218ac4db12590bb626a88a2841b079c0f181e506060c04350952c8357097c18a81ab06c6098444781e10a1a009c28d81e50032166405c88bb066658ba0d5d27f062a0a841a282e5041a16ac359850b104e1eec42d80c70c220744301870d11f6197438e81ab0d2e205439b874d24e60bb4a95471d854216ac06381d10e1a23ec82288b68e1b0a841a281e703ca050418183010e1a240a301c31511160ccc45b450b85ca143428f860303ce00ac0f080190a1604e4148450b862a0b94286851f0c06142a28cc587239d142e01581e1003204e428c85f3115e142c43d420d8d82098410688468d830984483420d8542031c0f381e504c221dc4e481d1041a24d40a08301137e22b40b784e709b20cc44394315909a0d8c48f8261062a27321b1c1e703c60b8416182c10d3606d41b1431590fe074418a89d10542031c38e89390d82237238ec6b7054216ac1a281e703ca05041818301138a1c3632b816f09ce5352360c87f062a2744150821524e61cd43a5952b04d6242a18ac1e70056078c0f2801905ca1b041b1894d10fe242c45981390366247c0928301059e0c5481646ff912602b441646fb89c649f218cc77f2c5d0c5618a88b711f60c744854315862a0c6419788be862b237418a89388b9b403c14690b088bb17343f594168543117412b82a08d471a8c45689cd138226fa351c6bb0d4622cc4e2817719e91a8e2c388851382234a345c1d52c011a0e0138019017119f6423882f1042213441e8849105a4b5426d93212ac10a8622e82590cfa0954341833d05411a164d288a3119a25244d980ad13810a860f381e506020c0c0de86a305411a0e286851b0b32006401380b903c20794a4c83392c5e2094465841d11ad1a0627183e48cfb037c2df82a08b37098c2cd466784c602e2321c51f0a1a18222dcc1e11ff914763598dbc8a33078486c450b824a3ffa22ec8e1111200ac00c88590272049447a88e10a3e078428688ef0c1217dc80841418306050220dc5b904a50ef634186850d010dce093812916a90dc624092f086df5994a31952085ab18f432186ac84df13f4a2e426587e648da10cc6a70d3a192a0d1c32517390656231844d23b9056e22f845d0892478a0a0c1e703ca19ac1844043839e0734417402d805a0c941918bb0805b32cc1958b58805351ec1a8402383a61bfc438401b834623f40a089510046006c01483bd1ae6245404340298052056c0a0895106de0dc40168d97096225b44618867106a25ac0a5841d03a2259c4b192b3082a25c40628043113500b61b783712b960504016801b0d7e365c25892e712da219c4b3896b027e0654094821912e106562718962805309bc0148519044600b413280230036231447488fd032a245c4bc851d050a05046cb8dcb10ce259c09f896b0252272c16a82e904d6085418a833b228509be132825912f109960ca815b028218ac4a8851d005a106c1de871d050a083c8af423d8d7a192a10cc42d139506560a082e3032a086413181410c3a099411e886712d6056c4a8897f2b36226a10cc219028212c44bc42658282008c00d847b010d06560a081950d821874418864c843325440ad81410c561c748af851d005a0a1c10c836f06e64dcc4a8815b23220dc41d389b8843309bc0a0415b82b6219c0d1c50b0281056e0ad81a30282564413241a382b6050412f819505a60864ac886bf034600b401180290036170c493891704ae564c474968b0cae068446245ad8d7a19321b6c61d08f5056e0ad836d06de0eec0ad841b8962050211ec36f06da0efa0adc15b083620d44b38259083a25e20adc95103460dbc1b988e50cce4dcc0ad8927106a23a44b6868b03a2031c274814b0daa1bec0b4896b025223f20b2d6171e6d056e474867d03da056c0b2836f06e6199c9b981a311ca249c41a896d018e))) (q (q (ReplayFast.packedGroup 6 0x4e601582a103ce07840f2813905960b4416e88570b720a3c84a82150d06142c7c980ad111d16e609c82cb05ba215c32182a1027e085428582d105ba2172285c1e703c6079416182c10d42563c42f44478c8607843418fa8827f07840f290a882730a8411b819f0d8204fc2fa8139119904fe32181e1218d04e6150819f046e099c1ad850d004e146c00c80b90b321d52015c70d0056212440f82dd027100ae386850b105600ac0a0882d04d60a840f381e5103e0b3c8a08215104900ae38685b90a1620ac321851f0056078428681e30032207c167867d095e0844223883d027e4e643d9467d8e1a00840f081e3003219f22dcc6430ca104e6410802b0032207c09c81250b711c360cf82a1046e1b0237fc49f26311b061ad82668cfb021c10846078d7e105c20981b709ee12c425683ae8087010c01382a1046e008407086c10dfe19f4386883312c2260428d802707c2147c0f3802b00420784286851500321e4493384b10956260c09f89890c0e0ec42fa882f29ed20ce41b8833039a07444294837804214541d6851f03ce078428680270a36006449e8965068e49f40ec84e3249625a4304897d07ca53dc2fb882f880e20ba419c6c30a3e00ac2868019027220cc93e84f1112e2524258860725be256a419c02b003204e40cf851f03ce00840f0850d004e146c28a84e30c120f9443e8833105e20dc20394f7076212ac93388631292538c4ab4837913e267c4cb898f133604b49814833906626cc2f989ae906717dc2fa89d0905f078487b470d92ea254c4c3927d24ce138c25889ab115a27344df89c919ae073498146ff869e1bfa360c19f067a19f43604043808619f41308846808720bc4268839033e0c2c15088210086209419c81410e1a210c3ac84d90f6221dc991467d90d220dc419884d033e0c2c420882f107a19f442486bf096213c440f88210e1a134c27181270ec2210c38581968cfb18ac42085f1104220bc2e186b3033e0c2c97a867d0eb605043f78727108521060cf830b24fa499c26984e3096212ac41e8821108621246bc884090d3067c185841d130225944cf86b3111a251493e926709c612c44c7889f132e266c43481270be20734333488d833e0c2c0ea96450eba1d843fb870b10d2223424c889313361afc44848938942263a446c99f033e0c2c446899b0d7e12c4448c4f1131e227c26984e3024e065c4cb488d931e0b7c0f381e32cbe17c44c981af17c62462444c65b1b362332440c8bf0282234a43fc2152c0a4cba43ec58503b20cf243dc261067921de398822d283521ce035948490df1364b1b479fabf24a043cf95cb0d3a0edc9bc479f81aa57e4940879f082921b60c1866b26fe110c182486b8d324d1a433d0d9052a42b2430c0dd005d216e24793090c3e0a1242cc6a70d3a193242ac12905b212740a5952306a1159605a80fc8ac7159427c856290a300d463548458a965952149c4a1085a0a4a00dc01b14b1157600d855c82fb006c0be483f803659a241ac01b262920c600d95d69053006cafb41f9803607e2411c01b28e1203e00d937c9007006c95846dd80361b723ffc01b2429055600d8154805f006c0174521803614823f5d32107791f461b28ccb00764b223e1c4d926451e0e0e996108eab07840f2961e8ea700ec1bc471d83aa0d620cac45f03291c160368ba486331ae418c43138a3e0c4a37fc33d033d09f628f827c891b153c24646cd8bce1f0a351c4ad0e090a7e1f4829e81b7006c11b82a101b5199e26c954e8c070b44a6d451d869e29d218cc2df0d990c560e592dc86271884ab142ab85a25502154c6b52ac109f6310827c8477119cb0a406f81ba01ba11cc1cf2b410836169939284031ae4ab541ab89ea06d416441a1854208dc133419f8356180c1008019004e02e40d0878304720a840f2819f042a3edc1068897015a20ba106c2a1042a1c343ac87310e9e506c980932f11524acc44f419f833e083411d82388403067c269820d0472180c150938f0402085411dc31511250806286851b0c0616641068783047206ac0f291570b0e24d44568953265a4d8c97a41a18f06180c0f081e52ba20c620cfc20d0f0608e430181ab0542078401381e50032080444b8893042a19740d088ad033e199cb15419f8cba1ad4189819f2649080611d820d0f0608e430181ab054207941558923042a05d499791530eaa1d4c3a7870b0e6e200cb3a851d105e254c10082a8855708ec3c1860303c20794155962b2ba212f627190d28557180c150823925ea1d643a7932f041a1e0c0f0802700320aac05c86ff1f2d0aae3c181e10a1a146c131859921ad08063c1860303c2079400c80d5040233649658318847706ac30182390f06083411d82a1112e22a4449865b042a4c040bc81a10eaa1d4c3a788ad0eae1cdc3ac84bd28361c341e38201113d08ee10687830c060a840f081e504761c74498423b841a1e0c11c860303560a8432d81770476248c10a932f0eaa1d4c3a7870b0eae1cdc4019675097a147441783c712a60804154d41b128908ee0bb87830472180c0f081e50d6a073c67a961b2645083611d81e703ca0c0c34c820d09a64b9a106c1e703ca0c0415480a70476083411c86b502de0c0c32b81410f0633d415582630d450aae99281d310a50aa63e8823b8c06083411c86b503ce079418081b30606) (ReplayFast.packedGroup 6 0x432c48cc56d0122101c9f99442922f543c2594915a30a3ef411691469227101c211d4032d2a108a487cfa5045a4292486c8632d1257323a4c749045e08a48a64749a2f208b48a2430d921a0c3218ec74919e60c7468e490d864e0ccc18d8cf692170c84196832f170524262b8859e920b2bfc5708a7b0f622be23d7ccfd0f5e57fc57147af8f5e3392481c573082d240631282c491ff013cb2848fd8806138ca1348fb89161ab247ccb4714e204b455248678ff2219a3a6c5870e9923de08d926091730d2435687d58faa22e20e1c6a903861252474c6a111d10be617c87d891eb20fc32548f38a6223be6ae85988aa31544326861d03f90bee2be82fa91d3160431248e78cd653b2472c5470a8a447a471d5c501812386b3b928a8a37146c2868598912f007444b48df90e60ec246ec12526050bee17d822091b7178c95148d987ae105a46bd53b19ae2c6246acc332499234e0568b5e91a350a41d648cf8a9a5a121bfc61106fd23369f181b72ab2143cb4248cb8c4a1ab2462c6a105ee0b1214ad0c721560a547fe48c3a172101c85d40438e36010a460c46b0c8522fe321846f255922ee2b888b98cca148245bd3390c46148245acc6705ae2b2a459cc9115fe0b3c671487d90fa34e2458c3a10aa901eea2c807a915f09fc184866b087d226e287889a915b12fca1348ab88b211bc7f548a99f063e3422b8f868f5f1ebc16b8cd0914f229c235846d230d229e8c0846f234122962349036914740dc8d0845b2325189631286210a4122862ae889f82fa133a2bdc57b0d59227625095789137145c31446458c7e19143564897804a056244ac6ad0612179431448938c82192435648919eba21047b2488b911622448e6863323852246318863523891f5ea2d87d68d071a0c8bc488f907e1932446c0ad16e9222e8bd91770c5e45ca13ac6310a4e09d2444cd5d0b3d12261df8489078922067c08fcd1fba3ee4a51846f255e524243ece6d19b5217e29a943490b7217c42d483390663f6243bc1ed040e179415d8d5d0a4121a604a80c08d071a0c8e5486783da081c0e387ff2d09218e35086990c99217642e8329064e2ec242fc3291aa5214e01b805910a52176697833316f5216e4f983331479215e01e884290a701e4a5c86db09f23bea426c159038d21262a28842908f433420390ca908714a4a5248418a524a24665483d80b2151c72348399fa2101c7e7483785364362419c6311fb920bea0386510a6220fa416cfa50c623ea2415c0f901e6071a369c1770cb61b4a413c53727612096412882713b204b44ea4827824e04a44f8482593c6286409289f890433e9c2928fa4903f09e410e802e901f05f426644c98aba1322404ccef1cd22a1a403cd2305a633a2352c6a5099d1bc62f2828489f715ec1f244378aba133a09ac107031a00e421b86f1026904ce01c813309f50f6e0be83db014920067cd90ef045a42720bfc17f0ff305ec01747ed81420f8a3dbc4f309e206d49c647af85a60b7c6734797901e03f23c8c33d06051dfe0758f688eab219c7ff474d82ee1acc19984d90e674d5c97492688e1b0ecc1b840b389b602ca360c5f109b60ef206dc0db04a51a16121857e8d07412c7b391bb1dae1b8c3b890d70d065a348da4683a92a3d9a33ec527242d190e321867d20de11a4829467d88a2114c82e4643a0ae41ea2fec4a1262117765fe94ef1a85176e2988c71161e176c2ee81410b3108e630d84af0ca502ce358955e801f073c191966b0471001600780050165176629387ed0bf9175635f84ad289516e601a80eb2c15147e27e83cc8a2b4a1ca2145018a020f32252d235288512460289130844b00941124479a7d21fe2223c285002e486221bd2390f2e10da098c03d026110d6aa3931e85db176468d8ae305ba31d2150c01327ed04e602d813884d736d42e9425d81924cd20d0d62121090546406875710121ea412e41418ba251f209fc5930b2a148209cc47902c2041c25287af0ee61e5c21a40b98536057c2ea404390b605442484021830619aca0483050afe1c6c1d3401980420064485402b847e1a3c98f40218042006441340218042098400c819f120e22dc19d888b0d66161c0a0886f120500860d085c30172010c202819f06164acc01088c1110a234c0ea86b506ae1ec426c865b0ec21d6c99287570fde4bb4400802a80434acc2d9819f0616008428a81390e9a225c4a781cd015a05dc26c96750e061edc97683c70c0e255c35886d30be2252209cc19f06721b0c18581e703ca075435a83570eb61fbc09f88a904d6239c09c816f0cae0c2209cc1390cfd09ae0cf830b09b61a1209fc1d50d6a067c18586c302724c8c43782ec8273160c40d40b991fe00660cf887b003100aea01922124f100660d0819f06b6067c19d82e90a1a146c2cc8027003202e401587550c8500ae09c851f03ce1434013851b03c614540f28019059604fc152894d05860b044e486a103760c243bf956d017200aa09fc50d004e146c00c813f059e111c45d413f8b720a840f381e103ca215c42e826b042a4252015c02b033e0c2c1508215027e49cc2c188070e6516e62dc86438056067c18588d71102221446e81cd02ee1acc44445b98a1a009c28d8019088f02e42cc813f83ce07840f2813f051e3e4c84a822d216104fe32181e1027e111c285c22d2225)) (q (ReplayFast.packedGroup 6 0x3f1c4218fbc9b2f081c0088e9f187a37f24d2cd81045a360a3fac555117112261df893104c61fd44398489134a071a6cacaef05ba34e26c6d4cf15310c7618e94b49b173d9c408912a8e8746b481f8f5d224e0dac08387429b07452c8a38d79222936068d19185224a35e66358c389aa745dc7a5916d2236353601b8c388feb174c1df887317e909be1bd826f108518de3fa86368f6b1ed48ca4d33a172425c84189192175331e8628cc7216911e67e68fd91f5a11e47854d1da53e157a68dc013075d3466070924099fb2e540568a5099ef1b0c97e43a9ad060ea2679d51b050933be1fc80be99d3427c7cf822d21fd319e633902f08ce461a673d22719cb17242b14cd98c4a0b1a1d4d50f075252242a782c6928b1ca44a2406b858601ac1604cd7a7d21f2a668c5bf19a12f965f2910499a3037c1294ccd8c4a0b0a285cfa90a1642a2663c22b212d32fe294852d234531ae01b803d1e29106e0db841a98cf118c232903c923b2c1c2c38b0a8e931d2448e8fc898bb483492a810d021620ac65f47798ef2431217dcafb0b0e2bfa17cd4f11a310afe1af835d05f64f34ad892130d5a0afc17c48a191424a9a3bcc77921691176194845c9867161c359886e97f326d46384bed848e56f25f2d0a1045643425eac82325012f2630d940681a7034caac4ba5822e0c1a5aad51b050d2d3e41184128ff30c0c182821b0ff10c961928d1106622dd23a6cbd717a22f2c5a78a8c89f710b43a644c588060ffc26284fa92e323345eb897117a22f2c5a7d59b165926d628b89b4864b0c941918b90956f441455b8fa091fb23f41ff491ba132246c84247e98be21fa2576d60921bd11362268467200d2ba65748aed0936127c5734aed95da12746964ae99a662ba42508d26968f161c6974b1fa1f2402422d9106956f08bc868491fac56247a552d023202a410448c9042954704b40948a7c95432fd42e941a3834631d45aa832b193d2a1e2e490e48eab11347ef429185221d520d1c1a31a3a0cc45bb41a38646068a53ac85d184229665f9832b1675293e2df95d292b7256c1ff49d38d6206724e8c5d10b2a24ea1eac39d07aa14824e7d19f20a927360be84d09397133c22248e98d4e23a2460c13f117f16c42aa4643917e190c23688c093931afc30247c58d7e1f124cdc99b26e524cea478517163d044e08b811312660a0a4e3c4e3102d271657a8c89024a2e222bdc6092b3a59da2bbc5770af5270e650841d195d270616f9598937f23344dec333064e320a4ddc34b0c3a357249cd2d9127126e66018a95093e3022465c34b119524de01d8936936f1a8434c864a915b0ffc45684028d031a04201445188a247fa4dac5090b31180607d83fc891f18049dd848e9367208c20c44c7898e13041fe46ff8d721bfa40fca5f1b5e2ebc4378da883cb079440f40b988b602e237fc2df0dfd26be26d955a85271ae4149415189aa054218fc1cf063d25b60e989ae921756ac5e7430f861e2fb2466c90b12d90c3e190830e849b093446641af8d7206ba2b2c0cf0ac9260e2f48982891b012ca7c414f829e4bfa09fc9b3027d01ae035848c9367098c00c44bf897e0f9c28383e3004a142422249b1810602040428019005d15360f6854c8a2707342894743806a1d0a253c037094d0c7e273831e8e1f0d0c38749af8936597a4bdc4a112f526b626b8d789357200c2aa49a792fe2fe24d2d38501c11a0634083fe9343437484390db1232426a46ec1cb11b9267e09385f12a99267616295890ffd240648081e30581230622a88c123c5266e2f5951510250f7e35883de93334a942684835ab1220d24cbc2dd1a59265616d82d91635264eae48c7293230b6457e461f9ade2bfc16f8d10891f187c247498f98be0b3416c8ad0931b4cfc0cd47e98d6a508c3f444c98bc613220aac155092522fe95688bf256e190a4c4d545154256645fc498790061ab245bc8b70d5925f65eb897d179526165f28bc892db25b4aba8bfa87bb0c941ee498385ee0a0a4b8c971152525964b28c1e93031eac1ac497f96860cac615497d86562cb225cc1d30d720d640a5965f0c1e12e460d45fd839617f24bcc6b90d6a30aa4bac14b17a925c6551832b14dd25b61928323168925ae2d1826a92d311bc22d91ac92cf1ae41a949659542049c5a1496380960fd443448e7a6fe110c473454d840e15324b0d59b180125766058bef166a1ec4602495b8ba6206ca43485583a621524acd455012e143c65c83b092af149c41e49559eba45b40af903e91430e841d188a08d4b05f426541bf837e1a924a9cfa30452428a09ac455026925460dd80a50ffd253e4858b5106522d8a426c0250142213218dc31b16a10c3e1878327169d05ee183817b0de20c0a4a4c66b2aad251e1a587ff005e071c08b82c8928b43447d0822921411e0e0a4878291bf257c924926511bd213602f884c92871ae4a66493f905257d249ec0610e5200741d8493bacee180249cd67d2cfe14821bbc52927c20dda49bc03d1ef1188e31185549163148431188b0926b14cc73b49338692071a40ed1b3239a458c40e904892631a7c35585d2925f151c91993ee8daf1a6c36b492d87d648f2495c64d2736194a494c329259d249e792822b1e51248eb1d90a492430bd419c491fac5e3e9c11490a6923b3ed41158fba817300d405c491ba19a) (q (ReplayFast.packedGroup 6 0x105434e8ddc9c0f3f5c0758f629c0b497482a8252889b1134880844f202113261ce85bb082506fe28881bf099135766ae82829c0715c41a4924702f635761a582b51ab91dfe3bf8fdc9307260cae088ce9c03208c20b4b8793ea2e3420e8b869bff127c307814b28ca11fa6fecb5b14e625b45a84dfba0e2481422d91f89bf35a0c8cf8dd49b9711b46e54df7802e542a6f9c71f21d2149c8724df19cae06347094def8f76325c24f8abc9bcf127c5ad4c998a525132149cc99192e2af41498c749bcb0d24140417d82fa1342376d2550dda055246cc02f01b223626f1c7bb2a9636ca6f0cbf5143137760db84f483f307e44a34a1193b228444f88a232b52286247dc5e311f5376e15282e69bb304f451048f58d7e23d2228c13d0522114464449cf939e0efa6ebc037007a3c4a6ead2f1249a4f3a694ca75061a34a43214dcb88d240fa667d04d08d646da488cf69239a24448db4861a1a218bc86c46779f2e435484290c91e524fbc33b8cce881f103c1df40d981b22182311c3a50c45372692e82529b77354c7944db59e320a249f7913493031eec5608caf195631e4af486b7130254826d9cc83197625b45654bf593b2284c4b68a1a91f74a9c26088fb17e936765f1924d09c657926cdc0eb1b8d36663cd90d891930c0c46483009b2f29346b6841d1aa10eae25884ad0755364e6ad8b8909b235526a9c0eb1f2d2fd62f192a4832b1eaca90415b82b60652228cc9109b62d4a0adc15b08a211a45fa445182b611448f34d29a812579469441959b2606548f4844b240134a618183010bce545258bcb17208d3476af29409102500b663c8b59196632b40e7802d264533de21f959d07a1333e38f94829903424ca1790f098bf48ec3a84c158d421a9c35488b68fdb15cc3f6411382260a125fac45323b52b3e8698fff031a3e5a4e8c7bb157e0b7c63b458d9b761632455cbcf18260b7454b4289a406477c836845720b108962be82ff044a0a22268c55d09a11ef601b80590f7922a645588a8937f506400048ab9156588c7f249a580b2151c68e498582a259c24aac9bf129d223e01e80371e2d131e00b94c08143043ca3f40898d86022444787430142131c13089550c9a18744c74955878231c2448c61b2a19223e04480a10d86098c00c85950b26223c43e833d0142022413180190b2a164c361888f10fa18ac26385c30c12176c2f0898490fb0d1c2ed474389620f12044c08904c2229c26340b98c62149c05c451d96362b9c16d8ac088f303ac78c4089898e098404482ec86ef2fc454b8b37182a3034ad98c128113098419e80a10b260f1425585cf042214d413084c70d86098c00c85c301120d2c31289d105860b1c2f28443282206d409f84f50a7e0fe44c4950906ee02b44a780eb11210dde23c894f10ba0c9ca3a88a881130efc1e284ab0b9e1b0c1318acf144a1a5428e80ad10fa36d44e8895501123f347d68fd910223c2a044cdb504c6170c26f8c5d284a02240128eff11b60ec432187430a7e0ddc6d949559b6a0fe427183d108f112263618d3b0ba5028605084c70422098436185d30dae216423d898f07f759cc2f0894c8143028413082ed098d028612c826107f6131c36183ff0ba6206c20185af0d02028445386c310360f14277848892630eac67f950c87f71b0c2e985b11036131c4d2826107f6340c482caf105b232121fdc6c30ba616bc67b881b0b622694108945504c224c405384c704c6509426f83ad01320fec2718c5d12ba241419e88c70d062554552852d194e057c3b48f651ebe489c93749a584c60f1425583bf0762007426f8210898f131c62f82630b86366c13089e1147e28cc1e284b109562fd452b44c798be098c2e18d9b04c2131c6678a0a898f170c62f8d9b08521e343b48d97134a173c36183c5096212ac1df89d1190234a43d983d10bc6131c422813e9a532694a068210990336643a98d9d1901333e463833d1aa5317e4d28e7304212d965bd8d2909b234ba52ec9f914ba136453049a596ca269462f86d708f6333a6ded4210421317e4d28b6518be333e13185c31b79317e13089a504c6170c1e284ab1b3628cc52b89e117eb317c5284b65934a098c05f49a597ea1b0c2e985af1036098c2e1826104222d9434088fd1b32366c92a89a514152d9636185d30b5e24c467b82630b86029ca2a84df01320fec2718c5d12ba0cf45b24bf58d86174c2d7881b04c60f141df84ab17ea0074a12868098bf25b4529498586923724186c30d1309263e62f898f15c20b3c6674dc9840e374c7538e8f00b2158c2a382a729ad36d600882071b6a3a9a446c88d1461371653782d3165d281e50389d69b83344457f82d319c519ee35a867a9b0715fc1fe4a07940e28226c0d57115292d966a98d810456360a4c8c9271e6d229e6e095c913221eea452c8a7205e229481e451d8a3a2d9453c82d717013706aee8d0e9b7b366c51f4d999b323f1a6ddd27706f525460e0895088f311e4b128fcc90fb0ccc193887c9b6b20446e9437790860ddc01e8631209936ce7b29129236641240af93829b3b3d3402c911c9b37366c6ce8d98990336cc6408db51e9a44748c3803312ad36d642089110a8e3cea640cf5723063204a5c4db39f8e3c244888fbc9b3b03ac7a68c3d1e7536667848fbd006e36647d54d9b9eae03ac7e34d998a8e) (ReplayFast.packedGroup 6 0x8bc7d247ab90c243523bac90f221d1bce882862f22251b3637e87a925ee4e04a90411d8382047406c45a5924e163e842892f124506b62bf891e822b0454a04827904f6163c2d240f1835a03c233bc7750de5010e98480428357083c0d582e305ca53941e241ab8cee06aca304679a4ce0cf233bc1ab28760672135c9bd129d06ae3a186790b2a164c1df8393078a17442e78209040609842e182cb003212ac30294e5067a04f46f982a50c4a232c58d81ab15b629d413580290f562c720d5c4430d9a06aa135c2cb0b860cf409e82a5163651ec35a83590eba1ea400c85930b2a189430284990b062fd442e826b09a613d40d581b3088619dc1f884cb103e0f746694b1b8c0a37cc6588bcb15b6110c14846798e860f04104826125160cf46cc426b8cf231a45fa832106a21d743d48b1d07ba09ac58d8da30d1a4e1a58ecdaf163a54846d246798f76378435c81d506b21d743ad87a90fde334c6f18db326521a3433c4cd3995654845604adba26a0a2456d8db497971eec55c8c8318f6378c5e54cb198f234b46978d2715ce1ac42f98dfe98d3074c0ea89e2987b0ca49924bf59842307c5e883dd17e51bc66f286f0930b1eec5b18b5b16ba2d64358954b0c1e26125e5c6b11bfd2f1e0568bbc961b51ec53c4ad595aa2b922a6c54d03f92a361678cda93fb13544fe46798d6219e24e5d17722da3eec61e911a93331ab42aa855c92db20fc2d649498d6e1acc5de490d883a324a483c205078922be5868b19083a278a44ad2551a3204ea403c29d2866483a227cbcb100d04e62278138821b043409d411988860462448c2df12d921de06e8cb08c4716ec311486d8d7e22422bcc6b52cdd09360de824c84a315e4128485b8032098c48344b985be12e23fcc34911291ede2ae89988a270d142894783a72a2432369c4d90da5169e0f388768287127c0a145a58306252220dc2d30f05046608c88ae861f16942d3871885072fb4112419d833a499c187885b033a13cc0db8282861f0674933830f0a66216c0ce82670f6e080c2798599286a106a3dbc4f109e61a6c34c9435036606d4a5f8307156a0e8e18690b4861f0674933819d0b6e216c2ce830f07e213c4279886d0d361a6426389b5036606d44e58492861f099c0ce85b710b6006427884f310da1a6c34c813d036a1edc7228493053a0f1473383a30e36020c3fc830e90b706742ce83f318d2216c0ce926694b30a743c3920e90b706742ce83f30b6e099c2ce83f907e6134c0ce858309c604f4436829d1c8a1eec0168ab51442389442d8b2d178e2a34ad48bd690bb217452c4bcb85be334a552c3fd0766104a4a9c95321a506467288191031e3dfa508c20b077d26067c48fef08b63fa24b8d60d1e5111e601994508867501402c831b81d65872141ce5504cd067624c859d0956067493f927d05c2138c1f983f9041e04f44da843f05061eec50882ab17a22d646578cb3186632b2155c47911510a0e104820f05c20a0c6dd8ffe85072bb43ee8283065a0cbc5d8428397be308460f82ab16750676255859d033a14cc1f983f72d1a0ee41d983e91bba0a0c16589b526ca50d4a92843f0636080c706431b827a23341488dbb05622a92141c59d033a0ee4b4683f30a6612ac18d821104ce090c55a89b526ca0a0c9078e0b2169067609e89b5095621b4a7282cb0b3a160c4b880a71ce60fe41f884c72546190c53a8bf517961eec5ac8caf143231e44c08cb30d7207340ce841d072632b42198ca0979726d414882b117960a1a5fad42507e258f404b8c6f26be467c9214bcb97961a6434e8307037a39725e5d63d09ea06cc9988bf492e312ac43694e5059625c45e587bb1bc2382c107877f077e378c1c98980979716741fe85730b3214d414882b10886190c5e54bf5841e099c6e483be92e31674255886d29ca26d424c858309a6138c21f89710412398a4b8c2cb0f7600b45fa88a91bfa378c10780ad12e21dfa731c29105622bb45e5c8cd054a083c33b41f783ee094a436c13d136a16744368e7307f2131c14e92a30f76190c5608c7914ea0b7c85a486d8b3a21b429a85990ae6562c42f934f2c7a099c8cf8bca90db26d42c1829d1cc6399c53a830f0c8621b421f4e678f7642d470f95452a1202b44194e638f76134c271802d087e1ecc4548e1f2a8a02b4a844e5da6d6099a72cc20319a2099a5d2cbed0d590a0e1428ba50505111e29a84469cab14d40ff885f2b16094a42dc85b015a253a728d02d22ea06347dd4e4fa422461a726cbf1166e52d46098a9712f63032724c9510589089611286ac9b2336ac52f841d1b2131a610583c497970efc7028266863708440fac1f504cd0c3e1878c6906362f2a723c0ad179d094612895589c8b07d4a874e4381d63ce271ec2052a3d20de318867c853b0a7471e88371ffd38f614c829720210a7685a90c7053a3ff260ac69b182938de31890d49c6714cc1e24e3191760c1a717c1fd042136660d18d989c57004c8984e2991161eea712cfcb1efe119c7e14e2383f60b1a710cd7b1afa2c0c68a8b951aee1adc0a595769c3f2d4416f8a729c3b0efc9e782109c2b546c1404e11a1a255a48044e0f9596127465d4e0d827a1eec6f08e0b154a381cb1984551c11382e3dd813d14ea378c6d98dfd09b60caca39907a9b7736ec4124e099ec203ac7e94ddd8826)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x178429042c9a6b62e9215acbf704c61b9c5f042b385a60b6463042b18d6a19fa149c341018e10d2106c1ff011104760de811c83f328b451e8a6d041a27b20f3cd5703cb352420e8a4283771bd43aa8fe4830b25c47814067827a019a08bc57d044504560e781cb157101be9918c8a80cf0454037825f12fe09ac12b82030412482cae780cf022e0a44033959105ce0a940c287291ffe06ec0d090d503b634747cb909912e2433c045805927de0dacb03418583ae573c06895f912be57d490580e321ae06140dd904d2092405468f8f16837752f4ab24067841225fc037825f0406095c08a81170522019c6b984a31c220b9c271864f1ac1019e104897f00de097c1018257022a045c14895cf019e09ac13180e300ce1ca47ff811b034243542a38bcb1a3a18ac35f8641102e23bc1f98523219234bc64c4067841225fc037825f0406095c08a81170522573c06880cf2bf209ac90580e300ce18ac17186bf0c820eac1418ba3152a52f47ff4067822e0a44ae781d704d657d417382b50376247c2bf87d904a2100417f806683773004a5890d88237534c54a4117ab9e034406795f903ae09ac0cf95f50596045cac882e70376128c1e283c3070633cc430811b0f2d06ee0eb95cf01a2033cafc826b12be57d413184990e9a0614b1e8729163a0efc14f891a830b247c68b88fd0fb255641c181e4822f09ac08b8d73094643441738d9d1ac1045e165849916a632446398abb2b36322208ac06f04be25fc12b8209022a09ac131859d21ae1774ac8826304d6167486b85dd022e384448e8376822f09ac131849909561e6c7108aa32099045608a9591168d0456ae780cf2bf2098c2ce826b05ce1eec5a38bcf123e087c3d584ab022a1eec3cd82931929044e04b8cb880df097c4bf82c9041201bc13580a71ae6128c9bc82e70d5e0acc415816f12c60f146ec811309c632c2089c3c50de501be4bf82c903ce082413182f9016a02dc08b82e30c921904101825701e603e414181132a3638544de89b50cca00bca048307037601bc13580a704c6152c86b411785f202dc05a897f0592079c10482cb05ce0ac415282b3056a20ac07980f903f2251c02a839305fa02d413580a7095e045c0c182ef0b060fe497390d31a3a1abc0c2864316ca4b341a942ef9be6098c86b854b0956110c0c2899112fa163a0c2caed1835045e13581170932098c0718813050e06144da84e321ae434c32189112aaa19cc25582ef184112be05a826b014e098c1fb949307ea0ecc86b92e70d3212bc0c1854b92ba25f46b244af822e204caec42f992fe0b249fa82f905c61924140825701f20084af742f992fe0b2410482e705620acc41580f301f20bf4471804b04d6098c2ce8499095e435c2ee84ab0886152c27684e503060be22a5c2630c86388217cc4f509a6393417c8922895f09ac131859d01c620745e742c984be08244bf8291033e12bc101854b1ae64de4173869b10520b222a5c26b21a235cc1738be31bdd12be13184af12fe067c2ce83f904be080c2a5882905921a6c973454b87f2361a257c499014e0824165897f033e0a4425782a505c20b8c135820304ae03cc07c8be30b4a20a4164869b0c4212cc4ac83bf072637cc27a8e8109c6152a4acc3f525cd16962d2826b2b6e038c64283bf179e256440ec991210a016486495c721ad169602580c1012e09ac131923721ae148c48585a517a512be104897f052212641658263095e097c173826b0c56435c40e85c918fe2b1c6628b5f2b3632ba257c4af07ea097c6c3c81705cd12be02595b727ea030404a825f05ce20ac0ac84af263521866c383c3078a237c1f9850f21aa088c7ff891f10c225926c3cd6121a134e6b1e943516a933c667890ec9a4f19cc6ad4927924e34e41998b80968f098c2ce8d26963b0eb425583b08a972bb40718c1b1b0e0bbe1318b470a961d741a8896705dd152e13187a9163a161c58c8da11b56074c36640c38a96030a6c3d0e729d63cda6b2cd0d171a35943d88d6c8de7098c2ce85dd201e441479b910f0de64f4a48ec263123a53cc2508d8885f3098c48e8da50b920be46bd897b1b0d36ce1d984a2907b172441e4da5973a161c5cc4da3a1da423c852891921e52e8e400877502ca151402d807910ba2e8a6ccc8010eea51440b24d899b12161c6c3491d84c6247266fd57b17ed2bde01a8956890b1214740436786ce016ca944ad1a9564fba0a6ccdf15ee05345684c9d8a8e07ca2bbc577193934be45491351e320a2401995269a5b531c2b04b47968e34aa693c2630bba58fc86b4d17aab2345c3ec4d1f8b92255a3aacd1f0ea9346642283ae99e72f8c9bd83b099b701647a547998f3249825ebd54b29622f5a3ebc5250b921f5c9374cd380da084260dcc2117e6306c3d88b3a86ff30045ee8bef18122cd41bf8c0a9963341c5c48d9319e931a60f1806d005d2fd629b8424979709ac5ded55521b12d560cf8e3096373cf47b48f4b04ea3d124cdc22f1e511c5e4cd926085fb027c17e871716a92b6e29b9360937b546c4de4947ab46251a295c73f15b647b429591ea95b7149429391ee84d723341354001a53a00024bec5c9124509ae135897c937b33ccace86f092ff097c19e48f38d421a64479494fa5e20842493c97f06520c9c5de490f90ba443c295911090bb149c2929112903f) (ReplayFast.packedGroup 6 0xf6e00e83da8387070c49c49458a2e3572492cc5f285d24766aa8d932645060625d818126ed244635b86b31add238e0e581cd039e277244ec981113a204c22a8fea913b114c2368f86912f114c78d4887a32e221c80884552201221e229846d200d045619e830480df095c2ce857f18de50d429983fd0aea55642ce885f18de519cae785750446134c00a8583010a097c107833d04d629646488b5318e6138c08a806e832306447288fc5031640da442ce4103de08a471c48839f4a429411490d48b8315bc2e041ad835a0ffa25ccc1715322fcc5e18c1f09723062304c6bd154116ee28285bb0826083c1d2854f0a221afc304864c90cb1b0c55043a58b764a0420b919f036e0e949498864874b16ec20983a5099212ca430c23b1bf516069478d3b0b0120a601f80f71c75129e29484a69027204c82e901104163c840ff820920fe4074408903c8fc31724203927b07921f8240ec53300a2486228fc08d006603ac28f94d8894f52e400584a690275a3480847fb8122147a3f9c3e90a66316a3ecce890e411f3e07594e88f8f03ac4ab47b9a4c2169ca87451fa4721dcc02d84070a3e0e5a3d5c595135604fa161d05505851e3e3c78e4f23411e3e3c7919308ae46023c7d21108a645f23aad3bd03551d3691f93ee85f7098c17d8a948e7b104c12884148e0b090c10846f58422165c04446f3a3c247bc22d905a8dcf336c88d46dd810a0f120bfc19f02fe2b22357c5c921851a4e14e87ba89cf0d042734661912e1f1a273c66109ce268a17fc14b0396135c11e812725ad0726298890905a906ee0e481bb27520f0436184f70372499c13184e5098234f417f87c51a7621b412c88db003e37dcadc808885ff4ea417f85310c7e1a4a17fd63f2b7e4a9419e8c628377098c3618cef09ee06cc17f93a9252206ec69e42ffa7ca0f0413180190a6203ec17f469384c600642ef84c1130d1a1e6888d0b13a62dd20e4d2670d8658fc131929109ee072426995730d0e35bc57e8d591a1e2e3c2bc812713191a1eb1f84d3170a2bc469e897b1a05086e01280150436036a33fc537289d19a638292f08c9f062c047464b87ea4aa2322c53126ca562c32294608c6718cc85946498a6650d2043c04500c60ed404346418a664e62319d16b041245841058f492d1a459c0ff881122310836105820c8c4300cc29280eb10790836104820c8c374aa4044461587e61672309c3eb0ff50ad613182b48b7f5a0460545b58d5a0b549a986dc8a3b14742da8995132d16d63dd82df18f116967fe90b708b242f22c6c3890716141468d44eb84ce09261248210890b12140e344af97fe282c20e8c0688ff1af42a541a7834e039c0cc41bb83761cf221ad3c1129d10665d78daf186636a21efcc370c6a18cc888439f84d6222a1b5c5c90b190d4eb0185c9103d0aa61a98418847b05dc96241038b6a562a047ca6f020627bc12f808e82072cd404781d106d60aa459e823d12de040c21a8b4282071b141a39677073d023e59a8b330b7e0aa459e836b0bda163c5a185a513de023c38e86b51689023e1548b3d06d617b4599858f168612c4257808f0b7e074c0a5875d0dfa1ea497b847f00e20e4c1e1408f8b7e13ac59582a9167a0dac2f6858f168616944f780c703a60d140a584e9110e220c34386930c26185438e875d0ec21d6437e81b10e621fcc11f808f07be074c0a5887125ee040c039807527664d722dfc2a9167a0dac2f6858f16860b2c6e2861d08f62cd22c7c1d3093e183c16f932886d70dac4f781d105522cf42c78b43167622445998261086b10d45a0436b8b1e2d0c59d82a906d51696ac88b348b1f163c59d82a9167a0b945998b2d04d621522c7cb350afb12c4328454b8c9a174c30b8619027d13ae1548b3d165a0954599826b10aa2cea268c49d206912be1548b3d07bf127459d42a987be2d041548b43166a56444f7823d083212ba1efc2a9168608f4256861b0d7e04dc35181b90bc61ab44358c710c950aa61ef8b410d862cd4255937913de074411e8419110a499c27b84f1166606d40dc84d30d720b7c1ac875d0eb61fdc3f78b3709c6134459d8b45167e183415485f109261ab459896710bc62db43348583004a131c6c7868089a3499c59982df09d51066255839b0f1e249420c43df89a22cbc30883df16660b7c4c5875d0fee13ae5a2889d167513461ef8b3305be262c3ae87a3166a12acb14924d167210ac20e89ef09462d142698b3b0942579c59643df9bd62cd211ec23d16690bfe26884e4847b1a74537823d16760bfc4f7937909560dae1b58b3c8353183c32d842d26ee1e9c3d487b90f9e06a493442ff85fe152c5a042ff96762cdc2be84e3167e29bc2be84d3047a16d4595834505fe2ce427585a3168a1ac42f8865b07be2ccc0ec953f167a183c216943087bf2d1413189ef03a20d3c16f826b07bd15f611e8a6f0d3a49f42788b330956224459e423d94de1a9c5a1857d09625a6c11e896f09a617b45998b45165a505432d8b3f09c62cda2becb41168656444f7854b85fe12be20e8b3885ff0d4c53785b316822cf417f8b43095e27bc59d836b91220daa257c1d108690bfe2d985bf05fd0d4e1cd8352886b1adc59d95af16590dae12f8b3286a71a7435384ab27a90bfeac8896f04cd0bf69248066822f045c35642f9928a2ada177d5890586)) (q (ReplayFast.packedGroup 6 0x138c9918c508a07074c16f83590eba1ea437e8759067e127c307858f02964bdca9087cd0bde21c402d86590a0511766228aad1336315416f826318a61aec0e983590eba1fdcb3289990b52315c1318c5313362f0c2c3845c933b32bca228daa9337097c12b8c429333266415482571899266612b8c4e897f463c25f918a8477266411d9613102516f67bc822d1ff107de13385bd03ed225e7b78813112e3c724ccc23b1bf6204c22990688cc30cb4092836a8b7716ec9e08d8480230044330484d802221321c8c011072116d600885b4857f004415f499780223172164c0110591260e0088982932b004468c498d8022345a4c5c01119ed22560088894930f00444cc428380220a0a112c011044923ee00888fa8143004405043d180220f4246dc01111b525f6008951a91df004447748f3802223ca4b4c0111d0122de00888b69277004449d48e180222382467c011119d224e008889280d30044034488980222222415c0111055176e00885da90e700444394845802221120a0c01102810b5600882d492c700445b6492b8022492a47bc0112cf9238e008947e8bc700442f14885802259da41ec0112d09179600885e48fe300449b7405f8022017a356c0110d59071e00881c68fab290c60080ad1711121600884848e9b369c6d68d2b0f622eb23a0c28d0c65113e235844e8e7b0044ace85e28e13301c0568b8c862f074c18b46cf8d421f52355c0ad065a53222d6c35b06d507260089407039216b2354c2df2ba91a7e55e82cd15a50ace15987848c9704f430283731025191609e85ff0f36181440945ff8bfe2c0c5518abc8bff04940938c948b43005c13c899c8af700442bd44bb802219121eac3d51c01118e2318465102512469e7924d20a912369b4857f0e7902f61f580bc88d319cc526444f88d2204a1edc5c908510dae1b58f1704163ffa1b5d0491ffe0dac81f820903fe40b4408901486d75a347ff434b8f724f3a1a4c41d1c31019e0088066868f0b645f742b195960cac539402985b204944c6802882d3352420e8d568267136432d8177039e1d843ad870b0eae1fbc0cb819925d612ec1589297020e161c09940f1839a066c38387090dfa16840788168856b33f4606427187be348485f42518a8e1d32103c2a7124906e647b8c68822f004412881168023081c0f682b50372084400882b50d521a7c495834906960d1c13841b98372165c00842b5841206e400882b5274a00440dc8bf506d637d41ed8e61275237c49248d9b13e90f6e1b58df5002206e45fa8dc714aa396c2928dc7040e366c41e436b802206e433f42eb884a14249cf42b5841e0ad40dc80111cd6398409e8e131cca123472b867308da356a15acdf51cca396c10382b51b8e0dac730803305d50dae0dc965100210ad600882070062012c02282b50b8637d46e38e650f8e396a175c5c90f8d0ad60088045009649249d04271866e09c2145c369011a1b3a0e2c44f15aa2c520dcc34b068e1a7c0dc84f700220ee427a81c50922081c0f694e5042109c655a830d1d2d071634f8011037213dc35585d3077209c40dc869f09ea004410381ed038a4e84108864b2b9d09c634f81b909ee0d2c1a394e4845712746db421791c657a458641ef87ce0f6a008c349068e0cd411582171c2e09c40f78011110a03ac2538e5a84e308ac70b8271042e38fc10b820f1b8d09c610b8e5b04e2085c071801103de081c2a393a10b862102138c217110a09c41a58347140d09c6165820703da0d2c1a38211010a360210bc22b0022081c1a4834b068e385c1058209041a4e8407182b5042e37a46e98dd11b9a14a42a382290bfe373c09e828b054e0bac6e18cc9159a041416f82710e82158210bc0110456082c104820d2742038c15a8e1706ca081c0ed803700b20dac74f8e7b1d2e52bc114821700f217fc36d8e8d027a386c363436b802208ac70b8209041a4e84071820704160ad44088ea71d0e08a42ff813d06d5193e02c80370a52151c696436b840e0d241a58ea70c9e3a1a15ace17040e0d241a58347056a0dac7538e871d3e1a549ca93b72772193e7168e9302be0a9c3f8436b92d2081a15ac20706920d2c1a38dd31ba2373434a93952772373c15382eb17b108ae1a5834712fa0dac1058209041a4e84071822b130e374c6e88695056a4e549db864f1b850ad61a3834b130e374415a80110bfe17244b1498781c6081c00889698a5253a24b1c2070a8e14a41a583471bda3a844b186950c561d32115c011040e25a42ff822b1bda258c01b834d80b22b42115c529040e0d241a694e91b7e374c9d5822b1b9925a6294820712d208bca748dd286d70dac0f78e61045e39021b5c1ef06d639824c0c52919950dae1a4834d06d6159c2b582211c710dae008803b12fa14a41b5497d9dee396c0088207041608346f493a100b2038cae34969840e37b44088ea092c7081c66a8e9492b318c49da4851a01e08ac7fc467d80b22144317929d0cf92186454818b08ab25a48e0423b90c208ec236845523fd255e2948d12928f0fa495444d794ba280c26b8a6692673c0c4cd8f368a3f16ac12044bf80b6147a1edc4bf246e005400b8932804f009c1ed423d89ae08f22bbc1c50aed15960428564927315d495c406f84c601ba137c52504dd1bb6ac48e488adf15bc70141df83be1bb20bdc34902f5) (ReplayFast.packedGroup 6 0x1eba30ac927134d1756328826b14b238a22a7c4370206589cb4d439f853a0e7c3dd44378206232c33c843724fe0814040808304ce17541dd86150b3a58f41f6919f076221b42a746159196006427896590d3a067406d86018b3a58f44da86008bab232c08186792c4e59642a7d461033910de107810282ab21ec2ce4103878638cc1e281032d360fcc94981b70d86222412c87f309ba22c430d83c324ce38cc1e281032d360fcc94981b70d8622243f984dd0a9e055467f83b10c4e0b9a0aace2b0789040e93388cb04ce040c465829f24ce099c8cf80190f56175430a84f109e64ef434d8699036606dc2ce94352c7a0ce421b80a50706381418495e502a91eae465829f24ce099c8cf859d286a58f44da94610f5621b470245d591960a7c8cf8019033a1afc47a85d5136e21142ba8e04919702141e284a307e64d42458d055091612420dfc5cf0ba206ac1f483f30a66006445881bf0f5522c610185cf0ba206ac2c98533003222c419e88ca91630f442f188b0919709ac10785cf0ba206ac10483f707d20fcc29988cb21a6135cb2c969b1c1224ec24c8aa509561dfc22984b8919706ac10483f707e6254c0c28d5309ad1eae0d583f31356173cb4d83b30b261744299801911961a8410187aa919749f400c88cb29c9135e52e84d709b627f24d5c1ab13470fcc93e965928c20cf40ce40bd809602f206dc4c70b22036a4cdc2f70671182637483c50786487c41380130d461822335c33b29c219ac971930691330ffc11c43499ffa0d24b46902e8693226478a90390a523ff41a48f7f01d626f21a4d0390a52268c81d88991e2a1f2c3b3923924363ff429a899b009226ac2cd89bd20420d2481849bd83fe53a480949ab91323c546379453046e501480949a39336172481c499ba07222646bc901303fe3ff24ccd56f120122661058ffc8eef51842e785d111c10d8e3ce840706c61dda239c89908e525ae09e8812921717dc40948f1807600dc78148939e4e522c7894815902a224c53d4191832208e2161d2610762153c16148e785ba348a388c2cd151d192e0a59532842b5a34106402b82ea085401541378b86167454b858704720ccc09b89e1017e02b419e8fda826f2a5c2c3823915c60ccc32592f50eb61fbc1de81d7160617c4584813709622bc2325c4db1605181e6478710847308e453e862b0c962e7211ccb9b0472239c5c240dd882e037430348e784c627dc12c8b49018e023c2c281d916ee12c4b4d84d314fa074435f8b9d0af20ca43ac84e50e62239c11f868f12d5239e0478213042a2dc4268c33d281108e65cd82392b222e1211ccb9b14fa2e6411c82e316ce05244fb8b8509a22e5424e8b97055210745c944d18596239c5bb8a7d00460dcc5ca423997362e142588a7d11ce2ddc35f82390f8a2e5c5b382d314fa2e5409e837309a123b62c38c3c8c972e6c5ca85f10c95239e4b78b848fbf1f7c93d471b8886543c38d48dd84aa15fa449c127025a2aea40ac12702522d4a407c5e11641200eb4588930a9a084230dc61b04211f365e68347868e2a5207ad00908de441a02fd4b3007e28aca7a80f500bd087e0d488e3004a087c4be47158ef2331c04b935e848b084412c854c843f091410f424784c6006440141a9848e56c2001c00303510a4e00182928a27000c289470f80061c3a388c0030e211c4e00187148363000c0d846d580061b5237bc0030e251b4e00188148d9b000c3e646bda21611ac807465988821bdc21f45ef919620fc17345a9867a09ac2d48dcb199d16a619e826b162d0eae2a290888543176c9de85cf05420eaa2a5c2e30de10a8612c86bd04c6080c2a8854b05410eae2f78cc30b5226dc131825918de09841069425067a09ac1d5891a8bdf098c2e78cef017e0fc420b81b7265516a613181410c2e186409f80be831f0ecc99341318a52057c14b846b031e04c22cdc5731c760fc42cd4559ab160b54a3042eb87660baa261c4c30909140e4858c9a89d3555440944cd839a1b4a0d3c1a7188a0b2c55684cd09d2310c169836d187513a64b784cc834f069c62184cd12de31120d3cc450872283c55681d10a060d443b08757099a12c45a581a709c21a8c62584e3085631445b58c56834f10e45078aad03a2140c1a887610e161d6419f8aad189e052c27484cd096210e450781d109c22d2c26981a70daa05dc62884e31895140e2818bc2899b16a42ac84cd0872283c0ea8c550d7219642d48c4506b21d743fb87a90dfa2ab42e18c4d0552313c24f858f2a42599497b85272cf65002266c003099a160c21c8c450b522f0c2818a0f03aa315435c865906b21d6c3958759155a0cfc0648c4b1696315c05685ef10de08ccb4d8c51042612ac4738c4f187e052caca44cd887231142d48bc3141e075462a86b90cb20d643ae87a9155a21ac6258b4b18ae02b43d88c5109c64cacb4d81b309561334ac68c4e8cb316a462a8aad05be15622d4cc53155a16a46268c31189631549598c5718a223745a545a988721074507455984c2310a281c32918ad10f6017843d101d10e612b843888bb17fc5ca443988725644622443984c6314c62a8c4508ba15642ab8c4b1786266c1318c530d762ab40e982df06b21d7447688f101c6075c62b8587065217bc97384f30d3a12642558c4f09d21b3428183b30b5210e462645ef89a6))) (q (q (ReplayFast.packedGroup 6 0x11f609e88ca84bb530c1b5424584c22b8c23e8b090d72098c4f081d5048a2c04b4b8583152e2bc4154823913de0c9c967424584c6278457181d508fa2c242a5824505964c5c3ac873102aa032420286b90b862a5c12c8aa904ba082411c80bf2536084c3ba80ad25a220846ed892e8a97098c4f080c9080a2b8c23e8b090d72170c5788a9704b22aa411c80ad064e591497c875d0eb201c43d48731078a0efc94d849909560e4c82a8b050112183c98782cb0356186c1048d31125d12b62f880a888fb2bc422d84b10dae501c107860888e3540c97a445b8962040a1c5c161069109764f08aa904ba2c02122c2450713191411c42b382ca587c0af84ca848b09142588651258209144b787c504720acc181c5ff06910916122807f09320dd425686bf00ee1934306861d0606134c578814d1a7e34f423e87a70f4211c40948c8486070914256838b002e0e2428492a300fe089cb1a88871a79091603f865082ab0c0c2ce85d10a6605542cf89bb0ae248dc9548013008a09120aac3030b3a174429981550c7e22220aac3030b3a4bec6ba82090542055413185d10b9e14cca159237002a005c02288db04b2152c3948291142e2f3c64a818501d6116a181c1550b3a098c2e8853304c20964181820f041250ac91b8e6f002a1ca4344859f0ade25143cd831d05221dfc50b445b9f523de422d8f9e8f8f43643e38f968d13167429985d10b9e24ea181d2a90c0a167412c826102aa098c2e885330b0650ac91b8e6f053a004c00a8045142e2f3c63a8c2f0e520844063818503aa03ac3448c6d11121a842a682bb060527f6484814093ef12ac08149ef847202b415a89e11466295c4488a5293a72fc46098c0f181a224454b49c5812e570a4e0c9c116520b6c56549bd81ee02fa4dbc05108ca0d224d5c29b201d269e2ba949f044125ae69b89c1158e0b6c592494b86ae4b4c281478591222ee234fc1cf03aa27c2159c78505661a7a462c88518e10c4635f8310858b0a3c7c940a18d42231405082c4928f319c028492788be349a478c8f11e5600cc7cc48f584d60cf404342478a6e178412348eb9f3200e480048e38a8a1d7a465c5ff06d522c66ad8d0717121ec46aa489f83aa02a2445c8d7102a2094ab38d55171230cc6ad41b9aa1e06e45b948698296008a39ec73d0889207e6428af1059e3372390c0370a5a4f2439047e3aace25aa054c6b50152252a3ebcbd729891f060c6808e8f2b0ee408146ed91d21bb2043c0870772082c107813d0d26181469d89c9110a2c82349c65111161a4a043c08704c604f41b5859711ae580c3ca4087841e021a3cac0452ca2165c86b4087808a59442cb90d7008a1e54043838b0f820f9c9d288590b2e04f414e88470826321a3e0c13d06d6165c9d2829d21b2434c339846d19651e562cb93a517791cde2a285c910851c4e39d921b054e51b40068c9c86c3207c887423f8e261cdc11f42fd93620efa0dfc7c105fa1e540df89aa84b703ac0c241bf8356013c92a87f31b0a096c12c8729037d096e402825b06c222523e0c2fd03560ecc081479585fa50ac0d542fd932e02141318bf905f91e2e86a9099219643341b18f2885a70b4c513421b804a086c143476fa8e60daa38ec13d06921a9640a89c48cab559c2cdc13d06910a5e09e956713120d22132c6052a96204a05ec299052e204a028c05124b23d52028d19b00a244840ff90be80a302f438e919d00a209942cd93bd22fe30e4a4a841d0ece486c91c94051c3208dc637914884cb00dc132459b80b201e4028871d233a1b8c3b8949504cb4ef48bf4051a45e02f438e919d00b219547e1803301d6023403c86df0dc61b943b880b1130245fc028859b04ca46622cdc18d281a0d2205ec1ed00e208448c680590caa02f42cd8fc3006603ac03c86e30ee226044a3917e8b3701242cd40bda31a151c8ce926d0c421f6c7e1876f017a52548bf40bd8caa02f435286128e3b07b403882110a8e49b43ed876f292a5a348bf46a5a17e021431dd68d0789186e35c863b0ffa1d8c38e45e7807a532a2decab505ce0d222c6d53b0a1b04f41b545038d721ad46dc44cb8b7a403a087c10f26cd0ade14f957d08250566339856b0fad043647584ca821732bc63f8ac7112232da017d2a900961e5490f802e812b1ab417b88e2805f153c98d93bd1cde00bc283809481832d8c0938aca812b12c43f1879b2226444404a90f7080e43c204ac5c9083e1e2c3b990f128023ce2034cecd0f39011e37b87c0805f02fc0258869012a4aa4025921f24a2011c9fa80f901e6098c286925316c24c6c2a7882b090a0304034802f01320e9c2558159056e0cec52c927f04d6140c34140c18096487c95485d4808f04ec0868047021620aa04ac04b2ba202fc06095b7292603cc07c8095113e1a942f384848a9f0ecc97d83b30b1a153c30d822721fd1eae07580b08c370ecc03b458d876612042c645d580ce08422a7c3b3044e4c6c1c4838b00ee1e542828013075e12047cf8f3121fa03ac2e48d4304c628fa21bc21104ae22c2081c54f120e040c21b929303b2232c041820f0b9e1b0c33c820b0032186c2ca8593105e24ec2ea461b820610dc94981d911960204041854f0776083c0db81b30d865a6c33c820b0baa0f049f28cef0b86006429880fb111210c45aa84dd19fe0c341d889cb2a1e) (ReplayFast.packedGroup 6 0x258c5108662837f0dac1d385ad10c2175204fc1bf0aea080c299845d03ce098c00c85cf0ba210c432a825904421ca404f8ac9020607f435085ee837f083c0f382631b62082422e81bf0caa0984135823b06d63e5cab380eb12e1195643d81e688bb079c1318db10a66080c2e785d104c2082410785c325f64ea491184250b2600540188d7f2d361174b1f833d03430dac31f818511061f1c0d0463fabe6023a2f7c1e70b9e17441308263003217bc0a044bb902a13a20f3c1e7041e12ec03341e78976079c306859d0c7e0fcc228d27d0679079e31f859d07e649f422881e7256616b2228c59d0c7e0fcc93e83f707d214cc4da86552c7e488c00b838f0412221c22292e1067a0a1c11d84511c0d195629981bf084918fe09e81ab0c7e1674172927d09c6222c27446478a8e1d7a31fc1ab0b3a18fc959813d067a09ac445836a8c7f0cf40d5826b027a0dac40a81e68c1b040c258819c8c1722dc259460997de302c9918c048bab2dd45c89323171516b63ea88b088bb191c49d431980c62652180d4090fda0c0215ac0e9008d087609e8825069100a664a821d1af617546068d3d04c204dc68a8321005235f4b2c8239056a1172014cd3d043a35ec1308d15026e0b6460685d514a216b4075823905b20c840e883510ec21c2c3ae86fd0d5600a424c84d32d3508762ea8a51181a34f420e8d71055235dc11c82b5065a087468a8609063235f2304d659026e11762698028863308e418c8136843b34f44b78d7d027a04dc22e82dd0439175669e8085026e18246be825f1a2a0b7c181806713921752304d5911a79175604293790b8f2fac03345ad83a64c5c3ae87610dfa1bbca688d77055235c411c80c90c1516a62e3866d0da5152e3eb87e28a3714e4a0e42c5858a3e5a1eac177062906560e98195262d0c5e28385170ae62d3a0d5c02703550abe27184f0852f082c88940f9810a019a05aca7f16f22e9c4488ba0804f097c042935104c6116ca308027277a0efc05a80b70a3658f418b8297055e175431f825701e603e443342afa6a2009c05b934c852f4d44131845b28c2009c9de80b70a960c5c9a68339061a265c2d482ae804f098cb1e808507aa16b49a8854b04c6116ca3089b5062e01bc1f4968d04be02142ea833d061a201c01387bb076604f414b83231066387c1b5818d12a516b6042825f12be098c2d68533067a34e22d6c08504c658f41ea454b84c658f49a8808507e60fe41eac3bf010a27dc0eb88de862f0214033826309750abe28e90b484e7165c108424b84be2ad2120c6510f7508762d68348812b30446038c29012a309c4b79659011e337c5fb84e3043a309204acc29153e0254611824117ee49f426984e3183a023c6128127085a17c4ac24241812a308c54f88911839087635a8a9f03960d5c3b087570eba1ea404a8c23043a3072100c3d51365025604a8a9e818b0b7c0a48201035e0c5c1578af710e1025604a8cdf067a163204ac095011e30a45e9833106b6163204ac08f17a60494614833103b21b1493f833b012a2f841678654812b2f4c31381572a1e49842d081ed04d2025417a85a30496071c5e280c5048221b439a8c270e8e0b7413944158a9608e2209c11d0b3a0fb49b4964683830d74133411d856e06ac2c184130d4e1a7445f89b50b3a1b641df80831bba0fe409e8ddd09c60efc209885926d21234202811d052a579413382051a662bb438987dd105a54dc7bc411d882621641dd8499077e1a9c20a81c1091a0474af295eb040a0b1c69989850f76276c45a860917a202b441646099152552c05687e2823b105400c811d067a37ac21f4295852a183430442b7853e0adc1f98ddc917f22fc299958a917f06ac42c819c8db314d447746079fca3c447f98fcb19ae3eca21bc1770c0d0b0e47c81a6849f4bd4a8192ec843b08f4346811683fb0ecc1c088bf0a41009e0f180850dba0f0c1c0838300da154c01380b507d631a412b80f301f21fc40fe849104fa2f52013c0850786154c03686dd07060e040f186d904ae07f412782c3086e415424881b911aa57944cc80cf043a009a127c08512be1b6403681e301aa0f5428b827d12020094972827b049e23623aac26305421d5425944bf9f9612fc7ad447f90b211fa465c5450a8e44da44ac209123d09d613a8f4691132004424826c910b09d4783484da23645dc7a5862122f10c8e7a59171228a45dc1b1916e847704f4412836b04760c8c502832713e10c8e1918321011d08ee5098a09065a27ca0adc15b11fe08ea389cdf31342332c3b387690ee648e49138c810e26422c70c90808e2750bc41b90ec8c970a3c3894117893a192a04dc09b022d1b3e34c86ce8ca7149c4ac46198c32194a15fc243057d009e00a80268f4f24dc47545038d76140a2d0c0250b411aa60e986a88f43201444a477f8a524bba001c4d500051a264c681c68c8b027442642ff893a0bfa31fc06319a518ce35f8930838b28940e2841d101113062e885cf0bc6111426088da8c371bc415d80948c1b0a3c14d8ffa8c13204c319828d052913062608483028117fe131801905aa25b22b8c6af218903ee44280fa8adf4f049788088858b0d6c7ca82c51f51152e7238a16862b4bd4195933f062909163988d9e826f2c2c2a58245026e2c1a23ec47d0471152e578896f07110c0e11c813d0605)) (q (ReplayFast.packedGroup 6 0x98c00c84cf067a027c1068ab504d642d20bdc09f0182096c04480830102164c2ca82630032133c2e885cf041a09846668ab502f6148419e817f05a505ee1b185930b2a098c00c84cf04c2096c04f8ccd156a17442e780c1041a09642aa86a110f6269c0bd82d286c7096c04f80c101120edc08142d3866a0e8a12dc5930b2a098c00c84cf0ba2173c47080c1041a098412c809f040a241c1df82d31c3a0d2c2a98625127a169c45c833d061a483c85a87bb1312542412d8832816b02d45cf40c18182040a1a5c553013e173c2e8825906950b4e04f80890aa601b41f883f9053f2c7499581b709b90a1e2038f4e82b7116c3bb40c1804e116c09a809f07720a1c0ad815507061ddc09e8a5901810a1e0aa83830a664862124c30d067220e20adc87b026b14cc2ac9223002e23fc2cb835727520a7c4da813525c20a1a09ac55911fe165c1ab95e5275214ccac5936509ae49f409a815b0b5904d6b1e85330ab2488c009829f275249f4133919f075a23fc2cb83572bca562c9b284d7286a0e3c735809f026a09249b584af0b5a22741b180eb111a0b4c4ef44d7a8c20b542704363912e228c1b184d68ab3268c2ce436381d63f1c7df8fc106c63ed223fca1f11a602521abc5d90f2a17342ec809f0bb61564060865104c21402060c2630fe617442e78533013e05541d9859307e60fdc23f8d8504b20984108813503da179c07580ef01820d5c7d440c18b86216c659889d0bc614840fd80c10b790d5e3dd86b12a9655246508a7518f24a6c92b83568bcf288c50c85e72a9644322f3ca231432136c4f845d99cd617342ac826125f60fcc19e8b532c7e2b3a2e6c09f0ab214cc9b2859d286a0fcc2c685cd24fa205c19e8791061a1eec4c990b48b9b16342ac964b0b3a0fcc14f919f2c8d16362ce83f30bb615d6013927d067a1832203c4071ea1156604f8575052a15645fc45758ab22fe4a16809f08a2483a2acc5cf0ba2231404f887b241d133e04f85db12d911560758033031a057c4df87aa849f27d45188a4d049e291a226d39b026910c60ba81b08837113458f441788aa0daa07ac43101ea438206ad50f08864cdc951407d9a0604dc03e8d3f00522154642407d9a0604dc0e982631a864b4c03e81bd03ae1d6c3f78be91a8a00a420b84f50d32351c26780d4882f04dc269897b113103566a085f10e4d01f603e8d032b9e083c06a8d3f17d253fc20b8be700a1105e03881d7026e126420d855919b90356ae780711a0604dc0e982631a864b4c3ae86fd0dfe35146b98499120a4bda03ec1d71a0604dc06a84172bf21e7c03e869d00e20814a8784f719ba126420d4337866e0c341b5456185c6388a1b9c373026d15661d481570e2e071a261cd49283610e2222c4c30889140619e839e89a3044445092a282d3097c0b4410d809e0fd4579850709ca02fc9bc810d1d3a201434c892d139912deb2982470dd106be4b3875d0fee06ba25ad683233e19a20cec0270339118e05380eb02c91176233802885b70b6c58a443188c6400423390e8884f239c4e843e991e614c42ac43cb98de360a1cac5cd218904d6299939902aa0e5404f8893084e0fcc1f48f2f1e263ce4799808d026a3cc479a83f31e663c4c23683e91e5e027c2938f270c6210c4796854507964fec2b044318e1a08421e5c545080e14042ec4395884e05541f983e90a66027c21283b31e4e3cd47968f2f1e723ccc31885270a8a023420385610fa61dcc91c8395079611dc25a84b7281e3cc2213c15507ee3c0a1c8c129121506fe9b09353037d0a2e0b2961902ce587a11dcbe527562ada110c85106d507f609282dd0691079e04c84de837f333455a41ab8bce40020c9c12706910396072819282d305a44b78b8882d3051c1a78ae702d206fc4128125035506fe5d88125196505a609e834f15ce0b941a4816919660b3c676861d08f6356a0b4c2e5027a0d241a78ae702d22d641678b690c3a11ec5c44169828e05a450c81ab97a230cc0148cad083a06869598ca082d30d3c57382e5027a0d2416781691452187423d8a4282d300a40d08bdf12de05a20d0c0290c3a11ec6008169828e30cc2138168828f32bc0a38b190342032c1678ceb0c3a11ec6ab41a1812a2eb4657832d163216340a382e50679051e4ce8605027a235c409410d81aa075c1c8892b008257e2065c13d11ae0d22057c25f015e025458c8d2b03a610e411b8bad1b5a15e43ac874f265e3404065857f09c64b82065c0af087202545d68dad1a562c640e985790eb21d3c99784d11a0102be6d38bad02ee34ac04a832708722c640e98345135236b43a68579049e136405787610eb24c8c3858731045a4ad4a0d81210516051c06581b0813f195409e8209013e083c08681fd11e2079c12c857f037e06ac10182610b86176c69481a083fb079c13183f1017d04360f3809f03560984b1f81e704c6027c0df81ab0b9e174410481fd054223840f382630412027c0d581bf03fa02fc2e890d32d3613d43aa81b504421204321810d1b2508860f385950b26098c00c8c150406173c2e888f7118107f61fe8220837f07f40df81e7013e08241318cef03560fb4110d2911f2d07f60f3809f03560984b1f41bf841e079c04f820904c633bc47884d30356098410b82590406173c2e885c30b06176c0d085750e52088401281bf0982) (q (ReplayFast.packedGroup 6 0x1a020bdc6c3007e174c2d886d708f609841319293055e4d040da81df092614046a58025098e256a0a2c13f02820984361803f0106085436b85d308f616c42d781450956274c0148137007e098c05f82392c3e049c6bf9255069105160148137268208e40ef81928283098447a4119892a046209fc6c3007e206a08cc0512c3e26e2080c05702021b1a07dc161134903b61ff813681ab1c84a0240c1807e167205dc605097502261a2823e80c704d401fc263003200fc03180c10b9e1744044853102aa0eec4fe86a10b69022603180c102aa03b44fb845b0052018c06082630032022405d820513fa020c040809f07824f942cf86290ae603540be80fa81db018c060826108b60bb205dc063018200fc0aa83be8113018c22d808904c20304176408980c6030413180bf0112018c01f8533077627dc13085090b9e030404f802901da03ec05d833881f710fc272878e81db018c01f853307760304044809f0052116c13089f7077e274c04182050a6a142428385cf0b86272c18e80bb087e1e3cb0787b309de4ae4495408981da018c01f8533077e098410285c3013e330c04440ed80c600fc29983bf04c208142e780c104c6170c04f817f011321ec07d406380c6027c04485db0ca10226031969b04c633bc130963f0112164c0dd9291067a3f52044c03f00c6174427b809f2d36098c0da8019011201440dd859503863582044c261114d018e130811900c604fc131805f007e0fc41508593013e02243b2963f114e0cf41914063827e04642ca803f02f61b0c130825901da5a1c1e58145007e58fc13180190b86027c2e7820d02821c944c3855d067208140fd818500c603ac5058a4113ea2934506887f145d018e0318fce830b3d2c0c28d80828b03b409f811907fa0f1c01f968704c258fc0bd82630ef6093ca59814501d6083419e8f28828b58fc01f859504c600642e1820d028223c40a281911086212429f8fcf0d9e0ce20c8c33d1fb1051619e8fcc81db0464130963f02f6098c2c184d307da138c0c885cf0282195c0a680ed1ad24c9468540ed84c258fc2c18263032205342ea80ed007e361412c86c30b2a00640a281771aa231240cc82490e0609143fa414d839a07545ba41458cae027c130858304c658fc0c880ed12ba00fc6c282590b2a00642ea93250d0e05dc6828c411a1e0924289886d117605142b0814c832327d45188a4d148e073c99140edac7e03b42ea80ad0c1105ee08c85930b2a098c00c8c15107e12ca09fc1190b2a10942e785d1027e17942cb8356827f173c13085d10232165421287f30c8200fc09f817b0d4223040ff81fb06ae08944cd963f0f1505ee2e881190b9e16542c982630032027c2ff860a823305541308263017e4a44106963f067a3e5a05dc6c325c2060c39283a709de120c24284c112720462031d40916de3f647858fcd006e2122030c5450a8e44ba01fc21502f600fc29983b32732018201fc5db007e05ec13185c3013e02ec0448063076e174413083a90f0628ac55a833d01f709ac4e540bb807e05ec050c55300da2c72030c03f013e5a0c1d480892ca223fc009801711a2176201fc061040a05ec03083b70b66027c05085d1037a02ec01f80fb02f6018c1db83af0a2231c207dc863096502ee038844c807f089c0bd8061013e543c2d980a10ba206f4350826104c6018c05d801904b603ec26e80d9007e0ff40e487af067a064207dc0a1013e05ec03085d12a1e188c113825b090216cc0de826104c6018c05d80190b8620a407d88630c862ad453a833d1395096e269817b090216cc03081bd04c2098c03180bb0d42027c12d88c50c99096e32b809f0b0623843788ab5052a1ecc53a8c79143232cc0ea9324844f05ec0308263076e37da0dec3b70d5a121c18c40a1841601860bd809f00c20224a2f821080c307fc0bd806125e2121c2d9809f04b21744130834b02824f3c2ca853103920cf4050829d0f7658fc12d40a18aa6537c2d980a12c7e229c85a40618ba2027c0bd83b3011209840ff806101822424298809f037a0cf409e829c837b03044848531013e16cc35081c910f609ac3dd809f04b5018604f817b0766022412c93cf0b6601840ff826101820f049a486ad10060aec1138531037a21ec180920f04e506f626e81bd06120cf44038273861a1eec12dd0d91c6e42d2113c09f02f60ecc0448259279e16cc35682bb00c203042cf857309ba06f4184839b03fe4d2440182a504c20f041ce8263003224ec11380bf067a0c3427288f1241e1edc20a8880844f05ec060859f0ae60e749a4829e82f7040c0bd417f9dfe52a20bdc09f0ba205fc978822704b60224a05817b0b75096e04f82630032089c2c9882f02fe173c3f98c2d04b60e94a05425b813e05fc9788272844f05fc978809f04b624d4113821084b7027c0bf93e50add05fe12c887b013e09845e4817f2a1e096c10582d30b2a0be2169c17f04b6018c131934b05a50be6131809f27fa5a6c0dd94b300a20be434a42d390f605fc12d820b013e2f242e885cf04c224ec1cf425b813e1bd20bfc09f04b217442e7887b04c207fc1a58dd50a6205fc47d84f082ff58fc349417b87da13c2060c5930b2a098c00c84cf0ba2173c47080c1041a098404f825b0112020c0bd85e5067a05fc312883511820edc92a839e82ff16542c980c104c2) (ReplayFast.packedGroup 6 0x14b41178faf29d23c32026c209010a07fc03b8027023e048c0268f05045e3cfa026c209010a095c0ff8077004e047c0918139276e0134986814104ea3dda0a0c52906ea021411788850c0d04e61ba8085027208bc086803d1e0104e60428f1f1e1e08a40c58f430afe2262091c0e3006e048c327834d0c560a9412541238a520dd407187cb24c652e43b6876902be002c3f3922702724edc09182990c622efc2b184ff0b9217ec7d883330ef904e680d822f1ef5048e042913f045e181a08fc37501c6064c08f852902722044931812302be18c41b593b7225904e60428f671e7a3c2c09ac03b0219048e29488110f9644ac673876880ef02140ff820906ea57d4131963f032614a409188a700ee0ab4a7e85c91b1501de04288a703c201dc4c74123810a3d2c7dd87cf2235047e0428fbb03fe2132026c04d010a57d43c382c081fb02140eb80fd01a24994afa95fb077e0f1458e85050a1e154c66c411183fe245a086c5c9187103ee9d283fe810b021412f814481ef04f40a04087aaaa431a03bc2630b3a24fc156406984be229a02fc0f700bd0006034800121ae027c01f90b5026a009c12f8d73114d000608690cf000202c4043811100ed021e8698001023e02c42928bf506d614dc08690cf0b0601a486880871e52172409c90cb01f637e46ea8613048606447cb40fb810e3ca401a80b100d2434407d9084823f02c4000806921a2062409180012c6a04462e4810d000201a40438f2907ea0f9c7cb8d53219a188448990851bf2432a086c00100d2043408f836b009e109408885092546122c0ef4123a1b2249c869411f80d24344000811f21b2119c0438f2902c22bd208fc07f264e005c6a584bd0a6e513c08f806921a2021c79484d303310436000818d06d605540259327219602c403490d1010e3ca40c6836b02c204348698001024643620c6d0cb01620434869806921a200045fa892721b105567cb90cb01620434869806921a20004230818d1711048e3398afe821b021c79481ef219a04341fa8f971aa61724489410d800201a4868963500fe0dac22e90d880030434058852500d243440438f291aa6172409190b502ce0004b484123816204347cb80871e5218840aa410d8162172404380690786012c868819f021a434c091818f241206ec0a3846108920dac0d690ce837701a4b4d41ad8bbe13420c7c06921a2434c05885c921b2117cb4d8146824701a486883810a6e048c86c410d80d2067c9df810d03134364058806921a2021c794836b0d2619f40aac203210901a60438f2902aa3e5c01783f707d6435c0c483b300d202c20c4c1551f2e00bc1fa90d303120dac33f90d908da0fdc69390d6831305547cb802f07ea434c1fb90d707d6012c0438f29016201a417583b3031e433c86c84531a4d01a62e490cd2196211c0344155810e3ca405381550312435c01f83f30a6604d40d68027084906260aa80b1014e021c79485830c4242140c4836b037643341f390d30d0a06420ddc0b1010e3ca431090850b92029c6a9891321960eccb4184050845062605880871e52188484285c9014e354c0aa818907ce433448990cb0766043c25a41898162021c7948621210a160c0538d5302aa434c20081892196154c1d9925b2b9e06ea0c4c0a70162021c79485c90a4a354c0c441bb97ea11a486c41558a9e021c0aa80a71e52354c05890cb0066435c2928e4a835b2b3c1b590d3013e42d40af8a81007e0dac23590c90c920dac7cb909903220dac04f90b5011611520cccacf06d6434c23081611501064648f87c0831300cca8e412388be00a2080c20f027502c686a808dad1a07fc04691cb04163d948d98209016239cc7ec40b1a25201648bb80eb0f9e5a3c27c852f0db61b8c8e6921b0ee24edc0f9875306d60a9c22c91630e3646fa046c20b236608248bb81ff1eca14b4044912900b21f3c1788fd902be0972044c19321aa02240468596811343540448fd90326021c7b2802f026e470c0b38190811b064c86a80891fb2021c7b280e307d60fd48de820922ee07fc4cb912906d64f6c36d8773288636cc8dc4089a1aa064c043820922ee3d9401980e3035a0dac0cc915503fe01bc89482572396076c02c93db0afe1b6c36f91bd24721b941b48569280602341e780b102021b1c204840b02ee06240918089034d06660cc81370326021c0d6836b041245dc7b280e303fe44a49ed86df0dca1f242dc91cb07e6471a0d6d441032506660c98087041245dc29d8f6502be4ccc1b54193a1aa064c1058f64832743540cc91b300e206b40c991ca835b44a402c803701c6009ca7480790a5e1b8c8e68771276e0de440a836a833307fc86a41938a5a3d9407194e9225106461049176830b0bcc10f417f807e12220bec03f10d504ee09d817b84c2051609e963f02831a9419e836a827704ec0a28261007e1b5c23d82ec8277051409f814104c21b0c01f825901060854102886b0dae174c23d817b0b4616bc255817d136204ec0bf818507fe100c269833d04d606b49d6836b011e36344b2812715362a4c54e8a9112f2139a0c2c3b728aa026419e826b1235051601f86d708f618140a28141027e020c01f821502f612ac36185d30b5e05f443589b102fe110409d84990dae11ec12c826104c61ecc25c833d0e2905fe27192e282fb00fc1318025098e))))) (q (q (q (ReplayFast.packedGroup 6 0x23b2033c027010a12649bc89c900cd01a6013825f2c7e1acc165806500da072c0348be900de342c6838d0f0cb605dc4cf406f8396566c48e406d95c22be4af887c280d358fc0e58069123a341a034c1cb09b6566c3048d0909f6342a032c02704be0b2c2c382fb12c22fba027c2631a8e177402780691a8a04dc0e98027059602145fe832900ce17b4032867b09a61a3425184991ca501a609b8027059635cc24c80292b3608e2032c7eb282d013e12f8d02809b274416c8426806304942cd40278062009c2cb897f24fe009cb1f802704c601cc0188085009e25fc93f81d703fe573c06895f9011a1724026811f114e46d489386970c6601bc9a883ed2352454448c91aa809b00c44bf8085021249fc027808d01c63eec8b6804d094d013e018897f010a038c0278065011a04248b6852903fe1b9ca5c4065804e25fc93f963e809f009c018897f24fe229ca108311131d009e04280652b9e033c06895f9009e009cac8803112fe49fc50883c501fa12ac58e850f0d02034c4e987af0e91019601881ff03ae00c402786dd01e612ac946850912d2148c09e942100ca013cac8897f24fe098c13584170a3a048c057406592fe49fc135847c809f5a34018c1d702aa095c12f8031009e03cc03e80652926012c03483b3094624ac9df850080d303cc03681d72d0619a45538831250101960aa8031010a075c12b80f3009e4f3c12f80652d06253c33488a7154e044c0ab897d18d220ac05b935117fa2484663406582aa013c036890703be009c01880f303ae095c9e781e300ca159405b8605062614f4100406584be0bb4181404f8062097c1318065004e265c19e826b06d6013c46b406584be01f4453871c809f021405885c90d0500c612f808504ae0554afc95cf2bea033c03e803126f21a6c0278495078635844538050806301f40348155010a573c03295f904be077c01883bf070601fc302833d14b101fe04381d7010a05540f18069006257e4ae7806503be0efc1c187970956009c03e825f04c6038c03f80890b9210a43c987db0216158a044c08503c61e5c862860504961eec2d08631066a0c348e7407f80fe168419a830d011101fe12687750d2a01fc862408783ae02140aa81e300d200c4afc95cf00ca077c1df83830702009c4af95f504be095c34d86a125ce15341f382bb0dda0cf4344407f84c61abc04a403180fa055404295cf00ca095c018869b0d4212cc313854c806301f412f826300fe1a6434e84ed0062135c4538086806301f4259808502aa01fc276806908021a1420186992bf2573c03281df093201f4067895f2bea097c0eb825703c6038c23b849701360f6421e843b00620e1c6cc852103f60dfa04dc79907ca143c41e407f82aa0214afc95cf00ca077c03e8069019e257cafa81d704ae098c97384b309c6125c3cc873d107a233c00b85052c7a488c262407d84be56440a2406982aa0214ae7806504be095c9a880690d7e56446b985510c7a01fc04d857700fa2ff4185891e80d302140aa95cf019e57e412f825700d24de434d8119009e0f0c453404f83c64154b4193cf092206e44838385009e4eec280411980d24de434d808526a20554ae780cf2bf2095c0f1811920aa5a0c9e781b9120e013c0e74119810a0144afa83c3092a04644dc9213049a51a43bc406982aa0214afc95cf00ca077c9a8826301c606b4259847700d2177409c41ad83c202140aa95f92b9e01940ef83bf035a12ac9a881ef2c3e1a143cd84be83df097c4e941e184be0bb20efd0552d060e8458e41cf869207261b980288247009c04280e3024617247ab912329d2460a0e1c947114a1ecc3f88444837b0e34594822b1b5d06ee1a08430835b01fc0cfc4b10c09010604280410f41064e2c3819882133ca4104819f1eba02c408481931e5207fc79e8b1b18724edc447419982f601ca084cf29016217247b3881d03263d1405885c91ece027c7a58f2903fe3cf4153854703320dac14685351eba14a4447875f16360dec31587670e7604249dd8f608333064c79480b10b923d9c04f81ff276e2c6a0c9cf29282202c40cc8f67033e3d744478f29021a064a0cfd68d1e5106667948199013e3d2c739968d023e3d720ccc0631eba223c058819900c63d747948647032506660588f29013e3d2c29a862b0c624d847b4419383fe3cf20c8c5f10c1e126c729418fa87650220c6c03f0dad03c610a821080e702546b68afb031a062c0a38c8d065e01cc686885510da357a039c18b012a35b4646832f028e17dc57d8129031a25cc4bb8b8d0196072c26d82cf031e338438387030e16097c12a87c50f4620344368a49188e12641de8d5f0e120d1406389af08ea16240a580f10daa10bc01b87cb00e605cc964418f971a2bec0a383310312097c3848a48831b2bec0c7818d1ad5063e0c580ca831b0b74646418ba8762e34646818b065a02520c5c147191a04b4286418989b6550a0aac085042105066768cb305a236ba09ccfc923463d6423c9188824704e48c2411f84be07fc1048375010a57d408f82ad01fa229a08fc98f2b222ad203bc4ab0789013619e8209010a095c0ff8077004e047c0918529009a04e411785c91e1235347d54139810a038c7ac94e92249048e1ba808501c6048c7ba913d1fe253a4114873f22b64edc2bf907d03162262091c08501c6) (ReplayFast.packedGroup 6 0xbbe09a8f5902a23d6c15a82df07f23c24a06834908de0d0216fc13501823d6206fc535007e037c12442b582a204d47ac803f0aea009213dd19f002d054609a85db1eb104d61ba813503fe3c9a09acf3b1eae3d3409a899718d6043209acf3b1eae3c2409a8f4c80071ac4307811700060544b3887a50b8a18da106c33d027a09ac3b74115841a045463f841d022a31fc63b8c7318ea0aa49598c7b18fa09ec3dd86b70c1e2ae46418c7915d2196c26a80032a960544b1c427b841a31dc63a92b318fa31cc1548c7b096204f455c8b51042e320c63c9473029605dc32d849d258e389c15a82fe82ff078413d8302822b31cc01f813d28e6320c63c833704ca1614258817d036605fc1078743096e0452052c0a504d907de18c81f6856f56b456b416984c205a20cac2df03290a9e04f8894852f00fc36c4227807e089a035c06b020509d601f85d283cb0a5c7bb41bf807e217a0d5c03f2c790676299864102060e3a099c32b0265038601f834a81bb00fc43240038d62000a06bc27505dd0296265846f0a1501ce01f858d1c7901ae01f83b3056d009600b803f013e009493e80c12c7a26d41f68c7100d6555409e86a5102501ae42c80dc804b00946448d07013e2bd416c871c804b005c2c18025040232446428c7303aa4acc64584d52c7e4c8a012c32501ed005e01f8017027a2fe400fc3550d4a01cc17c88130bee079200bc45b007e26d463881bf0b3a58f400781d3013e04f40ce833d09560d7c1ae927d03560a9c1f684e3087e01aca6e801701c2007c01280a501ae170430d8aed06020c8c16e8d32803f074c01f963d136a31c40ce833d06ba01aca6e80e1001e007c17e40e190e62c72035c03f136a31c40ce809f027a0cf41af81d3095606fcb1e82950db207fc070806b0c510b5e3dd821f03f6083411281ef2a96163a0dfc03f03a612c4a30834d095626d42ce800f067a04f42a5927d054e138c21f81bf043e099c1328224837f06fc45489c2837f06fc056841d16ad03860078a10803f009400f80e112f9005e9a68017002a004c29a968d03a600fc04f958b2c7a4d9416b8b1d0f725a2c17e84b281c3095407041d3861e00fc933824881bf037c0e9430f813e040c2ed865104aa229c04f871c85af00fc4da844684ef00fc4da425b84a60922114c03f07d1089e19c8317293507e616e821c83a700fc2cc958b120506ae01f818510be0a520b6c001219105ae09e8660820b034c09e8605072204e2068c13d04ce0992062c345018e1bda043c68d0fd101e606781df018a034403c82d70356033c04386110ffa487412d821e80f3077c0678227045203440d582d700ce0c2c0fc86a90eba01e4062c4a102a901e63a5952b0dfa05240e986b90ffa18441a1816b02da180ca5d8639018a041402c80350a8e149c2eb80790db61cec187871904ee197c369408784c2021a16bc0d10356033c0ef806d0292077c38085fd02a906ae06782d703bd018e6eb81aa801f003c03141f7801e07da1aac00f2c9506fe007847e803300640df41e7801e079a18bc019062d0d36007860c843b003c10e434b803218020e2c00f03890476007811c8683003c3ea41c1801e070219cc00f08250cd6007869e865b003c4e24323801e22ba18ec00f287d036e00780da842f003c10b41f5801e07d218cc00f09d507e600781f883cb003c0f24313801e3962184c00f0f410c0e00c8ccc8603003c6c842fb801e2e1a17cc00f1b2d036600c80d885d7003c94842d3801e131a168c019169d0a9e0078cee8543003ca12429f803223a214cc01912a10a3600784de84eb00643124273801e53d2133c00f1049006e00c801a84c700646c7425f801e57a212ec00f2bbd096e00795e284b300644114257801e4aaa127c00f18c909360078590849700643ff40bf801e02fa070c00f01c109260078266848b003c4f1423f801e27a2115c00f107508a6007884e844f003c4254225801e286210fc00f144508360078a128403003c50a41fb801e286a0f7c00f13b1078e00789d683c3006429041df801e27b20ebc00f1485073e0078a308397003c52641b9801e277a0d6c00f1415063e0078a468317003c5224157801e27e20aac00f14c104e60078a5e8247003c51a411f801e296a08cc00f14c5044e0078a388217003c50f40fd801e292a07cc00f142d03ce00789f081c7003c4f240d3801e27aa068c00f1459033e0078a6c819b003c4f940b7801e27fa057c00f13a9026e0078a00811b003c4fa4089801e29a2043c00f14d5021600789dc80ff003c51b407d801e28ea037c00f13f501b60078a0280d3003c5324067801e28f2032c00f1439013e00789e68033003c00c402b824a2ec2013c4ed0956262a007c027001e098c015818a801f003c015d591004e181407c400f804e0b2c12f804f005634445c8806509c6356c6b4800f1921019601380850b8e128a015c04f004e0b2c033806909c601b4032806f0056258454a406f804e097c04f8ae11a0e136c093813d20f100ae013806700da019402780692566271c12f963f059657c41aa87590eb61cc43a787ef00de10e42618d49019a00ac109818f19f101be01382cb2b361b0457e406d809e01a44e38067004e097cb1f82cb16ea2e240478b8f2be2161c2f887e90d1a4ca2034c06704be01a45ba8b8b1712023caf8865b09aa)) (q (ReplayFast.packedGroup 6 0xedc1dc85c90076011469880db21de43d409e8205201e424428a8ca6808b00ec1db8229023a005a01dc005041e00bc1db8071040a00ec00585712106239485c81db07e207b402e804504920dec04cc23727fd00ee00285c901fe00ec7d3808b8132527201dc3b7000a172407f90ef040a424402e83b9005e02741b2808b007626043b3819f0d2209542bf90a681ff00bc1db81ed04924da400b409d81b6436c84381ed033e1f4c114883721d1022e10280050b92083c01783b70772003407f89b107ae0274051808b049208dc12986a70d3a07cc06d845b07da13d4aed81c483e726043b387692436489ca40908921224e8c31882292125022e2e481ed01b6424404590ee83db0fb493e408b8a8a26043b3877324360e643a88477054a07643224005841e0edc1dc90e521da430c0f68fa503b6332c3b387710ee6486c3758205211e067c368942f0ea2095423b841d19e20a942bf808b01fe00144d8888306ba1912045c3b7077243940ed81ed1f4a083c86190ed040a022c84741db9eda08a438f408b80ba076c66587d10ece022c0cf88dd214907b61db8205012f527404c80971b45067e3b9921b00ba1524a1781f3080a0a9425881c4830b0a242e486f2821f4224848926f211d036e54390e680c3232c42b900a809701842af402f841e0304014802f096202fc1db83b905da0764362927f027a284430288ab014a12340c2829502fa243407c402f80e2002c25880bf076e067c060879b1f9607948c591a500761cda00fc2a1149e036a000c2cf03da165c01782d107d60b8c00081ed00964c9c00f4001805e07b41fa82d104ae043c4648b6f00010b8e8cf824883db00bc1d9968d07720fd40f642d1805e0fd493e42cf805e0fd4228427d899252349b482d110ee09f471741eda4fa072e0b683be832705d40568a890b0e06fa0bac1df0b0e08fa0a9d51124dd05260c980e595fe072c0cc814905960394180927f0616302c5c88c91116602b416e8125059e10746b78255189204f406381530a3e1ce438589410335054e30e815310da49fc36281ed124a253417b89951f0a0c4402f8dbc81cb05240e581d1033233ec5c882e31a22187c6e08b6f16221d743b087590dfa1cc46ad8175024e358c0a5849d01ca57f2171c14905960b8a180c1491a220b6464841499816052407bc8c701ed052638e8c91039607440cc82e105ca338c6b789110c220524a238d5a85c70cec93f41bb846e09220bac1cb03320b8ca878e4503da599c62440e58e1605d407281ba84d704a416c849d10d104fe173881304ca06f4135813e85ff3cd42e48f3683ef55cc028401d803a07da00fc01d003d009e00e802685fb00741a64147803a051a065c01d0195071600e81c4823b007408e41c1803a070204ac01d01290bee00e894a85f300744b542ef803a140a173c01d11ad0b7e00e857a83eb00740fa42db803a0c4a061c01d01850b0600e82fa856b00744044287803a177213ac01d15b1097600e825c84d70074a224249803a092211fc01d047d098e00e8b5e84c3007456f425b803a2ac2126c01d1625091e00e8b248233007408c4113803a044a085c01d021502de00e80b6842b00745bf41dd803a2b1a0dfc01d1509022600e8088837b007466241b7803a2d320dac01d164506ce00e88748353007443c419d803a2baa0c6c01d176905f600e8c9a82f70074593413f803a36e209dc01d197904d600e8bba8243023c1988c2a819f30ac5e380ce8203092c160406780ce2fec0568b8281f71234a1340f1806a0d9c09080fa81bb03ac3d840a19356444a01fc9b700150076130833d014208540bd8101078a1b0c27b81b302fa0074183830d0001007636182750b5e028427b81b5036608540bd810107860f140ce817d031a00fc09a832d03522fb4182801d24aa12dc12380dd092617ac13180f10276058409b413b86d6204c317861481e32adc1bb40a1836e04ec0db817b027e03c40de80a1077d06f610a816d86ea09ac19e816c836f06f413581b6837b12c40bd41b785ce080c1528215041e067409a803f0b86181442e892f067a42120cec26b067a04220a8c85d2c3e142c0b288010c624a82026c04d13a20b6c572413584c209ac19e80b0820f082488740fb806648a2048cbe50442058c6634087810e55e2022c03b1f29002e00590b704160152005c055041601540488107008a002a054c62d0b5101160548045264e06fa054c0a9076a430c85c813524dd02a602281bf243e06dc0df85370bda18ac028819d080203ec26983b524ce04ec2718217091e06f457490bb02a2161c194814701521284591415182a2430c3ef90b8837f0f7c02841b7836e0fd44de41b78276499c27984f1036e1a741028045049a096a005c0550122002c85d90c319ca04d63e9921b033a15c40cc83b5217204d42b590970ace028c1118685046e1f948414135a186067498e9493040a587c8418bb30afd002e0ce85690ae2430c2928135078e230c85c85450792156c3c087d3079a1dcc00587be82a33f1c3f08fbe826b0ed40cc4107a18617241dc8198812301540ce90c480ab3c9c02a968d1e99015679381351eb20ad40a88f5b0a5e0d9429a81bf07a63d047a881dd0ada024416f83f909c63c2401d82ef13ee332ca06827703561d9c1a4843f24723d4c1e68107080a0a1c36380550761) (ReplayFast.packedGroup 6 0xf408a80130006010c0a3403d800600f4022817c807b06f4131832b0d6a591401e4045809a098c0de804500c204ec271965900961eea030c7610e160cac26c82e7032d01760ea83590eba1fdc3d486fd093e052ca6896650b1e06549bb802300b601d42ab83970cee493a026c0030331012ead98146808b000c0ee4043827a010a01ec003021500b600480548053253428d8210800700b400187bb002600a408a402d844a087c00187bb040200b403286bf09620abc07c402d80061eec009811503de0f540794003809600b402281fb043e18ac01e8499044a07bcaa5800300ca138c93e82d6809700b407c4045805a00f42558200807b00b410f822524ce03cc08a95b303dd00b63158389008a00f4959804b005a013456282b114e62b0c4d68aca809b22445ad8cbb07aa32d2016c1d5069e00f4959804b0d6e18ac659802d0a3a2b046558b59195a03744ba4045807a4acc025862b022a499c24c813d0c0a01146598b59195a30cc5e840458c5601140268cc116ba049c132404d83a201345b18cbb02ee183c0a581170f5a031412a8c34809b18ac132954b024e000c5ad4045808a2b2a01ec04b083a32a46498ca3007a134c2718b57194a328432d8177085a060455f403d80961074651862b24fa045455f804d093e22440a5803d0045012e20e862b009659246548deb022a2d5c65095b3157d012e15480e5027a1a941328c88805b107419a81a1009600b45a98b5714e60aa46f3404b9916329456282a9093e32d2016d2f50ec60cac35d833f09b24c8c054889e80530d3c20e808f2cb2134c0168137193e324c11c81a305524bd464b875d0ec2052c37e870b039200a40cd849d00b900b6047965909a60d3c025806115822d64659802d195a17243d880e701110186025808f03aa10740308acb056229cc55f8ac525a60aa432d876115861d5c11e4061827a023c258845b083a01846548b630552049c70790750b92022a030c04b011e12c422d86bf083a018404083d50b922d5c1548b5b093a10b403d91fc811f2aec6428b5301ca012c64483d51915022e09e8c9119522d8c65984b10552049c7079072811310740408b59191232b4650831f0552052c6554081883a01841ea8b5716a61afc25882a916b6127421691fb00f7590410c83d080c32d746458ca525ea0cac093831505521d743b081a5196a1bf4385849d0312017607595fc80974acc27196592c91011609e862b04ca011409382670a9630cc20e8ac503924acc55f4045827a18ac132954b14e6128405d81c924ce12ac93e8b5b09c6000c5ae404385ce09940de4013a4ce12c401282e50086499c009863d0c2e49f409e81690962165c436820b008a138c21f87b31e320a240cc81ff008f44d44088184808b499c009863d027a05a4258813701ca0e446424013a4fa0b940219267027a05a425885970d8a21b414b864d0a72146cb3981eb117a2c3c12a81ff01ae0b7c2ef8013080a0ebc0728045050e207c3da404589c61c7402386a5029240a483082072035010e93e82e50d8a21b493f825524ce25bc0b4804309c601141f983f5027a039402580470292017453d839116a501760cc805d031613ec0c7405d83321acc056886f1f16049c57c404b83321acc18585ed0c7a4e6c09e9327002a0b24025808f035a301454a863f03a2199a025c1990d660acc0b281b914f62be407584cc808b49f402184e302d225bc17284d310da49fc185813d008a029c1698441009603940cc814915da17b49ba880b0e5a08d2025c045014e49f402184e312de0b9412a84d310da49fc185808f18062f040d68c05152a052c1a280c703a210da022d27d0086138c0b4896f05ca095443680e5008a011e0478c03178206b46028a9502960d1406381d102ee011c9634045827a499c4b78149008a08a4352900e808b04f4021816912de095401283ff0afe0292021c96f050e02fc060896f05d63e9a020c8f110021dd4471826c807f501402c807a807b32840928b9e807751dc3dd402f811208fc08c88910225009e004820b000a040c01d80f5004e028400d802e80770ed410580050012040c01382950142010c01785c9028e110c20d402fa01a0a6c8884027841600141388240803717240a340098012082c00281030ae2051a004c071000a00fc00580510896082c9ce90bc800b082c01783b70772001404a820500360024876908f0a92017404b90e51a623e941ff8775199602642bf40098036001404a8205041e00bc1db83b9004e00241ff8147027a1e9c444857f091a028c94c88ad17da095426289b1029e169416a82b48013006c0028205076e0ee4045813d0011009e00d8005040a00bc1db83b9027a009c01d800907de03ec01e8061089e1dfc4ab83aa807b439c86d90e921c6056484d40099a62002486d804b210e129486e40098012329c3b4803d244e30e40874009a01e3fdc80190050012043201dc3b9076e00bc002801b027a009c04584e32b49009e04a87a71112123447e401b800a0814040820f076e0ee40a382291be600ec00d943d0a8e009c3e990b921b643c4325884108de42bc7cd86c92005006e872911108de115c80690fd24aa006a013c3b9005e0014102814704520bf401d805d1be64fe43e98773243650bca408405046e09240e0927d0082138c0138aec807704f4a4b4005800a))) (q (q (ReplayFast.packedGroup 6 0x9e02a88a700aa00344c7801d80520c4200bc149001e005c104820f1e6d005e1048017003a0d6c0728149001e010c86b401d81fa03940a481991a1e053419482fb083a1d6c6a7872b05b6084c0758232802f0b94104963f067a005a00dc249046e151ca2b4017801e052486b400f804a005c13b89f70206030400d927d09c610fc9a2800f000a116c0ad809f001a089c1c98211281a000c00e881300760b9c13386b705561f7416e81251bfe2ea200ec15b0182006c0d5827713ee116c362800d013e040c0028211052e18a400182a5281a49f4271843f001e0074013901705123c642fc8250804f051c20c8138803b027c2f985f52aa207f45d8401b8206001404f800d0492005c66880df0e0900360068027003609248cf8061004a009a00dc255040649fc0ec86c5004e09dc00e85ed03fe015c102813d0036009400b898329ba01ac15c82bb038e0cec02985a101b1009e00e85ed040607fc0138073027a006a013c203004e00742f680390afa09240ff8057001a467c02f4039804e081402b81ff02ca011c00e8203001a0764933803907fe0e041d983830eea200413e86530fa61f6c12a87730dc20c243ce8ed7200900e6009879b0039009e102805703fe011c00e85ed04061dd431880270ca20a2c57e4027827a00740ff8057008e1dd42f6820502ca080c15984cb241602e40a8837119d10076102802700ae07fc101801d00720104006813d056603b2013c203003a00e402b81ff008208140b280271002003409e82b324164f7436d8f9d0ff63e42013c05703fe080c00e80390082247c01383b30cf1009e013800d233e5a0a020c00d04f6009e101801d03fe015c7d4824910fa015c101801d007207fc12480270a1500e610181ff00ae090c0398249002649fc18580030c0a0b1200ec13d03fe015c0328073003a081402d401d803a056c409800f03fe056c8748039020600144fb8df306f638f43b484050f1a390c210401d809e019403981ff001a17840208077040a14dc933801d03c250dc2c08ada80ef019403981ff00ae1e9ca1b80470eea09b426596190c6a11940b184a8808301cc03b804080e7090c039927f049101060ff80570452011c0018605040a21b49788040809f01940ff8057009e01cc012850a80ef07fc02b880f009e003c285807385e60afca0f406583fe006c2ed820500ae07fc00183950036064c1598243004e092202dc2b308c600f202bc05700ea0cf402bc20324fe015c2ed8249048607fc663820503ea016c006919f038a21b44e7898e80b7015c0ff800d277a4efc000805b0406019412481f50486331c8cf84e103890196101805b027a000402b93bf277a07fc0108255275608ec0488723044211843ee405b800219e202bc20303fe01dc09e804e80370a54001400d83fe016c09e800d013e0fc41f687f301c249f419e804e801b081402d806507d604f4006900100b601941f5800d00e6439c02d83eb21ca016c2e483eb00ae3caa006c07300b601941f7813d001a006c23591090d7a3ccc2e4805782be011200dc00d00b601941f58d31027a018c1bd876900ae489c80685c919ca09bc3158264801b04f400680570036403202bc13d201d003602d806507d634c409e806306fa1dc437c807307de029c03d910f1e6e442c72f815f0262498c178823501de03a400680570e5e04bc0c381b080f7019400d8685124601de19e807580420cea039c05b00ca0fac6988203027a018c1f78055069242dc860846b06f21da4913878d2186377c85c8073080a15c420f4073a0aa01dcb4140658d0a04f402382cb040a0acc01e804508c61dd42e48fa6808309b43ba8165292a1dc437188f11002010416e93dc80c327dc039405f83ea0714023405b83fe1a1405f8205040604f406082b3026d011e101961e804f004c30240218026265c302805b0042009c02f4021808e1814010800300b602fc14a926700021becaf2927d00962bb42698060808f008402492190a120a34049827300b60d740ff8e7303ce499c00086050006012c24283a724fa134c030813f03863c64023828880c30c2c05387dd028e01843598587046a1cb440583bd26ae17cc6d440619b5e2ec4018c2dd0061016e1ad8021804249fa027c29d0005008612a82d3241a000c17082e5013e0d3c01086c524ce013430282090002083c14882692bca0a143788aed0bd2561c183899104420b0c15b8ae702de0574133803b018e1c3a026c013009718142a54045812a00f40a3817b008a06fc0568333009606d432d87b102ee0674b3a80130e16091c40680b28097066401e81372566093406484e302f602540df8333015a07340228147036606a4b2c927d048e067435889430af233d497c82610ec21d6c0b8817325c21c2c3c487ef078e066c059812b0d1e1b2c02d840c808b05ec0a384db037d010e1978002807b012c0ef8043010a011401e804f015e05dc238926880970914025803d009e10ac21686a301c5012e02181df01a608fc042803d009e02bc025813325e9012e0578085065600f402780d3042e011425640438086078a022c03d009e02bc26c81de808702bc01e804f02ee08fc0ef81750d660ccc26c8733048a10b40718deb037100f609b84e324fa04dc05781e303be0ccc0ba8085042e15e43ad803d0fde034c3608244807b138cb2c81b88007) (ReplayFast.packedGroup 6 0x8c00080148047499c2db820902d9008600080f6803f00845458021003e2aca010c2490006004c0d38605025204f41c888130bea316200fc03d04b604dc5388c33155e10749598aaa80230044933401d8062000a00cc16707150056258804a801f12c40258001004d001e5ed8a92800300540088249046e003c00680050422001c0008fa7020e42442198f3680030014006800f0022092411b8015000e00046988211020e424487380231e6d001e0068011002a00141088249046e003c003801f00320004795801d210d007e5f5890e8033001c00c80150022092411b800f000a007c00e8f2a803f001c00c8011002a001412482370766007c79a8fa521da016418d87e4803f00a40a98f2c803300540068005210e3c8c8478f8f07661494019908901d6392a003c007002a00441248237001a006400f80b101aa421200fc0110679006600a80051e6a0054002800d1e460dd409e80630219001e00a8011049208dc007800d000a0064000801f1e563c8c79a82ff000d007e00a800f0032000400f90e7003e00540078019000234c40068011000a084412482370042041c011c7d928090086007800d2121007e00c8001001a005400282110596126400f908f1c6a421c2e4803724d609bc42187690cea19c433785430a82489c36694a119c9007e00a800f003200046988011049208dc02c801d2b8e0bc401b8019000a004400a81cb0726003c0008d31001a08441658249046e043493587670ed6486c93a81f109fa010c2c585cb083a007cb2d80211a6a12c41b7861480430c84001401f8022349425884ab064e02d200ecd3121ca036ca7340198022092411b830b00320054007800d1f1e001449983611042539c1a98fa680330c2c00a8011049208dc007800d000a029c1178933212200cc07594ad06c10056008833d12aa008c1048249003e00647dd40118956005400e835b05c2082409e8beb0022000c14882d30501007693f833b002b1b14009803504aa12ac007800d000a0084008835b0006181409e802d2d1a14ac01d857f0072144428b850904fe19940bf9219002a00fc37d83bf0cb2030c378801d069200bc3d9802a807f0f841f1840f03061fe201dc3ff071100e6007801309560084008860506b6000c09e802d2d1a14ac01a8005007220641a48915005e11bc015403989560084008835b0006004c302813d005a5a3436281d9006a001400e8443077e000c302801d05ee0bd4b46800510e6211458e803900f20aac0a04039801e003413c8039038e0b1c06c841103d20a7a01cc2bd0d5a096420781e90531004636281d90026095493f82e1041204f45f582a7000600441484035806a09542558013008600e45d78147034e2ea43588587068a16ac30782390df649f45d584d30cb6497a01cc0390026003c0018605027a0344aa5813f0722161c53b81e5004203ac7fa40398086004c12a800f05d21814aa5833b0a32197425581bf031a02dc0db814b03a20a4c0bc81350df608e201ac013006a00e40a3403580260ccc2c3803b015a00d401cc003027a04b41324035800a1f7401a80388077004c01d8105000500ee01e803503f2000a01cc00f001a084401c80751f623c3c7e48ff110225a347f14039801e00340848fdb225645e40588001102246d201ac35b02d6000a016c00d00590076007801d10260a3c7be901f045a40a2017c00f001a4af402a87bd122900b600282108047008c01680ad007900b612480270046001400684b109562a241278217150229e45418191059600641084023805a02b401a802304120872016c249004e00d40118209005a03ac01a8249004e12640ab84b1095600ba011c023015a00d412f8249004e126425884ab007200ec10a806717022df44a485f101d6050a01dc0ad05de00ec3c280ce80770d443ae87f7015a00ec5db818d0b0e021a01dc0eb12e900e6056825f028e0c745d88b7b175225242c383dd083a0172011c0350492009c24c800f001a00e41d984b1095600bc0ab81230456051c18e8155023e02ac2c3814b0dfe0654011913901e100be12f802f019a01b404d819100dd00be017825f024e00ec03e806700fe09749cb403b824e566c011814b00d100e60538249004e0014478800f00723cd47958f37001a04347914039814e0924013800511e208dc006803921ca52b48434039849208dc0078d31001a1f2c42987690f1a424400683db211d00d61248027000a0034165821100320922014c5c929cd0066013820900720db401a820b046e0034001833d2666006401440398416009cb468743156900d6104820b004e08dc006853903d215f4001833d00522ad4a089255020100a605e80b102120dac01a815f053600fc896401f809200a40138039004e12ac00f40398002284200fc00d003d00a6105863b004f0954b1f820d01ca005c01381990c56229c345875b0e5605240a686b7001a00a4118821319a20b02014c0ad1251009e0a480170c56229c0e780e50652259c3ad87ef01ca023436081d6803b0a6c3a0401b801a245a008c0110446226c1414017802e004c07e80e503322e3c619841d1a8a359c9598d4e802f052400b833d2c7e082c00790d6802f231c00b819901ca1acc0a48027003603f4687814d01d64b3a00dc017004e00341088149001e5a3400e898f224a468c8c28cbf0035)) (q (ReplayFast.packedGroup 4 0x18ac00d4009800e000c00b82dd0e39001e026800580020014004800700065a3410583c501ee2624028805518162fbc54a963f0b7e4db40b087450545001e00180092d1a082c0028651276e0f1407b800700a2015400c8a94800f03dc3e280068013000c00281d30016003c19e8015001a084400482f9002627046ca401580060cf44c490b50c0a09c4090400f81ee26240fb400b800600140e986511a76002c19e800f002a09d4003802b0027161c0094015919a42d2007c1bb03ea253415682110bc2008c041824a80170014315800303a603dc04a800f2186431429286bf10da1864005843521722fbc54a8c030a8a09ac64c400f81ee1f32002c1bb001e0054001800500421264088898918122fbc5ee963f0b7e06ba00ac1bb001e000c0028021002a001c08d859a800b06ec0078021000a262404a80250ae100160108003004e0014108802d03ea001a013c027005d001e00395190e2100be010809500060d1c2b8402d812a116c2b8402b80560b64546402b95de0b3456e401583fe0fec188400b8d7e186431590b7001601c43288435104e0052013c45b0049007e013801e801f003c00f4029846e19aa011c21b003d005602a90c300a242e423990bc80270cbc86b400180460004009813d0d4a0052011c0010289005630284e88003) (q (ReplayFast.packedGroup 1 0x740464003800a001c008800524ce03940038003002e002402282dd01950026002800724fe007c004813714f630cc57c800b09c600a2005c007002e) (ReplayFast.packedGroup 0 0x400280070022001c00b8003007a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31459 : (runProg 6 (evenMask 217) (s31459,get4 s31459 0) p31459).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2985 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [30] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6169 := (m.poolC false [17, 18] [30] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h38 h40 h76 h78 h84 h86 h88 h90 h104 h106 h112 h116 h126
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s31459 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,(R Z7043 u18 18),(R u1 Z3 1)⟩,⟨(R u84 Z999 84),(R Z4766 u78 78),Z7839,(R u84 Z999 84)⟩,⟨(R Z1974 u104 104),(R (R (R Z5375 u36 36) u86 86) u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z3012 u106 106) u126 126),Z6063,(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩⟩,⟨⟨(R u84 Z177 84),(R (R Z4120 u76 76) u126 126),(R Z7173 u18 18),(R u84 Z177 84)⟩,⟨(R Z1282 u90 90),(R (R (R Z4914 u76 76) u78 78) u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2217,(R Z5540 u90 90),Z2217,Z2217⟩,⟨Z3202,Z6318,Z3202,Z3202⟩⟩,⟨⟨(R u1 Z408 1),(R Z4400 u90 90),(R Z7282 u18 18),(R u1 Z408 1)⟩,⟨Z1494,(R (R Z5021 u38 38) u76 76),Z1494,Z1494⟩,⟨(R u49 Z2518 49),(R Z5690 u106 106),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3439,Z6713,Z3439,Z3439⟩⟩,⟨⟨(R u79 Z659 79),(R Z4590 u38 38),Z7648,(R u79 Z659 79)⟩,⟨Z1750,(R Z5146 u78 78),Z1750,Z1750⟩,⟨Z2750,(R Z5802 u38 38),Z2750,Z2750⟩,⟨Z3663,Z6890,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3978 u78 78),Z7070,(R u65 Z26 65)⟩,⟨(R Z1071 u86 86),(R Z4824 u90 90),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),(R (R (R Z5402 u86 86) u106 106) u126 126),(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48)⟩,⟨(R u127 Z3057 127),Z6135,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4160 u78 78),(R Z7197 u18 18),(R u65 Z238 65)⟩,⟨Z1311,(R (R Z4950 u76 76) u86 86),Z1311,Z1311⟩,⟨Z2258,(R (R Z5559 u90 90) u106 106),Z2258,Z2258⟩,⟨(R u127 Z3253 127),Z6486,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z460,(R Z4468 u126 126),Z7338,Z460⟩,⟨Z1511,(R (R Z5046 u76 76) u126 126),Z1511,Z1511⟩,⟨(R u113 Z2540 113),Z5727,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3505,Z6747,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z728 15),(R Z4648 u126 126),Z7684,(R u15 Z728 15)⟩,⟨Z1799,(R Z5166 u78 78),Z1799,Z1799⟩,⟨(R (R Z2805 u86 86) u126 126),(R Z5840 u106 106),(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩,⟨Z3708,(R Z6912 u18 18),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4026,Z7119,(R u65 Z63 65)⟩,⟨(R Z1154 u24 24),(R Z4860 u36 36),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2131 u106 106),(R Z5454 u36 36),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3107,(R Z6190 u18 18),Z3107,Z3107⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4270 u86 86),(R Z7234 u18 18),(R (R Z298 u78 78) u86 86)⟩,⟨Z1388,(R (R (R Z4972 u76 76) u90 90) u106 106),Z1388,Z1388⟩,⟨Z2327,(R (R Z5580 u90 90) u126 126),Z2327,Z2327⟩,⟨(R u127 Z3297 127),Z6571,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R (R (R Z510 u78 78) u90 90) u106 106),(R Z4518 u38 38),Z7411,(R (R (R Z510 u78 78) u90 90) u106 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5085 u78 78) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2595 49),(R (R Z5756 u36 36) u38 38),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3561,Z6781,Z3561,Z3561⟩⟩,⟨⟨(R u79 Z751 79),Z4700,Z7722,(R u79 Z751 79)⟩,⟨(R Z1868 u116 116),(R (R Z5317 u36 36) u86 86),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2855,Z5955,Z2855,Z2855⟩,⟨Z3741,Z6974,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4076 u76 76),Z7143,(R u65 Z116 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z4888 u106 106) u126 126),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2149,(R (R Z5512 u38 38) u90 90),Z2149,Z2149⟩,⟨(R u63 Z3140 63),(R Z6226 u18 18),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z349,(R Z4314 u90 90),(R Z7252 u18 18),Z349⟩,⟨(R u84 Z1425 84),(R (R Z5002 u36 36) u76 76),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2372 u38 38) u48 48),(R Z5614 u36 36),(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨Z3357,(R Z6663 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z580,(R (R Z4554 u36 36) u38 38),Z7577,Z580⟩,⟨(R u88 Z1649 88),(R (R Z5113 u78 78) u90 90),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z5777 u36 36),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3618,Z6833,Z3618,Z3618⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z4742 u38 38) u76 76),Z7757,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1920,(R Z5349 u86 86),Z1920,Z1920⟩,⟨(R u113 Z2947 113),Z6007,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3811,Z6996,Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3876,(R Z7048 u18 18),(R u1 Z7 1)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z4788 u86 86),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R u40 Z1980 40),(R (R Z5380 u36 36) u86 86),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R (R (R Z3016 u90 90) u106 106) u126 126),Z6083,(R (R (R Z3016 u90 90) u106 106) u126 126),(R (R (R Z3016 u90 90) u106 106) u126 126)⟩⟩,⟨⟨Z194,(R Z4130 u78 78),(R Z7179 u18 18),Z194⟩,⟨Z1287,(R (R (R Z4920 u76 76) u78 78) u126 126),Z1287,Z1287⟩,⟨Z2224,(R (R (R Z5544 u36 36) u90 90) u106 106),Z2224,Z2224⟩,⟨(R u63 Z3234 63),Z6342,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4412 u90 90),(R (R Z7287 u18 18) u116 116),(R u1 Z426 1)⟩,⟨Z1499,(R (R Z5027 u38 38) u76 76),Z1499,Z1499⟩,⟨(R u113 Z2527 113),(R Z5711 u36 36),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3455,Z6719,Z3455,Z3455⟩⟩,⟨⟨Z682,(R Z4614 u38 38),Z7658,Z682⟩,⟨(R Z1759 u106 106),(R (R (R Z5150 u36 36) u78 78) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2771,(R (R Z5816 u38 38) u126 126),Z2771,Z2771⟩,⟨Z3686,Z6897,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3996 u90 90),Z7105,(R u65 Z30 65)⟩,⟨Z1084,(R Z4831 u106 106),Z1084,Z1084⟩,⟨(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),(R (R Z5416 u86 86) u126 126),(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48)⟩,⟨Z3068,Z6151,Z3068,Z3068⟩⟩,⟨⟨Z250,(R Z4170 u78 78),(R Z7201 u18 18),Z250⟩,⟨Z1355,(R (R Z4957 u38 38) u76 76),Z1355,Z1355⟩,⟨(R (R Z2268 u36 36) u48 48),(R (R Z5565 u90 90) u126 126),(R (R Z2268 u36 36) u48 48),(R (R Z2268 u36 36) u48 48)⟩,⟨(R u127 Z3259 127),Z6535,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z475,(R Z4480 u38 38),(R Z7350 u116 116),Z475⟩,⟨Z1515,(R (R Z5056 u76 76) u126 126),Z1515,Z1515⟩,⟨(R u49 Z2544 49),(R Z5733 u106 106),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3527,(R Z6753 u18 18),Z3527,Z3527⟩⟩,⟨⟨(R u15 Z733 15),(R Z4661 u106 106),Z7688,(R u15 Z733 15)⟩,⟨Z1812,(R (R Z5172 u78 78) u106 106),Z1812,Z1812⟩,⟨(R u63 Z2814 63),(R Z5845 u106 106),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3719,(R Z6916 u18 18),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4042,(R Z7125 u116 116),(R u65 Z67 65)⟩,⟨(R u88 Z1161 88),(R Z4865 u36 36),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2137,(R (R Z5472 u36 36) u126 126),Z2137,Z2137⟩,⟨Z3116,(R Z6199 u18 18),Z3116,Z3116⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4280 u38 38) u86 86),(R Z7238 u18 18),(R u15 Z309 15)⟩,⟨Z1393,(R (R Z4977 u76 76) u90 90),Z1393,Z1393⟩,⟨(R Z2342 u111 111),Z5587,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3318,Z6587,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z518 15),(R Z4526 u106 106),Z7429,(R u15 Z518 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5093 u38 38) u78 78),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2610 49),(R (R Z5761 u36 36) u106 106),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3572,Z6817,Z3572,Z3572⟩⟩,⟨⟨Z758,Z4722,Z7729,Z758⟩,⟨(R Z1892 u38 38),(R (R Z5328 u86 86) u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u40 Z2871 40),(R Z5963 u18 18),(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3756,Z6980,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4090 u76 76),Z7158,(R u65 Z128 65)⟩,⟨Z1235,Z4901,Z1235,Z1235⟩,⟨Z2153,(R Z5521 u90 90),Z2153,Z2153⟩,⟨(R u127 Z3165 127),Z6234,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u40 Z360 40),(R Z4332 u36 36),(R Z7256 u18 18),(R u40 Z360 40)⟩,⟨Z1447,(R Z5006 u76 76),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5630,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3378,Z6675,Z3378,Z3378⟩⟩,⟨⟨Z587,(R (R Z4562 u36 36) u106 106),Z7622,Z587⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5120 u78 78) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2706 49),(R (R Z5782 u36 36) u126 126),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3633,Z6838,Z3633,Z3633⟩⟩,⟨⟨(R u84 Z906 84),(R Z4748 u76 76),Z7765,(R u84 Z906 84)⟩,⟨Z1956,(R (R Z5354 u38 38) u86 86),Z1956,Z1956⟩,⟨(R u113 Z2956 113),(R Z6018 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3830,Z7023,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3880,(R Z7052 u18 18),(R u1 Z18 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4813 u90 90),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2016,(R (R Z5387 u38 38) u86 86),Z2016,Z2016⟩,⟨(R u63 Z3025 63),Z6099,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4140 u78 78),(R Z7186 u18 18),(R u1 Z213 1)⟩,⟨Z1294,(R (R Z4940 u76 76) u86 86),Z1294,Z1294⟩,⟨(R Z2237 u111 111),(R (R (R Z5550 u36 36) u90 90) u126 126),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u63 Z3239 63),Z6410,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4423,(R (R Z7291 u18 18) u116 116),(R u65 Z441 65)⟩,⟨Z1503,(R Z5031 u76 76),Z1503,Z1503⟩,⟨(R u113 Z2531 113),(R (R Z5716 u36 36) u126 126),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3462,Z6730,Z3462,Z3462⟩⟩,⟨⟨Z691,(R Z4624 u106 106),Z7673,Z691⟩,⟨(R Z1763 u106 106),(R (R (R Z5156 u36 36) u78 78) u126 126),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2779 u38 38),(R Z5821 u106 106),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3692,(R Z6902 u18 18),Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z35,Z4008,Z7110,Z35⟩,⟨(R (R Z1098 u18 18) u24 24),(R Z4849 u36 36),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z2090,(R (R Z5424 u90 90) u106 106),Z2090,Z2090⟩,⟨Z3086,Z6163,Z3086,Z3086⟩⟩,⟨⟨(R Z269 u38 38),(R Z4184 u78 78),(R Z7225 u18 18),(R Z269 u38 38)⟩,⟨Z1369,(R Z4963 u76 76),Z1369,Z1369⟩,⟨(R u112 Z2285 112),(R (R Z5570 u90 90) u106 106),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u63 Z3265 63),Z6547,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z482,Z4494,Z7356,Z482⟩,⟨Z1519,(R (R Z5076 u78 78) u86 86),Z1519,Z1519⟩,⟨(R u113 Z2572 113),Z5738,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3536,(R Z6758 u18 18),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z741 15),(R Z4668 u106 106),Z7693,(R u15 Z741 15)⟩,⟨Z1817,(R (R (R Z5177 u78 78) u106 106) u126 126),Z1817,Z1817⟩,⟨(R u127 Z2837 127),Z5854,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3726,Z6930,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4048 u126 126),Z7129,(R u65 Z71 65)⟩,⟨Z1171,(R (R Z4869 u38 38) u106 106),Z1171,Z1171⟩,⟨Z2141,(R Z5489 u106 106),Z2141,Z2141⟩,⟨(R Z3121 u116 116),(R Z6211 u18 18),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4290 u86 86),(R Z7243 u18 18),(R u79 Z331 79)⟩,⟨Z1398,(R (R Z4981 u36 36) u76 76),Z1398,Z1398⟩,⟨(R Z2347 u111 111),(R Z5599 u38 38),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3322,Z6611,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z551 79),Z4536,Z7434,(R u79 Z551 79)⟩,⟨(R Z1627 u24 24),(R (R Z5104 u78 78) u90 90),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2635 113),(R (R Z5767 u36 36) u126 126),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3591,Z6821,Z3591,Z3591⟩⟩,⟨⟨(R u15 Z763 15),(R Z4730 u126 126),Z7736,(R u15 Z763 15)⟩,⟨Z1897,(R (R (R Z5333 u86 86) u90 90) u106 106),Z1897,Z1897⟩,⟨(R u88 Z2900 88),Z5982,(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3773,Z6984,Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z141,(R Z4100 u76 76),Z7163,Z141⟩,⟨Z1256,(R (R Z4906 u76 76) u78 78),Z1256,Z1256⟩,⟨Z2158,(R (R Z5531 u90 90) u126 126),Z2158,Z2158⟩,⟨Z3192,Z6255,Z3192,Z3192⟩⟩,⟨⟨(R Z374 u24 24),(R Z4343 u106 106),(R Z7264 u18 18),(R Z374 u24 24)⟩,⟨Z1471,(R (R (R Z5012 u36 36) u38 38) u76 76),Z1471,Z1471⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),(R Z5653 u36 36),(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨Z3412,(R Z6691 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z619 15),(R Z4572 u36 36),Z7635,(R u15 Z619 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5129 u38 38) u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2731 113),(R (R Z5789 u38 38) u106 106),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3641,Z6873,Z3641,Z3641⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z4754 u78 78) u90 90),Z7770,(R Z940 u20 20)⟩,⟨Z1960,(R (R Z5364 u38 38) u86 86),Z1960,Z1960⟩,⟨Z2977,Z6027,Z2977,Z2977⟩,⟨Z3848,(R Z7034 u116 116),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3884,Z7062,(R u65 Z22 65)⟩,⟨Z1048,(R (R Z4819 u90 90) u106 106),Z1048,Z1048⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R Z5397 u86 86) u106 106),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u127 Z3049 127),Z6118,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4148 u78 78),(R Z7191 u18 18),(R u65 Z227 65)⟩,⟨Z1301,(R (R (R Z4945 u76 76) u86 86) u106 106),Z1301,Z1301⟩,⟨Z2242,(R (R Z5554 u38 38) u90 90),Z2242,Z2242⟩,⟨(R u127 Z3248 127),Z6454,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4438,Z7331,(R u65 Z450 65)⟩,⟨Z1507,(R (R Z5039 u76 76) u106 106),Z1507,Z1507⟩,⟨(R u113 Z2535 113),(R Z5722 u38 38),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3467,Z6738,Z3467,Z3467⟩⟩,⟨⟨Z695,Z4632,Z7678,Z695⟩,⟨(R Z1789 u36 36),(R (R Z5162 u38 38) u78 78),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2801 u86 86) u126 126),Z5830,(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩,⟨Z3699,(R Z6907 u18 18),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4018,(R Z7115 u116 116),(R u1 Z40 1)⟩,⟨Z1141,Z4856,Z1141,Z1141⟩,⟨Z2109,Z5432,Z2109,Z2109⟩,⟨Z3094,(R Z6174 u18 18),Z3094,Z3094⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z4260 u86 86) u90 90),(R Z7229 u18 18),(R (R Z294 u78 78) u86 86)⟩,⟨Z1381,(R (R Z4968 u76 76) u90 90),Z1381,Z1381⟩,⟨Z2314,(R Z5575 u90 90),Z2314,Z2314⟩,⟨(R u63 Z3271 63),(R Z6559 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z4510 u126 126),Z7368,(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u126 126),(R (R Z5080 u78 78) u86 86),(R (R (R Z1550 u78 78) u86 86) u126 126),(R (R (R Z1550 u78 78) u86 86) u126 126)⟩,⟨(R u113 Z2576 113),(R Z5752 u126 126),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3542,(R Z6763 u18 18),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z745 79),Z4684,(R Z7702 u116 116),(R u79 Z745 79)⟩,⟨Z1859,(R (R Z5182 u78 78) u126 126),Z1859,Z1859⟩,⟨(R u127 Z2847 127),(R Z5872 u126 126),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3735,Z6960,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4062 u76 76),(R Z7134 u116 116),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4877,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2145,(R Z5508 u126 126),Z2145,Z2145⟩,⟨(R u63 Z3126 63),(R Z6219 u18 18),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4306 u86 86),(R Z7247 u18 18),(R u79 Z341 79)⟩,⟨Z1406,(R Z4988 u76 76),Z1406,Z1406⟩,⟨Z2358,Z5606,Z2358,Z2358⟩,⟨Z3328,Z6623,Z3328,Z3328⟩⟩,⟨⟨(R Z562 u76 76),Z4548,Z7478,(R Z562 u76 76)⟩,⟨(R Z1631 u24 24),(R (R (R Z5108 u78 78) u90 90) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2658,(R (R Z5772 u36 36) u106 106),Z2658,Z2658⟩,⟨Z3614,Z6827,Z3614,Z3614⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R (R Z4737 u76 76) u90 90),Z7747,(R u112 (R u79 Z794 79) 112)⟩,⟨Z1905,(R Z5340 u86 86),Z1905,Z1905⟩,⟨(R u49 Z2932 49),Z5994,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3797,(R Z6989 u116 116),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4111 u76 76),Z7168,(R (R Z164 u20 20) u36 36)⟩,⟨Z1273,(R (R Z4910 u76 76) u78 78),Z1273,Z1273⟩,⟨Z2191,(R (R Z5535 u90 90) u106 106),Z2191,Z2191⟩,⟨Z3198,Z6291,Z3198,Z3198⟩⟩,⟨⟨(R u88 Z393 88),(R Z4372 u90 90),(R Z7278 u18 18),(R u88 Z393 88)⟩,⟨Z1481,(R (R Z5016 u36 36) u76 76),Z1481,Z1481⟩,⟨(R u49 Z2509 49),(R (R Z5665 u36 36) u106 106),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3420,(R Z6703 u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z634 15),(R Z4580 u36 36),Z7641,(R u15 Z634 15)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5140 u78 78),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2739 113),(R (R Z5797 u38 38) u106 106),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3647,(R Z6884 u18 18),Z3647,Z3647⟩⟩,⟨⟨(R u84 Z951 84),(R (R Z4761 u78 78) u106 106),Z7833,(R u84 Z951 84)⟩,⟨Z1970,(R Z5371 u86 86),Z1970,Z1970⟩,⟨Z2985,Z6039,Z2985,Z2985⟩,⟨Z3861,(R Z7038 u18 18),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3873,(R Z7044 u18 18),(R u1 Z4 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z4767 u78 78) u126 126),(R Z7841 u116 116),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z1976 u104 104),(R (R Z5376 u36 36) u86 86),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z3013 u90 90) u126 126),Z6067,(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z4125 u78 78) u86 86),(R Z7176 u18 18),(R u84 Z183 84)⟩,⟨(R Z1283 u90 90),(R (R Z4915 u76 76) u78 78),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2218,(R (R Z5541 u90 90) u126 126),Z2218,Z2218⟩,⟨Z3203,Z6331,Z3203,Z3203⟩⟩,⟨⟨(R u1 Z411 1),(R Z4402 u90 90),(R (R Z7284 u18 18) u116 116),(R u1 Z411 1)⟩,⟨Z1495,(R (R (R Z5022 u38 38) u76 76) u106 106),Z1495,Z1495⟩,⟨(R u49 Z2524 49),(R (R Z5708 u36 36) u38 38),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3451,(R Z6714 u18 18),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4594 u38 38) u106 106),(R Z7649 u116 116),(R u79 Z660 79)⟩,⟨Z1751,(R (R Z5147 u78 78) u126 126),Z1751,Z1751⟩,⟨Z2753,(R Z5805 u38 38),Z2753,Z2753⟩,⟨Z3665,Z6891,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3980 u78 78),Z7071,(R u65 Z27 65)⟩,⟨(R Z1072 u86 86),(R (R Z4825 u90 90) u126 126),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R Z5405 u86 86),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R u127 Z3061 127),Z6139,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4162 u78 78) u106 106),(R Z7198 u18 18),(R u65 Z239 65)⟩,⟨(R Z1314 u18 18),(R (R (R Z4951 u76 76) u86 86) u126 126),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R (R Z2263 u36 36) u48 48),(R Z5560 u90 90),(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨(R u127 Z3254 127),Z6491,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z466,Z4470,(R Z7340 u116 116),Z466⟩,⟨Z1512,(R Z5048 u76 76),Z1512,Z1512⟩,⟨Z2541,Z5730,Z2541,Z2541⟩,⟨Z3506,(R Z6748 u18 18),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z730 15),(R Z4652 u106 106),(R Z7685 u116 116),(R u15 Z730 15)⟩,⟨Z1800,(R Z5167 u78 78),Z1800,Z1800⟩,⟨Z2806,(R Z5841 u106 106),Z2806,Z2806⟩,⟨Z3710,(R Z6913 u18 18),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4030,Z7120,(R u65 Z64 65)⟩,⟨(R u88 Z1156 88),(R (R Z4861 u36 36) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2133 u106 106),(R Z5457 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3109,(R Z6194 u18 18),Z3109,Z3109⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R Z4272 u86 86),(R (R Z7235 u18 18) u116 116),(R (R Z299 u78 78) u86 86)⟩,⟨Z1389,(R (R Z4973 u76 76) u90 90),Z1389,Z1389⟩,⟨Z2328,(R Z5584 u90 90),Z2328,Z2328⟩,⟨(R u127 (R u112 Z3298 112) 127),Z6578,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R (R (R (R Z511 u76 76) u78 78) u90 90) u106 106),(R Z4520 u38 38),Z7412,(R (R (R (R Z511 u76 76) u78 78) u90 90) u106 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5086 u78 78) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2596 49),(R (R Z5758 u36 36) u38 38),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3563,Z6791,Z3563,Z3563⟩⟩,⟨⟨(R u79 Z752 79),Z4704,(R Z7724 u116 116),(R u79 Z752 79)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z5320 u86 86) u106 106),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2859,Z5958,Z2859,Z2859⟩,⟨Z3743,Z6977,Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4078 u76 76),Z7144,(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4891,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2150,(R Z5518 u90 90),Z2150,Z2150⟩,⟨(R u127 Z3162 127),(R Z6227 u18 18),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z353,(R Z4316 u90 90),(R Z7253 u18 18),Z353⟩,⟨(R u84 Z1429 84),(R (R Z5003 u38 38) u76 76),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u112 Z2376 112),(R (R Z5616 u36 36) u126 126),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3359,Z6667,Z3359,Z3359⟩⟩,⟨⟨Z581,(R (R Z4556 u36 36) u38 38),(R Z7585 u116 116),Z581⟩,⟨Z1655,(R (R (R Z5114 u78 78) u90 90) u126 126),Z1655,Z1655⟩,⟨(R (R Z2672 u20 20) u36 36),(R (R Z5778 u36 36) u126 126),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3619,Z6835,Z3619,Z3619⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4744 u76 76) u106 106),Z7758,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1922,(R Z5350 u86 86),Z1922,Z1922⟩,⟨(R u113 Z2952 113),Z6010,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3813,Z6999,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3877,(R Z7049 u18 18),(R u1 Z8 1)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R (R Z4789 u36 36) u86 86),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R u40 Z1981 40),(R (R (R Z5381 u36 36) u86 86) u126 126),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R (R (R Z3017 u90 90) u106 106) u126 126),Z6087,(R (R (R Z3017 u90 90) u106 106) u126 126),(R (R (R Z3017 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4134 u78 78) u90 90),(R Z7180 u18 18),(R u1 Z200 1)⟩,⟨Z1289,(R (R Z4937 u76 76) u86 86),Z1289,Z1289⟩,⟨Z2229,(R (R Z5546 u36 36) u90 90),Z2229,Z2229⟩,⟨(R u63 Z3235 63),Z6343,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4418 u90 90) u126 126),(R Z7288 u18 18),(R u65 Z434 65)⟩,⟨Z1500,(R (R (R Z5028 u38 38) u76 76) u126 126),Z1500,Z1500⟩,⟨(R u113 Z2528 113),(R Z5712 u36 36),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3456,Z6720,Z3456,Z3456⟩⟩,⟨⟨Z688,(R Z4616 u38 38),Z7659,Z688⟩,⟨(R Z1760 u106 106),(R (R Z5152 u36 36) u78 78),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2774 u38 38),(R Z5817 u106 106),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3689,Z6899,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3998,Z7106,(R u65 Z31 65)⟩,⟨Z1085,Z4836,Z1085,Z1085⟩,⟨Z2083,(R (R Z5417 u86 86) u126 126),Z2083,Z2083⟩,⟨Z3071,Z6155,Z3071,Z3071⟩⟩,⟨⟨Z255,(R Z4172 u78 78),(R Z7215 u18 18),Z255⟩,⟨Z1356,(R Z4958 u76 76),Z1356,Z1356⟩,⟨(R u112 Z2273 112),(R (R Z5566 u90 90) u106 106),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u127 Z3261 127),Z6538,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z477,Z4484,Z7351,Z477⟩,⟨Z1516,(R (R Z5073 u78 78) u86 86),Z1516,Z1516⟩,⟨(R u49 Z2546 49),(R Z5735 u106 106),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3528,(R Z6754 u18 18),Z3528,Z3528⟩⟩,⟨⟨(R u15 Z734 15),(R Z4662 u106 106),Z7689,(R u15 Z734 15)⟩,⟨Z1813,(R (R Z5173 u78 78) u106 106),Z1813,Z1813⟩,⟨(R u63 Z2815 63),(R Z5850 u106 106),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3722,Z6920,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4045 u126 126),Z7126,(R u65 Z68 65)⟩,⟨(R u88 Z1162 88),(R Z4866 u36 36),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2138,(R (R Z5474 u38 38) u106 106),Z2138,Z2138⟩,⟨(R Z3118 u116 116),(R Z6202 u18 18),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4282 u86 86),(R Z7239 u18 18),(R u15 Z317 15)⟩,⟨Z1394,(R (R (R Z4978 u76 76) u90 90) u126 126),Z1394,Z1394⟩,⟨(R Z2343 u111 111),Z5596,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3319,Z6595,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z519 15),(R Z4528 u106 106),(R Z7431 u116 116),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5095 u78 78) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2632 113),(R Z5762 u36 36),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3575,Z6818,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z759 15),Z4724,(R Z7730 u116 116),(R u15 Z759 15)⟩,⟨(R Z1893 u38 38),(R (R Z5329 u86 86) u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u40 Z2873 40),Z5966,(R u40 Z2873 40),(R u40 Z2873 40)⟩,⟨Z3763,Z6981,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4092 u76 76),Z7159,(R u65 Z129 65)⟩,⟨Z1236,(R Z4902 u126 126),Z1236,Z1236⟩,⟨Z2154,(R (R Z5522 u36 36) u90 90),Z2154,Z2154⟩,⟨(R u127 Z3166 127),Z6242,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4336 u38 38),(R Z7260 u18 18),(R u40 Z366 40)⟩,⟨Z1452,(R Z5009 u76 76),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5635 u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3380,(R Z6679 u116 116),Z3380,Z3380⟩⟩,⟨⟨Z588,(R (R Z4564 u36 36) u106 106),(R Z7631 u116 116),Z588⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5125 u78 78),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2707 49),(R Z5786 u36 36),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3635,Z6842,Z3635,Z3635⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z4749 u76 76),(R Z7766 u116 116),(R (R Z915 u86 86) u90 90)⟩,⟨Z1957,(R (R Z5356 u86 86) u106 106),Z1957,Z1957⟩,⟨(R u113 Z2958 113),(R Z6019 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3832,Z7026,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3881,Z7056,(R u65 Z19 65)⟩,⟨Z1023,(R Z4815 u90 90),Z1023,Z1023⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z5388 u38 38) u86 86),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u63 Z3035 63),(R Z6102 u18 18),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4142 u78 78),(R Z7187 u18 18),(R u65 Z221 65)⟩,⟨Z1295,(R (R Z4941 u76 76) u86 86),Z1295,Z1295⟩,⟨(R Z2238 u111 111),(R (R Z5551 u38 38) u90 90),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u63 Z3241 63),(R Z6438 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4426,(R Z7292 u18 18),(R u65 Z446 65)⟩,⟨Z1504,(R Z5033 u76 76),Z1504,Z1504⟩,⟨(R u113 Z2532 113),(R Z5717 u38 38),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3463,(R Z6731 u18 18),Z3463,Z3463⟩⟩,⟨⟨Z692,Z4626,Z7674,Z692⟩,⟨Z1765,(R (R Z5157 u38 38) u78 78),Z1765,Z1765⟩,⟨Z2782,Z5823,Z2782,Z2782⟩,⟨Z3694,(R Z6904 u18 18),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4010 u36 36),Z7112,(R u1 Z36 1)⟩,⟨(R Z1100 u24 24),(R Z4850 u38 38),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2104,(R Z5429 u90 90),Z2104,Z2104⟩,⟨Z3087,Z6167,Z3087,Z3087⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4186 u78 78) u126 126),(R Z7226 u18 18),(R Z270 u38 38)⟩,⟨Z1370,(R (R Z4965 u76 76) u126 126),Z1370,Z1370⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R (R Z5571 u90 90) u106 106) u126 126),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u63 Z3266 63),Z6551,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z483,Z4496,Z7357,Z483⟩,⟨Z1520,(R (R Z5077 u78 78) u86 86),Z1520,Z1520⟩,⟨(R u113 Z2573 113),Z5741,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3538,(R Z6760 u18 18),Z3538,Z3538⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4670 u106 106) u126 126),(R Z7694 u116 116),(R u79 Z742 79)⟩,⟨Z1846,(R Z5178 u78 78),Z1846,Z1846⟩,⟨(R u127 Z2840 127),Z5855,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3727,Z6931,Z3727,Z3727⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4050 u76 76) u78 78),Z7131,Z87⟩,⟨Z1181,(R Z4870 u38 38),Z1181,Z1181⟩,⟨Z2142,(R Z5491 u106 106),Z2142,Z2142⟩,⟨(R Z3122 u116 116),(R Z6214 u18 18),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4294 u86 86),(R Z7244 u18 18),(R u79 Z334 79)⟩,⟨Z1400,(R (R Z4982 u38 38) u76 76),Z1400,Z1400⟩,⟨Z2348,Z5600,Z2348,Z2348⟩,⟨Z3324,Z6615,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z555 79),Z4542,Z7440,(R u79 Z555 79)⟩,⟨(R Z1628 u24 24),(R (R (R Z5105 u36 36) u78 78) u90 90),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2636 113),(R (R Z5768 u36 36) u106 106),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3594,Z6823,Z3594,Z3594⟩⟩,⟨⟨(R u15 Z764 15),(R Z4732 u126 126),Z7737,(R u15 Z764 15)⟩,⟨Z1899,(R (R Z5337 u86 86) u90 90),Z1899,Z1899⟩,⟨(R (R Z2906 u104 104) u116 116),Z5986,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3793,Z6986,Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z146,(R Z4104 u76 76),(R Z7164 u116 116),Z146⟩,⟨Z1257,(R (R (R Z4907 u76 76) u78 78) u90 90),Z1257,Z1257⟩,⟨Z2159,(R (R Z5532 u36 36) u90 90),Z2159,Z2159⟩,⟨Z3194,Z6286,Z3194,Z3194⟩⟩,⟨⟨(R u88 Z382 88),(R Z4344 u106 106),(R (R Z7269 u18 18) u116 116),(R u88 Z382 88)⟩,⟨Z1478,(R (R Z5013 u36 36) u76 76),Z1478,Z1478⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),(R Z5654 u38 38),(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨Z3413,Z6695,Z3413,Z3413⟩⟩,⟨⟨(R u15 Z620 15),(R Z4577 u36 36),Z7638,(R u15 Z620 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5137 u78 78) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2732 113),(R Z5794 u38 38),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3642,Z6880,Z3642,Z3642⟩⟩,⟨⟨(R Z941 u20 20),(R Z4757 u78 78),Z7782,(R Z941 u20 20)⟩,⟨Z1967,(R (R Z5366 u86 86) u106 106),Z1967,Z1967⟩,⟨Z2978,Z6031,Z2978,Z2978⟩,⟨Z3854,(R Z7035 u116 116),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3885,Z7066,(R u65 Z23 65)⟩,⟨Z1063,(R Z4820 u90 90),Z1063,Z1063⟩,⟨(R Z2029 u111 111),(R (R Z5398 u86 86) u106 106),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u127 Z3050 127),Z6122,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4152 u36 36) u78 78),(R Z7192 u18 18),(R u65 Z232 65)⟩,⟨Z1304,(R (R Z4946 u76 76) u86 86),Z1304,Z1304⟩,⟨Z2245,(R (R Z5556 u38 38) u90 90),Z2245,Z2245⟩,⟨(R u127 Z3249 127),Z6455,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4440,Z7332,(R u65 Z452 65)⟩,⟨Z1508,(R (R Z5040 u76 76) u106 106),Z1508,Z1508⟩,⟨(R u113 Z2536 113),(R Z5723 u38 38),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3498,Z6742,Z3498,Z3498⟩⟩,⟨⟨Z696,Z4642,(R Z7679 u116 116),Z696⟩,⟨Z1796,(R (R Z5163 u38 38) u78 78),Z1796,Z1796⟩,⟨(R Z2802 u86 86),(R Z5831 u126 126),(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3701,(R Z6908 u18 18),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4021 u106 106),Z7116,(R u1 Z42 1)⟩,⟨Z1142,Z4857,Z1142,Z1142⟩,⟨Z2121,(R Z5436 u106 106),Z2121,Z2121⟩,⟨Z3096,(R Z6175 u18 18),Z3096,Z3096⟩⟩,⟨⟨(R Z295 u78 78),(R Z4262 u86 86),(R Z7230 u18 18),(R Z295 u78 78)⟩,⟨Z1382,(R (R (R Z4969 u36 36) u76 76) u90 90),Z1382,Z1382⟩,⟨Z2318,(R (R Z5576 u90 90) u126 126),Z2318,Z2318⟩,⟨(R u63 Z3273 63),Z6563,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R Z4512 u126 126),Z7387,(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R (R (R (R Z1551 u78 78) u86 86) u90 90) u126 126),(R (R (R Z5081 u78 78) u86 86) u106 106),(R (R (R (R Z1551 u78 78) u86 86) u90 90) u126 126),(R (R (R (R Z1551 u78 78) u86 86) u90 90) u126 126)⟩,⟨(R u113 Z2577 113),(R (R Z5753 u36 36) u38 38),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3553,Z6767,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z747 79),Z4688,Z7703,(R u79 Z747 79)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5184 u78 78),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u127 Z2849 127),Z5915,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3737,Z6971,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4066 u76 76) u90 90),Z7135,(R u1 Z92 1)⟩,⟨(R u88 Z1217 88),(R Z4883 u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2146,(R Z5509 u90 90),Z2146,Z2146⟩,⟨(R u63 Z3127 63),(R (R Z6222 u18 18) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4308 u86 86),(R Z7248 u18 18),(R u79 Z343 79)⟩,⟨Z1407,(R Z4989 u76 76),Z1407,Z1407⟩,⟨Z2367,(R Z5607 u126 126),Z2367,Z2367⟩,⟨Z3351,Z6627,Z3351,Z3351⟩⟩,⟨⟨Z573,(R Z4550 u126 126),(R Z7486 u116 116),Z573⟩,⟨(R u88 Z1643 88),(R (R Z5109 u78 78) u90 90),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R Z2668 u36 36),(R (R (R Z5773 u36 36) u106 106) u126 126),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3615,Z6828,Z3615,Z3615⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4738 u76 76),Z7754,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1906,(R Z5341 u86 86),Z1906,Z1906⟩,⟨(R u113 Z2940 113),Z5995,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3799,Z6990,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4114 u76 76),Z7169,(R (R Z165 u20 20) u36 36)⟩,⟨Z1274,(R (R (R Z4911 u36 36) u76 76) u78 78),Z1274,Z1274⟩,⟨Z2209,(R Z5536 u90 90),Z2209,Z2209⟩,⟨Z3199,Z6302,Z3199,Z3199⟩⟩,⟨⟨(R u88 Z396 88),(R Z4374 u90 90),(R Z7279 u18 18),(R u88 Z396 88)⟩,⟨Z1482,(R (R Z5018 u36 36) u76 76),Z1482,Z1482⟩,⟨(R u49 Z2510 49),(R (R Z5671 u36 36) u126 126),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3432,(R Z6706 u116 116),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z656 79),(R Z4584 u36 36),Z7642,(R u79 Z656 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5141 u78 78) u106 106),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2743 113),(R (R Z5799 u38 38) u106 106),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3649,Z6885,Z3649,Z3649⟩⟩,⟨⟨(R u84 Z952 84),(R Z4762 u78 78),(R Z7834 u116 116),(R u84 Z952 84)⟩,⟨(R Z1971 u104 104),(R (R Z5372 u86 86) u126 126),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2987,Z6043,Z2987,Z2987⟩,⟨Z3863,(R Z7040 u18 18),Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3874,(R Z7045 u18 18),(R u1 Z5 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z4785 u86 86) u90 90),Z7845,(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1977,(R (R Z5377 u36 36) u86 86),Z1977,Z1977⟩,⟨(R (R (R Z3014 u90 90) u106 106) u126 126),Z6071,(R (R (R Z3014 u90 90) u106 106) u126 126),(R (R (R Z3014 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z4126 u78 78) u86 86),(R Z7177 u18 18),(R u84 Z186 84)⟩,⟨(R Z1285 u90 90),(R (R Z4918 u76 76) u78 78),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2219,(R (R (R Z5542 u36 36) u38 38) u90 90),Z2219,Z2219⟩,⟨(R u63 Z3232 63),Z6335,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4404 u90 90),(R Z7285 u18 18),(R u1 Z414 1)⟩,⟨Z1496,(R (R Z5023 u38 38) u76 76),Z1496,Z1496⟩,⟨(R u113 Z2525 113),(R Z5709 u36 36),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3452,Z6715,Z3452,Z3452⟩⟩,⟨⟨(R Z669 u78 78),(R (R Z4596 u38 38) u106 106),Z7650,(R Z669 u78 78)⟩,⟨Z1754,(R (R (R Z5148 u36 36) u38 38) u78 78),Z1754,Z1754⟩,⟨Z2757,(R (R Z5806 u38 38) u126 126),Z2757,Z2757⟩,⟨Z3666,Z6892,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3986 u86 86),Z7097,(R u65 Z28 65)⟩,⟨(R Z1074 u86 86),Z4827,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R u40 (R Z2054 u38 38) 40) u48 48),(R Z5409 u86 86),(R (R u40 (R Z2054 u38 38) 40) u48 48),(R (R u40 (R Z2054 u38 38) 40) u48 48)⟩,⟨(R u127 Z3062 127),Z6147,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z244,(R (R Z4164 u78 78) u106 106),(R (R Z7199 u18 18) u116 116),Z244⟩,⟨Z1341,(R (R Z4952 u76 76) u90 90),Z1341,Z1341⟩,⟨(R (R Z2264 u36 36) u48 48),(R Z5561 u90 90),(R (R Z2264 u36 36) u48 48),(R (R Z2264 u36 36) u48 48)⟩,⟨(R u127 Z3256 127),Z6494,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z471,Z4472,Z7341,Z471⟩,⟨Z1513,(R Z5054 u76 76),Z1513,Z1513⟩,⟨(R u49 Z2542 49),(R Z5731 u126 126),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3517,(R Z6749 u18 18),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z731 15),(R Z4654 u106 106),(R Z7686 u116 116),(R u15 Z731 15)⟩,⟨Z1808,(R Z5169 u78 78),Z1808,Z1808⟩,⟨(R u63 Z2808 63),(R (R Z5842 u106 106) u126 126),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3716,(R (R Z6914 u18 18) u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4032,Z7123,(R u65 Z65 65)⟩,⟨(R u88 Z1158 88),(R Z4862 u36 36),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2134 u106 106),(R (R Z5466 u36 36) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3110,(R Z6195 u18 18),Z3110,Z3110⟩⟩,⟨⟨Z300,(R (R Z4274 u36 36) u86 86),(R Z7236 u18 18),Z300⟩,⟨Z1390,(R (R Z4974 u76 76) u90 90),Z1390,Z1390⟩,⟨Z2329,(R (R Z5585 u90 90) u126 126),Z2329,Z2329⟩,⟨(R u127 (R u112 Z3300 112) 127),Z6579,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨Z512,Z4522,Z7423,Z512⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5087 u78 78) u86 86) u126 126),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2597 49),(R (R Z5759 u36 36) u38 38),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3564,Z6807,Z3564,Z3564⟩⟩,⟨⟨(R u79 Z754 79),(R Z4706 u126 126),Z7726,(R u79 Z754 79)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5324 u86 86),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2860,Z5959,Z2860,Z2860⟩,⟨Z3745,Z6978,Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4080 u76 76),Z7146,(R u65 Z126 65)⟩,⟨(R u88 Z1228 88),(R Z4893 u126 126),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2151,(R Z5519 u90 90),Z2151,Z2151⟩,⟨(R u127 Z3163 127),(R Z6230 u18 18),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z354,Z4324,(R (R Z7254 u18 18) u116 116),Z354⟩,⟨(R u84 Z1438 84),(R Z5004 u76 76),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),(R Z5619 u38 38),(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,⟨Z3375,Z6669,Z3375,Z3375⟩⟩,⟨⟨Z582,(R Z4558 u36 36),Z7586,Z582⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5116 u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z5780 u36 36),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3620,(R Z6836 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4745 u76 76),Z7759,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1923,(R Z5352 u86 86),Z1923,Z1923⟩,⟨(R u113 Z2953 113),Z6011,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3816,Z7000,Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3878,(R (R Z7050 u18 18) u116 116),(R u1 Z9 1)⟩,⟨(R u84 Z1010 84),(R Z4803 u36 36),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2003,(R (R (R Z5383 u38 38) u86 86) u106 106),Z2003,Z2003⟩,⟨Z3018,(R Z6091 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4136 u78 78) u90 90),(R Z7183 u18 18),(R u1 Z201 1)⟩,⟨Z1291,(R (R (R Z4938 u76 76) u86 86) u90 90),Z1291,Z1291⟩,⟨Z2235,(R (R Z5548 u36 36) u90 90),Z2235,Z2235⟩,⟨(R u63 Z3237 63),Z6402,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4420 u90 90) u126 126),(R Z7289 u18 18),(R u65 Z437 65)⟩,⟨Z1501,(R (R Z5029 u76 76) u106 106),Z1501,Z1501⟩,⟨(R u113 Z2529 113),(R Z5714 u36 36),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3458,(R Z6728 u116 116),Z3458,Z3458⟩⟩,⟨⟨Z689,(R (R Z4620 u38 38) u126 126),Z7662,Z689⟩,⟨Z1761,(R (R Z5154 u36 36) u78 78),Z1761,Z1761⟩,⟨(R Z2776 u38 38),(R Z5818 u106 106),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3690,Z6900,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4002,Z7107,(R u65 Z32 65)⟩,⟨Z1086,(R Z4837 u126 126),Z1086,Z1086⟩,⟨Z2084,(R Z5419 u90 90),Z2084,Z2084⟩,⟨Z3074,(R Z6158 u116 116),Z3074,Z3074⟩⟩,⟨⟨Z261,(R Z4178 u78 78),(R Z7216 u18 18),Z261⟩,⟨Z1364,(R (R Z4959 u76 76) u106 106),Z1364,Z1364⟩,⟨(R u112 Z2274 112),(R (R Z5567 u90 90) u106 106),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z6539,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z478,(R Z4486 u106 106),Z7352,Z478⟩,⟨Z1517,(R (R (R Z5074 u78 78) u86 86) u90 90),Z1517,Z1517⟩,⟨(R u49 Z2547 49),(R Z5736 u106 106),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3531,(R Z6755 u18 18),Z3531,Z3531⟩⟩,⟨⟨(R u15 Z735 15),(R Z4664 u106 106),Z7691,(R u15 Z735 15)⟩,⟨Z1814,(R (R Z5175 u78 78) u106 106),Z1814,Z1814⟩,⟨(R u63 Z2826 63),(R (R Z5851 u106 106) u126 126),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3724,Z6921,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4046 u126 126),Z7127,(R u65 Z69 65)⟩,⟨Z1167,(R (R Z4867 u36 36) u126 126),Z1167,Z1167⟩,⟨Z2139,(R Z5481 u106 106),Z2139,Z2139⟩,⟨(R Z3119 u116 116),(R Z6203 u18 18),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4286 u86 86) u106 106),(R Z7240 u18 18),(R u15 Z320 15)⟩,⟨Z1395,(R Z4979 u76 76),Z1395,Z1395⟩,⟨(R Z2344 u111 111),(R Z5597 u126 126),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3320,Z6599,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z531 15),Z4532,Z7432,(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5099 u78 78),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2633 113),(R Z5763 u36 36),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3579,Z6819,Z3579,Z3579⟩⟩,⟨⟨(R u15 Z760 15),(R Z4726 u126 126),(R Z7731 u116 116),(R u15 Z760 15)⟩,⟨(R Z1894 u38 38),(R (R (R Z5330 u36 36) u86 86) u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2881 u24 24),Z5970,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3765,Z6982,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4096 u76 76) u106 106),(R Z7160 u116 116),(R u65 Z130 65)⟩,⟨Z1241,(R Z4903 u126 126),Z1241,Z1241⟩,⟨Z2155,(R (R Z5523 u38 38) u90 90),Z2155,Z2155⟩,⟨Z3182,Z6246,Z3182,Z3182⟩⟩,⟨⟨(R u40 Z368 40),(R Z4341 u106 106),(R (R Z7262 u18 18) u116 116),(R u40 Z368 40)⟩,⟨Z1464,(R Z5010 u76 76),Z1464,Z1464⟩,⟨(R u112 Z2492 112),(R (R Z5637 u106 106) u126 126),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3395,Z6683,Z3395,Z3395⟩⟩,⟨⟨Z590,(R Z4568 u36 36),Z7633,Z590⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5127 u78 78),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2719 49),(R (R Z5787 u36 36) u126 126),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3637,Z6847,Z3637,Z3637⟩⟩,⟨⟨Z917,(R (R Z4750 u76 76) u126 126),(R Z7767 u116 116),Z917⟩,⟨Z1958,(R (R Z5362 u86 86) u126 126),Z1958,Z1958⟩,⟨Z2965,Z6022,Z2965,Z2965⟩,⟨Z3843,Z7030,Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3882,Z7057,(R u65 Z20 65)⟩,⟨Z1025,(R (R Z4816 u36 36) u90 90),Z1025,Z1025⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R (R Z5389 u38 38) u86 86) u126 126),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u63 Z3037 63),(R Z6103 u18 18),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4144 u78 78),(R Z7189 u18 18),(R u65 Z225 65)⟩,⟨Z1298,(R (R (R Z4942 u36 36) u76 76) u86 86),Z1298,Z1298⟩,⟨(R Z2240 u111 111),(R (R (R Z5552 u38 38) u90 90) u106 106),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u63 Z3242 63),Z6442,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4428,Z7295,(R u65 Z447 65)⟩,⟨Z1505,(R Z5034 u76 76),Z1505,Z1505⟩,⟨(R u113 Z2533 113),(R (R Z5718 u38 38) u106 106),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3464,Z6736,Z3464,Z3464⟩⟩,⟨⟨Z693,Z4628,Z7676,Z693⟩,⟨(R Z1786 u36 36),(R (R (R Z5158 u38 38) u78 78) u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2791,Z5826,Z2791,Z2791⟩,⟨Z3696,(R Z6905 u18 18),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4012 u36 36),Z7113,(R u1 Z37 1)⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z4852 u106 106),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2107,(R (R Z5430 u90 90) u126 126),Z2107,Z2107⟩,⟨Z3091,(R Z6169 u18 18),Z3091,Z3091⟩⟩,⟨⟨Z277,(R (R Z4188 u78 78) u126 126),(R Z7227 u18 18),Z277⟩,⟨Z1371,(R (R Z4966 u76 76) u90 90),Z1371,Z1371⟩,⟨Z2295,(R Z5572 u90 90),Z2295,Z2295⟩,⟨(R u63 Z3268 63),Z6555,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z484,Z4502,Z7361,Z484⟩,⟨(R (R (R Z1548 u86 86) u90 90) u126 126),(R (R (R Z5078 u36 36) u78 78) u86 86),(R (R (R Z1548 u86 86) u90 90) u126 126),(R (R (R Z1548 u86 86) u90 90) u126 126)⟩,⟨(R u113 Z2574 113),(R Z5742 u126 126),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3539,(R (R Z6761 u18 18) u116 116),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4672 u106 106) u126 126),Z7695,(R u79 Z743 79)⟩,⟨Z1848,(R Z5180 u78 78),Z1848,Z1848⟩,⟨(R u127 Z2841 127),(R Z5856 u126 126),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3729,Z6934,Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4052 u76 76) u78 78),Z7132,Z88⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z4871 u38 38),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2143,(R Z5492 u106 106),Z2143,Z2143⟩,⟨(R Z3123 u116 116),(R Z6215 u18 18),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4296 u86 86),(R (R Z7245 u18 18) u116 116),(R u79 Z335 79)⟩,⟨Z1401,(R Z4983 u76 76),Z1401,Z1401⟩,⟨Z2354,(R Z5601 u106 106),Z2354,Z2354⟩,⟨Z3325,(R Z6619 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z556 79),Z4544,(R Z7441 u116 116),(R u79 Z556 79)⟩,⟨Z1629,(R (R (R Z5106 u38 38) u78 78) u90 90),Z1629,Z1629⟩,⟨(R Z2645 u116 116),(R (R Z5769 u36 36) u106 106),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3595,Z6824,Z3595,Z3595⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4733 u76 76) u78 78),Z7740,(R u15 Z766 15)⟩,⟨Z1900,(R (R Z5338 u86 86) u90 90),Z1900,Z1900⟩,⟨(R u49 Z2920 49),Z5990,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3794,Z6987,Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z152,(R Z4109 u76 76),Z7165,Z152⟩,⟨Z1259,(R (R Z4908 u76 76) u78 78),Z1259,Z1259⟩,⟨Z2162,(R (R Z5533 u38 38) u90 90),Z2162,Z2162⟩,⟨Z3195,Z6287,Z3195,Z3195⟩⟩,⟨⟨Z390,(R Z4366 u126 126),(R Z7270 u18 18),Z390⟩,⟨Z1479,(R (R (R Z5014 u36 36) u76 76) u106 106),Z1479,Z1479⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),(R Z5656 u106 106),(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨Z3417,Z6699,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z621 15),(R Z4578 u36 36),Z7639,(R u15 Z621 15)⟩,⟨Z1712,(R (R Z5138 u36 36) u78 78),Z1712,Z1712⟩,⟨(R u113 Z2733 113),(R (R Z5795 u38 38) u126 126),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3644,(R Z6881 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u84 Z948 84),(R (R Z4758 u36 36) u78 78),Z7786,(R u84 Z948 84)⟩,⟨Z1968,(R Z5367 u86 86),Z1968,Z1968⟩,⟨Z2981,(R Z6034 u18 18),Z2981,Z2981⟩,⟨Z3858,Z7036,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3886,Z7067,(R u65 Z24 65)⟩,⟨Z1069,(R Z4821 u90 90),Z1069,Z1069⟩,⟨(R u40 Z2040 40),(R (R Z5400 u86 86) u106 106),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3051 127),Z6130,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4156 u38 38) u78 78),(R Z7193 u18 18),(R u65 Z233 65)⟩,⟨Z1307,(R (R Z4947 u76 76) u86 86),Z1307,Z1307⟩,⟨Z2246,(R (R Z5557 u38 38) u90 90),Z2246,Z2246⟩,⟨(R u127 Z3250 127),Z6458,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z455,(R Z4444 u106 106),Z7333,Z455⟩,⟨Z1509,(R (R (R Z5041 u76 76) u106 106) u126 126),Z1509,Z1509⟩,⟨(R u113 Z2537 113),(R (R Z5724 u38 38) u126 126),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3500,Z6744,Z3500,Z3500⟩⟩,⟨⟨Z697,Z4644,Z7680,Z697⟩,⟨Z1797,(R (R (R Z5164 u38 38) u78 78) u126 126),Z1797,Z1797⟩,⟨(R (R Z2803 u86 86) u126 126),(R Z5836 u126 126),(R (R Z2803 u86 86) u126 126),(R (R Z2803 u86 86) u126 126)⟩,⟨Z3703,(R Z6909 u18 18),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4022 u106 106),Z7117,(R u1 Z44 1)⟩,⟨(R Z1150 u24 24),(R Z4858 u126 126),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2122,Z5443,Z2122,Z2122⟩,⟨Z3100,(R Z6182 u18 18),Z3100,Z3100⟩⟩,⟨⟨(R Z296 u86 86),(R Z4263 u86 86),(R Z7232 u18 18),(R Z296 u86 86)⟩,⟨Z1383,(R (R (R Z4970 u38 38) u76 76) u90 90),Z1383,Z1383⟩,⟨Z2319,(R Z5578 u90 90),Z2319,Z2319⟩,⟨(R u127 Z3295 127),Z6566,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R (R (R Z508 u76 76) u78 78) u90 90) u106 106),(R Z4514 u36 36),(R Z7395 u116 116),(R (R (R (R Z508 u76 76) u78 78) u90 90) u106 106)⟩,⟨(R (R (R (R Z1552 u78 78) u86 86) u90 90) u126 126),(R (R Z5082 u78 78) u86 86),(R (R (R (R Z1552 u78 78) u86 86) u90 90) u126 126),(R (R (R (R Z1552 u78 78) u86 86) u90 90) u126 126)⟩,⟨(R Z2593 u116 116),(R (R (R Z5754 u36 36) u38 38) u106 106),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3555,Z6768,Z3555,Z3555⟩⟩,⟨⟨(R u79 Z748 79),(R Z4692 u126 126),(R Z7709 u116 116),(R u79 Z748 79)⟩,⟨(R Z1866 u104 104),(R (R Z5192 u78 78) u126 126),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u127 Z2850 127),Z5951,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3738,Z6972,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4070 u76 76),Z7136,(R u1 Z104 1)⟩,⟨(R u88 Z1218 88),(R Z4884 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2147,(R Z5510 u90 90),Z2147,Z2147⟩,⟨(R u63 Z3128 63),(R (R Z6223 u18 18) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4310 u86 86) u126 126),(R Z7249 u18 18),(R u79 Z344 79)⟩,⟨Z1410,(R (R Z4990 u76 76) u126 126),Z1410,Z1410⟩,⟨(R (R Z2369 u38 38) u48 48),(R (R Z5608 u36 36) u38 38),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3352,Z6655,Z3352,Z3352⟩⟩,⟨⟨Z576,(R Z4552 u126 126),Z7567,Z576⟩,⟨(R u88 Z1646 88),(R (R Z5110 u78 78) u90 90),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R Z2669 u20 20),(R Z5774 u36 36),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3616,Z6829,Z3616,Z3616⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4740 u76 76),Z7755,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1911,(R (R Z5342 u36 36) u86 86),Z1911,Z1911⟩,⟨(R u113 Z2943 113),Z5999,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3800,Z6991,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4116 u76 76),(R Z7170 u116 116),(R (R Z166 u20 20) u36 36)⟩,⟨Z1277,(R (R (R Z4912 u38 38) u76 76) u78 78),Z1277,Z1277⟩,⟨Z2212,(R Z5537 u90 90),Z2212,Z2212⟩,⟨Z3200,Z6310,Z3200,Z3200⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4384 u36 36) u90 90),(R (R Z7280 u18 18) u116 116),(R Z401 u104 104)⟩,⟨Z1490,(R (R Z5019 u36 36) u76 76),Z1490,Z1490⟩,⟨(R u49 Z2514 49),(R Z5674 u38 38),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3434,(R Z6707 u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4586 u36 36) u126 126),Z7646,(R u79 Z657 79)⟩,⟨(R Z1736 u36 36),(R Z5142 u78 78),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2744 113),(R (R Z5800 u38 38) u106 106),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3651,Z6888,Z3651,Z3651⟩⟩,⟨⟨Z969,(R Z4763 u78 78),Z7835,Z969⟩,⟨(R Z1972 u104 104),(R (R (R Z5373 u36 36) u38 38) u86 86),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2989,Z6054,Z2989,Z2989⟩,⟨Z3864,(R Z7041 u18 18),Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3875,(R Z7047 u18 18),(R u1 Z6 1)⟩,⟨(R u84 Z1004 84),(R Z4786 u86 86),(R Z7852 u116 116),(R u84 Z1004 84)⟩,⟨(R u40 Z1978 40),(R (R Z5379 u36 36) u86 86),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R (R Z3015 u90 90) u106 106),Z6079,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4127 u78 78) u86 86),(R Z7178 u18 18),(R Z189 u76 76)⟩,⟨(R Z1286 u90 90),(R (R Z4919 u76 76) u78 78),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2223,(R (R Z5543 u36 36) u90 90),Z2223,Z2223⟩,⟨(R u63 Z3233 63),(R Z6338 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4410 u90 90),(R Z7286 u18 18),(R u1 Z415 1)⟩,⟨Z1497,(R (R Z5026 u38 38) u76 76),Z1497,Z1497⟩,⟨(R u113 Z2526 113),(R (R Z5710 u36 36) u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3454,Z6718,Z3454,Z3454⟩⟩,⟨⟨Z678,(R Z4610 u38 38),Z7651,Z678⟩,⟨Z1757,(R (R Z5149 u36 36) u78 78),Z1757,Z1757⟩,⟨Z2768,(R Z5814 u38 38),Z2768,Z2768⟩,⟨Z3668,Z6895,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3994 u90 90),Z7101,(R u65 Z29 65)⟩,⟨Z1075,(R Z4828 u36 36),Z1075,Z1075⟩,⟨(R (R u40 (R Z2055 u36 36) 40) u48 48),(R Z5415 u86 86),(R (R u40 (R Z2055 u36 36) 40) u48 48),(R (R u40 (R Z2055 u36 36) 40) u48 48)⟩,⟨(R u127 Z3063 127),Z6149,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z247,(R Z4168 u78 78),(R Z7200 u18 18),Z247⟩,⟨Z1343,(R Z4954 u76 76),Z1343,Z1343⟩,⟨(R (R Z2267 u36 36) u48 48),(R Z5564 u90 90),(R (R Z2267 u36 36) u48 48),(R (R Z2267 u36 36) u48 48)⟩,⟨(R u127 Z3257 127),(R Z6522 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z472,(R Z4476 u36 36),Z7343,Z472⟩,⟨Z1514,(R (R Z5055 u76 76) u126 126),Z1514,Z1514⟩,⟨(R u49 Z2543 49),(R Z5732 u106 106),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3524,(R Z6752 u18 18),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z732 15),(R Z4656 u106 106),Z7687,(R u15 Z732 15)⟩,⟨Z1809,(R Z5170 u78 78),Z1809,Z1809⟩,⟨(R u63 Z2811 63),(R Z5844 u106 106),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3718,(R Z6915 u18 18),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4038,Z7124,(R u65 Z66 65)⟩,⟨(R u88 Z1159 88),(R Z4863 u36 36),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2135,(R Z5470 u36 36),Z2135,Z2135⟩,⟨Z3113,(R Z6198 u18 18),Z3113,Z3113⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4276 u36 36) u86 86),(R Z7237 u18 18),(R u15 Z308 15)⟩,⟨Z1392,(R (R Z4976 u76 76) u90 90),Z1392,Z1392⟩,⟨Z2338,(R (R Z5586 u90 90) u126 126),Z2338,Z2338⟩,⟨Z3317,Z6583,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z517 15),Z4524,Z7424,(R u15 Z517 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5088 u78 78) u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2598 49),(R (R (R Z5760 u36 36) u38 38) u126 126),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3566,Z6816,Z3566,Z3566⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4708 u126 126),(R Z7727 u116 116),(R (R u79 Z757 79) u111 111)⟩,⟨Z1871,(R (R Z5327 u86 86) u90 90),Z1871,Z1871⟩,⟨(R u40 Z2862 40),(R Z5962 u18 18),(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3746,(R Z6979 u116 116),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4084 u36 36) u76 76),Z7151,(R u65 Z127 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4897 u126 126),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2152,(R (R Z5520 u90 90) u126 126),Z2152,Z2152⟩,⟨(R u127 Z3164 127),(R Z6231 u18 18),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u40 Z357 40),Z4328,(R Z7255 u18 18),(R u40 Z357 40)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5005 u76 76) u106 106),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5623 u38 38),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3376,Z6671,Z3376,Z3376⟩⟩,⟨⟨Z585,(R Z4560 u36 36),Z7596,Z585⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5118 u38 38) u78 78),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2700,(R Z5781 u36 36),Z2700,Z2700⟩,⟨Z3632,Z6837,Z3632,Z3632⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4746 u76 76),Z7762,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1955,(R (R Z5353 u36 36) u86 86),Z1955,Z1955⟩,⟨(R u113 Z2955 113),Z6015,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3823,Z7022,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3879,(R Z7051 u18 18),(R u1 Z12 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4806 u106 106),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2015,(R (R Z5384 u38 38) u86 86),Z2015,Z2015⟩,⟨(R u63 Z3024 63),Z6095,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4138 u78 78),(R (R Z7185 u18 18) u116 116),(R u1 Z211 1)⟩,⟨Z1292,(R (R Z4939 u76 76) u86 86),Z1292,Z1292⟩,⟨(R Z2236 u111 111),(R (R Z5549 u36 36) u90 90),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u63 Z3238 63),Z6406,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4422,(R (R Z7290 u18 18) u116 116),(R u65 Z440 65)⟩,⟨Z1502,(R Z5030 u76 76),Z1502,Z1502⟩,⟨(R u113 Z2530 113),(R Z5715 u36 36),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3460,Z6729,Z3460,Z3460⟩⟩,⟨⟨Z690,(R Z4622 u106 106),Z7666,Z690⟩,⟨(R Z1762 u106 106),(R (R Z5155 u36 36) u78 78),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2777 u38 38),(R Z5820 u106 106),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3691,(R Z6901 u18 18),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4006,Z7108,(R u65 Z34 65)⟩,⟨Z1096,(R Z4839 u36 36),Z1096,Z1096⟩,⟨Z2087,(R (R Z5422 u38 38) u90 90),Z2087,Z2087⟩,⟨Z3085,(R Z6159 u116 116),Z3085,Z3085⟩⟩,⟨⟨Z264,(R Z4182 u78 78),(R Z7218 u18 18),Z264⟩,⟨Z1366,(R Z4961 u76 76),Z1366,Z1366⟩,⟨Z2276,(R (R Z5569 u90 90) u106 106),Z2276,Z2276⟩,⟨Z3264,Z6546,Z3264,Z3264⟩⟩,⟨⟨Z481,(R Z4488 u106 106),Z7353,Z481⟩,⟨Z1518,(R (R Z5075 u78 78) u86 86),Z1518,Z1518⟩,⟨(R u49 Z2549 49),(R (R Z5737 u106 106) u126 126),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3533,(R Z6756 u18 18),Z3533,Z3533⟩⟩,⟨⟨(R u15 Z737 15),(R Z4666 u106 106),Z7692,(R u15 Z737 15)⟩,⟨Z1815,(R (R Z5176 u78 78) u106 106),Z1815,Z1815⟩,⟨(R u127 Z2834 127),(R (R Z5852 u106 106) u126 126),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3725,(R Z6929 u116 116),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4047 u126 126),Z7128,(R u65 Z70 65)⟩,⟨Z1168,(R Z4868 u38 38),Z1168,Z1168⟩,⟨Z2140,(R Z5488 u106 106),Z2140,Z2140⟩,⟨Z3120,(R Z6210 u18 18),Z3120,Z3120⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4288 u86 86) u106 106),(R Z7242 u18 18),(R u79 Z328 79)⟩,⟨Z1397,(R Z4980 u76 76),Z1397,Z1397⟩,⟨(R Z2345 u111 111),(R Z5598 u36 36),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3321,Z6607,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z550 79),Z4534,Z7433,(R u79 Z550 79)⟩,⟨Z1606,(R (R Z5103 u78 78) u90 90),Z1606,Z1606⟩,⟨(R u113 Z2634 113),(R Z5766 u36 36),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3589,Z6820,Z3589,Z3589⟩⟩,⟨⟨(R u15 Z761 15),(R Z4728 u126 126),Z7732,(R u15 Z761 15)⟩,⟨(R Z1896 u38 38),(R (R (R Z5331 u38 38) u86 86) u90 90),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u88 Z2889 88),Z5978,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3767,Z6983,Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z139,(R Z4098 u76 76),Z7162,Z139⟩,⟨Z1254,(R (R (R Z4905 u76 76) u78 78) u86 86),Z1254,Z1254⟩,⟨Z2156,(R Z5530 u90 90),Z2156,Z2156⟩,⟨Z3186,Z6250,Z3186,Z3186⟩⟩,⟨⟨(R u40 Z371 40),(R Z4342 u106 106),(R Z7263 u18 18),(R u40 Z371 40)⟩,⟨Z1470,(R (R Z5011 u76 76) u126 126),Z1470,Z1470⟩,⟨(R u112 Z2493 112),Z5650,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3397,Z6687,Z3397,Z3397⟩⟩,⟨⟨Z618,(R Z4570 u36 36),Z7634,Z618⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5128 u36 36) u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2727 113),(R (R Z5788 u36 36) u126 126),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3639,Z6870,Z3639,Z3639⟩⟩,⟨⟨Z935,(R (R Z4752 u78 78) u86 86),Z7768,Z935⟩,⟨Z1959,(R (R Z5363 u36 36) u86 86),Z1959,Z1959⟩,⟨Z2966,Z6023,Z2966,Z2966⟩,⟨Z3847,Z7033,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3883,Z7058,(R u65 Z21 65)⟩,⟨Z1026,(R (R Z4817 u38 38) u90 90),Z1026,Z1026⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R Z5390 u86 86) u106 106),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u127 Z3045 127),Z6106,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4146 u78 78),(R Z7190 u18 18),(R u65 Z226 65)⟩,⟨Z1300,(R (R (R Z4943 u38 38) u76 76) u86 86),Z1300,Z1300⟩,⟨(R Z2241 u111 111),(R (R Z5553 u38 38) u90 90),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3247 63),Z6450,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4432 u36 36),Z7296,(R u65 Z449 65)⟩,⟨Z1506,(R (R Z5037 u76 76) u106 106),Z1506,Z1506⟩,⟨(R u113 Z2534 113),(R Z5719 u38 38),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3465,Z6737,Z3465,Z3465⟩⟩,⟨⟨Z694,Z4630,Z7677,Z694⟩,⟨(R Z1788 u36 36),(R (R Z5159 u38 38) u78 78),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2800 u126 126),(R Z5827 u126 126),(R Z2800 u126 126),(R Z2800 u126 126)⟩,⟨Z3697,(R Z6906 u18 18),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4014 u38 38),Z7114,(R u1 Z39 1)⟩,⟨Z1129,Z4853,Z1129,Z1129⟩,⟨Z2108,Z5431,Z2108,Z2108⟩,⟨Z3092,(R Z6170 u18 18),Z3092,Z3092⟩⟩,⟨⟨Z286,(R (R Z4258 u86 86) u90 90),(R Z7228 u18 18),Z286⟩,⟨Z1375,(R (R Z4967 u76 76) u90 90),Z1375,Z1375⟩,⟨Z2300,(R Z5574 u90 90),Z2300,Z2300⟩,⟨(R u63 Z3269 63),(R Z6558 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z485,Z4506,Z7366,Z485⟩,⟨(R (R (R Z1549 u78 78) u90 90) u126 126),(R (R (R Z5079 u38 38) u78 78) u86 86),(R (R (R Z1549 u78 78) u90 90) u126 126),(R (R (R Z1549 u78 78) u90 90) u126 126)⟩,⟨(R u113 Z2575 113),Z5750,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3540,(R Z6762 u18 18),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z744 79),Z4676,Z7696,(R u79 Z744 79)⟩,⟨Z1853,(R Z5181 u78 78),Z1853,Z1853⟩,⟨(R u127 Z2846 127),(R Z5862 u126 126),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3733,Z6935,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4058 u76 76) u86 86),Z7133,(R u1 Z90 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z4874 u38 38),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2144,(R (R Z5493 u106 106) u126 126),Z2144,Z2144⟩,⟨Z3124,(R Z6218 u18 18),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z340 79),(R Z4302 u86 86),(R Z7246 u18 18),(R u79 Z340 79)⟩,⟨Z1404,(R (R Z4984 u76 76) u106 106),Z1404,Z1404⟩,⟨Z2355,Z5605,Z2355,Z2355⟩,⟨Z3326,Z6622,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z557 79),Z4546,Z7442,(R u79 Z557 79)⟩,⟨(R Z1630 u24 24),(R (R Z5107 u78 78) u90 90),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2652,(R (R Z5771 u36 36) u106 106),Z2652,Z2652⟩,⟨Z3613,(R Z6826 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R (R Z4735 u76 76) u86 86),Z7742,(R u112 (R u79 Z793 79) 112)⟩,⟨Z1901,(R (R (R Z5339 u86 86) u90 90) u126 126),Z1901,Z1901⟩,⟨(R u49 Z2921 49),Z5991,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3795,Z6988,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4110 u76 76),Z7166,(R Z162 u20 20)⟩,⟨Z1260,(R (R Z4909 u76 76) u78 78),Z1260,Z1260⟩,⟨Z2189,(R Z5534 u90 90),Z2189,Z2189⟩,⟨Z3196,Z6290,Z3196,Z3196⟩⟩,⟨⟨(R u88 Z391 88),(R Z4368 u126 126),(R Z7271 u18 18),(R u88 Z391 88)⟩,⟨Z1480,(R (R Z5015 u36 36) u76 76),Z1480,Z1480⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),(R Z5662 u126 126),(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3418,(R Z6702 u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z622 15),(R Z4579 u36 36),(R Z7640 u116 116),(R u15 Z622 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5139 u38 38) u78 78),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2738 113),(R (R Z5796 u38 38) u106 106),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3645,Z6883,Z3645,Z3645⟩⟩,⟨⟨(R u84 Z950 84),(R (R Z4759 u38 38) u78 78),Z7807,(R u84 Z950 84)⟩,⟨Z1969,(R Z5370 u86 86),Z1969,Z1969⟩,⟨Z2984,(R Z6035 u18 18),Z2984,Z2984⟩,⟨Z3860,(R Z7037 u18 18),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3974 u76 76),Z7069,(R u65 Z25 65)⟩,⟨(R Z1070 u86 86),(R Z4823 u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R (R Z5401 u86 86) u106 106),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48)⟩,⟨(R u127 Z3056 127),Z6131,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4158 u78 78),(R Z7196 u18 18),(R u65 Z237 65)⟩,⟨(R Z1310 u18 18),(R (R Z4949 u76 76) u86 86),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2252,(R (R (R Z5558 u38 38) u90 90) u126 126),Z2252,Z2252⟩,⟨(R u127 Z3252 127),(R Z6482 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z459,(R Z4466 u126 126),Z7334,Z459⟩,⟨Z1510,(R Z5042 u76 76),Z1510,Z1510⟩,⟨(R u113 Z2538 113),Z5726,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3503,Z6746,Z3503,Z3503⟩⟩,⟨⟨(R u15 Z726 15),(R Z4646 u126 126),Z7681,(R u15 Z726 15)⟩,⟨Z1798,(R (R Z5165 u78 78) u106 106),Z1798,Z1798⟩,⟨(R (R Z2804 u86 86) u126 126),(R Z5838 u106 106),(R (R Z2804 u86 86) u126 126),(R (R Z2804 u86 86) u126 126)⟩,⟨Z3707,(R Z6911 u18 18),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4024 u106 106),Z7118,(R u65 Z62 65)⟩,⟨(R Z1153 u24 24),(R (R Z4859 u36 36) u38 38),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2130 u106 106),(R Z5447 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3101,(R Z6186 u18 18),Z3101,Z3101⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4266 u86 86),(R Z7233 u18 18),(R (R Z297 u78 78) u86 86)⟩,⟨Z1387,(R (R Z4971 u76 76) u90 90),Z1387,Z1387⟩,⟨Z2326,(R Z5579 u90 90),Z2326,Z2326⟩,⟨(R u127 (R u112 Z3296 112) 127),Z6567,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R Z4516 u36 36),Z7397,(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5083 u78 78) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2594,(R (R Z5755 u36 36) u38 38),Z2594,Z2594⟩,⟨Z3559,Z6777,Z3559,Z3559⟩⟩,⟨⟨(R u79 Z749 79),Z4698,(R Z7720 u116 116),(R u79 Z749 79)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5314 u86 86),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u127 Z2852 127),Z5954,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3739,Z6973,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4074 u76 76),Z7139,(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z4887 u106 106),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2148,(R (R Z5511 u36 36) u90 90),Z2148,Z2148⟩,⟨(R u63 Z3139 63),(R Z6225 u18 18),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4312 u86 86) u126 126),(R Z7251 u18 18),(R u79 Z346 79)⟩,⟨Z1413,(R Z4999 u76 76),Z1413,Z1413⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z5611 u36 36),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3353,Z6659,Z3353,Z3353⟩⟩,⟨⟨Z579,(R (R Z4553 u36 36) u38 38),Z7573,Z579⟩,⟨(R u88 Z1647 88),(R (R Z5112 u78 78) u90 90),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z5776 u36 36),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3617,Z6830,Z3617,Z3617⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4741 u36 36) u76 76),(R Z7756 u116 116),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1917,(R (R Z5345 u86 86) u106 106),Z1917,Z1917⟩,⟨(R u113 Z2946 113),Z6006,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3810,Z6995,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z4118 u76 76) u126 126),(R Z7171 u116 116),(R (R Z167 u20 20) u36 36)⟩,⟨Z1280,(R (R Z4913 u76 76) u78 78),Z1280,Z1280⟩,⟨Z2214,(R Z5539 u90 90),Z2214,Z2214⟩,⟨Z3201,Z6311,Z3201,Z3201⟩⟩,⟨⟨Z406,(R (R Z4386 u38 38) u90 90),(R Z7281 u18 18),Z406⟩,⟨Z1491,(R (R (R Z5020 u36 36) u76 76) u126 126),Z1491,Z1491⟩,⟨(R u49 Z2515 49),(R (R Z5679 u38 38) u126 126),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3437,Z6711,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4588 u36 36) u126 126),Z7647,(R u79 Z658 79)⟩,⟨(R Z1737 u38 38),(R Z5145 u78 78),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2745 113),(R (R (R Z5801 u38 38) u106 106) u126 126),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3661,Z6889,Z3661,Z3661⟩⟩,⟨⟨(R u88 (R u84 Z997 84) 88),(R Z4765 u78 78),Z7836,(R u88 (R u84 Z997 84) 88)⟩,⟨(R Z1973 u104 104),(R (R Z5374 u36 36) u86 86),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2990,Z6062,Z2990,Z2990⟩,⟨Z3866,(R Z7042 u18 18),Z3866,Z3866⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31459 ok31459)
