import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s22522 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 57349) (lf 57349)) (node (lf 57727112224777) (lf 11275206696) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912858300615) (lf 891820491177246788) (lf 114912858300615) (lf 114912858300615)) (node (lf 16443662547) (lf 134153707094086) (lf 16443662547) (lf 16443662547))) (node (node (lf 92368641532038) (lf 136350381572160) (lf 92368641532038) (lf 92368641532038)) (node (lf 7583637521) (lf 12214337590) (lf 7583637521) (lf 7583637521)) (node (lf 134704470204565) (lf 114358336749576) (lf 134704470204565) (lf 134704470204565)) (lf 8389615707)) (node (node (lf 116558702747794) (lf 1134986279256981520) (lf 116558702747794) (lf 116558702747794)) (node (lf 66524279136297) (lf 138546787516488) (lf 66524279136297) (lf 66524279136297)) (node (lf 778319) (lf 114359142055956) (lf 778319) (lf 778319)) (lf 8658034801)) (node (node (lf 1319055) (lf 756690503600504860) (lf 1319055) (lf 1319055)) (node (lf 1564859) (lf 882810540257738772) (lf 1564859) (lf 1564859)) (node (lf 16040911015) (lf 7674692309255023198258) (lf 16040911015) (lf 16040911015)) (lf 3359035))) (node (node (node (lf 1597579) (lf 3375485) (lf 1597579) (lf 1597579)) (node (lf 102815948431499) (lf 11543248940) (lf 102815948431499) (lf 102815948431499)) (node (lf 62127843385361) (lf 14966898758) (lf 62127843385361) (lf 62127843385361)) (lf 136905641320661)) (node (node (lf 9887652997286160605188) (lf 123158389456992) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 837769598262853778) (lf 138550948364346) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9076798001593970114710) (lf 11140382732) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 114852675792889672658288700)) (node (node (lf 84626873552489231146975240) (lf 94565516541976) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16644513960) (lf 138552827412566) (lf 16644513960) (lf 16644513960)) (node (lf 1153045214564941984) (lf 882803388063301668) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3285391)) (node (node (lf 4362346525) (lf 837755300114546716) (lf 4362346525) (lf 4362346525)) (node (lf 11953940559313576148996) (lf 122610311200804) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136355080077480) (lf 103366441533496) (lf 136355080077480) (lf 136355080077480)) (lf 3342663))) (node (node (node (lf 13221666949) (lf 10939662360) (lf 13221666949) (lf 13221666949)) (node (lf 59926403964941) (lf 12482723886) (lf 59926403964941) (lf 59926403964941)) (node (lf 118211795902611) (lf 15570821224) (lf 118211795902611) (lf 118211795902611)) (lf 7986667575)) (node (node (lf 936836693155233928) (lf 819734300642885648) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 4094107669) (lf 16643981376) (lf 4094107669) (lf 4094107669)) (node (lf 53332555817045) (lf 15570108428) (lf 53332555817045) (lf 53332555817045)) (lf 9445872513900345131228)) (node (node (lf 14698111123) (lf 113254932676632) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150619963546) (lf 9298276022413756923988) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892515) (lf 13288128548) (lf 1892515) (lf 1892515)) (lf 3408153)) (node (node (lf 1466531) (lf 117658213859356) (lf 1466531) (lf 1466531)) (node (lf 1035945575395639430) (lf 860290894866645042) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727060930605) (lf 8560226100085774745656) (lf 68727060930605) (lf 68727060930605)) (lf 3227987))) (node (node (node (lf 7305658333200028598407) (lf 13086752814) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3154485289) (lf 14630469678) (lf 3154485289) (lf 3154485289)) (node (lf 64327135158293) (lf 801715503818375176) (lf 64327135158293) (lf 64327135158293)) (lf 13872496543863466164280)) (node (node (lf 12013756563) (lf 954842291477413904) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 1135043453861691456) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733455517) (lf 97866467393556) (lf 121510733455517) (lf 121510733455517)) (lf 2105535)) (node (node (lf 121508719763613) (lf 14630469656) (lf 121508719763613) (lf 121508719763613)) (node (lf 8389107757) (lf 1004418174752014344) (lf 8389107757) (lf 8389107757)) (node (lf 15906709733) (lf 101166210285606) (lf 15906709733) (lf 15906709733)) (lf 3178789)) (node (node (lf 8486322021408760414342) (lf 94569274638376) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12175256455500754599946) (lf 882810542673657912) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584210991) (lf 9003002003250161090620) (lf 7584210991) (lf 7584210991)) (lf 3440993)))) (node (node (node (node (lf 155659) (lf 3506545) (lf 155659) (lf 155659)) (node (lf 101716168335497) (lf 837764092583591980) (lf 101716168335497) (lf 101716168335497)) (node (lf 113813078204559) (lf 936856487451033668) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315731) (lf 127556905664586) (lf 16846315731) (lf 16846315731))) (node (node (lf 2885787659) (lf 10939662408) (lf 2885787659) (lf 2885787659)) (node (lf 1466419) (lf 116560447045686) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 134149546344456) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16980599019)) (node (node (lf 1237015) (lf 10469212184) (lf 1237015) (lf 1237015)) (node (lf 8120705081) (lf 123159127523406) (lf 8120705081) (lf 8120705081)) (node (lf 1827023) (lf 120956211920916) (lf 1827023) (lf 1827023)) (lf 8657969217)) (node (node (lf 1269903) (lf 9297933718055750565916) (lf 1269903) (lf 1269903)) (node (lf 4362543137) (lf 105015306240036) (lf 4362543137) (lf 4362543137)) (node (lf 9076870068535266164902) (lf 107764085456946) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408193))) (node (node (node (lf 872488965) (lf 3539325) (lf 872488965) (lf 872488965)) (node (lf 1053944578930204834) (lf 94565516771372) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 15034097870) (lf 14966931530) (lf 15034097870) (lf 15034097870)) (lf 136905641205973)) (node (node (lf 9731956871) (lf 79169132363792) (lf 9731956871) (lf 9731956871)) (node (lf 8929061901273685835922) (lf 113254932742208) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357961242) (lf 11945787404) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 139105067245805)) (node (node (lf 10330428900450345598984) (lf 123151745138712) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 94905178124558541550665754) (lf 138553095848026) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876645) (lf 1098976173398310948) (lf 876645) (lf 876645)) (lf 3449251)) (node (node (lf 6509830169) (lf 954848888547180572) (lf 6509830169) (lf 6509830169)) (node (lf 116561454579844) (lf 1004410480183771174) (lf 116561454579844) (lf 116561454579844)) (node (lf 7449960491) (lf 7453367412465659838520) (lf 7449960491) (lf 7449960491)) (lf 3162443))) (node (node (node (lf 4764803079) (lf 954870333855924252) (lf 4764803079) (lf 4764803079)) (node (lf 33538124849165) (lf 117653516058670) (lf 33538124849165) (lf 33538124849165)) (node (lf 133605361344659) (lf 16376127604) (lf 133605361344659) (lf 133605361344659)) (lf 16712130743)) (node (node (lf 114359947894920) (lf 954842291477266448) (lf 114359947894920) (lf 114359947894920)) (node (lf 7852204053) (lf 116555749425216) (lf 7852204053) (lf 7852204053)) (node (lf 51133398294557) (lf 801722100888141844) (lf 51133398294557) (lf 51133398294557)) (lf 9335178535360133824700)) (node (node (lf 1286173) (lf 123151745286168) (lf 1286173) (lf 1286173)) (node (lf 35738222026797) (lf 1135030259722092640) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990851) (lf 990906273405468708) (lf 1990851) (lf 1990851)) (lf 3522841)) (node (node (lf 30239724199943) (lf 136349911810076) (lf 30239724199943) (lf 30239724199943)) (node (lf 40136939708425) (lf 891817741525762098) (lf 40136939708425) (lf 40136939708425)) (node (lf 13429788191944845590572) (lf 127555697705016) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3359063))) (node (node (node (lf 40133852274697) (lf 136350381572142) (lf 40133852274697) (lf 40133852274697)) (node (lf 4362461225) (lf 16912449582) (lf 4362461225) (lf 4362461225)) (node (lf 64327135043605) (lf 1098953083654012936) (lf 64327135043605) (lf 64327135043605)) (lf 136905775554745)) (node (node (lf 1220629) (lf 1116971880478670864) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 14630469704) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103322218653) (lf 8560117993903508357140) (lf 139103322218653) (lf 139103322218653)) (lf 2056383)) (node (node (lf 8117414157133615939732) (lf 16912449560) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 139100906021037) (lf 1044940126038065160) (lf 139100906021037) (lf 139100906021037)) (node (lf 15906676933) (lf 6789203553321033809962) (lf 15906676933) (lf 15906676933)) (lf 3326245)) (node (node (lf 31338833174565) (lf 11274666024) (lf 31338833174565) (lf 31338833174565)) (node (lf 129207314800843) (lf 936853738202202168) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407344877774) (lf 115461874925636) (lf 131407344877774) (lf 131407344877774)) (lf 3539297)))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 1204357) (lf 1204357)) (node (lf 101166412513416) (lf 954857684640055340) (lf 101166412513416) (lf 101166412513416)) (node (lf 8781650092016033906830) (lf 14966882372) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 9003002014245277368400) (lf 2007157) (lf 2007157))) (node (node (lf 11476885643) (lf 15033720928) (lf 11476885643) (lf 11476885643)) (node (lf 7718002739) (lf 1135007169977909302) (lf 7718002739) (lf 7718002739)) (node (lf 12617996332616565440534) (lf 93461307228172) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 16846315707)) (node (node (lf 5838921751) (lf 1134992876326060056) (lf 5838921751) (lf 5838921751)) (node (lf 66524816023593) (lf 119860995244116) (lf 66524816023593) (lf 66524816023593)) (node (lf 12987084341976450695200) (lf 9003001981259928535060) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 17249018081)) (node (node (lf 1564823) (lf 1008892084880785436) (lf 1564823) (lf 1564823)) (node (lf 614467) (lf 107764957872164) (lf 614467) (lf 614467)) (node (lf 108807751488355205487820840) (lf 114361155321906) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3547567))) (node (node (node (lf 1409392645) (lf 107212047761424) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 11543642156) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 14966980688) (lf 1728595) (lf 1728595)) (lf 1135043461982863572)) (node (node (lf 44531361898505) (lf 756683905322778640) (lf 44531361898505) (lf 44531361898505)) (node (lf 7852204083) (lf 136347495497792) (lf 7852204083) (lf 7852204083)) (node (lf 120410684874907) (lf 12348489740) (lf 120410684874907) (lf 120410684874907)) (lf 141304224719085)) (node (node (lf 3959660571) (lf 100060390408216) (lf 3959660571) (lf 3959660571)) (node (lf 103916399583387) (lf 16643981424) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892581) (lf 1044936275599491108) (lf 1892581) (lf 1892581)) (lf 3293449)) (node (node (lf 15100813469) (lf 1116978477548437532) (lf 15100813469) (lf 15100813469)) (node (lf 1630279) (lf 1004423674323501094) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 8707746009480191049784) (lf 15906726091) (lf 15906726091)) (lf 3342667))) (node (node (node (lf 9597689991) (lf 92369916002344) (lf 9597689991) (lf 9597689991)) (node (lf 12617883818) (lf 138546787123246) (lf 12617883818) (lf 12617883818)) (node (lf 8929206032956583854226) (lf 666607512983797768) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 16577781943)) (node (node (lf 5570256915) (lf 1116971880478523408) (lf 5570256915) (lf 5570256915)) (node (lf 7852040213) (lf 1117010363385823296) (lf 7852040213) (lf 7852040213)) (node (lf 68725987057693) (lf 936830091722522644) (lf 68725987057693) (lf 68725987057693)) (lf 1007735)) (node (node (lf 51131384569869) (lf 589848) (lf 51131384569869) (lf 51131384569869)) (node (lf 8389107771) (lf 105012487356424) (lf 8389107771) (lf 8389107771)) (node (lf 7047258181) (lf 14764703780) (lf 7047258181) (lf 7047258181)) (lf 3473693)) (node (node (lf 88859811120685952419553314) (lf 9150539909450900865052) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729796874309) (lf 1004418177570586674) (lf 57729796874309) (lf 57729796874309)) (node (lf 138554371817700) (lf 107764756545596) (lf 138554371817700) (lf 138554371817700)) (lf 3539287))) (node (node (node (lf 79791760605864921497911300) (lf 10939334720) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7583686673) (lf 123152819290158) (lf 7583686673) (lf 7583686673)) (node (lf 134705007206611) (lf 9002812823478508863496) (lf 134705007206611) (lf 134705007206611)) (lf 136905641238713)) (node (node (lf 1946361877) (lf 119856431841296) (lf 1946361877) (lf 1946361877)) (node (lf 1515577) (lf 16912449608) (lf 1515577) (lf 1515577)) (node (lf 9298167940976811344028) (lf 107762072190996) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 1958111)) (node (node (lf 270359) (lf 117655261069336) (lf 270359) (lf 270359)) (node (lf 138551150198956) (lf 105015306240012) (lf 138551150198956) (lf 138551150198956)) (node (lf 7047274567) (lf 9002839863767970807850) (lf 7047274567) (lf 7047274567)) (lf 3195179)) (node (node (lf 7046766631) (lf 819747495453573160) (lf 7046766631) (lf 7046766631)) (node (lf 981897982089117834) (lf 14966784056) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584161873) (lf 134153572876356) (lf 7584161873) (lf 7584161873)) (lf 3342691)))) (node (node (node (node (lf 1335431) (lf 3506553) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 100067101294636) (lf 1400875) (lf 1400875)) (node (lf 62128917192783) (lf 1098986074036666436) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121131093) (lf 134155183489116) (lf 8121131093) (lf 8121131093))) (node (node (lf 80999653353768227677749252) (lf 1008922877850550356) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102816619585683) (lf 102262098100282) (lf 102816619585683) (lf 102816619585683)) (node (lf 118211661586583) (lf 294924) (lf 118211661586583) (lf 118211661586583)) (lf 9298289549712696230074)) (node (node (lf 14429642887) (lf 11274616856) (lf 14429642887) (lf 14429642887)) (node (lf 12416630952) (lf 138552693194836) (lf 12416630952) (lf 12416630952)) (node (lf 123709890896033) (lf 828755793682972708) (lf 123709890896033) (lf 123709890896033)) (lf 3195139)) (node (node (lf 8191210140627507527822) (lf 100066027552796) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663171) (lf 122609103093796) (lf 1663171) (lf 1663171)) (node (lf 136904835899561) (lf 134152364916786) (lf 136904835899561) (lf 136904835899561)) (lf 3260741))) (node (node (node (lf 4630683653) (lf 107212048302096) (lf 4630683653) (lf 4630683653)) (node (lf 7315234859) (lf 100060390408238) (lf 7315234859) (lf 7315234859)) (node (lf 102158438020456222141603906) (lf 1004423677276291154) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 8121147507)) (node (node (lf 5435957257) (lf 6715389541134645952528) (lf 5435957257) (lf 5435957257)) (node (lf 3422855189) (lf 14362001472) (lf 3422855189) (lf 3422855189)) (node (lf 9224371956933029675162) (lf 13959299084) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 139104664527069)) (node (node (lf 10537361547) (lf 12482723864) (lf 10537361547) (lf 10537361547)) (node (lf 138001260109995) (lf 963886876006727764) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876131) (lf 990895278289027108) (lf 1876131) (lf 1876131)) (lf 3244301)) (node (node (lf 352291) (lf 1008892084880998428) (lf 352291) (lf 352291)) (node (lf 98531217821732469624815622) (lf 12819185706) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16846250187) (lf 8560181064089500958776) (lf 16846250187) (lf 16846250187)) (lf 3490127))) (node (node (node (lf 11208351879) (lf 107213658914856) (lf 11208351879) (lf 11208351879)) (node (lf 15839232173) (lf 136347495497774) (lf 15839232173) (lf 15839232173)) (node (lf 64327672045651) (lf 6567707497755597504520) (lf 64327672045651) (lf 64327672045651)) (lf 70926621122665)) (node (node (lf 12013707411) (lf 819734304535265296) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 1117015860944044096) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709890978005) (lf 9002776801278559600660) (lf 123709890978005) (lf 123709890978005)) (lf 2105595)) (node (node (lf 103914386186389) (lf 136347495497752) (lf 103914386186389) (lf 103914386186389)) (node (lf 8389140541) (lf 882810539452432392) (lf 8389140541) (lf 8389140541)) (node (lf 7315693605) (lf 1098999263142838308) (lf 7315693605) (lf 7315693605)) (lf 3408159)) (node (node (lf 127005875314855) (lf 1134992876326748188) (lf 127005875314855) (lf 127005875314855)) (node (lf 99135754491495030974873608) (lf 1044940128856637490) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 138554371768492) (lf 120958896275516) (lf 138554371768492) (lf 138554371768492)) (lf 3277149))) (node (node (node (lf 756683911430455428) (lf 548928) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7583834157) (lf 138546787516462) (lf 7583834157) (lf 7583834157)) (node (lf 134704470319253) (lf 103363220307976) (lf 134704470319253) (lf 134704470319253)) (lf 1121531563521933496)) (node (node (lf 117108525670547) (lf 954842293356625936) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737953558569) (lf 117655261069384) (lf 35737953558569) (lf 35737953558569)) (node (lf 1826911) (lf 8117459186528457113620) (lf 1826911) (lf 1826911)) (lf 8658067577)) (node (node (lf 778263) (lf 123152819290136) (lf 778263) (lf 778263)) (node (lf 532543) (lf 1564684) (lf 532543) (lf 532543)) (node (lf 16577798375) (lf 6936804531906789441586) (lf 16577798375) (lf 16577798375)) (lf 3244337)) (node (node (lf 2751766537) (lf 954855485616947240) (lf 2751766537) (lf 2751766537)) (node (lf 1695823) (lf 1004418178241675324) (lf 1695823) (lf 1695823)) (node (lf 7852679219) (lf 114362497499206) (lf 7852679219) (lf 7852679219)) (lf 3342697))))) (node (node (node (node (node (lf 90117) (lf 3441009) (lf 90117) (lf 90117)) (node (lf 3825541129) (lf 136350717116456) (lf 3825541129) (lf 3825541129)) (node (lf 131405666967755) (lf 1004411581708681284) (lf 131405666967755) (lf 131405666967755)) (node (lf 16443662515) (lf 9003002008747719229510) (lf 16443662515) (lf 16443662515))) (node (node (lf 92368641532036) (lf 136352529055808) (lf 92368641532036) (lf 92368641532036)) (node (lf 7583834129) (lf 1008906378532094006) (lf 7583834129) (lf 7583834129)) (node (lf 1098999269653364932) (lf 120955406614536) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 8389615675)) (node (node (lf 116558232961156) (lf 85764994203672) (lf 116558232961156) (lf 116558232961156)) (node (lf 66524279136281) (lf 1135043453861691464) (lf 66524279136281) (lf 66524279136281)) (node (lf 1843423) (lf 8117504222524730900500) (lf 1843423) (lf 1843423)) (lf 8658034785)) (node (node (lf 1564833) (lf 9297915703657241051164) (lf 1564833) (lf 1564833)) (node (lf 1564855) (lf 12819005460) (lf 1564855) (lf 1564855)) (node (lf 16577781959) (lf 103366038880306) (lf 16577781959) (lf 16577781959)) (lf 3506491))) (node (node (node (lf 1335443) (lf 3391869) (lf 1335443) (lf 1335443)) (node (lf 129205167038635) (lf 94565516705836) (lf 129205167038635) (lf 129205167038635)) (node (lf 62128917192721) (lf 1098987173548294214) (lf 62128917192721) (lf 62128917192721)) (lf 139104664576213)) (node (node (lf 5301739535) (lf 136350381572208) (lf 5301739535) (lf 5301739535)) (node (lf 1089973376620322978) (lf 981886980865081402) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1794139) (lf 828755793682972684) (lf 1794139) (lf 1794139)) (lf 114852675792889672121417788)) (node (node (lf 10330320810210796666888) (lf 4295344152) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1531963) (lf 123159932829786) (lf 1531963) (lf 1531963)) (node (lf 9445746397716005126304) (lf 891810587452260388) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3293443)) (node (node (lf 6509830173) (lf 85766739329052) (lf 6509830173) (lf 6509830173)) (node (lf 97926681115941660810297348) (lf 127556167467044) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925227) (lf 8560136028093227171896) (lf 1925227) (lf 1925227)) (lf 3375433))) (node (node (node (lf 107762072748165) (lf 13087146008) (lf 107762072748165) (lf 107762072748165)) (node (lf 3020201997) (lf 4832362542) (lf 3020201997) (lf 3020201997)) (node (lf 133605361361107) (lf 15571083368) (lf 133605361361107) (lf 133605361361107)) (lf 16712130803)) (node (node (lf 114358941237384) (lf 79169132544016) (lf 114358941237384) (lf 114358941237384)) (node (lf 7852236857) (lf 16912449600) (lf 7852236857) (lf 7852236857)) (node (lf 68725987057755) (lf 15838576652) (lf 68725987057755) (lf 68725987057755)) (lf 9445872513900345131196)) (node (node (lf 12550627467) (lf 116553870213144) (lf 12550627467) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 1008923971792142422) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990891) (lf 1098987168514752548) (lf 1990891) (lf 1990891)) (lf 3424537)) (node (node (lf 88255274378863047984037892) (lf 119857237147676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466157489704943750) (lf 1004406082942500914) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 110016824881924623630630956) (lf 9002947957855609290808) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3277139))) (node (node (node (lf 1122313) (lf 13086818350) (lf 1122313) (lf 1122313)) (node (lf 4362461229) (lf 15033172014) (lf 4362461229) (lf 4362461229)) (node (lf 64327672045637) (lf 828737101985251336) (lf 64327672045637) (lf 64327672045637)) (lf 13872528070710259417144)) (node (node (lf 14161240211) (lf 963849490866372624) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669479) (lf 13825065032) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103053766813) (lf 9002812830075578630164) (lf 139103053766813) (lf 139103053766813)) (lf 2056439)) (node (node (lf 121508719730837) (lf 15033171992) (lf 121508719730837) (lf 121508719730837)) (node (lf 8389107741) (lf 12818907144) (lf 8389107741) (lf 8389107741)) (node (lf 16443580645) (lf 9002839861568947552294) (lf 16443580645) (lf 16443580645)) (lf 3195173)) (node (node (lf 1035927981061849222) (lf 774711502401011752) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12175328513094792527882) (lf 891817741928415288) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449731119) (lf 108864805060676) (lf 7449731119) (lf 7449731119)) (lf 3473761)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539313) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128105521160359) (lf 94562295332908) (lf 128105521160359) (lf 128105521160359)) (node (lf 8191291231262545068174) (lf 945863686705791044) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846315699) (lf 120960238452816) (lf 16846315699) (lf 16846315699))) (node (node (lf 5033271307) (lf 13087146056) (lf 5033271307) (lf 5033271307)) (node (lf 3959873587) (lf 12214730806) (lf 3959873587) (lf 3959873587)) (node (lf 1098999269653250196) (lf 9003001974662858768392) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 16980599003)) (node (node (lf 3691192343) (lf 981870486713761816) (lf 3691192343) (lf 3691192343)) (node (lf 3825541145) (lf 13825343566) (lf 3825541145) (lf 3825541145)) (node (lf 1843297) (lf 127553281785876) (lf 1843297) (lf 1843297)) (lf 8657838145)) (node (node (lf 1564827) (lf 85766202310684) (lf 1564827) (lf 1564827)) (node (lf 96718788228421268288241696) (lf 122607492284452) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1908841) (lf 9002893911361545863218) (lf 1908841) (lf 1908841)) (lf 3440961))) (node (node (node (lf 1409359877) (lf 3359103) (lf 1409359877) (lf 1409359877)) (node (lf 1053936882281627786) (lf 116559775957036) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 123159329751184) (lf 1004423676739420234) (lf 123159329751184) (lf 123159329751184)) (lf 139104664461525)) (node (node (lf 13892722831) (lf 79172353589264) (lf 13892722831) (lf 13892722831)) (node (lf 4094107699) (lf 117653516124224) (lf 4094107699) (lf 4094107699)) (node (lf 104576584825608357357895706) (lf 990889780730806284) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 139105067180253)) (node (node (lf 10330428900450345582600) (lf 7516569624) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 94905178124558541550600218) (lf 15033303136) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876647) (lf 846777889042399268) (lf 876647) (lf 876647)) (lf 3383707)) (node (node (lf 6509830161) (lf 963856087936139292) (lf 6509830161) (lf 6509830161)) (node (lf 125357547602052) (lf 1004413778718703654) (lf 125357547602052) (lf 125357547602052)) (node (lf 7181262891) (lf 7674728341350577111096) (lf 7181262891) (lf 7181262891)) (lf 3244363))) (node (node (node (lf 2617368583) (lf 1008913529384468508) (lf 2617368583) (lf 2617368583)) (node (lf 59927477723173) (lf 123151745286190) (lf 59927477723173) (lf 59927477723173)) (node (lf 8929206034056162730178) (lf 16376389748) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16577880279)) (node (node (lf 3422724115) (lf 963849490866225168) (lf 3422724115) (lf 3422724115)) (node (lf 4093943829) (lf 1117009263874179136) (lf 4093943829) (lf 4093943829)) (node (lf 68725718605853) (lf 846758097832935444) (lf 68725718605853) (lf 68725718605853)) (lf 9445872510601273245884)) (node (node (lf 33537050976269) (lf 7516717080) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738222026781) (lf 9298276029010826690656) (lf 35738222026781) (lf 35738222026781)) (node (lf 8929278100447367282850) (lf 1062963868517138468) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375389)) (node (node (lf 56628540203047) (lf 138548935098396) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729796874311) (lf 1004413779524010034) (lf 57729796874311) (lf 57729796874311)) (node (lf 13429788193594314358828) (lf 129754720993336) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3424599))) (node (node (node (lf 40134926016521) (lf 100066497396790) (lf 40134926016521) (lf 40134926016521)) (node (lf 7583686697) (lf 116555749425198) (lf 7583686697) (lf 7583686697)) (node (lf 12544308438262509879364) (lf 91268592222216) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 136905775456441)) (node (node (lf 1946329107) (lf 1134986279256588304) (lf 1946329107) (lf 1946329107)) (node (lf 9076653869361651925142) (lf 15033172040) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053717661) (lf 7674692292762348781588) (lf 139103053717661) (lf 139103053717661)) (lf 2023663)) (node (node (lf 990895282853224602) (lf 1008919572671741976) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 139100906021021) (lf 1099000913752653832) (lf 139100906021021) (lf 139100906021021)) (node (lf 16443547845) (lf 97867943788586) (lf 16443547845) (lf 16443547845)) (lf 3162407)) (node (node (lf 22542605918217) (lf 927833887449923624) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410416439435) (lf 12348547128) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129722695761) (lf 120959433146436) (lf 62129722695761) (lf 62129722695761)) (lf 3162467)))) (node (node (node (node (lf 1597573) (lf 3424633) (lf 1597573) (lf 1597573)) (node (lf 127555698237606) (lf 94565516558380) (lf 127555698237606) (lf 127555698237606)) (node (lf 1712209) (lf 1044942878508122180) (lf 1712209) (lf 1712209)) (node (lf 68727597867093) (lf 120960372670546) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13624369291) (lf 1335408) (lf 13624369291) (lf 13624369291)) (node (lf 63225878470707) (lf 102259413745722) (lf 63225878470707) (lf 63225878470707)) (node (lf 12618104422856248672278) (lf 97859890610188) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16846250203)) (node (node (lf 12282159251) (lf 819747494782369816) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023577) (lf 123159530176596) (lf 66524816023577) (lf 66524816023577)) (node (lf 106390194929471084095471648) (lf 828753594659684388) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 141304157634784)) (node (node (lf 1826967) (lf 1116978477548290076) (lf 1826967) (lf 1826967)) (node (lf 680003) (lf 122608700391460) (lf 680003) (lf 680003)) (node (lf 108807456308923179341512744) (lf 9002947954557074407474) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3178821))) (node (node (node (lf 2483134469) (lf 89619861864464) (lf 2483134469) (lf 2483134469)) (node (lf 3020251173) (lf 136350985551916) (lf 3020251173) (lf 3020251173)) (node (lf 50033618231379) (lf 1062972121565462608) (lf 50033618231379) (lf 50033618231379)) (lf 1117027414004498644)) (node (node (lf 1140957193) (lf 756683906530738192) (lf 1140957193) (lf 1140957193)) (node (lf 4094058533) (lf 138546787188800) (lf 4094058533) (lf 4094058533)) (node (lf 138003407855771) (lf 12616957964) (lf 138003407855771) (lf 138003407855771)) (lf 141304224653533)) (node (node (lf 6107144219) (lf 100063074762776) (lf 6107144219) (lf 6107144219)) (node (lf 138001394393259) (lf 16912449648) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925349) (lf 1098979471933243428) (lf 1925349) (lf 1925349)) (lf 3326217)) (node (node (lf 15100813457) (lf 1134992876326354972) (lf 15100813457) (lf 15100813457)) (node (lf 47834058006599) (lf 860285396771553322) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906726059) (lf 9002893914660080746552) (lf 15906726059) (lf 15906726059)) (lf 3359055))) (node (node (node (lf 10134560903) (lf 107213658521640) (lf 10134560903) (lf 10134560903)) (node (lf 129754989961386) (lf 589870) (lf 129754989961386) (lf 129754989961386)) (node (lf 8929206034056095482002) (lf 74769206706184) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16577650871)) (node (node (lf 5570453523) (lf 1134986279256440848) (lf 5570453523) (lf 5570453523)) (node (lf 11363716799950966112276) (lf 1135024762163740736) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 68725718556701) (lf 9932406804) (lf 68725718556701) (lf 68725718556701)) (lf 1007727)) (node (node (lf 85837127663781805736280084) (lf 113254932742168) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570860077) (lf 860268901815189512) (lf 68723570860077) (lf 68723570860077)) (node (lf 7047258149) (lf 15570108452) (lf 7047258149) (lf 7047258149)) (lf 3490077)) (node (node (lf 88859811084653856798556166) (lf 1008892085954936860) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120437257) (lf 12819251250) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307833233580) (lf 108864268189756) (lf 130307833233580) (lf 130307833233580)) (lf 3391835))) (node (node (node (lf 79791760605869319544422404) (lf 13086818368) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 4362444841) (lf 1117015860944044078) (lf 4362444841) (lf 4362444841)) (node (lf 121510330785941) (lf 101164197019656) (lf 121510330785941) (lf 121510330785941)) (lf 141303956185273)) (node (node (lf 46731190542357) (lf 123154966773776) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362543159) (lf 1117009263874179144) (lf 4362543159) (lf 4362543159)) (node (lf 1135030266232520860) (lf 8117450179329202356244) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 1958079)) (node (node (lf 270351) (lf 1008926169741606936) (lf 270351) (lf 270351)) (node (lf 138551150198940) (lf 122607492284428) (lf 138551150198940) (lf 138551150198940)) (node (lf 7047274535) (lf 103365502009386) (lf 7047274535) (lf 7047274535)) (lf 3309867)) (node (node (lf 31338833174537) (lf 9150404808059149271080) (lf 31338833174537) (lf 31338833174537)) (node (lf 1053955576127045770) (lf 1044940129259290680) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 111225898279995991999184976) (lf 9003002007648207601732) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3211625)))) (node (node (node (node (lf 1597575) (lf 3539321) (lf 1597575) (lf 1597575)) (node (lf 90067113590792198824411146) (lf 819749697698054188) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53331750412305) (lf 1099000917779185732) (lf 53331750412305) (lf 53331750412305)) (node (lf 8389566549) (lf 129757942218856) (lf 8389566549) (lf 8389566549))) (node (node (lf 9887652990688889487364) (lf 1135023667417153620) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 133603213631667) (lf 1116994970222854202) (lf 133603213631667) (lf 133603213631667)) (node (lf 1108007568553951430) (lf 120952453365772) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2072701)) (node (node (lf 14429905047) (lf 1116985074618007576) (lf 14429905047) (lf 14429905047)) (node (lf 136351858475176) (lf 119861129461846) (lf 136351858475176) (lf 136351858475176)) (node (lf 141302345375905) (lf 1098971775351734308) (lf 141302345375905) (lf 141302345375905)) (lf 3219847)) (node (node (lf 1318945) (lf 819740901605031964) (lf 1318945) (lf 1318945)) (node (lf 1728707) (lf 122609640030244) (lf 1728707) (lf 1728707)) (node (lf 136355080093924) (lf 9003001997752602951730) (lf 136355080093924) (lf 136355080093924)) (lf 3293509))) (node (node (node (lf 4630814725) (lf 100066497314840) (lf 4630814725) (lf 4630814725)) (node (lf 33538124898341) (lf 12214255662) (lf 33538124898341) (lf 33538124898341)) (node (lf 102158438002440724053245970) (lf 1099000918718709842) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 8121147495)) (node (node (lf 114908697059465) (lf 6862963493724590800912) (lf 114908697059465) (lf 114908697059465)) (node (lf 7852154917) (lf 14630469696) (lf 7852154917) (lf 7852154917)) (node (lf 9224371956933029609626) (lf 1062963868517138444) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 139104664527037)) (node (node (lf 12550643867) (lf 102262098051096) (lf 12550643867) (lf 12550643867)) (node (lf 7010609527555859234970) (lf 9150566961834990714964) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925351) (lf 1098981670956531748) (lf 1925351) (lf 1925351)) (lf 3293453)) (node (node (lf 417827) (lf 85769423749148) (lf 417827) (lf 417827)) (node (lf 1035945575865442498) (lf 14966669354) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16846250155) (lf 9002902921859335503928) (lf 16846250155) (lf 16846250155)) (lf 3539279))) (node (node (node (lf 11208417415) (lf 837764099630121004) (lf 11208417415) (lf 11208417415)) (node (lf 3154468903) (lf 138546787188782) (lf 3154468903) (lf 3154468903)) (node (lf 51132995624981) (lf 81372987424776) (lf 51132995624981) (lf 51132995624981)) (lf 66528306077753)) (node (node (lf 14161191059) (lf 102264245534736) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 1135030259721961536) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103322218715) (lf 6936777493816350752788) (lf 139103322218715) (lf 139103322218715)) (lf 2105591)) (node (node (lf 121508719730843) (lf 138546787188760) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723839311917) (lf 891817738707189768) (lf 68723839311917) (lf 68723839311917)) (node (lf 7852564549) (lf 1099005860212703268) (lf 7852564549) (lf 7852564549)) (lf 3440927)) (node (node (lf 819747502366670982) (lf 9298275991627431346204) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 12101532530700077023240) (lf 1062954527366152242) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1957999) (lf 127555966140476) (lf 1957999) (lf 1957999)) (lf 3318163))) (node (node (node (lf 79174032212100) (lf 1597504) (lf 79174032212100) (lf 79174032212100)) (node (lf 7583670289) (lf 1135043453861691438) (lf 7583670289) (lf 7583670289)) (node (lf 134705007206597) (lf 107761266884616) (lf 134705007206597) (lf 134705007206597)) (lf 1153058410315186360)) (node (node (lf 117108525670533) (lf 963849492611383312) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953558553) (lf 123152819290184) (lf 35737953558553) (lf 35737953558553)) (node (lf 794719) (lf 8560181044298291658772) (lf 794719) (lf 794719)) (lf 8658067569)) (node (node (lf 86441664369572614215221262) (lf 1135030259721961496) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 516155) (lf 1826828) (lf 516155) (lf 516155)) (node (lf 15638257863) (lf 7674674294856513683506) (lf 15638257863) (lf 15638257863)) (lf 3391797)) (node (node (lf 7046766629) (lf 92366493450280) (lf 7046766629) (lf 7046766629)) (node (lf 44535523139655) (lf 12819333180) (lf 44535523139655) (lf 44535523139655)) (node (lf 7718199347) (lf 120959567364166) (lf 7718199347) (lf 7718199347)) (lf 3178861))))) (node (node (node (node (node (lf 286725) (lf 3457393) (lf 286725) (lf 286725)) (node (lf 7046897705) (lf 954855487496159272) (lf 7046897705) (lf 7046897705)) (node (lf 131405666967751) (lf 909834889686761540) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577880275) (lf 115462277578826) (lf 16577880275) (lf 16577880275))) (node (node (lf 1138699) (lf 138549404860480) (lf 1138699) (lf 1138699)) (node (lf 11215908652483279650832) (lf 100063074844726) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 990909030104334484) (lf 127552476479496) (lf 990909030104334484) (lf 990909030104334484)) (lf 8255135803)) (node (node (lf 954848892909928580) (lf 85766202163224) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362543145) (lf 116562057658446) (lf 4362543145) (lf 4362543145)) (node (lf 1827035) (lf 9002947938064399990804) (lf 1827035) (lf 1827035)) (lf 8658034753)) (node (node (lf 1826977) (lf 774704902110019612) (lf 1826977) (lf 1826977)) (node (lf 4362575929) (lf 14966489108) (lf 4362575929) (lf 4362575929)) (node (lf 16577781927) (lf 8117414167024857743410) (lf 16577781927) (lf 16577781927)) (lf 3350935))) (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (node (lf 129204227498123) (lf 1135001672419377196) (lf 129204227498123) (lf 129204227498123)) (node (lf 12396716465226540187664) (lf 1004418179181199434) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 139104933028069)) (node (node (lf 5301985295) (lf 136352529055856) (lf 5301985295) (lf 5301985295)) (node (lf 1089971177395601554) (lf 1008908578629353530) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51133398278219) (lf 11408850956) (lf 51133398278219) (lf 51133398278219)) (lf 114852565098911132447113276)) (node (node (lf 10330428900450345598996) (lf 4832215064) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33539064487979) (lf 14630649946) (lf 33539064487979) (lf 33539064487979)) (node (lf 1153045214564843680) (lf 11945787428) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3318163)) (node (node (lf 2214797329) (lf 10469507100) (lf 2214797329) (lf 2214797329)) (node (lf 11953940565910645915652) (lf 129755190755364) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315742795) (lf 9002857885863061717048) (lf 7315742795) (lf 7315742795)) (lf 3457353))) (node (node (node (lf 1105927) (lf 136352529055768) (lf 1105927) (lf 1105927)) (node (lf 7315234853) (lf 524334) (lf 7315234853) (lf 7315234853)) (node (lf 120410819158163) (lf 15839256684) (lf 120410819158163) (lf 120410819158163)) (lf 16712130791)) (node (node (lf 114359947894926) (lf 79169669414928) (lf 114359947894926) (lf 114359947894926)) (node (lf 3825508373) (lf 113257214492736) (lf 3825508373) (lf 3825508373)) (node (lf 53332555816989) (lf 1098999263142838284) (lf 53332555816989) (lf 53332555816989)) (lf 9445872513900345000124)) (node (node (lf 14698111115) (lf 117653516058648) (lf 14698111115) (lf 14698111115)) (node (lf 1548349) (lf 1008926170815397978) (lf 1548349) (lf 1548349)) (node (lf 1925315) (lf 13556596772) (lf 1925315) (lf 1925315)) (lf 3473689)) (node (node (lf 1368103) (lf 123155772080156) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 882810542271004722) (lf 44535120453701) (lf 44535120453701)) (node (lf 13429734148749317144620) (lf 115461069619256) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3424597))) (node (node (node (lf 40133852209159) (lf 1335342) (lf 40133852209159) (lf 40133852209159)) (node (lf 3154485265) (lf 917550) (lf 3154485265) (lf 3154485265)) (node (lf 51132995510293) (lf 9127100424) (lf 51132995510293) (lf 51132995510293)) (lf 13872528070710125199416)) (node (node (lf 14161436819) (lf 1008885487811166224) (lf 14161436819) (lf 14161436819)) (node (lf 100617327796375) (lf 14227767368) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103322218709) (lf 7674674278363839266836) (lf 139103322218709) (lf 139103322218709)) (lf 2056431)) (node (node (lf 846764701413228692) (lf 917528) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 68723570745373) (lf 14966390792) (lf 68723570745373) (lf 68723570745373)) (node (lf 15638241477) (lf 108862791794726) (lf 15638241477) (lf 15638241477)) (lf 3227941)) (node (node (lf 1384489) (lf 837761893560336424) (lf 1384489) (lf 1384489)) (node (lf 12175328519691862294538) (lf 909832140437930040) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943823) (lf 111063828348996) (lf 16040943823) (lf 16040943823)) (lf 3490145)))) (node (node (node (node (lf 1106053) (lf 3277173) (lf 1106053) (lf 1106053)) (node (lf 128104447402121) (lf 94562832203820) (lf 128104447402121) (lf 128104447402121)) (node (lf 8781650092566125297806) (lf 1004418178778546244) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16309182643) (lf 127557308317776) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033517067) (lf 138551552344136) (lf 5033517067) (lf 5033517067)) (node (lf 7717969971) (lf 138550679928886) (lf 7717969971) (lf 7717969971)) (node (lf 1761367) (lf 81366276538380) (lf 1761367) (lf 1761367)) (lf 16980598971)) (node (node (lf 5838675991) (lf 1008892084880637976) (lf 5838675991) (lf 5838675991)) (node (lf 8120639513) (lf 138552290541646) (lf 8120639513) (lf 8120639513)) (node (lf 12987084341976450695248) (lf 129752305074196) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 17249050873)) (node (node (lf 1826971) (lf 85766739181596) (lf 1826971) (lf 1826971)) (node (lf 565315) (lf 105015708942372) (lf 565315) (lf 565315)) (node (lf 66528037642313) (lf 108863597101106) (lf 66528037642313) (lf 66528037642313)) (lf 3506497))) (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (node (lf 8633913990596238000266) (lf 119858310889516) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14027440272) (lf 1062972121162809418) (lf 14027440272) (lf 14027440272)) (lf 9298276040563618513108)) (node (node (lf 13892706443) (lf 702640711002193936) (lf 13892706443) (lf 13892706443)) (node (lf 3825623077) (lf 123151745351744) (lf 3825623077) (lf 3825623077)) (node (lf 121510733439179) (lf 882806686598234124) (lf 121510733439179) (lf 121510733439179)) (lf 139105067180221)) (node (node (lf 1269787) (lf 136347495284760) (lf 1269787) (lf 1269787)) (node (lf 103916399648939) (lf 136354475212896) (lf 103916399648939) (lf 103916399648939)) (node (lf 942187) (lf 936849882931986468) (lf 942187) (lf 942187)) (lf 3178761)) (node (node (lf 6510092321) (lf 1008892084880932892) (lf 6510092321) (lf 6510092321)) (node (lf 1026937276495052932) (lf 12819152934) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040960235) (lf 107764488110136) (lf 16040960235) (lf 16040960235)) (lf 3260747))) (node (node (node (lf 2617434119) (lf 92369915854888) (lf 2617434119) (lf 2617434119)) (node (lf 59926403915789) (lf 7516717102) (lf 59926403915789) (lf 59926403915789)) (node (lf 8043744303020015894674) (lf 1099000919389798492) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16577880247)) (node (node (lf 5570207763) (lf 1008885487811018768) (lf 5570207763) (lf 5570207763)) (node (lf 7852236837) (lf 1008923970718318656) (lf 7852236837) (lf 7852236837)) (node (lf 68725987057749) (lf 882786895388770324) (lf 68725987057749) (lf 68725987057749)) (lf 1056891)) (node (node (lf 51129237020685) (lf 136347495432216) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723839311931) (lf 122608163479612) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876069) (lf 1098992666072973348) (lf 1876069) (lf 1876069)) (lf 3391773)) (node (node (lf 56628003266567) (lf 927827292662120476) (lf 56628003266567) (lf 56628003266567)) (node (lf 44535120453641) (lf 936853737799548978) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104127639725) (lf 134152767569976) (lf 139104127639725) (lf 139104127639725)) (lf 3473751))) (node (node (node (lf 79790579942186610048679940) (lf 102265520652346) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4362461201) (lf 1117009263874179118) (lf 4362461201) (lf 4362461201)) (node (lf 12544308438262509879316) (lf 93467615510536) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 141303956283625)) (node (node (lf 5704425491) (lf 9664266256) (lf 5704425491) (lf 5704425491)) (node (lf 9076653869361651826838) (lf 917576) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1135030266232520916) (lf 103364025614356) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 2023647)) (node (node (lf 990895282651873428) (lf 113257214492696) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 139100905906333) (lf 105013292728332) (lf 139100905906333) (lf 139100905906333)) (node (lf 1099008067021611204) (lf 9002812842170206535722) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3211559)) (node (node (lf 57727112241189) (lf 954855485616799784) (lf 57727112241189) (lf 57727112241189)) (node (lf 129206509461643) (lf 12819300408) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584194665) (lf 127556503011396) (lf 7584194665) (lf 7584194665)) (lf 3228003)))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 1138823) (lf 1138823)) (node (lf 127554691580040) (lf 1135001672419229740) (lf 127554691580040) (lf 127554691580040)) (node (lf 53331750412361) (lf 1062957277017636932) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389599349) (lf 134154512400466) (lf 8389599349) (lf 8389599349))) (node (node (lf 13624500363) (lf 917571) (lf 13624500363) (lf 13624500363)) (node (lf 63225610002451) (lf 12482773050) (lf 63225610002451) (lf 63225610002451)) (node (lf 12618104422856248573974) (lf 101158828146700) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16846250171)) (node (node (lf 14429642899) (lf 92363272028184) (lf 14429642899) (lf 14429642899)) (node (lf 66524279021593) (lf 14227996756) (lf 66524279021593) (lf 66524279021593)) (node (lf 12987084341976450596896) (lf 11140382756) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3162371)) (node (node (lf 1564815) (lf 1134992876326207516) (lf 1564815) (lf 1564815)) (node (lf 1614019) (lf 108864469516324) (lf 1614019) (lf 1614019)) (node (lf 108807751456828358694338600) (lf 120958225186866) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3195205))) (node (node (node (lf 4630618117) (lf 107212047908880) (lf 4630618117) (lf 4630618117)) (node (lf 4094009387) (lf 138550008840236) (lf 4094009387) (lf 4094009387)) (node (lf 63227757764691) (lf 14094426194) (lf 63227757764691) (lf 63227757764691)) (lf 1135041812513980628)) (node (node (lf 44531361882121) (lf 756683909751963664) (lf 44531361882121) (lf 44531361882121)) (node (lf 4094058517) (lf 13825065024) (lf 4094058517) (lf 4094058517)) (node (lf 9224371956933029675210) (lf 13153894412) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 141304224653501)) (node (node (lf 6107389979) (lf 1116992771199516696) (lf 6107389979) (lf 6107389979)) (node (lf 138001394393243) (lf 138555109113976) (lf 138001394393243) (lf 138001394393243)) (node (lf 1990885) (lf 936852081955274788) (lf 1990885) (lf 1990885)) (lf 3178765)) (node (node (lf 303139) (lf 10469572636) (lf 303139) (lf 303139)) (node (lf 47834057990151) (lf 860288695306485802) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943819) (lf 7674737348549831868472) (lf 16040943819) (lf 16040943819)) (lf 3440975))) (node (node (node (lf 11208302727) (lf 13087604776) (lf 11208302727) (lf 11208302727)) (node (lf 15839109290) (lf 123151745351726) (lf 15839109290) (lf 15839109290)) (node (lf 1744981) (lf 9126903816) (lf 1744981) (lf 1744981)) (lf 9150697582724241866934)) (node (node (lf 10134659219) (lf 819734301314039824) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 1117012562409111616) (lf 1499191) (lf 1499191)) (node (lf 12839492372788973043740) (lf 1098959680723779604) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 974959)) (node (node (lf 85837127663781805736280076) (lf 123151745351704) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4362575917) (lf 105012487553032) (lf 4362575917) (lf 4362575917)) (node (lf 7852630117) (lf 15838576676) (lf 7852630117) (lf 7852630117)) (lf 3522845)) (node (node (lf 88859811120682653817520134) (lf 9150593952646429409308) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259970569) (lf 14966734898) (lf 57729259970569) (lf 57729259970569)) (node (lf 138554371817644) (lf 111063291478076) (lf 138554371817644) (lf 138554371817644)) (lf 3490139))) (node (node (node (lf 92918464454791) (lf 524323) (lf 92918464454791) (lf 92918464454791)) (node (lf 7583670313) (lf 1135030259721961518) (lf 7583670313) (lf 7583670313)) (node (lf 134704470319301) (lf 8560117987306438590472) (lf 134704470319301) (lf 134704470319301)) (lf 1153058410315284712)) (node (node (lf 5704458261) (lf 9664593936) (lf 5704458261) (lf 5704458261)) (node (lf 3825655833) (lf 1135023662652096584) (lf 3825655833) (lf 3825655833)) (node (lf 1135028616763703452) (lf 9002893894868871446548) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 9445859000902036996286)) (node (node (lf 221207) (lf 119854284357656) (lf 221207) (lf 221207)) (node (lf 138551150084252) (lf 105015708942348) (lf 138551150084252) (lf 138551150084252)) (node (lf 6912794663) (lf 108863060230186) (lf 6912794663) (lf 6912794663)) (lf 3326251)) (node (node (lf 57727112241161) (lf 92363809095720) (lf 57727112241161) (lf 57727112241161)) (node (lf 1053962173196812426) (lf 882810542942093372) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1990771) (lf 9003056050843736145988) (lf 1990771) (lf 1990771)) (lf 3228009)))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 837764096207568940) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192777) (lf 936857586962661446) (lf 62128917192777) (lf 62128917192777)) (node (lf 112434676557187077582389332) (lf 134155988795496) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9887652997286160605194) (lf 117660831318102) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 133602945163411) (lf 119859250413626) (lf 133602945163411) (lf 133602945163411)) (node (lf 1108007568553951382) (lf 134148203511820) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 68727329366109)) (node (node (lf 963870385950048390) (lf 94561087356952) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16644513974) (lf 123159664394326) (lf 16644513974) (lf 16644513974)) (node (lf 1153045214564942032) (lf 828760191729549348) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3227907)) (node (node (lf 2214830105) (lf 837755296893321244) (lf 2214830105) (lf 2214830105)) (node (lf 1613893) (lf 1564708) (lf 1613893) (lf 1613893)) (node (lf 128108541542568) (lf 7231970454783723536440) (lf 128108541542568) (lf 128108541542568)) (lf 3342661))) (node (node (node (lf 10000343173) (lf 10939269144) (lf 10000343173) (lf 10000343173)) (node (lf 24741897609229) (lf 100063074762798) (lf 24741897609229) (lf 24741897609229)) (node (lf 102158438020455122562727954) (lf 14765514844) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 8121147479)) (node (node (lf 114909770817673) (lf 774698305040252944) (lf 114909770817673) (lf 114909770817673)) (node (lf 7852154901) (lf 15033172032) (lf 7852154901) (lf 7852154901)) (node (lf 9224371956382669815962) (lf 14093533196) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 139104664395965)) (node (node (lf 14698127515) (lf 4832362520) (lf 14698127515) (lf 14698127515)) (node (lf 9224227824150620029098) (lf 1008922872280514644) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990887) (lf 13153894436) (lf 1990887) (lf 1990887)) (lf 3326221)) (node (node (lf 1368227) (lf 113260167282716) (lf 1368227) (lf 1368227)) (node (lf 963883583311200390) (lf 860288695843356722) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15772246187) (lf 111063023042616) (lf 15772246187) (lf 15772246187)) (lf 3211601))) (node (node (node (lf 13355901063) (lf 94568939257900) (lf 13355901063) (lf 13355901063)) (node (lf 3154468879) (lf 14227767342) (lf 3154468879) (lf 3154468879)) (node (lf 64327135158341) (lf 8117233999950018412552) (lf 64327135158341) (lf 64327135158341)) (lf 13872528070710259515496)) (node (node (lf 12013723795) (lf 79169669562384) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 136347495825472) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709890977949) (lf 7231925398996240449556) (lf 123709890977949) (lf 123709890977949)) (lf 2105583)) (node (node (lf 103914654638229) (lf 14227767320) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723839311901) (lf 909832137216704520) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852564517) (lf 6789203551122010554406) (lf 7852564517) (lf 7852564517)) (lf 3490079)) (node (node (lf 1035927981128999074) (lf 774711497971826728) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1663051) (lf 1098983324385181746) (lf 1663051) (lf 1663051)) (node (lf 7584211051) (lf 129754989428796) (lf 7584211051) (lf 7584211051)) (lf 3375457))) (node (node (node (lf 756683911430455428) (lf 10939662400) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4362412049) (lf 102266795671606) (lf 4362412049) (lf 4362412049)) (node (lf 121510330671253) (lf 108860778528776) (lf 121510330671253) (lf 121510330671253)) (lf 1153058410180968632)) (node (node (lf 85771907383428) (lf 1008885488885170192) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524816023607) (lf 1117015860944044104) (lf 66524816023607) (lf 66524816023607)) (node (lf 778331) (lf 9002902902068126203924) (lf 778331) (lf 778331)) (lf 8658067553)) (node (node (lf 1319067) (lf 136347495825432) (lf 1319067) (lf 1319067)) (node (lf 516151) (lf 105013292859412) (lf 516151) (lf 516151)) (node (lf 15638257831) (lf 101167015591986) (lf 15638257831) (lf 15638257831)) (lf 3424567)) (node (node (lf 31338833158153) (lf 1116985074618204200) (lf 31338833158153) (lf 31338833158153)) (node (lf 100949364644900102929465358) (lf 14966816828) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577896691) (lf 127556637229126) (lf 16577896691) (lf 16577896691)) (lf 3244397))))) (node (node (node (node (node (lf 155655) (lf 3482023) (lf 155655) (lf 155655)) (node (lf 7046766601) (lf 819749693805674540) (lf 7046766601) (lf 7046766601)) (node (lf 114912858267791) (lf 1004413780731969604) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577880243) (lf 120959835799626) (lf 16577880243) (lf 16577880243))) (node (node (lf 1812045835) (lf 1597512) (lf 1812045835) (lf 1812045835)) (node (lf 11216124825265393434640) (lf 1116992771199598646) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 1098995421161226388) (lf 129751499767816) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16980599027)) (node (node (lf 116558702747780) (lf 85766739034136) (lf 116558702747780) (lf 116558702747780)) (node (lf 4362543129) (lf 119860592590926) (lf 4362543129) (lf 4362543129)) (node (lf 1827031) (lf 115458653700116) (lf 1827031) (lf 1827031)) (lf 8657969249)) (node (node (lf 1269911) (lf 94568469331996) (lf 1269911) (lf 1269911)) (node (lf 8657575997) (lf 105014769303588) (lf 8657575997) (lf 8657575997)) (node (lf 15503777959) (lf 9002857882564526833714) (lf 15503777959) (lf 15503777959)) (lf 3375425))) (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 837764100167843978) (lf 11543314476) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 123709085573265) (lf 13557555274) (lf 123709085573265) (lf 123709085573265)) (lf 139104933028053)) (node (node (lf 9731956875) (lf 79167924404240) (lf 9731956875) (lf 9731956875)) (node (lf 1089973376418857106) (lf 589888) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 67626206978131) (lf 1062942977795899404) (lf 67626206978131) (lf 67626206978131)) (lf 114852675792886373586534460)) (node (node (lf 10330428896601853558792) (lf 376856) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 94902964506261946789871642) (lf 136354072559706) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 843877) (lf 990889780730806308) (lf 843877) (lf 843877)) (lf 3326211)) (node (node (lf 4362346521) (lf 927827290380304412) (lf 4362346521) (lf 4362346521)) (node (lf 125358554259650) (lf 134153237332004) (lf 125358554259650) (lf 125358554259650)) (node (lf 7315742763) (lf 7305793459875714990136) (lf 7315742763) (lf 7315742763)) (lf 3490121))) (node (node (node (lf 2617319431) (lf 89620667170844) (lf 2617319431) (lf 2617319431)) (node (lf 7315234829) (lf 116553870213166) (lf 7315234829) (lf 7315234829)) (node (lf 133605092909203) (lf 15839518828) (lf 133605092909203) (lf 133605092909203)) (lf 16712130775)) (node (node (lf 936836693155233928) (lf 9664053264) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 7852204069) (lf 1117005965339246656) (lf 7852204069) (lf 7852204069)) (node (lf 68725718605909) (lf 765693303332306964) (lf 68725718605909) (lf 68725718605909)) (lf 9445872513899808129212)) (node (node (lf 14698373275) (lf 119852807749656) (lf 14698373275) (lf 14698373275)) (node (lf 4362575931) (lf 1117015860944175200) (lf 4362575931) (lf 4362575931)) (node (lf 1925283) (lf 13959299108) (lf 1925283) (lf 1925283)) (lf 3490073)) (node (node (lf 30239724216359) (lf 10469900316) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259987013) (lf 1004410480989077554) (lf 57729259987013) (lf 57729259987013)) (node (lf 13429788193594314407980) (lf 120958627840056) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3490133))) (node (node (node (lf 40133852209157) (lf 13087146030) (lf 40133852209157) (lf 40133852209157)) (node (lf 7583686701) (lf 16643981358) (lf 7583686701) (lf 7583686701)) (node (lf 64327672045589) (lf 1044909887320260616) (lf 64327672045589) (lf 64327672045589)) (lf 136905775554793)) (node (node (lf 7748434236364146507923) (lf 79172353916944) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 14362001480) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709890928797) (lf 101165002326036) (lf 123709890928797) (lf 123709890928797)) (lf 2056415)) (node (node (lf 990879889489084564) (lf 16643981336) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 103916399599773) (lf 1004423672310235144) (lf 103916399599773) (lf 103916399599773)) (node (lf 16443613413) (lf 114360350015526) (lf 16443613413) (lf 16443613413)) (lf 3309861)) (node (node (lf 2751782949) (lf 92363272077352) (lf 2751782949) (lf 2751782949)) (node (lf 99740291233317385788735498) (lf 1004413779926663224) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911055) (lf 114362363281476) (lf 16040911055) (lf 16040911055)) (lf 3514795)))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 1138821) (lf 1138821)) (node (lf 128105521160329) (lf 11543101484) (lf 128105521160329) (lf 128105521160329)) (node (lf 8781650092566125265038) (lf 13154902084) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9224480056519836713138) (lf 134154378182736) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11476787339) (lf 14228676692) (lf 11476787339) (lf 11476787339)) (node (lf 3959840787) (lf 1008906379606097974) (lf 3959840787) (lf 3959840787)) (node (lf 65426781003847) (lf 9932275724) (lf 65426781003847) (lf 65426781003847)) (lf 16846315739)) (node (node (lf 5838659603) (lf 85769423388696) (lf 5838659603) (lf 5838659603)) (node (lf 35737953443865) (lf 117661971955796) (lf 35737953443865) (lf 35737953443865)) (node (lf 12986944728738600452128) (lf 134150351650836) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 17249050849)) (node (node (lf 1237135) (lf 10469359644) (lf 1237135) (lf 1237135)) (node (lf 581699) (lf 122608163455012) (lf 581699) (lf 581699)) (node (lf 62129453998121) (lf 9002902918560800620594) (lf 62129453998121) (lf 62129453998121)) (lf 3522881))) (node (node (node (lf 4630585349) (lf 3506559) (lf 4630585349) (lf 4630585349)) (node (lf 1053944578863022218) (lf 123156845821996) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15034097808) (lf 1099000918181838922) (lf 15034097808) (lf 15034097808)) (lf 1135043461982863588)) (node (node (lf 1187857) (lf 9297861653864642740240) (lf 1187857) (lf 1187857)) (node (lf 3825623061) (lf 7516782656) (lf 3825623061) (lf 3825623061)) (node (lf 138003542139091) (lf 891813885987192844) (lf 138003542139091) (lf 138003542139091)) (lf 139105067049149)) (node (node (lf 1946378259) (lf 100059853537304) (lf 1946378259) (lf 1946378259)) (node (lf 103916399648923) (lf 138553498501216) (lf 103916399648923) (lf 103916399648923)) (node (lf 106994141370981130044981282) (lf 12348489764) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211529)) (node (node (lf 10805813393) (lf 85769423683612) (lf 10805813393) (lf 10805813393)) (node (lf 1026937276495052932) (lf 14966636582) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16846266603) (lf 8560172056890246201400) (lf 16846266603) (lf 16846266603)) (lf 3293515))) (node (node (node (lf 4765048839) (lf 107213658374184) (lf 4765048839) (lf 4765048839)) (node (lf 130304812884139) (lf 136347495432238) (lf 130304812884139) (lf 130304812884139)) (node (lf 8929188018558074372242) (lf 1099005865245966440) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16577781975)) (node (node (lf 5570224147) (lf 79172353769488) (lf 5570224147) (lf 5570224147)) (node (lf 7852236821) (lf 117655261069376) (lf 7852236821) (lf 7852236821)) (node (lf 53332555767837) (lf 891794094777729044) (lf 53332555767837) (lf 53332555767837)) (lf 1056887)) (node (node (lf 51131384569877) (lf 138546787123224) (lf 51131384569877) (lf 51131384569877)) (node (lf 4094124061) (lf 107764958093380) (lf 4094124061) (lf 4094124061)) (node (lf 7315726437) (lf 14093533220) (lf 7315726437) (lf 7315726437)) (lf 3440925)) (node (node (lf 56628540137479) (lf 954848890426392604) (lf 56628540137479) (lf 56628540137479)) (node (lf 57729259986953) (lf 945860937054306354) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104127590573) (lf 9003056044246666379320) (lf 139104127590573) (lf 139104127590573)) (lf 3490135))) (node (node (node (lf 79791760533807327459983364) (lf 102265521045562) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7583834159) (lf 117655261069358) (lf 7583834159) (lf 7583834159)) (node (lf 121510330785989) (lf 97865662087176) (lf 121510330785989) (lf 121510330785989)) (lf 141303956283577)) (node (node (lf 15944596496389) (lf 79172353982480) (lf 15944596496389) (lf 15944596496389)) (node (lf 9076653868811560468630) (lf 16643981384) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008927827197329564) (lf 9002857866071852417044) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 2023615)) (node (node (lf 990895282853224596) (lf 1008922871206674456) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 103916332482716) (lf 12818087948) (lf 103916332482716) (lf 103916332482716)) (node (lf 1892455) (lf 101166478721066) (lf 1892455) (lf 1892455)) (lf 3162411)) (node (node (lf 2751782921) (lf 92366493302824) (lf 2751782921) (lf 2751782921)) (node (lf 1053962173398212802) (lf 12348809272) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8657969257) (lf 129755526299716) (lf 8657969257) (lf 8657969257)) (lf 3309923)))) (node (node (node (node (lf 1204359) (lf 3473785) (lf 1204359) (lf 1204359)) (node (lf 127555698237576) (lf 819749694476828716) (lf 127555698237576) (lf 127555698237576)) (node (lf 62127843434569) (lf 1062972120760156228) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121131109) (lf 127558113624156) (lf 8121131109) (lf 8121131109))) (node (node (lf 909820593553129611) (lf 981901280086278228) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 63225878437907) (lf 1008908577555349562) (lf 63225878437907) (lf 63225878437907)) (node (lf 135804116164807) (lf 114354578292748) (lf 135804116164807) (lf 135804116164807)) (lf 16846119099)) (node (node (lf 12282159239) (lf 92363808899096) (lf 12282159239) (lf 12282159239)) (node (lf 136901614297257) (lf 136353669906516) (lf 136901614297257) (lf 136901614297257)) (node (lf 141302345474257) (lf 801734195516096548) (lf 141302345474257) (lf 141302345474257)) (lf 3187075)) (node (node (lf 1826959) (lf 819740898383806492) (lf 1826959) (lf 1826959)) (node (lf 1630403) (lf 111063492804644) (lf 1630403) (lf 1630403)) (node (lf 136904835915945) (lf 127555295051826) (lf 136904835915945) (lf 136904835915945)) (lf 3227973))) (node (node (node (lf 2483200005) (lf 89619862257680) (lf 2483200005) (lf 2483200005)) (node (lf 3020251149) (lf 100059853537326) (lf 3020251149) (lf 3020251149)) (node (lf 50033618214931) (lf 14966997074) (lf 50033618214931) (lf 50033618214931)) (lf 1135043461982748884)) (node (node (lf 5435957261) (lf 774698303832293392) (lf 5435957261) (lf 5435957261)) (node (lf 7852236851) (lf 14227767360) (lf 7852236851) (lf 7852236851)) (node (lf 8191345281055680184474) (lf 13288128524) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 141304224522429)) (node (node (lf 10537361555) (lf 102258876825624) (lf 10537361555) (lf 10537361555)) (node (lf 102816351084699) (lf 963883577471844430) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876163) (lf 12616957988) (lf 1876163) (lf 1876163)) (lf 3195149)) (node (node (lf 319523) (lf 927827290380369948) (lf 319523) (lf 319523)) (node (lf 98531217785703672605851654) (lf 882810541734133802) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943787) (lf 108863999754296) (lf 16040943787) (lf 16040943787)) (lf 3457359))) (node (node (node (lf 13355786375) (lf 92369916395560) (lf 13355786375) (lf 13355786375)) (node (lf 129754989961386) (lf 7516782638) (lf 129754989961386) (lf 129754989961386)) (node (lf 51132995625029) (lf 666607514057605128) (lf 51132995625029) (lf 51132995625029)) (lf 2039929)) (node (node (lf 10403094675) (lf 100065222246416) (lf 10403094675) (lf 10403094675)) (node (lf 31339772796967) (lf 123152819290176) (lf 31339772796967) (lf 31339772796967)) (node (lf 12839492374438441811996) (lf 6567806583544469602324) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 115457138689183988937637950)) (node (node (lf 85837127663781805736230924) (lf 7516782616) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4362575901) (lf 860285394489851912) (lf 4362575901) (lf 4362575901)) (node (lf 7315693637) (lf 16375513124) (lf 7315693637) (lf 7315693637)) (lf 3359007)) (node (node (lf 100616656707719) (lf 1116978477548830748) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729796874249) (lf 990896933328093234) (lf 57729796874249) (lf 57729796874249)) (node (lf 1135037413930598572) (lf 9002947960054632546364) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3244381))) (node (node (node (lf 92918464454789) (lf 1335360) (lf 92918464454789) (lf 92918464454789)) (node (lf 4362444817) (lf 136347495825454) (lf 4362444817) (lf 4362444817)) (node (lf 117112149942421) (lf 9002839845076273135624) (lf 117112149942421) (lf 117112149942421)) (lf 1153058410315284664)) (node (node (lf 5704491029) (lf 138548129792016) (lf 5704491029) (lf 5704491029)) (node (lf 8120639543) (lf 1008923970718318664) (lf 8120639543) (lf 8120639543)) (node (lf 1135030266232471708) (lf 108861583835156) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 2105473)) (node (node (lf 188431) (lf 1135026961187029016) (lf 188431) (lf 188431)) (node (lf 1564735) (lf 107764957872140) (lf 1564735) (lf 1564735)) (node (lf 16040927463) (lf 114360618450986) (lf 16040927463) (lf 16040927463)) (lf 3359023)) (node (node (lf 3825541157) (lf 11274813480) (lf 3825541157) (lf 3825541157)) (node (lf 8634058124478159274122) (lf 1004413780195098684) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679251) (lf 111063962566726) (lf 7852679251) (lf 7852679251)) (lf 3309929)))) (node (node (node (node (lf 1335435) (lf 3219847) (lf 1335435) (lf 1335435)) (node (lf 90068884532266470469812234) (lf 94562832351276) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 53331750363153) (lf 13289119814) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104933028083) (lf 9003074085033454960744) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9887652997285959254020) (lf 123156241973344) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 133603213598867) (lf 12483166266) (lf 133603213598867) (lf 133603213598867)) (node (lf 1108007568553853078) (lf 828753594659684364) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 114852675792889672658419772)) (node (node (lf 31337759285257) (lf 11543085080) (lf 31337759285257) (lf 31337759285257)) (node (lf 136351858475176) (lf 14362214486) (lf 136351858475176) (lf 136351858475176)) (node (lf 1013431976714698912) (lf 846774590507466788) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3252619)) (node (node (lf 2214830097) (lf 102265050841116) (lf 2214830097) (lf 2214830097)) (node (lf 11953940565910847266882) (lf 1826852) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 136355080093864) (lf 7674692312553558081592) (lf 136355080093864) (lf 136355080093864)) (lf 3162439))) (node (node (node (lf 13221568645) (lf 13086752792) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964965) (lf 102259413696558) (lf 59926403964965) (lf 59926403964965)) (node (lf 120410953392339) (lf 14967079004) (lf 120410953392339) (lf 120410953392339)) (lf 8121147447)) (node (node (lf 87970662170760) (lf 774698308261478416) (lf 87970662170760) (lf 87970662170760)) (node (lf 4094107685) (lf 917568) (lf 4094107685) (lf 4094107685)) (node (lf 1810525) (lf 14764703756) (lf 1810525) (lf 1810525)) (lf 139104127525053)) (node (node (lf 12550627475) (lf 524312) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150620029082) (lf 9150593983432754987092) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892547) (lf 1098986069003108388) (lf 1892547) (lf 1892547)) (lf 3375385)) (node (node (lf 1400995) (lf 116558702215196) (lf 1400995) (lf 1400995)) (node (lf 1035941177349128326) (lf 1004403883919212594) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941613) (lf 114361557975096) (lf 1941613) (lf 1941613)) (lf 3162451))) (node (node (node (lf 13356032135) (lf 94568939651116) (lf 13356032135) (lf 13356032135)) (node (lf 91277957943849737030778894) (lf 14362001454) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 46734814781461) (lf 9002677715489687502856) (lf 46734814781461) (lf 46734814781461)) (lf 13872528070710259515448)) (node (node (lf 14161207443) (lf 9664200720) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669491) (lf 138546787516480) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103053766869) (lf 7305712375291212873748) (lf 139103053766869) (lf 139103053766869)) (lf 2105567)) (node (node (lf 121506840682645) (lf 14362001432) (lf 121506840682645) (lf 121506840682645)) (node (lf 4094009373) (lf 936853734980976648) (lf 4094009373) (lf 4094009373)) (node (lf 6778560549) (lf 7231952430489609371686) (lf 6778560549) (lf 6778560549)) (lf 3522847)) (node (node (lf 1035920284480454790) (lf 774711499179786280) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 58829174300683) (lf 1004406083345154104) (lf 58829174300683) (lf 58829174300683)) (node (lf 7584211023) (lf 134153036005436) (lf 7584211023) (lf 7584211023)) (lf 3408225))) (node (node (node (lf 92368171745412) (lf 13087146048) (lf 92368171745412) (lf 92368171745412)) (node (lf 7583834153) (lf 100060390490166) (lf 7583834153) (lf 7583834153)) (node (lf 134705007206549) (lf 111059801817096) (lf 134705007206549) (lf 134705007206549)) (lf 2056315)) (node (node (lf 954848892909928580) (lf 1116971880479064080) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 31339772715033) (lf 136347495825480) (lf 31339772715033) (lf 31339772715033)) (node (lf 778327) (lf 111060607123476) (lf 778327) (lf 778327)) (lf 8658067521)) (node (node (lf 1319063) (lf 138546787516440) (lf 1319063) (lf 1319063)) (node (lf 516143) (lf 860280997248581652) (lf 516143) (lf 516143)) (node (lf 16040911047) (lf 9002839868166017318962) (lf 16040911047) (lf 16040911047)) (lf 3506487)) (node (node (lf 57728185999397) (lf 1134999473396121640) (lf 57728185999397) (lf 57728185999397)) (node (lf 100949364644900102929432590) (lf 1004423675799896124) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846332147) (lf 129755660517446) (lf 16846332147) (lf 16846332147)) (lf 3342701))))))
set_option maxRecDepth 524288 in
private def p22522 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x92c6e680811cde34ba739c1fb1a5d39c62d285c49cdf14e429b82d10576339c6be803d01b2009a736c3c11b6d02060408d2f006632c2733c5691a5e00ec6d641c3859a3732040c081038634ba3f9c7970ed7203c3fe41c380aa35840db8017049637342a685390a6a07b40e182cd057636846be82a7065a08cc6b740819a5e011402b8db70ec21c5c3b580551ac206dc2b881ed03a6020412d8d6e8103015c6db87670e4a1e6c1c7854d0102372c2b48dad078e0e82040c5330a72015c6db857100aa35843b087170ed601140db81ed045e075416a87eb071e014c028824b0b16153429b8bed17e21fcc1e58dbf1cce14bc2d28dbd07ea051c0cc80bd04260202733c0171b9a14e429a85f9054a35f23f9c7630e361fcc02b8db70ae2163e2f68592849715342b58d2f1b5a0e3401d824b0b1e39963b387250f360e822c7cd2f0ad636b401d854d1cd634bc2b382451b95092e7368d2f0ad636b401d838d036a159c6e5854d0a7214dc299853107a20f1c1ea8e671b7e36dc6398ce700ae0efc1fc84011b7a1694732858f1ade07ec0e1823104960ae41168da1065a35f22c7c5a5011a08fc1f188390f52163c38b87fb0b8939b6697856b1b5a00ec1c6854d1cda01ac1d04e6d9a5e159c6e58e450ad636b401d854d0f361c943b38e6b83f620e2732c7670e4a1e6c697856b1b5a00ec1c6854d1cca339c73383a09cd30fe42008db70ae201241db4e678ad636b42b18dc90a7214dc2988bed17e20f441e383d51b7e36dc6398057077e00f4203802701ae02f403d4e658ece1c943cd87610e2e1ea4697856b1b5a00ec1c685631b92153429b85311cca36f41d083c707aa36dc6398057077e0fe41f1808b196139962b58dad0a6e14cc7338e6507e9399e697856b1b5a00ec1c6854d0749399622f84651cc7371c2568dc49cc315946e4854d0a7214c441c81e5040207b46398d6100aa077a72dcd2f049a16fc0198dcd036a153429c8535071a0e742b68e5b05a235f467382cd01b20a9c6d08323065a35bc04485a7043e1dbc38b87930ff60e9430d85c89cb7158c69782bb1b99393e329811b05d501f619682a680d701f46de80951ade32c4035815f847a34ba035c07d1b7a396c3cd87250ece1e5c38f87391962393c2a6808500d6026a03ece4f02be32c4697824319621e5c38f87390a9a021403e809a82bf0e342a68531010a008400a815f1b9a159c2b18dcb1b9234bc2d283c71c8a36dc1df83f907c61ea438b87610ff6393641c858f0b89057e1c6854d074a115429a8021003a3934231845d19ce371c6e2845102be36dc7308cb082bf008429a801d08a205142278531002a003c5f68bf1077e1264056819902be0412730c4a3071a02141e383c91b9231cc72a8561015e34bc6e58e450b4a026c72183e49cb70e342a68535004200746588035074a115472d8db7078e37242b18dcd08c611746e38e5f9b8a397625684509cb7115429a85310042007400a83bf08020fac6df845107a237146e4845d0ac6373203ec79b0e4a1d9c69780af002a003c41c81e500fa02cc639406b996200d404a8d6f037201ac0e18d2e9cb336dc20083be80d702bc00a800f03ca01ac03e8c72803f14d400f801d0ad6373469782bb054e35f2722c24d196138be2b48dcb1a5e0214010800f1c8a339c658824d075215a46e585a5072215ac6e6854d08fa11dc6e38dc50d3a129471e8e2f07c939162b58e449caf17b42e24e55802a003c03d4e53806a06e411e855f038539461c683a11c9f00d46584e4d8ab600e423483a49c97194c08d849c9c93068c0bd85110eae20b43ee40cd894612b46e283930bee033421e4e4788f639161688dcc9c871ea440e87349c83199c33686f49c77043431e81290cc6041e3a387e71031040634584b88107041c00881008103020c00680808a4b140c29245cb873238ea2e3c5cb0a52171a71fc0d701f938f62d285c89c7716f404a83f28d97152c2f485ff0de9035e06b80d503311b2636486d90d9536060e08d80881b14242064e39903a1ea2002c7170f3d000600280010ae6074a715c3951c551f0e40e876e8e431c843e14e378ae20eda71ac71b0fe538ce2b28e2c9c631724717c7a9103a1fea3b6c81f0ed938b61ca83aa9c5715ac24083ae8f5f1c943d74e298eda207c3b84e27903a1daa2ecc1150232009a2eac5d90a661752712c1170226009a711c68b027a12e231bc07500ee009a318c6370a6a18c217bce231c4a0c3417b892e9c4b388c54382f51299388e18482f3060e24d2653c245048608cc6534da59aaa091c64c4d939b5a115c6e24d8181b2180c1524d7f82fe061c0b54d799af235fc6bd82b71b8535fe16182ab1b2535e66c08d9f0562375a699c1bd003614fc0f14d1d830206240b54c53878e0f5463e4c5185b60c7241cc1b503850a6e0de853d0536078a41ac83918a220d469d82ad1b0d20e662982c305560afc694483585620b1c68f405b80b621fc41a827110c1016e02d886704da20e2628cc5118a7314c15b82cd1a39314e69982b31afd31466958d7905763692422c84511a223b6575842311d9234620e84171611211659588f5083e2bb2418c3070612211202dc26f050620c202cc05900b6066201bc26f05062342015c02b006e00a40168c8c806f00ac62b803318a100ae0158031006e314a710c1ad0715) (q (ReplayFast.packedGroup 6 0xe641f843ef87320fba205c5090815103e284840e85d30e0c17442ed87060bb2177c38305dd112e1cd844a86870e041a1433b87020cea0f0c1bd03c107760de81dc83c706f40f142a183820a82152c1c10549114e1cd8452889b0e6c22641db837a076a1e0c3970781128628384a0893f141c24f449d8a0e1272173c38305cd0bae1c182ea8553070415442a383820a8a153c1c1054d08be0df822e87870e5c1e143bf872e0efa1ddc39707750ef61cb83bc87e70e641f943f587320fd2228c39b08a1126e283849a8a43140c29044bd8a0a12f225cc505097112de28284b68977141425d451f8a06147a28ec5030a39148e28185229ccb0e5c7324e5f8736397a116c1bf0459392e2838e4a82df07040b74e4f8706393a73cc0411c5539de2b1862e9ceb0494737c7e10e8720543a14e6d81b604123acc75902f51f3e3f387ce8efb20543be4e6982760592733c569075d399602f858707850c06344830087470e341d14a8789f61c2c28849fd89ca14824f9c45505fe27c64f8846108ba33c24f8cd0708d237a217fc39b05fd24d60a2892f814e066248ac1a30fd2054c3aac7910ea9244e09a8685086612a219ec68d0679145627d8514875b00fc1d648138fc2113e40a8812860313ec0d184cf0a210bf6180844f122a0bf4489444f86260c0c4f84301862a0c04188892e80f3015401e807885ff183422742f985fe0be2227c0e5089d246e1cc85bd0a950cfe1c0833e8eeb1e143ba42ff85fe0c3c17d89f285ff27f417f8a8685f324d448d82f91299398e06d84509cc3353c22b8d3c9cbf1414283844a9cbb16142c086f49cb709c45274e538d1a0cfa398c39b089d16562b880490b2a01cc3fb87db0e6139460de857d03b90d061c083409c9304ec0b5422d8b7a02541164e478df218543504e45835e0312717c5510b29086e0dc80890435087e0dc8089043d35f66be8ded079e378a6bec3d5079237f2573cb251666130c59548958df61a8240fc0350fc91ff60dc808d043d1f962ab83a48f371f6c3cd47bd8ace1aec31747a98a7614f434c479f81ee054a3bbc6ff07151dbe3e187608e5f19f438686f4830319ac33986f48193023410e40c38192060406140c181560302395c54b0c3e1742394c0e508a50b661be82d88e4b02c43ca471f805e0e8238dc0271c4a0a741754717905a1dda344c7df0d0f20943a6467d8d121a1c2a541df837a077a33cc68f088612e22e1c78d09631f9c3f244ad8d0a04d419444398a06139c29044258a0a0e0434b86f4875701041d544098c4e1b120b7c60d01ca0a920b6c16d02fa05ba125c52f0ede17220afc839021f01c43b180b1903e1cba003c0071b9215946d685630ac2372c72d8cb0803f372c7228d2e800f007c6398d2f040202c40038dbd0a9a043c2b48dcb0b4a091441c87650e3e1ff40af85ed0b85057e00f8c731a5e0804058854d021e15a46e5824510721d9438f87390ec21c5c3d480071b7a092c6e68cb10d3a371c34d85a50722022c0af83e5013e128c0a484f482bf1a746e3847d1c8e339a087c01f18e634bc100824b1b9a14e429a8dad021e0b4416682bb19ce36846be80d9054e0cb46b78e531961043e00f8c731b5a0f5405880071b7a0e442a68e64819b19f436d8678816300b4697400782be14dc2998007071a0e3c6d68db70ad2372c1f984011b7e17ac44a400782be007c639854d0a6e14cc0038dad0ad234bc6e583f319620fe4100824d10721d843b187170e361e7c3de80b11b7e0f5c21240b19cd210041e78db681031dac3b2400782be14dc299800707e901be3e4882d0e7d001e003824b1b9a02040af801f18e60f541ce85370a6614c41f98ae50906122c21884b1087e03a4573806f008a0124736406f803e092c6e6815f18e60f5439287930e2e1e7c1fc87950e361cbc29b85311c6e36dc03783c1021a017c03981f51ac101be00f8c730a6e14c45f68bf117de36dc24883c108121f2402e805f0e5606646b0873f033607d40928072800f092c6e6808102be007c63983d50e4a1e5438d872f0f261c5c3df879f0a6e14cc5f58bef1c5e128c25680cd1b8a17dc21e8439000e043c06883f31cd236fc25f8ae509c2137c26c89b515e22bac0d186fd0a2239243f080b10e5201bc3a181249c5f057c29b853307e9109605a85eb08490206234846308ba339c6e38dc501b60202392c54d0a6e14cc1d1846308ba398c1fa415f803e31cc2a68e2f1b5a0f54728801f18e632c401480951ade057c2a6879b0e4a1d9c6978e59840220e2717c01f18e632c401480951ade057c0dc8085003a00541258dcd0a9a14dc29885691a5e372c10085a710721d843b287170e3e1fac39c87fd1c5e36fc72f8dc71cba37141c985f70a5e15c472c4e5d8a6e14d42378e5c9cbf1a742e44e2f805202d404d40818a6e14d422a845d1cbd01ae35f85d4803f007c6e5806b196101f60fd8233107101ae2a6824b1b9a02042b48dad00d639443cd87250ece34bc733801d0a7214d47178d6f03f620e412482bb1b4201f46be4e2f8f361c943b38d2f0ad236b400a85390a62394c0f281ed03be358200fcd2f0b7e0204125858b0ada38bc00f476f8ff620743f5401f8b1616fc125856d1c8a32c4019801f0ede1c5c3b08e60803f02046de80951ade169c2c585bf049615b472281b5010a087c191801e8103) (ReplayFast.packedGroup 6 0xe0c79d4f559e9a307a0afc0b30486057a7a9c22717653d4618c8bf29e9f08a45d947238112034c41c87230ecd3d361c18f4b8b0e017c0f14f498aca0eaa7a3c05707813d16045809e9e87039430682a89e8316c42e84f3f87023af279ec54f1cad3cee30182a29e73022404f4f37803a040a79ac7390ec93cce35f837285270a4c3f545918ec638d43b2876b0aa609142f685c50a561642798c3cf0ae201241dc4e2f878e15c47174f2f8af60f02796c6e10dde19da795cf25063500fe01f8e2c9e531aec1b84f278c02398a792c6e10dde19d2791c38300aa076a790c3590eed3c7e1bd86830fd93abe75788388c0f182c3034f1d99ca370c1688d2c9e3718f432e4f19884e1b742924ec3814a3b0a78bc63d021a125278ac1470d2e12e2789c70d0c4e19da773c6fd1dcd3c4638886769e1f029c05480269e1b139c782c71113f934c632882ee98eb043431e849298c7318c10381f91a61318e63a81fb18c5273620e84151399369620c89ba991f0c0c782414f829e05446474cc39b4a09141218cc29e17046c250491189862442416c68110593c260d481289e0f18f432f4f0582163ac2071c0e301be0662781c43f09353ac63818aa383523ac244ac6830d022a8a263c681098e2252780c1a706b21bfc183838a9d970e0409d819880d301a4765415d82ba035a77fcb31083a2bba77ec6030c65168609984c90f3d167e2cf85310b413bee21f849c903b13ec086881d0a291d5e3ab874302413be62b3862e9def05d40904ef581e206740a94ef38d021a8a3bfc7470efd3bc601e807a9ddf044c1734eed8f6e1f8a775c0d905413ba608d849e9dcf1444415c82b0d4120b637e882c9dcb0e6c1cc84b69d67005c07e4d118c3603dc68847bb9d661ed23adc75b0f753b8e0a081988f071d4c3c14ee18e861d5a3a6c4d10e990ca61bd87810e4e0ca4084828905d53b7e21f8e4a9d431cf43ce40eb81d63a8276ec0d702053b6e6ef8ced08d2374276cc03f07513b5e09e84dd02d53b5606c81029da706cc38785249d9f08847674e918e1e3a42768c7c90fba1452767c299004d3a163878e84826f04dc09c86369d9b04dc09c80269d97042c0944ec98a2a39bc0954ec78db61b8c3634ec58e7a1ffa325c64b0de93b0e2f183fc8c0f181c37a4ec1806a027a75fc4d10dfa144a75ec5b304513aee0d6870b0a293ae63518eb78fe21e2275ac7a50fc53ace3e584949d63145473781289d5f1da43ce4ead89b61482755c07701853aa61c58e2102513a9e71282ec9d4b02941ff4ea38d2e12f2750c12f02a53a7e25e84bb087e13da414c6870eb11d563aa88289d3b04d4342832a9d370a641734e99845e095274bc21904a9077e02a81de905b20b42894e958afa077a749c569074d3a460d884e90a453a3e09e84ba9d1b161c1e044ab8266132c34084aa9d17051c34b84ba9d131bac24f4e878f1a12c428a4e8589d227f2741c5c30a253a0634584ba8bbf177c1d983fe9cff1c543c94e7d8366148271bc1b30a4938863a3878c93fb06c4290493587660f6a489c565074d20be390879889531a04254482d8d4620ae3f887de904b1e6c3ae4823821a049240ec7270fb9205602880530331203e3c08328901b039430682a6900f1fc435348058826030a3f3c6a10aaa1a8a38dc3830e351cae2b3872a8b2b0f3c2ca47e58a0627f23edc50512690bf627e891285f30bf417c477786f21dda3eac38d0fc91c7e1c6871e819316ac0644791871e38da204c70d081101f62a9807c843b06e410e43e787220f9a289c4fb0a250ee61c783b883ab06dc0ea41d1836e07420e9c1b703a50f8e1c883e284bf0dfc12f443b86f238821c5c37907150e861c683a0873f0e341cf43a5871a0e921c9c39308750ede1c783b6895713f425543fd8a020ff23adc7910eb51e3e3c8878e8e931e443a4417b8fce05ea3e3c7e70f8d1d4e3f387528f731f9c3dc47a78fce1f523c2c7e70f4d1d1e3f3874680171e1400547698f0a1da239ec7850e791cce3c287328e471f6c391473b8fb61cea400c80710091ede40387b68f4b201c3d247c5902a1f123e5c8150f951fc641288228fa720943e9477b904a1dea3f6c82d0fd91c9e41687268f9320b43e447b3905a1eca3c0c82d0f011fbe400880c8fb320043ec47d7901e1f5a3d5c80f0f551de640787788e73203c39c47eb903a1faa38ac81d0e291efe40e87be8daf20bc36b47ed90561b5a297c7ed0a5d1fae3f5852e8ebf1fc4297475d8fde14ba0bdc75d02f51d6e3af817a8eaf1d6c0bd47278eae05ea005c72700151c8e391800a8e3b1c7400547198e32002a38ac71500151d360d184fb0a261f7c412874d0262054c41186830d421f744168781057a0ca273dc04108fa0eba193c37b064d0ca61bd832886570dec19544a989fa12a2249c4ff0925124627f8490892b13fc24a43ff8a020ffa1f0c39107c10f961c883e4887b0e4c21e451189f61442286c4fb0a19143e27d850e9ccf0e547334a87835a2a1a19ec38106790eb61ca83ac82031414080491b837e246a729c3811ca5398e1cd8e628ffb16ac3fe47298c1a1ca221cc1b1087112b61bd84ac87570e541d546798a0a19e2711c4e31c4510462848410844f06fc113422b837e08aa114c1bf045112d628284b487530e541d443af872a0eba1d3c395074d0fde1cc83f687e3))) (q (ReplayFast.packedGroup 6 0x141458d84c316411ce61b686c68e3b026c39c871c9e17141c2848c4316ca0f541e78c1118420ef41dd800d0a6238b2746c0db08a538c628385051c6139463008e5e9c9b05942774e3181b611326d2c39b0e513186282850918b316c41f74c5780ae0ef2627c495079e198a611c697028e0d024e6c1bd042526de02f8e8c922327346d289b69217242c488890c983b013c0e941e18afa078238fc08b0e3d303e60782bb057a315a607cc5905a231825eec5d10a7616bc2d6818116a12f6e2bd83be97af10c425f8bd697b31a2c25a4bd7896a2f3e2528b108baf16cc12785d6979316cc2e94bc18b7a0fd25dec36d04b12ece045809a975b13b427b813d09790ede2b883cf00920eda1f1c08b0b4a0f8a5d3c5a70482087a0f0c2db03c12e9616d82a49747194c7854b978a6614c420083bf002a0fca5cac08b0b4a38c41f14b898442050c19d4b878706079418c482f905e0e925bfc1e710712dc61c0816316e12df640d865e96df0e0479447878e4e1e1a069c0d316dd2dc635e837296df17ec21e4b5d85662f4a40dc78f10352d5e53e8b6e96ab389c0e94a7d94fa2e0c7ab82d118912d462b0859a94fb0e041c18eea91b70b445c048d7880210b2392c24d10711c7e25283e48b8b007415440818102171214ac09f099638f213bcb77047a2eda014c277005e00a45bb427796b200d45a8426584ca09dc526415f84e20a0c491411f87022d4a046c3c907a63072022cbad07063d6c0468e51041a29f408f8725181e011401d802f16a901161c18e51041a01145d383831b022e245aa8381032a060c05f8b8711b60a2c46b4045870615f40f180451ca207941068f4d0abe0ab438f829516ae0f240af8b708e4b29f45ce82c51705047e53e83831ca207941068f4d16ba2dfc2ad82c7172a2d545be83c9005e047c23480730e4a0e8a5bfc2c717212d7653e8b5d181d2db6044808b176e3d846024b5d870615f40f18017008a003472881e5041a3d345ae855b16da2dfc5b482c7170f02cc5b74b7f87920b1c5ca4b6d858e2d525b4c02f07461c940384b5d88aa040a5a9c25904a216cc1174a7d870639441058bec948f0e0c17b47918a76175a046cf5b011a1e442a9855117211e46609855f174502367ad808d17591d8e29d85d08ebf1edc3e6472382c603fa2c7c10d1e0e14be083812483b70a0c1388a46811b076c0464073809201ca14bc5670ba10a362a1862e83b73d341c0871f03b630045c88bc5051a0e3c0da82b305720ab460c8bf5052e2e045f085670d7614bc3af837116b211e4118824f005a01246058b770e462eda0edc1db173908ee30080db08f21cc20edcf4d07020e0c01d81db04760acc15c82ad052e31242b3858f17f60dc4118824f10721d9c3b1873b0f3638d43c88a7d00aa14bc0f18bf317c614f471786570f7929f67a68b6916b62d4c1e3875f08aa0e8a3c8c38106e208c41b981490f222db45bf80b30feb022404c47919e9a1d7c22a8d7d07451d7e1c186350a7a078c3aec00d002e040a2c7c6bb17f514be1048f22852f07941c181fb1ea108ee38f8f4d17ba0a545ec823b03ca08047918b56847708ec01d8297107108ee1c082311e7e2ecc11d8f2917810a5e1e385670ece1d8c3cd8e35074638bc22a86570c6618c430086b9179e115c5eb41db80761c7c7a6861105760b1c5de8bc917b20f1c0ed81e5052e1d9c3b1879b1c6a0e8c30c8e2e852f20e403e82311e7e2eca0edc3831e550236046871f051a076c5d182bb17b1076e5ce871f1e9a0e0c15d803b17922f6c1e3875d03b607942c7852e851b2e440eec2bb17890236046828d052e3d341c08383052a15bc38f8b8917b600ec0ee853b0eba076c0f2858f107208c411f8f4e8b1f07942b8858e8ebb077429d803b0702005402a822f16ae2ecc1008f63047e20e20eec03b07020e0c0ee81e303ca005402a8b571ec620e4118823f1ea51c7e1c0838305460a8429e801703c50a561c08383052915be1c083830add0a5e1c08383052e15be60c8f3b17890a5e7a6838107060f1c14acbc91e76308a146c3810706313c79d8bd8811b023462041bb8112026a046c08d052a303c62281bb00763d3414b81e51e460a345ad8005078e1e4c1d0429780760a5c7a6824510721d8c71a85ed0b260f1c60f452f848a20e2146cf4d0706076c0ee8f23008a005429d8b5b16ba0fcc1e383f90f2106ee01d838d052e06ec2d28245051a1d743af852f0f361da43b58e4d07410a5e7a683830ade15c40f1805516b50a361c0838305220a3453e4295811a3d345c88b55172a2e941e38f230ae207942f685930fea1dac14a8b970b4a2afc53282630b890a567b08b870b4e08e42e2408d9e9a0e041c18f5503ca08040ed81dd17222e545d28045002a14ec2b7802f07aa08bc5c3808d172e0fcc1fc8791000a1e4c38f408d8b4e0e340dd8381070602341d087930fd61c5414b829514f93d567aa8b9d181e3d941e7871e9ecb00b42b883cf00921e743ca87330ed238d4038883904f6164a7b1c571079e163a7b0c3810f9f16f404a822e8b1f1d8c71a858e8daf1f3c36b4f5b975a3d6c2b583830a62078c1c08535002e0aa45ce8c4905762f4a7adcf5b17593d7e141827114893d7600883ae9eb70e041c183ab1c5a003400881e30a7a0aa45ce8b8305722f4a7acc8df118e09bc47a4f578702) (q (ReplayFast.packedGroup 6 0x19f221ec4a502a213543eb87c081ef10f407b80f1128510f648280f5135110d62de809509c60fd21fdcd031a920b4470843df8bca152a1dcc6dd0dca1b021dbc70d0ce90ebe098834f0e06068c26285110fc21f743ef844f0f021a1c33284ad057a054a124c5051dc5081e0d18152836b1c0c78340318e0606a47688c74800b10f41c78185031a1414284858b000a11d45bd8c3700f200c407482d302ce30fc0a68073036a30a47a983f118c22eec0428c470372090404f89c3137a081c39a41b5894a270a076c5070a0a131458d40738a0e2702002c58b0e423044002843d0bea154401c83a30f2a38d403983fb0b2607ec5cf40738a0614242f88429186100ae301862e800b00140158c1108d2312a015c02b08aa0922015c00508be3042002c43d0056115429a8e5f0ad6119c76c8004805711541d68455087a141c282876f000a3d742264005800a2d8423082d316d50016074802b08aa0ebc1ce8b9f00920f3c25f838f07f606d42a9820101ea01cc2ca872d0e6600143fc83b70772164c31e870105a20b14076865f0e2a20643e3846b086a1fac1ef8c2888cf119c62684611871119e233845b18751dbe22a876f1ca230fc2338c4a8edf30fc22d8c368eb71dbc3fe475981b20412394c45f07491c8603c8b7a8cb7196c15682bf1785196e5ef82b3177d196639987a08c3b115c5e745f988f238c22fbc2db054517d61e38c108baf0c1c2b8c12509f338841c5443788e2394203cc079173d0fee2b9857108790ed600e810483eb007407e407980f2318403c8c4309021d943b582430aa6140c282850907de168c2148c43032e140c0c28509018a211472b8c3280f3310c281850500f22e145cf8553006613e412184810ece1cec1da81f5185a13bc0458149013d07d662181b50aa600cc121848103ea30a21dac7670f360fec23e847f076907d62d2808b07f610dc22a847d08fe07d227cc0331886154c24087670f3639ec1fd8f5b076913c606c80fc890300cc2a982431cd507d61c887610ece1e6c1d28c0d183607d42fb87ea886f140c28287670eca1cec3b5809f0b92052434d84f08857154c72c43fd82c6140c282847f1ea10fee2398e30876b30446258c3708ba0e92169c5030a0a11ec7b28e4c80f301e45c240b593921314596407980f230fc05a8c2905a63d5436f86ed0cea141461b84a5164d0b4e61f8079016a30a47aa8c430a0e14141698c4b0cb230dc25283b507f610ac58d83fd0a2910ae2828509160e105457443fd8a0a0fec17887e10e86208c4b043fb835225821dac5030a0a2c8a169cc4b0cb62fc210fc75b07f9081e21b83b50e2907d628385090ae615c45d48e65180502d660886ed00f21b7c33a8c3f1886140c2848551006a0b4c1d28793000a312c10f865b17e2081c1fd8b6503ea011c7858b69015e02d42158c3087f700f45cf82bb17aa3cac06c84830205081e1038c4287c3090c5cf4207887a2ebc61483e116ca0edc1fd8c31040e01241e385510a06142421580af16d110f62838509175e399461043e1807a082402a807e85a7118c625421f843e312a14ac5070a0a3a3210fc0350aa21b9c36f85030a0a118c1d287990fde087c2418b3b167e130c262861d168227442fa85f90bee1b141b580a317a1087e283850507361ca45cf81ff85762f52067c0411ccd01e603c8b851cf230fc06786e703fe087c124419f8a061414264819e8493394461b421f88ae2f5a0ffce510dce140c0c2818d0a0a30342528bd7164613342678b29138605ac35d836d182e28b41268b92819f39446128c2b180e115c0678c2d0a0606140c6850516222c4c26184c5163207fc4df40cf9ca230946158c0708ae1b9c36f85030a0a16fc0678b11162628ac26184c516321ce44df41ff8d7605aa0cfc4cf164501e603c8b8482a312940694079987e310c22a848108f201e45dd8c290b56054460684a50e3e1ec43d687750e42034c5e380d10646087c11e8b9282a316ac2a88035074a1e4c3ce8e390ed21c7c03e8b9a81a3180c051c0d9054d01e623c848108aa01e46238c11187e0e3440f87970ed61e7439e87931c7200d4621854f014630a2067c24d1731028e04585a50e3e0f94051824d1735028e045829480f311e42408455188601e45c98ba117362e642a88035074a129404587930f3a1e643df873d0fb2034c5c5860301b20a9c1968b8f02a2027c1b084d480f3159c62185d708aa120423c8249182200cc2a983a50066154c3c9879d1c721efc39e8769107207940ff81ed0402033c045809f013602bc03c8bff17f2129405140cf97ee0acc06740a38c22034c05180cf97562f9c5e582db1b01028e069808b07c2027c1f2809b0a5a02bc0cf80a3087a033c06882d300f305445b3807917610b4e27c8b4d05a61dec3ac424984922ff4750c5670baf1aec2eb47d59e723a843ea4e4d8a0606140c685051cf239327b2c6bd09d91e1e3c3838a9ec7204c33147ab8b4a1f0439087ab0f320f9400187d488eb11d47284c578a0e142462b47918a621e427adc6b90a06141423f84ec9cf715a473d4f5588ee38c27a9c5050a120fde04a85bd07ed3d4635e84f09e9f180c15343af8a0a14241f883ef001e14cc1d74f2b8a0e14146d24f29898a2582791c03b1d5e0e924bbc2ef0639242e4858f2312e613444bb4f23898a132c4bd4b218a0e) (ReplayFast.packedGroup 6 0x15dc2cd43df8bce0f7a6c7cd8f0f1939be73781229a1b0c1c2b8498586c62612685cd0d0bda342a331c6631af915c60d385709da303d430c852e892b0bec24a4a2985e628a2601c10b03520bd4601457181e20d5c2b84ec98c22183a08cc49d093604641df4ebf82360bbc7258eb583820e6c306854a9ce70b3c6ab4df9857a34926bbce731b91198e31e87c91022198a332c0f50c3204aa330c6650d9e1982422c6bd0c61080e10188448cbf1f843ef844f0fe2197c3688e468bbf127c2ef849a96071cc425e4af59606186457a4d678c322cd23bfcd6704b635da16cc77f05b11ede7068de7078e37e2088c0a502221eda754c68102661a846e0c75502a5328e22787f11945305e1898c169947185465147b7876619043db4db58dfa2a8a403c6f91e020d6430a88069b5737046da83c71b55329e6188b410429314e6538c529d1f04340914e8d860e0d5460b4e8789c63a3a297c52f0cbd055e07881569d071c0c28a4e759cea143a607c11b05dd273e0788363103e13443f087df0e861a1c0918175040d055e1b18156922b30342ca83cf11cd196607880f5139d144e48a851280e30124798865900e1239e60788e69cf71854733c6f90e821d1c3f8881919471a7c368865e992b399c64a82331945399e12182371a31200e2f988030cc9396620e8e58991f042c3808c8f1e1217c43a3881901391f3620e87d08f7706a472c47b78f760ffa0b9c3b31afa399c3e681730f6e0ffa735c0bd08d5399e0868d7d00df01bc0944cfd825633d41e38cfc926b13441ae85c28f0b105c380858d0be61e1449a47d183522ea22efc11508a1125608583b30c8212543e687d10f6e1d242ef8173025135f60868d7c8e3301c405887189ccb16340d68ba89cbf1c2c741843a9afb0ecc31e849499231c1c28a45958b2a32425d5c701175528a61ab8a868f5b35f43d648bd917a28a272cc58d1751395e06b811c9c9b109c71b4e3d8c7e0c0c3314ba98e0e2ea428a4e359dc20492715c70b154538a60d380f106ae13e40934e2383663c62708c0e10331201e40387889bff1c1c20e8aa2885737e41e48de6821f00b421583cf0092043a6f7c11b05d92d5629985310bd122fe5aa87609013005c03d47858f0a20221d0c03b0741099613288be983b15d460e48bf916e22fa6c7c7b907fd352e68582b91b2d321e0d0835d0eed1f4e3e9878887433abc1d041bb8066321c0dd4d498066000c643cf35107131c66438def079237fa4f1c26113c5317e0788120981f303c62f82b918e104ae33288190e8e049e0958171024d350e0ba815282af134440f868902ad1d3637e874c942714cc2988a129a4704fc31b4d1185ee001a681c705199d284e50980c499bf25c41d9896c999f069c7544c97857a331a648cd43199e0af46914c699a96091c64b45c184f2099c52242758b822bc2130c26104f2099c13a89e6989b051c1a1426184c227ec13189ee84f73134632426584f60992629cc531aa909ee133827b04f2230a629c24704723242473cc0f18d1233e30c80f51a1d1eb66428c5318f51df619782a684e706a431f810b0e061df2132c26511ce098c467426184e60984526477d8a2a1f843a1877d089e1eb409282bd0cbd30ae6158a3099731be430a865e98fb06b420a8a0c98cf1c0c631c1a90a29278e61589e3144531360f78d1483a738a40e94c3989ca10a2619c4050bd130c6202805f077d30b66328d3d07923502615ca2104de283a612ceb50a292f7e3818bde982f069c5064b95972a3822606ce1d1a160af46cb4c0782c6020a601c0f117ff39d428a4bf9876612525fbc10902512a1e0d68a0c943f063c05f4a13815617a22e1ca870b8610ea506c70b1d0e10ea45fca23117e09b450948bd943e09bc50648b7916e09c413788bc916f282c14188b697e7038c2294be78dba1bac33a4bdf9ec6145248fc313123d2f5e20185ca81431cec5d9409d8c7e198a001c0a1000602725e7c05717b52f0e409851493c7278c1348a12977f0cfc06e8636976310142144bab8be6198c401c44f10052ea63f18ba1900217ca5b5cb6b06120c1c4be4b6b95ba0c344a54b6995be185456e4b6782fa062405f4b61835e05925a6c29905dd2d0602b83be967f06bc05f481d83523b22394c1a910391c6e2a4871a887b115c21e403980721ca22c8c1fb0b2120b6261882c80d306940344b3b89a634423a6c3510e991dbe2bb876e8e4b00cc39249d1806a0e92411c5571c79177e20b85de8743157c1d047338482208a08bc1170e6510ae016842a939306c476b481f83463afa3f2c70f0fc906e61c6881e819306e4064443b8e1610ea4e0c4791e4d26a62828e22874300ec1d048f382fa0624062484598c607dc1028c66904702242d3821c820b035c08247fd807a38aa3f7c6531dd11f1e2bb85790de91f062b2803e8f2b13843ca47ad8c7e0b623d0c5131dda0ffa3cac43f027a12e23bdc53f0a6e166a02ec05d07790f363bd83d3079a378a3bdcc7d078a31ea3bac18702fe059a3b7c5ad0ac2152a210c57f077d107e210841f083a23d2210c8f308422caa399c1d705d9080e1018c6281731ccc05c80b718a91cce64080b319711cb60d780a9033116562ca82bb057233f22caccdf05a2363a2c9c04503da07a45f944758c0e0a9a235c50901560662234c1a70249119e0de83970b0e)))) (q (q (ReplayFast.packedGroup 6 0x1c1c6488f930fd203c43c78bff1eba043455549158f5a0e541d583a707be188c48a4ed7921e24d44bf4e1b8106039a4dcc2f10ba215a44dc4a6784de299a6a5c2db0429265e0788996989f24b4078894c95232b6c53ac26f14e92a3e7678f971901266e5428a91133624d45474b95932a3b5a4d0c39913b202ac205497d93422a641a789ae920f1c0c3828ad688931124307469d861225f200cc01901851a2620e84ee8a9b06b40d181a9120913be55e842b84de298a00ccc2b0032109c4834019943e30ac7c78b6700321a241ca841308561b94375842907f21794055840508062cfc24f8f8b0976153471683df075600347cd8215042e096414d82f1068a13bc7ba890b189e2e546a58d528a9b08c42a6856b042e0964178834509de3dd4485869d172a313e5398a871dd12e562c68abf150e2d0c4e98c4f16911a7670d8e1d0d3a2e527c5c4f709e611bc25e49079f163e2200cc42b1856241c7b98405003125de6f880618576362200ccf7301562cfc2f3877b0dd6287c12a825906e60cb400c806104220bac7bf4061841625da00cc0610032082c688495b8de61bc471f490792b630ac5b38907035e05ac59f8367014e320412a4907943e1b744ad8e7d082610ac3758907080a127c7cc89b98f5a13be27789b8920f1b744ad8c3889df13bc4dd890709a22a1c5594ed795be0d8c4d74bb19bb637441ea8c7889df13bc4dd495b92b6109c5d88c2a990316dc1174bb18de61b9437886dd042a39747c64b0388d610a24adcbb10dd6287c24f87ad097e10ac21480ab167e26ec7cc84ef89de241e4ca8aa689df26e44ad890701e2329a215c4ef01850f361e6842b190129b64c889ac941b32046f383d51c1913be61586e50dba29b42f284ef0d8e1b041b48a0d0ad63e6c7164a0d8dba1b9427786c116063e645064b038ac6179a506c4ef14da02ac202842708261b7437286c7068a02fc0cd8a0c89df29b40558b3f1f2a1a247cc84ee8d1315942f344ef94da02ac59f8f950806101421385e508262cfc37286eb16ce287c05f849f03361a241d483a709de004429a8b028d1312fc61586e50dba11f423d86c3068a0da47cd8e2d000e08546288915137626e428786891dad2e566608b951c353e6e0078e989f2b29b42f28c2b0dca1b743758f9505e20bdc7cc85e70ac614d43618369143e09541758f97045d3e6617882169f2b29b42028427015617942098c2b0dca1b743758a1f017e127c0cd8f950f5a179c2b18535000e1b0c12a820b063a0da411782ef1f2f00741534f95897e26ec4dc850f0fbe1a1c76b8357154d3b5e5768ed71f2526e64dc8aac994f1c1c7704a6d8dba29b461cce7d0851287e0bf8a1e94db2d545368c39074d25f6183892d925a25f2536c9d91ee629b42108acb8f5a294e5298aa694ab2a1c52a4a6d815229b400c831d042d006600c8015001a075c712806094db15fc653495b96022abc4ad8956936329fc1378a3893272b2c1378a6c929b264c4d8492d929a09bc4964949929224fa4ddc9bb13453e4e49e826f12493e464828363129d240e0d081a7121e09bc481497992ca25261378926925325e44a4826f12513dd66fd8e17079e320a418c83111060c3441f495b8dfe3caa4accf751299241e4ac890712b52bf60d381a1035a243257bc949033a26b24dcc95515fa26e457b87050ae304342b84ee993623ba457040318e0600c2506c7ad154e28345754f8f837e09527c4c5e91ee63e2252cca5915613df652a8aac95f73df456b4a5594aa2bea4ddc9bb04de2632529caed04de294a7c6c5e91f1716dc12a4f898b0208527c3cabf157a106455a4a5984de29627c2c5610bcd264e4c9826f13ad26464c889d29ee71bcc37286f10dba1f1c2f385330bd1264613789908cbf268c559865f155910ee2e1843b097e1e2c1dc844f1ee53e0e2658b229e1718ac1dc49a186ae0d1c4d049d98a7e3c2a4cac9d904de0d5c1ac899493b30d5c1ac89d89eff1bcc37286f10dba3dfa7c0cb47150e2b7256cc0ab085129ce5a38ad904de29ca52ac26f14a92b4e569865f13553dfe72e81e29efb2b7c32f89ae9eeb253c32f8904920f197c4834c2b98563dd413185c18b822afa7bdc31d04122e8c08d8eb505dd3de60d788f302cd3dde093806301853dd62e08a649ee718443304f1982fe3c62793c3131e4d3d467a8873e8a5f03c40ce86f90c2a14ba3aac681099604cc3aa45c18b8230aa7b8c10d0c7a3dbe1868ed09edb132c55d4f6b8b1a03c47b4c61502553c1e25f81529d9316346e449538832254a018c1a91d061f8422786e50dd600c47648f069ecf133c7704f639d0618f47b14c318afe30c27b2c415076614547768ea49ebb06841ab838a9eb706ac20d85149eab07e46354f5182661c9a36bc6830dad3cc629e85430bd13cae07883571db1313e086863d034e1c141ae8777199e1e2c3e5844f189d3b660ce8ed907153c9e07981a706ba134c3bb8ed98f161e343a187531db11d560a987551c8d14be085863f0a5d3ba637e80f11dd13c660c780c496fb0c4c780861516f93b262188ec88cbf1be40d1865e9e1715142f4479f82620d3c3cf4ee989a23b82402c06310093b8e0de81c105d1204e40986608cbf0d8c32f4ee1833a14443f087df0e861a1c76ccd430249197e26886150cbe144276bc1a901e2054c0ba8e748bcf) (q (ReplayFast.packedGroup 6 0x3e5a0cdce5914a505ee37986f101ba384204ec37b12ca00641bd8c2b013a2dac0d78f8f00ee018c37986f10dba05ec1d789d9026e2cc40cd8199017638da0cdc1af0212066c1a28f8a8337063c37986f11afe05942738edc82f70064615809d035e095c0bd819a84af00641bd8c2b16d63e3c03186e50212061c0c78f1908260ee475888a115ae3e541a2834704ae245455243b994e638ac56e437b985602740d78f8f003201dc37286dd0bb60dec17b869d05e220c409b83b9031e3c6471281130236197421384030c5e025c494892d1f26251411084fb0e06163449b8739129e0db4363874782ca13ac08147398c7a185478f88111e3518be18684ef8d3a2b021dcc6f308d6066a1bdc949003230ac04e83b9075e3dcc5aa837b0e7213bc03181090e0209641a28ccf1e6218bc32e831d05ba1d1c3abc58d154d1d1e60680e91ed22b0a1bdc01918560dec1dc47398dca1b74274873889df042400c806315821c241378ccf06b229ea1dcc3b9003230ac04e81af03360ee42148f18887709bc7808a7a877325246158019013a05ec08480ab1c8a104c03183b91d6213ba0bdc0ab035e1bcc378817a877330ac04e80ab1c8a104c0d7801900c61bcc3788a730e0e2a8c084817b88d63b2c3a3409d88762dac21d809d075e006403a8421185601dc0bd837b875e06cc0cdc07704aa09641dc892e82f72cc41d78b5513b206cc6158f8f00c6176c0848187031e3c644ad8413007e0dec4ab894b121e24ac0cd896d06f2240c4dc8501014a1e340bd87b902623b0c752893b07ba337c2ec87418442025a1bdcb551e6230ac3a08905068a0da46818a99149a26bc562837b0262067407885010ead1d065ca862f1a062abc4d78adf16d203c437c8cfc887702741d78c2b0e82263449f8c2b087602741d78f3116aa24141b481b312220954497c6f30de2320432f892e9223006403b809d0366063c4ad8f1902122634615843b075e3cc45aa890506d2244403a84211ee6018c2ed865d063a046c4ac89bb15562a4c5218aa9033a04c407884ff06f61d5e052875692b3104c2c6895919f62ad41d98ab8931b252404e83af1e622d5421d8905068a244448189b90f161d0c6158369036600640318c2b0de61bc412a8c810cbe029c5fb819892b3018c07889479376269c0b989aa9287050c691491584422efa488c09d075e2d54798801900ea10840318c2b125a2534627843b120a0d141b4874101cf067436e86eb01ce293c5638a9b06fe140405281310eae0424086849f15a1241637286dd0d861b1c27286328e830bc432ec2550b6e3dd221dc019013a0ebc03b8c2b04b20dcc1dcc9d91f1e1bac12a85b704420cb41588f74875f06cc193c0ab084e0312158c209063a389417740e7833a039c3c5878d0e861d4c73e8121097e350a073c709071502766158f8f0032018c3758f99013a2dac07382b112ca2afc48386e50dba240c4dc878b0e86049c32c8991182e170c20984bf122a3c2c360862307be38a448842b198560d1412c419b92960d5c48740e796d62e5457d80e71dae24a2073cafb00c6340c084810b1336095412c8373065a29b204ecf9918561c0404e869d01ce24a47c989050a9a163420e85150fc21f742278781033609641a28369126e04c474b832b064e1b44158865c83371534482894f1f221854268865d0da23b9a073c09d061a3e6204ecf990e0230ac04e89291f2615342c6841d0a2a1f843f4844f0f1e1984308861901ce0cc41dc834506d210ec482893712860ebc26f894681cf15344ac89951371027600c8f990e02018c61580e706620d141b4809d1e32095410c8c81014e03140cd898d1efa16344c889ad152e03c4098812702561d0430886871e0e0ee24c8ce291321263638086eb131a265c4cec41d154d265e031881d0a2a2a8c4cb87dd02ea1e044ce8327051229b6175820905dd2676078899c931b305c2f8843a813b018c37986f1082602ec05e809d03321d1e12a865f8122320204ec70102123ac46818f7d135a16340ce8e3b02522b343a3811b10320274541433184b230aa073c0191f3230ac7c7806306622454479865f1e32095412c834506e6088419680e70c6d197e3808f7d1522163430a812b01e229b2073c701131a039c20e865e81cf207455180e901ee0434073844115a5263660b826f0b86107452d84d113190cc600c8f9900c630ac20980bb017a0cc24cbc99701e209cc4d643318e021bcc378825504b20d141b98331033204247588d031efa2a447b589ac9f3300640318a73125a2534627854d1f323e6e5b58add0e1638a27ccc019125a29cc0318c2b0bb61bac3838f9705e20bdc34e8ab1149e107428a87e10fba1d0c38b812302ee042417681c51d2e097a7cbc707103a38a420e8ab09f2b104c7c48929150e252a7c6cb33157e24d44e34f8b9a062afa7c4c90700c61bcc3788413017a06640848aa31a062b5a7bacf730bd216041094c25984a0f6a774cf7f0425228e0e080e10c6d21a6451888104de21a257fc5410a8e17a257cce4b063926e6382838a922b0e5c4d04803898a2aea018c58d0e02200a00cc019018616b401884271f1100c600c80c31f0a104c50f8b670b5a30ac37986eb1f12085c10a80ab080a11ac17881bd167e127c0cd89b90b9e314448a8f7d13763ba44458af915fe255c01883de9dd3) (ReplayFast.packedGroup 6 0x2742df85ad01ce04a40d7833702f6108479889d916aa2bfc09b8173125a24a4381813912ae24ac4b6894b16d606b463e8f65068a0d644b8816b02ca25fc5d1847309c6398a09cc92d12523e4c09c8e6512821e143f7894482f7039c0bd894916d505ee00c80e7185604a449683af12521c0c27d80ab1c8a100c2098337035e01dc37986e50bb605ec420892b1086252c543837f026e06b41a2846b0a2a042408d8e250fc21f744b880970f9618f424989150fda10c449d84bd0d0a25d20bdc12901563914209801901ce0ebc4948337125a06bc04e85bf0de6176c7c9858d1cca2eac41f883d0c7a04dc4a2811b08d504a60738019013a3e142d6807700ea30ac2ed8257066e24b47118f3113b22d5457f85e90b0205ec17881291a623c6408d84130562243c4ab892b12da252c66f80a50e0a363c7ae42b19f261634158412983661b7416e8a8f04a204a405d8f0f0a460a6479942b18b0206cc2d686dd1a62063c4ad85d1181a0a7635c8e7c84af039c04e85bf0bb624a4496854d12ca39647c941398272254c4aa4139883a105c4b540e7813a16b400c8c2b027206cc07383af13b22d5457f813702e71744274836d02d5039e09c81b3013a006403b86dd0dd60cdc0bd82f10412039c71189d915fe2cc412b81730a463c6406286bf077105ce1a28f3100c6176c20980bb0252042408d817284af006403a8077013a04e419b8c2b02f60bc410480e71c463cc44ec8aff166216b42f480630bb61bac1288a8f1a620ac45c481091e32046c4be841302e7340c5578ac502e62b3a0bdc5ad1c463dd2073c09d0272388c5aa86dd0b5a174407386bf1cf904a637986f10dd60bbc0cc817b0ef9039e04e85ad1856006409c83370412388c57f89d90bd23cc407385bf00ee01d403185db0dd609445478d3105622e240848f190236104c0948903033a251a094c12904ae340c14e425784ae0a7409440e7866e04e400c809d1f0a16b403b8c2b129a21a462780e71eea06cc055842712b60dea073c0751c46108479889d901ce0d2a1dccf0f169a0dca073c34516aa16b403185d106d2039a1a5c075084201dc03186eb04a22a3c1588b8906950dee67485f119c90d2e073834f06ae2a6a14ec7010e8a20043ab85f284af1c04481826f02521d1440085f30b1a26ec1a58a3e8273006404e8f850b5a018c12b829d035e2dac19b837b139a0ee448381390212061c0c78f19023619745a18ad70c7a3e240d38b7d1da20d145a48b3d09d605aa09cc1af00ee01d437986f10dd60bac7ba80ab08d63b2c0bd81390e360a9a1dcc1af00c61bcc5a388a515ba04dc385865d09dd0dee19b801904ae30ac14e8b6b013a01dc031837b120e0ee40c3818f1e320b7432e889f11422b5c7c48e25068a0d1c5c48aa4877308242d6807700ea1bcc375878f05de09440e0836d07722d542e843b9835e11ac2e88537026d0dee104807700ea018c5a38add0e1619743c782511dfe0d147c04337803202747c28075063a3ba214ec37b0032095c04e8f8500ee01d40318c2b0dd6241c5b583b90a2218bc21d8659066e25f47c58109021a0bac14e83971d12227219bcf85139a16b403b807500c61bcc37886eb06d219741758f7504a202ac767833703320e5c05e89a08cb301d4774462f93222b5a21dc31d0412173c48385ad00ee01d403186eb087625f47c5865d021a0bbc14e83970a7e3dec44e4511937638a4557429d901a018c483865d12fa1bac7c5810d053a10842508acf18fa2cda14ec06312fa3e2c086880d0382173c01f80ab07be180c14e80fd0a221afc24486591c96343c4f98b388a2325f40d489070dca1b7412886c50cbe12fc7c485110b861f844d7874301e23dda21dc07700ea018c37986eb06d2094432e81bf05de3b3c19b839713b239ac4d043b98032095c5b5837b120e018c57d8f8d13210dee12b801913ae2d1c0318f9a84af006404e8f850b7e30ac37283b9139a095c317837b08760db439c8ec91ef91ce63808c2b035e02742d6801900c61bc432e8f7504a202ac765892e887700641dc86e5185602742df8f85139a095c317837b0b5a10ec7be8a910b1a185414b8dce88771c04615809d0b5a16fc00c807700ea018c2ed86eb03523964647865d13620bac1448f75087602ac1a283671c8a104c39c437b80c629cc52c8707083a0dec40e836d01d203d40b684eb132513be2358f7484af095c18684ef04ad1d1e10c82508773027400c807700ea018c61582f10412095c0d7831d07721d241b682510f1e061c08987471afd1e3e0df81af0de61bac177892f02763b3c23589d88e931c042df85db0e923df4548858d0c2a198440b88010d1217ca3a4c701035e16b42df85db0dd606a472c865d05de0a2421d834506ce1ce42098a130ba11ce60d48aa3182e3a0c0ba8ab315261f74341880e887706bc3728251087624ba32ec1091e32104c551443b837e392409d833f1d9e12fc439880711190ee661582f104ae06bc00c809d0b7e018c3728a7310d21c1c52c8dff083a0dec084881d06da03a41288b61027624ba1bdc707035206bc0318dff083a043440e851501d203d43f489930f1e10ec4418ae115a204dc3ca816515aa0d144164257813a006403185db04ae1c042df837b1efa26444d6858d0d1203c42f981270e92202a1bdc54d0335095e539894d189e))) (q (ReplayFast.packedGroup 6 0x60c0624261979e0e2445282610ac226421c4c993032a2f3c379840d16ee2db42098c05015e0fe41d88b4f008a0ddc1c1858b00c607941078b9117c200cc121897d071225c460a83d9131a1e8c5db85ab0192253c3b9804b009a1cec3d78727013204cc1f34993979e098c4ba898d132330544be8b90931b158479f88a5049e083c5fa838517c1262e2bd839716a22e445228975037e16cc39582c7183125fe0ca8183080203124bec0af07f230145bb80330a2925d6022825b176d25c651c82fb124925b606b803d020504462f1811092d7169c2e44959937e2c642688b1292ab0bd4271495384b6253a3bbc6ff06121ddc3c58ca30f11253e044852b8a5614a429381d383a60872295c839117e1d8429587c3043922fe45f8838929b191c24d49499ea204924a3c0f503520492314c6290c42152a49dc1af02d505160a2893a928b150c31a451f8366147a297c30d0a5d051e0a38697067d25062bd8f4692230e642b389109277050401341f5801e07d249bceb90715238638788e0925f00fc0614693828e3a8a347c68f0d26152a496ca67166124ae055840e9253179c2cd857b081d024e04983f4923302ac72243b5801e0ed248ac7110a3924462d8854a921f14ec2e949078e222372482c4731cc5075e00b81d70541240e2af8b7e920306b472f48ff8c3e18941ef48fd8706192437a4587812a2f0202fc05f0b0d016602c81e291d723ac16882bb19b923ee65a8cb7078e330247ccc9b057632aa2c3c587077d23be327849e91d7333415e8d208c132bd430d861515e5181630486050de9211658c8615162d17fe2b48e2c8b430a2c2d045fd8bfe17f437a482b8ce2211237ec68d0685143637e84cd0c361a0c415850c91d32fc45f6819891cb1914321854a8a23173428848e39b8a373422e8dac91c3139428e48dd8c8e19d228acbb31c860f8a211c627076d06ae38381ab0846145246ccc8d057a324a46acc971a2d164e0d78b610d7e059a18fc61f076d0be61c1831f05f2164c5c648d3808a2e740f68c4091a3191c24f47d78fae1352466c3071c511d1629d85430e8922d629885350232177c3a2c451002e0efa141c28313de22d413689fa83b7076c3a248b38b061bd21a5c7c70b350cde6f88337191105ce0b9834a8c5f18bc6dd428391660a0c13788b09167279c13888b291971c4429048c99e6a3ce2462c53d0b3522be1e6857b0b350ea602083a891571b643718674800b001462148a98e221492452c57b0b39228670e83cf1c01227e2b485d090371c1c37e8ade8fe72d145a484cb13a51df66d5881b1b5e0f146dc45818b6e1602094c703025106960d2877c8f57178c75247258ab21c92210c68b1d0d10163298dee843f140410f43158ac22f72188c405084109fe13f826f13d10c3e3d58311061e2b02188c311062a24fa1cfc7f3073d148e0d98522910706a4737430f861e259a20ac88311a21054585489d9bb60f446e84891835203a473a488d8ac2174a441c8d1165521fe1348a6490e715a401f4869830e12e23ebc7d70f2d03060d98427018116062c085e890c315fc6194817902e2bb242cccb31a6e08f46b9485393da27e41378a04909f156c6ad47ab9232280c18989f681a71eac06945778aee15842ce48439086213c43f826b10c1213e13f826910cd210e42c884f04de214a420cc731a5e07ac6b0465991221074449460d8c1a196241fc55f037520de63482451976090c634454d95fa1532419cabf133a2af2418ceed1d8520b62628b10903736ac1e883cb1b4d15362a68af6840f04cc26282068743157c1d0481788322b8a0ddc23d0375039607284869023104c71b46a39b821a8a407cefb09e51e0e35c85208eaf110c27b45a1869e12b43c185a0836b1c0c5e181b48de30f2465a45f18bb626541b185f08cbf1bcc37885b7045e197c04781988bb71d5c14185da89bf137c360480b89ba27f2400c6151e02206c33047e9903632e238dc1bf04a119761b188ea83ab013c0ea401980323d7c32e8abe87730d6438d40198772006447a43b980320ee2274c4e50d89138e27484e282531c14094475586c61d523c7cf6d15851e1670e83c71be10ee61dc88c68e930b2c68241db83b61d24564477d834e067445647578bb609b453c474984da29aa3a2c8e111f209bc46447398b5a174221dc43b11d51c6e1a88a988a23173c2a544e98a220a0c274446d81ea186c23646858e063d8a32ec28304da299232cc0e508a118be63b83c91b6517ce55d8433157114462888a848be326bc138898a8bb72b7c1388a5089c7235427188d88a2309c451b44fb86b20d5c45744ef906e09bc41944e984da28f2271c26f1181124e1368abe8877234c1378900866f0f247004173866e05ca1a5c8dd069623ba20bc4170876232a1dcc26f11bd0dee1dc837a882f124c138826d159d0ee61dc8283082d124e524828314dd0dee1bd88fc8877238c13788fa87732b5c1368a70869709bc4624037869600dc56e826d14ed00de01b8e5a86970d2c47f415f8772057c454826f114d105e1388a4a8773252c455826d12550dee466826f11c90d2e01b88e8866f0a0c1388a428563036c24142579942096c652417b9a8e34041688e0e82e7295c1368aae82730f1c2ca41298df22b6a073cdb71b920f1c6d6409d9b5a0f146db4019803201d40318c2b0bb6) (q (ReplayFast.packedGroup 6 0x6dc022838103ce1c943b087670f861cec0658bb90f9e3d14613400b973a002c000856903962fec02283810306062c0e786bb06e20dcc0f38b79006607240238b630ffa0eb423d8166836f072c5fd838102920dcc0e68c450d7606da0e7c287189107365bc8b9d0ab2073c1c081cb17f605241b981cd187a0dbc118869b032206540c1818b070605342e48b830ffe3bac3b48bd30e4a0ab45c388e8839f072c5fd838102920dcc35e81b6839b0e042d385a517721f3c61341cb839a072c5c182b51eae2f4a0e6c1cb17060b3c62441cb973a0e041c18eeb16b907261188045043e254c5dc400b96f2002c62281c9043e2ee40db86bb173a00ec0228381047a0dcc0a488c9120507265ce8a7d17a60acc5fd41b785163122069c5610ba1002e1c08383051631240058f3b17a5002e0058bb90b4e155c1c6804516f200d4120808901a6052479c81b70e69034e0058bb916f22e741598bfb0112090401a85a70aae0e3402280d3036f1f0c5d38733036e0a4414787eb039a1c52069c3810ff625ac34d83728197096c399400b80162fec1598b9c80170e043e78c27051631242ab838d008a06dc1c18b79006a022c0698b830196002c14986bd187a0534232898f133227440e48e7e80170a2c62483810f9e309c02281b716f2034c5c185a50aae002c1308c35006a06440ca81830316059c23881cb055e23a20e5c6bd070220ac62083710c6208c432b8b9d11a6164441c400b87021f3c0698b8301962de41458c49008a15d460f81cb0d7a0a4c0a4800b039e0734154400b87021f3c613808b006a16942ab838d008a06dc00587150f3a1ec439a83a500720f941f1809f08aa30d425183f904621d1411442a9870628ea149c38106e5072e5c18b79008a060c0c5838302ce30f40a6898f03962662069cc2705163124374818b16e212ec61e89c1186a129422b80d285172e74143c38107060b4415d8b831dd62f4a142c0050bf909fe283864a84ef14d42e841418282111425b4261871a00e42fd8824848f115c2af89d08473211430d8d66846f18345d1423590f621dc013422d927e0bd4540422784de2a2a10ec5970b32152a10dce57033107c60f889f7148a09ac55f41f184fe21fc50041ef8a8214e42cd41dd81423e3a0e8c8eb1b160ae467a41c78aae15442ad8e1e82cb34f4064c551109d02de6d68dc508be339a050c5470a72174204cca21123e28ca040c53b0a66166a026c3830226384432482ea80533b340b24001809a00a4000825480fb10045e7404d97222ddc02680b316b2026404083810f9e30140008c150b4a00a411880450e4a01f43b085ed1c4e38e46098c1d07c630041fc8bce809b013404cc04503ce2e42040c0450706020413481c7150102061c087cf180a000460a8b770b4a00a4118804d04e22e4403ec55901021c92026cb7707021f3c60280290462000460a8b910e4a00cc025c0a10ecd00a60008c150052091c5bb402980fa00a45f0804b07060134503407d80522f84025838304de286c17d8920809701141c083831416285c4ba82d70452089c5e285430b8900a60008c1516ee091c025807d04d200a404c89e08053012c03e826f070200a411485430706089c00e82a9178a000460a8b77048e08b460283910b4601140db8c130ae63cf42a78a1b143a0a4c3fd40998702000460a802916ee012c03e826d0452150c1c18227003a0aa45e28247032a060c10780bf11760a2c45c407d8096000460a8b77048e01140ca81830706285c0e389df00fa17b445b8c13041e02fa03ec001182a2ddc1238a228097000460a8b77048e283a014c001182a0e041c18bb712ea08e45048a0700523bac03e402980522fd41c18a07070228245c0804b00fb0a2c5e2404b8dd20e0437083831e863d5c6058c1906e20dbc23086c109d62842014c3811412282c37486e1068a0d341928a15178a3d5c3614001870200040148f3f176e25d411a8a0b068e2822014cb9100020e040258bb70b6608bc00e802907020e0c150404b868a1d1a014c2b3178900060228bf5043e2edc4ba800116b2011c0f7807d04622ddc014894f172100065fa821f12ea2edc02283830002012c5c881e7046627745058a07041e2f84026c2fb1239012e10f8975176e01141188b77172209845b6803303ce30141ec80c9009e1dc43e18c010eda1d842bd88390a4e15745a881d1183215bc33882d717c100065fa821f12ea2edc02281c5169e0ddc60981f1000201f41188b771722084c5b6803309020bc41ec87610ece1d94027804d00961f0c39d87791802032410d8c05016e0a1414380990bde06840988786816f02bc05b88d7181101f65fa8b9116de306446d838107063bac0ee400196ee011460981f117ea087c4ba8bb7043a301411b80c90ee21f0c3b687611722000403e421f849e3cfa10ecb6d008a304c0f88381032a0ddc0c183dd1ec22edc4ba823713ca279c5c8803300fa253c3b08767009e013402587c30e76300410e85a9050602bc0628099082610040d08131043e27aa130cf61172209dc0198b6d008a06540c1897503ce0f640278c01179e09842008be11812031410780b711610f665db804512ea079c29542619ec225d41c18bcf0802302413083d916ee02dc46082fb114d0f660228383146e230c16b80b716ae2f12130c98b04c225fc5e74389832a) (ReplayFast.packedGroup 6 0x3bd2016c18d0de9009601d855f105e0542010c64905d1006e09d833a802709140108013108600b400d820f1961006e1ca839711f5004e0108025048a00b400d8013072e00bc697806d041e01fa017c025006a0084016801b00260e6403d807f03ee02bc0f2820f0e8a012c6de4021804a00b400d8013072e01ec03f80af03ca00bc0108d4100761d143b3873b176632da010c021007200be119802e804300b400d801300fe07dc10681e5004a00842a28c991942157c01d8745009e15d43b088bf1c4e095c0ea822f05ae32a41968233196500e60168013003601fc0fb820d03ca01ec057802500b615141cd80350116026c39a873d0e76389c3ce87670e8a353c68a8061007207544e88cd305aa0b5c22e8d251b02355a0fbc02d0026091400d807f03ca01ec0578025072a0e5c1cc806d0abe00ec41c87670e7607e41e381f71c1107e60128397048a01b401d80af072a0e646fb81f7976623ea0bec7b7078a0f446fe406d9a820f1c6a9402f804a016c1cc8d451baa157c01d81f710721d9c3cd83a508aa01b4017402580b60e5469e817d08aa0e540128cf10e820e141914025804a004c081417d872a34f402d817d03f237c415982b91ba20a4467841f9872a05f415d8d3c82fb0e5469e805b1b1205f46f882d119e20b346e8816303f105f61ca805b02fa33c469e802d0a92009400d853700260a9422d802b058a36b418b807e88b70e5469e805b070b1af41658dd082fb11fc447405b805a006c009805b00f502c62af8f2280b7016c2a2839507320e6c057817d1a7a35146a78e61193200d4045809b0e6a1cf471c879d016227420bec0af00b600b4012801b072a004c1cc839b00fe07941c28de51bd2129422d817d090a03f40a48cb51a92000c29487351c721c7a0bec3990736225c38a8ee50bde12d444d817d0db21484325445b87360e546f480250026115422d810319e10e160168013003601fc0f280af004a0e6c2af803b10721d9c3cd83a508aa115c2328d0701fe05246a48cbc80b700941ca8013073235446f58e070abe00ec02d80af197e022c04d873d0f3a0e9422a81030bf50c8e2a4853708aa18d43a0427b859a0b2c687424389e61a4c1b941f9872a004c6c484f119e102c6294871f00c23542036c02500261c8a030c55b1aae155c2a88d551aa61ae4069402f87320e6c702845f19fd00b64438395005a0e5c3ad402d872a0e5c01687ad110d00b61ca802f1a7a07e42a48025005a36b433883171be20a94030402d872a00bc69e802f072a32d41ca802f18f600b40fc81e5072e378c02483991bca090c059808b01361cdc058874700d907e61ca802f18f621540fc8d3c848b218c445826f046900be11a802f10c609bc4454233870a08d2017c763072e0e5429b8545185a00bc191827b04660f2463581d51c4e1d844818231048a174c6384233864609ec1ca8397185a157c01783991bee1d9429f82328ecb0e5c1ca875b8ef61eb229fc395072e30b43d68549004a14dc29f86711c020aec6c682a5062e1672191c395072e1eb429b853f0646082c2ce4323872a0e5c616855f005e0e643ad83c903f237dc119cdb7058a0b1c15682bf19ee38046c68dd301a20cb419182331ae91d6e1ca8397185a157c017839918fe31cc0fb82c5058e0ab415f8c5b191231bc63c80d1065a0c8c636823384661d6c41c4763803614fc16a81e3072e0e542a482d5004a0a94616876518de1eb429b853f0ec60aec3b68c888ecb0e5c1e4854905aa00941528d8d072a1eb429b853f0eca1d8c15d8e010edb19c42cd476585aa34ca3b1c3970ec60f246c68db705ae35923b1cc6f18e60b5c635402f805e00ec6324747860e08d213dc27b03ce3d523a2c55f107107562ba81d48e830e541cd873393e237c4687845f1c2908d6012801b0042004c11a41cb82c6121a0e4c1cb03910df6085837d10523bd2392c8f919891c561cc839b17b1192e32584d309a22262325c849099a212a312ce131bd6117470c45fb872a0e6c7098deb08be34222f7c13d1dc917161668d248b5b370c6a682bf1bad0ad615a82cd03910ad615a8cd5056e332215ac2b5059e34a22d5c6b30d561bd22d4c80f09ed169630284508b470d9c73445918b06194c7a345738d5a1e420a1c1430e8115be383858d1849151e0d184c50a2515062c186471e8d14ae2dd8333045d074647581d08a4f06cc45444a390ae21341378850892716b42d786f48607042c1818f08890314c43b1438d8abe0e32230c6531d7d11166878cd3057633821f3c2c7057e377a1f2c6491e250f8e32483718e1a19ea140c8df050227da146c53305190d361a682f506e10f667258f4a8747110408ac11504c10a3e3008450815b02b4147439f8c3e18942a5439182363d2a1c6c03b1d5e0e8a1bbc1b301890dc6179894a869b24cc1838a84864b299424988f4855f25540af42a9873e171a148c47f180d0a061408abe84fb09f413488c6851f0fb4206428b8d720a5a102c20503ee354a037c10d00de3c5a143c7110c8e19ea130c647093909363888e4c847b194c60741d183a234fa10fc22304031a541a141cf8a7a14d42cd41cd88fa0ea20e5c2bb059a0b4466d41c983920ae41658d86839333bc1598ce2836f0d8c30a86a6821f14cc4a240cb9c1a083c6df40478402043a005cb79001631145ce824d0066))))) (q (q (q (ReplayFast.packedGroup 6 0x6d628385090af60f0a0cbc22306e506360c6830b060a24f20c6c917060e27d20c2cb6507923042076cb9f058a2e12067c03d01f9031e62b8c20816b0f845bd40738c7a0c22012c505098201cc1f78073004a12fc0c6893b02bd01ce28285090dce009436f84bf018e1b1c62c86c5030a063403980ed1ca23924067816901a21d8a039c4bf0982009406386e70dbe1b1430886c70a0a142462c8503030a06342048197052a05a437e80730e3e06d405a41978a0e14142848b1b160e2c9420c84a4818f009426084bf030a063428285090e8e2c8449d816901d21d140d4810d06f204943a1878b0fc207fc7808ebb161a106c47b4025898200940cb81850a0a14241a284c506da07fc59081ad0e1608fc58384c307161e342588745021a333c5438f5b00c6104c06344c3804a13141b683798a0a13040ff83070e8908fe01284c506da14142818ae7004a13141b3836d0982130c55081350a122c3428281ff164208fc20c870b06f202943948744898b1304282843d0bf2131430ec9c704de263a2fccb2504de2982260c50309822af22ebc1a712c51306281842b88562caa252c6110c4e06d459340c7818e23c221ec80313490fbe7948908874b1a74560830d127d0a562fc8c29094a30da123c197032606140c688e8847f29a42618a60819f06140c680cf02cd07fe55d84c31585009639580e90a061d6c0128505098a1cba012c72b01d2140c282802515ce07fc39183650e8a2c8408685050a1208fc5868ac308323a3211fc1a909860d842eb8aba83ff140c39a8a2e804b1a6c13c872b097e141c2828509098211540ff80250476189c5cf8c11186e00ec2af83a50f321f6426a84a5185231847a983ef188e08fc5dd4025897e1cac13c84c103fe03e422a869b0dce1b7c28285090d821b1462c871506d60a54153802517362e2c5c9843d1731009612382bb1876306c0128c2e848f2dcc5e88bcb178e091c25287d683ff03e437386df1cf21b043628c4b173e1c541b582a703fd1306395861d0e5612fc3b080e90dce1b7c28385050d8a0d143b284c10e5d1d9658a8b0f12ba2adc383810d0352175a3b1cb9f18222f5461b8025185118767188c370a0a39e4608861d08ae30a45158c611ea6314a3b0c0e90a061d6e5178b2b157a140c4b181a70a0e2c74086870906aa175a395c4bf030a06340b3872b04f3261c4e38279134906d60d4830d03691cae282875b098a1cac5c2475b970a12fc0c6818502ce140c4e280f112c51d1e3a089cb0986270a3a2c969098625823a0c4c509a22ca239bc2b9173d1cd613c8abc8e5f2c94516827915751cae07889608e4728b42618a348e3f10644e384c5164903b628280ed0e371c6c267882c8e37270c26089be8e2b150c29a85d28dfb140c2828509160e2c2426289bc833f15a42e940ed8a062714281819f162501ce07680728d97186c26986a08d4f0c3440046a5835203c42688ef71de900ae2b186710055199643281c1037a199412d8d131ac60aec6ae4353861a0bd418383528d1f20f4179883a8cfb191c33b4665838206fc6b48d19057635c2325c8dd0db21e52265c4cb095118de00d836d03b918a60c5818302cd17ee2b186348ab302542de822a857b34ec15e8d1e895304cc25487d3190d08fe11f85590f2e1dac4b5869b05190cd619a837288ef010406d847702050e7e2bf88b286130c243f48f208027004c1cf45118026144210ec013043917be00986288bc7004c347414580260512014c013005117660098ecc8b13004c472457180263a9a2adc01311fd15460098ece8a97004c4a14137802604da2a4c01311450f7e00983de8a8b004c3b7453f80263c3a29bc0130e5d144e009872a89df004c33e44df80261b2a25ac0131c49128e00985d8890b004c31b40278026009a232c0130a95117646c8c9c88b7004c72085bb0c51068e0808372805b062c016406d834601b2012c457004909a613484a2856b0d1415a4285808a0a12206c68b09bd09ce3828272872f00ec3a240c98abe032218fc643063d0d96385881a815b1794056435b8346144a1a4c4cb1d510cf60d189ce86770c343324273862615c2136c3071e55055e0ce815680e30f3c038426b8626340a129c30d04e5006e00d871b04a5006e00d833a84cf2194133826d04d5099e277886480371c6c0e081bf00360cf41ad834904ce21921a4c71b038206fc00d833d06910d6e42d834710b909c6055840c84d709c443e426990ca09a4135435391020e64435426384de224a129c8650736217200dc01b0676094a00dc26304a608c40e081bf06b60d941a9801b108d098e129886504c62212129c39704a621941cdc26f10bd0e660e081bd062e00821cbc71b10b9094e0df8252872b00d479c426b84d621f20f9c1f31a290e1637e836e86a72174442835310d90d2642f887d069221ba19dc1bf10b10c8e6f08d3905763612129c0a104a50b560d987e485230db40b642838362139c0b342818c920c6213ec6a70d9a1a9212bc3b30f661f241ff86d517f109163228588846b0a0413e82828273074409c8c0c80db133c3cf4013846a01b400942338dca1b12103c64905d907e627e80f3129107de078820683ab06a45ff4151998e335c15d8cd880ff0434234406d84c609e443340618bc63d9202dc313190d012e055841080730ecc3d5402f8266) (q (ReplayFast.packedGroup 6 0x6740fc437d833a0df2286c41d0add06de37c81b686a30d44286455183821542309c027027f04fc30941e783ce1e6a284c5091e391fd65788aef136a25445748723833a1c8a3f9c2cd056e349a3f5cac309a226923b2c2eb1dc612d2173c765037a0b9a237c4bd097611bc27b476d927a03c44d1432d84aa08bc135c255065a0962094c76d02521fac4b1826b15791fae54387ea8ae33b8c2b843c99be6380c1e48c8a8fd72a8c49f42f385e60c1c49846138036184c1a047e981c206123ebcac10c2a2b0a39acbb31d8a39c2156c7351a8e0ab46c847358e6a0ab46c683c51b111f563a389008b87170c54384bf08263de23e9c1a706b21f223e3c7c712191f2637f89368f8f25ec59d896e8f87152c04844a992f624344b9890b09511ede2f1860e8c27088c309833e8f63128c24e40479c2e35446fd80471905128603b84850946038c25044cd899a2b0a0d4c1a9127d050625f874702821eba048c091045d1ebe28587ae82232a045228ab9154e044455a439d81c60e723d7c959099a133c4e547a38a5609521b8c64706e11e7e35d801a8f3736fc6db8dad1a5e0f141d0436186c21012015c02b080a25023cac0bd0176061213fc27f03250e161c2898514491dde1ac87768f2300d43fa47878b120eda3bdc5890e621aa40c9438586b20d5c4c441fd870a0dd20f4c1fd03d231aa0f6c04503d91a7e37f869f1d6e3c023bcc01b02d605b401e85d88e37061c04b84b485ff0bfc39946c7870612d4013818501c20bba276c6c70309024e0a2809285030a0433a43cb8e362c8c58984c9138905f63db817d1bc60f2c6f641cb89e6072c2764773821a09aa3b8c38103091dbe06b80e3090d0d7e25184b506bd0d8602f87ee86bf15e432a435586aa0d7c1b089b28edb259c5968db5166915ce0e2804503c615cc2ac462d8a7e2cfa284c62d0a120b1c68247658c9a0baa3b1c76304211d5e3ab84f28d2b0d0c34886948ec715f402c46f198aa1bc465b47618786174a3adc6eb0dba19da3aac57b11dd1cde3778191093d1cd669e83c51a811cc62c486748e5f01ac73e472d8d2e3132395c1590309130600584c08d8f0054363472381e21d52182c3050e611c860c18195017d1c7e3a387f28e071d1c53146b7835e059a357c2311855193e35786b6898319340c942cb8e1a0b2a13fc27f0c9e1192222c445098237e46ab46fd8932061234ac69508c91bd607187308d6f1adc0c946ed93b613344ea465199f233cc1e48c5c8c9b194432684648dcf051425d45b98b72064a29bc88318c5141629b8504878f354c69e83c71a810f560e888e707aa303236fc5b308c91b1e00e811c8d3b03d4093468f8d5a1ad40c944a5894a374233dca7f05ea24f232dc4850a7e025a316c50919a1184e14f846489bf137c6eb46078b1207aa302c6b105a5077e10481de8bfb0b6c7a545f59e6215122d5c2c91a751696487859a8ab307b40f1454981b2009a2a3c1af0276059a283cf4f0546044c28344b9828a12e229bc0910a91142616282c91a99141e10382ed0af2166a1a9c3530d1d141606e81848a0700cc5d941198c8e0462063c5ef018d079e69781e71ac1137e1688cea898b0b446ef44c3847e0a92259c4b30059130622282d105723662252cc790792374a249c569125d11d6418881e857b107475d41c983920af4665445f81ea0c1c38583571ecd116e2b088a4886f136477d86db0a41106e3878eac84fb184c269827c883334c40898452860700f40cc41078e0638f4083830287fb02440c243f383420c1c62f4275944e09d457643f187e60fc42dc84b887df06142ec8198873f23143164005800a0e7a1f0c00508b50f0e0028492873b00142d24379800a16aa10dc00504350d2e002896c809b00140264315800a11d2185c00506950c16002860485a700142fe4059800a0162165c00511f904160028104855700143964295800a1f1a123c005062908fe002860682bb00140ae4229800a3b2a071c00501c507fe002881483db001472e4181800a06020f5c0050a6d07860028e40836b001426f4199800a38fa06bc00501ad064e00286f4830b00140cc40ed800a18145f940c78b1219da05ac0050b6e116a03cc5b3049e08a42ac8e8a805701541068e94804b04cc2a3400583262f540028b85047e009461f816300562d945cf80ed180e003422a847d16f6304403c81b503c230845d7818503d602d2015c23f0326009461f800517aa2e1406c8163019d00160028c4b05a22e7a002cb9f0056310c06381ff000a30441ea8b64800b001460840c7818e07fc60840c78056310c1ce80050bea031a002c02b000a310c0f68247004a30fc21b8c3708be02d605a838c805708fc0128c3f0d7a03b40c9802b17a9091e11f8025187e0ff45c2423f847e2e7c39082cb17f908fe5cf823f004a30fc123847f17fa0b2c5c242478ac603b433881931dfa2f5211fcc4b17fa0b345cf41e1841607820c9c19305662e7a076c0ed048d064e39b819283ff00941698c3e83272ff40c98b84801b00347594193804a30fc1fe8b9f0576312a076c1ff05562e7c15f82f10dda064c07682eb004a30fc11f86bd17f908fe3018025187e0a5423f8b8481db08fc07642ab858a2e7a14ac6df0dda18c42fd867a848309043ea423f85e2009461f8d8107fa196c5c582ab171d07fe62582c7173d) (ReplayFast.packedGroup 6 0xaec16c806887a70b8404080d305c215842cd83790af23e1435f86b50d1e212c21742e194a60f5c52982e10f590f3601b861508750b8611a8a5307a610b4203842f0a6621845cb8567079a0de410a8f4b1e9a0b8417184591e960b847a685fd07aa13040d8872a89830bc41b98e8b10a20f6222cc5190a2e056c19ac185066a064a1e9c23514a610b420383cd0ba210bc1bc826705e208547a585fd1e9a26dc17082e308b60f0c28d818507b210c41ea8159010610dc26543cd86f2099c52985cf0b9a1aec35686b5085e14f413387ad0637218442b84c1042a0c6a1bcc5db06f221541e2c673109d0de62ed8a5306f20f3422c8e91109219c418b88e10fa90236000808d078a0f4c5ad445994a6107c1bc85db05e22154338831708b2057c271837b097e042c44884de90ab176c529837910931584457408d800202345af4379846a10bc2ed837910921c44427c66b01a6002c1e1484986f221242ed445389060ac422943798bb610bc1bc8671062e116474284e50fab020c38dc1db0e3611121bcc5db085e17341bc441982c20c721bcc5610b3615e42bd8f850e1e082c4278379108e0a2c4254379863a0e0c3f7841906f2120c3ea45db94a60f5c42a82348877176c21d485594a61eb442a800b04ce08542fe845b0b89215652988550e1e17342e78267042a1eb442bc8611e96119c26044898912076a42aca53085e0f5a3e3c0d30b5e158439c87c6852719ac149883c89f713ec76d48518862132a427c70f08361a2c0c18294909b002c1bc484b830614823e3c081001606023aac75511a22d423d7cd57074237c2269c4f7010618c43d7895909a6233c3e348498102034a309c01b0f9e025430948478ac21aa4358830a85630ac424544598ce219cc2cb845884c721941318876908b130418e46ed84a22d4c3e7808f0821134e37684cf09a62d2a421c551045d21065b380588ffb394c5a947bd84ee116c08787bd07023c341b944cb89963d7c7ac46218c02180c3108e1a8fe70a5c2f8c5b304a113ee2f884fa8a7b1c4439844198a7a369420c47d58646076a2b7cb670ade2d823e9c215062e3d2a3e4c2770902159c48887390821118e0b0846288b709dc240845b021d1ea63fe801887b30f644db477189d60a4238fc72116ce287c06181af16051c0e0e280448dfb085418b80588c5b085419044a98a9a1f54254862d0fa629d43e4462d8e0609bc38f456f81f203ec316434391560d0a06cc4a3020612d406c82ee88b715bc77c43cd88b60f3224bc49703251b761e1886103250d3e4d2834f1529189620f88ed15d908ce36e82328b7730e4216451183da14422a9c77b0639128e0078f36892f07b42f4446384fe16ea04bc09709450e767058e0f08c6379a182c39d0dd6125c182439d87862184182839d0df9116600d85cf09de1b12064c0c90aba154c6fa44579566296c1378b0086471894191846308b10c8e22b8df085670acc1914749800a14420b7c48702de0722159c7f31ab20acc6cd45c58e920ade3b882b70b891dc66cc82b31aad1d266ef8d83057634da33dc7710549116622c8de889bf19ec26f471b82de1cca33dc7491a9a0b3c66845e38bc612f2334c4ef0d850ff604783fc85e70bcc33d465d95862a3417d896889f713ec32e88ac8c57063c38d45df8c4618ac23245a9890e12642d443e18fca0f82257c57b0af21d542ef849b0e6e05fc25785208b071cb427943e78ad20eaa1f0c4d90f5103b63348f3101d9017602f805c87770374152438d871a36720f9c1f31af5070e1f381c285db06fc1f0847a83d307a4420405d880a0eec02e858305d90f5e50683d7190a0f4463d43d787ae0f4c6f6465598ca0f3c6a045a9890e122c24b85a88b77064c00286548ad716dc2dd81e089c30b346cf41f39b860aec69641e983d207ca23dc66d0cce07ac16985fa868315ac23d83a683e707cc63240e181c20d021f3c3e71a6e0b0c6ab41c39a5e070c6d042b981ba0a9a0a8c15109c20ae41688d6c8e930b343a444df89be34d241ec3c301a5200e16e832f03091dee407857f0ef50ad62e6880283930ad40e4483b932a2b0c1b189a482c31ac435484c082b705840ad81849063051425e482f8c921b1a416c38301ba3bba3f4c02701bb03743f4482b8c9219d2414c2a5088920960b78444896704f425944e191aa346a259c4e10d6d0e76259839c8ee3038406e877105451ff62ad8be68c6b18d42dccf3105a516d62da85b8851b0a3414b4415882a1ff22d1c1af0b45043e0878296903707ac347801a81b7036c0674817874a001a072c0d901c911362268732902b09ac153466f870619241e1456f8cde15ba34ec5d50e1a1a7433a47378e6e09fa407c31f0a21200e2e7877a829732fc0a58d0889a313444d148018a56064a265c4cb138d1ffe2148411028f161c0a387ce8ffb205c57547fb8e26109222bc4571c291f2656b87c916911dee386877a8f3716cc069477394ba2c541378ab6840b08146bb47619dbe2ae2365c9c7157e2cac49a8b328d3b159c35887608c9b2adc58b895d0ee62c3a2b8c531121d150e326857084ef150c13b46698916121c26c845289972ccc55f84cb16490bfe22a82fe8adf19a41e185ee870b0d8c3654029803600a21aac35507090c36186869c85f3079417c4241806a0902089c1131d3507b60e281ec83f3))) (q (ReplayFast.packedGroup 6 0x2f405d831d00de033e13b83ba80df0cfc2a5834280a702340348037003609442d987c300ee02f405d805100a6094400d81c900de007408f80dc80df121411082a080a70e0c3ca82dd0391014607e80d50332256c00e86ef0dc2033c08f403782e601bc03480d9011a05940288037062e014c1b382a10271014e13b82a5039100de18e838300a201a40b2817300de036404680630b7e0bc400c83cd0876057c01b813905be014c1a283671cce0c54406830d0e26145c2444053870605940ef813b02de1c4c28b851b02d10146034816502e601bc04685bf007a040c0288f0d085d0146778805100a603a4209806305e20f3421d815f006e1be440e812702560dec73d858d036208a41dc416f83260ce4128406f882601a406c808d00c60bc40e5806f062e05940b9816f06e60e045f384e30876057c09c810b098636d4388837a82df01a40e5808d02dd01be0b9806901b2023403182f1063a1fbc1e6878500dd05be27d816f03b5077e13b82a683970034778416580222022064c0c902c9069608f80d6828f013c1494145828e0942037c417006e01bc0af410f87020a8206dc1450bc5036606d806903e20364046856700ee015c24082770142116c14b810f1e820f0477c818b0b660e8c32d40db80d207c406c808d0396069418b805709020efc1e089191e32098406d8824834b036403481cb00ae023424083bf078224640558377034a16a406d8af8834b134c27b8e191c2e37ac0d28e0a839701a40f8808d03be0c5c79281cb017a09dc05d83bb0889072e03481f103be0c5c05e808d04ee02ec79283bb00ae12041df84270782028403b834b07de0c0c24c864b0906072c2e241df80d2015c0468481077e100421383c1014202ec05e81f100ee077c13385a9090e04dc5b08441049e196a133c06900ae023424083c1014202ec05e81f100ee0c741c1811b07dd077e034805709020f04005831d0e26077c7254263876a39b43d841df81c60c1206cc069011a07c406c831703be0916133800b08b5077e02b807b007a004413b882881b30234146806900ae01ec01e81f103ca023406c823108aa0f346f880b11aad06961e8860880df069403740d983b6057c4678036819f0dcc1c08334811b023415b8a530b9e01a4067817d05c20a7418f8be708521e7c1ef40cf8de61bac2e685cf0afe0b641e281df066d023604682b700d207c41048077019e091440780230382006c31b80fd0d761112067c54100160f12046c2b7011a1c3c2e68e7d0d7e006c2e786ab1089023615b8a5300d207c403b808d02fa002c05e80bb063618dc0e0801b0d760664222408d80d207c41048a5304c6002c067808d0d521ac43028748819f06fc43286590efd023603485cf0b9a098c005808d03e20adc03b80d909160ac429f8e45019d036603485cf0b9a294c131800b011a07c415b820900ee018c18e859101b21a3c14884df106622743448387138e23344b242638b9a173c13184190852100415b8069017602f40f8807500ee01a40f882090b9a002c18e85910d8e1a3c0a182510122061416e85c485b315fc7a342b780d207c41048a5304ce17342e782f1073a1c3c15b86e50de60b640be8057000a0f04230855285b3099c3d4842c856f294c03482f103e20e7438782670b9a173c15b83c906f2106416c437986f205f216cce55023e1c3c13385cd0b9e10b45a9868d04fe1b1427484db05b20fd420881db00a20f2c03d439d84ce17342e7842f083e002c0be80570ef601ec01e82e1011a0e7435486b10c0a118a1cec48b073a032c58a858d162d0a76386829d17cd0f2e008803d08990f262e685cf0d5a211218dc069085202f405d831a867f2194444826f10e10c6e20881f100ea01dc2e685cf01260c6c37682510d1a088419f850509090ade2e685cf056a060c15b43c58b9a173c1db879f0ef50de6387851d0a4a060c046433788c20c72046c6bf0036023218dc6ad0d6a2112170c01903e10b6602b8311011b1aac359827f000a3d1a034c069011a030a168c2a108890b363878522811b01a404682cd0e42091c0348a530ac2093c5b38721015e173435d86bf0d5a1ad41b4836d06160a540c0859d10c217a473e81e5062e30b42018e8105b2122c1e5865105a20f2216ccc2d1dd61bc419b855d057606ec6b542cd811a1f1c04682d914a60b8433882cc85c3006c2b080690af613bc33586730e421b7216cc06914a602342b0859b0e42211c2bd82cd894a30b41668336856f1c343c187308527096c45f426988562af20bfc61d1349023604681f114a61f4c3d6408d94a61eb41908a5302fe093c0348721068a023420985bf05e208546288f4b00be0b8c1d780ab0e262cfc36e83730cfe1cb41ec84310952291449f86cb15822af42f087ba82ff0c840468a530f5a294c5d88069042a017c0558b3f107502e600c868e811b2b2c2e685cf011a1ab435a831b037a0854134408d864217344308a531762006c2e782151e9617f40b082b680d3294c170806906f20bc404683c5068a1afc48a837b083e2a1c05c88de811b294c17080690ac20de4040859b1f0a15ec2bc808d0d1e034a034c2e107a619ac339867114a60de41788235062e057c2718069046a0c5c3398671085e0a4c7868f05180e1c6a034c10b0d7e1ab4217852102fe060c36e8c2d0eaa105c32083371eb2) (q (ReplayFast.packedGroup 6 0x1be12a8215029e003c389806f08e613cc18e837304860b8c5eb842480df053c00782551f1e068c2b68713001e003410a8b6704620c740ef837305c607641998465032619e4618806e834711dc10a8b670462068c1ec806e829f003c5b38a1f036606140538f8f015203e4060821504aa0a342c0805f0b96053c10f870f048a075a10fc19305c615620ebc4bb0f5a1fd20a7c1b316ce11dc02081cd096e05643f280690fe900de01b8a26829b24b4560414b829a053c0a5414d99da32cc0a68dd8801f003c046418184aa09ac110821f0bd2200200ac255143e0dcc0d78b3f0cbe0a340c0400f9856075c0078369002a158402886b50d5a38cc1858011062e0b4200ac1d706d2003c0618a1f04163e3c12a87cf040210a400a85970b320c5c33581eb19020074168401584aa073c040831d045e005400e8815047a0bbc79786eb0095080612a8369143e06cc38780bf0cbe029c146822f030214cc18541d79856003c1238a1f04aa075c0d78b3f0b46029c146822f0cbe060404041d7801e091c1b9826b088907264018444833f0ae4222400f801e030a0afc22714750386249805080b315a40284037945e1074518400f806e003c18b81d6801f085402c800f1e960a4202cc00f006e01642b4819f0e2a2f242d7815f1a9603820afc0370391003e01b805900a208540af81bd18a217fc5b3800f0ff906f62e6856900361e1a0afc0510be2227a05cc26f14d100de6158059049e08540de8b67143e014400b81d90ad20b6c34a82e3062e057c0fd81af01720dca00bc1bd00a215a41278037002e0aac18e8be7056a174413b8373174a080201bcf7f03c6161401b415f80b208fc0af85710366085414982db03910a4e420821482bf01442ff8e9304a2003c2d9822f113e1a340af423f80b2109c11f85d50d6a1cba11fc1b300a22d9c10a85691d260a0c0de823f0dfa14ec29e423f837a01442b4824f063a31440ec82e30d2a0dcc35a86ad0b9a125a02cc0590119075e10a8c51039102ce7be8a5509a2115a037c4f3012202ca02cc44518560854628805904d60dcc0eb85f70e1a01bc11f425b8f9e161c1b487fa80b3095450f8b67042a06bc59f86b706da168c053828d0cbe0a4c29d80590dfa0b8c122819281b320ec06c8901053901261c780490e31074e12d804f03a50a861508268854729547be89a30eda24f41b28ee085432a1c21e829d853a2694078893e853b2a1c4d28abf194e24fa149c5a31d310a4635787ad1179001600283c0851b029c3d1427b8b1a198211bc2371c9d099e3b1821684c328bc50c8987145228820e3c1c70a9e15546fa42458a2e1c4a114c4230db61b8c763847f0d8503b6076848683fb2d9c0fe41fb83f6030a0d1cf15034501a603482450452354a122c655057631bc1e78d8c84530aec6cb42239b2a386415d8d5083f72b6405f41b188e6058c0d885cb0485077e112822301f20dca0edc3eb0841043e072810e83a32adc2668abc821f043c26141cb87e212da0d8c58306e502ce0598046834b025c468413f803a04fc11741958d061a0454e411b823634ac0fd8da281b32a1c3f5409181b21d1c4e2408f845e024404784ec8167320c0598cbe82fb13cc3ab87b682df173430341658c461aa43588510816b14ec05a40d98e8203620afc70f09d105660e0854882a306fc36f413b8c06141a09cc0770cb504861b186a481fb158c1cf40b5837e02d207dc3590d3d025e0c3818f012d03e607d80f9004d038615280e10545037606e80fd024216ac665412185860b0466a411f823e16b416182c71a69047e2d684e11a59046e1c68d2a81fb0b1415f82c719dd03766e68da1059e339a046c08d04f639cc66940d99f062cba06ac78f1349033e2b480c987561dc2046cced098a34da037c3171efe0852034c8a11911014e1f3805180d200a410781f0806f1a3c240402983e200a406c808d006e1fcc05087bd08b606541c487c9085100de0468245005300a406c817d14a500a6034803701b20234118805100520d9c03780530192033c16e8138819f0e0c3ca80a1026d03261c1833f026e1e5416e844480a70c5c1c18345029202ec05e80af03ca0bc4074816302b20d2c3ca81090236033c0648053078d033e03180cf13fa120c37b843101aa290c49e8ab3155e2ac45558a9306fe178427f863d0dae31d206ac0d5034e13e409040d5924a09bc4ab40cf8826018c52a8457127a36d4556406f80a200a41b3808d00de09dc151406f806e0c7432b8029049e01440a480af03ca0364118806f02a230342ca81d11c5e1fdc3fc873b0ed20e5c3c8845c80df0c747928a5300d2023406c803700a200a40b18159063a052405d80bd00ea104c06482f10696086c3ca8f0d0c8e3c0c46e8109078e1bdc05781e500c608c40378abf127e37fc55e406f9a9210ac3928aa30e89014e6a488fa805301440348037017602f403a807701b202341288779005209dc037801d0946088427382a70ffe014c00c406f8036069424240538946139c5f387fe80a301a401b80bb017a01dc06c808d00a2014c1b9838100de033c06e8138819f01bc046805306e60e04034803700ee02f405d805101b2033c09c406f811a014c1b98381006e01a403780d501bb0b74197879481ab0234034803700ee02f405d8051088901be046805306e60e041278069006e) (ReplayFast.packedGroup 6 0x13c2cb8599082a02042fa838911e609440b78f41027203940d8817a810305443218f1304ed013e20a88371c1e351c16381e6808f0e242cb86670cda00dc2f780b50786017a01bcf19040e011a011c0ab03e200ac10788f31e320e2406281af009e02043ad81f1005623cc78c8389015603140d7804f0102008c0078077125625042a083a3006e111c08a4037871216642cb81eb04e202ac06281af043a246c2d883e904aa314c27b8091006e098c1fd408180461664333866d010209c416985b504390206011862107bd013e0f8820f001e00ac2cb8599041a3c6410380ab018a011c242804f035e0204661808f006e0982047c25504b208841b9408183e2121405683890c0e004c3ad404f815a0e2444685130ba21d6c0b7404790ee006c02380a10d760102023c865037e0954629839a80830d4c332402b83de073c040800f03e2083403b820f03ca1f046158231011e02ec05e8429016e00ac2b08b511f0a17442bc857b009602cc127868f008a00045da8b7517c62e34027803b12a500ae0f8800f011e10a405e80bb185607bc0e7807500ee096412a802b01b2100c04a85871ec2009c124835f04b500ae0f8800f011e30ac12c8345016e104c107858b00c60ec4015804700820db40b88128816f07c4106800f011e10a405e80bb185607bc03a8077041e02dc12a80d701b200ac17b40d98032012a06bc0950b0e3d8401382f7096a092205bc1ef039e02042b08b511f0a17442bc857b009602cc523868e8167051412880950a8619ea047cc2b04621f040f8820d041e0e940478bcf03cd023e1d281f1041e02ac0038928808f1534020c269029a294c2868965020e2a2a00ec019081d003e615800f0102011c213801d0ac22d447c285d10af21c3c42685ba803b003c0f8820f102e011c21381f104aa0964007823103de073c04087c1041e06cc10680770b36179c2bc80410db21ba4199852b003a16ec1f0864f095e1a6407e808f09ba0ba407f82ff0ee50106007859b0af2073c02381f1041a179c21385cb03de02045e787c1041e01d403b80630082101405986e10e6d02ce05d81b300ea01dc0f284a10326007428b849b0dce114417b84551b5a02c46974041868a07bc0e7800b03261c3c28b86e70082112c32680fd0645003e0238427179e1f040f8820f041a165c2cc800f016602dc61540c78dd20ccc3058021011d02de0df80b70b6616242898f10816f1c4421385bb0176096400581f100ee01d40d980c70b9606fc3888063016e12141128589036a3c4205bc345097e20b406b80e301b6036427a836701da184408780b70cba0d3411686fb032a1a8441387a7060e24e44af82fd12c1043e5728b0512ba2adc5448b15092a2c3a06cc6bd01d9031e0df87111e1a031c2728196816706fc08c864711a23c440c886010ad61192007cc2b001607c403a80470176109c3e082550b7e166438885bb04a21afc39c85d10b5e19bc03b8bcf1e8207740d2810f04ee0d1425f84130366162c0f080d90f2a056c096854b09ea05fc00780e9022202cc05cc0b91665043e0d981870322047410d81e101c61dbc076c7330ee5036626c86f5106102ce37f81a102a61a8c3a886d317422252037c57503a5011e293804680bf09546154047808e0204615825504a215842e886bf0599011e293859f03de011c107820d003a02041178113045608c41d78bcf0f820bdc0f3404780ee14fc1bb40419cee114a00bcd931b8d00562b0860716a1003e26c876f01d900360078053002a011c00b800d035e0c5c020857105250036029800f001a00540238017008215c418b81e304290106028805904a216cc0de85d0802f003c0298015008e0c5c00b80410ae206bc14940478b3219ac3398f49078601442e94041801e00540298017062e175435a800d0ae6085200bc053062e2d9c50f8017042900561988053001e011c6158053001e07d402086730cd60954400801506d2320200ac053001e020c020866b03ea19cc12a88011f1e16dc10e85970dca2d9c2cc8015030209ac060860f02fa110c04882228083030c00780530082017c38f890701823c343ae83bd1595017e02f8041001e0734034c1af16ce05aa02fc04100a6003c023c1631e0a1c7a020c00f00a6011c02f8069010622ac114835500822ec413a8ddc8083006c006808308ee010423e84f1097202441594069801e014c18b804700be020c006837506de1c3434688dd0d82103423e8be7021e10a4002804b0b0e07f202fc00d010603043888907077a16ec23e8aca808f096402f8413042a0d140298231001e00340fa831705e209542958f4b03c61564298870d0756011c25f87ad0545011e3d680af0166011a02fc05316ce06cc38886750c8a1bf2029c00f00a63d2402f856100a2169202fcc2b00a6017c59f80a704b209541b38081045d017e615800f03ea014c178805f04aa09640618413010208bc1b480d904d1017e029800f04b208c400681f5063a3d2450f820b03ca03041008bdb01020cb417786db0106115473e84d90fea30b4058897680a7030c615800f00a60964007806f0752020c5b38a1f035e11ac1b6823103ca0854628805f047201a43d7406f9f1e287c5b3800f00de0aac59f80a701f101be12a8215029e0d145b38413001e0bc40fa806f06d20c7464082e304b614ac32784bb0541)))) (q (q (ReplayFast.packedGroup 6 0x15c01e802900d600b41b682310d3605245f78dcb17d636b46e48557000e32c401a8041006e36f46e3816d047626a46e280170372090403d87930f3a1e643cb8d6f1b7e1efc39e87d90ed60fdc04f800309aa135c2e485c7080200240d584a70e0e14b42ee8db70fba0e4c24787ec80f7155c1e885eb0551001e016837100d636b46e58557000e0db41188cb1006e3b1c6bf816d093a180423c863280af00b41b680290d9200f40358dcb038e01ac6d68231196200de34d8149008236f421a80371add010604588231d8a3b0201ec03d069a08b41378040807b00b41f183a480530db400d8e8500fa07c40148429085e02ac0d7813700ea1de45b084eb00160d2a014c0851d0a020403e806b005a00a42e685cf06da015c01e816d0516047a02bce550052006c03d805700aa150c0b982af0ef9021674281f1010201f4035802d005217341b6801b026e3aac03a8e4512762d84053828b02b235e2040c413082a2464312407d805a01ac01482171d0a01f4217862500d600b40148dbf07ae063203ece850e3d01be00d856e80d701ac5de4069801e2cfa02fc81318cd00b65de805f06da006c74285cf0b9a01bc35c86b10d5201a4217862500d6014403e8b511f0a0c2c2bc8161005a060c1c0804517d205a40688bcd05ae138a03ec61f043901a6007806880df3a1403781af001e07ea037c36d1d0a10bc312806b00a2047a035c0cf1d25017e1b6805f0ac2096202fc59f046a0db400d8bbd0b9a162402f80510e1a06bc33b870d00361ae4354851302d6062c14a405f922615940644053842607c2023c721001900de1ca8ec512d50006132805300be15842b38047000201ac01b80bd017607c403b81990119017e02380010baa1acc2b38561009f00dc00682810641011e000806b00a6159c2b08047017a02ec0f88213038a011418180dc8003159c2b0804f000200de1c18f2506390006000804f0ace158400683210632192434e4001809e02bc02985670a6a02f405d81f100020c0c01b83170cf6111201bc31d006e07241b7404f8ace1584066804e80a7175402f8265035e159c29a80530c52059c2a38189033d014e132853900de3a1402f8265035e02bc2b485670ac214e429a816b06d61ad4051800100fa0204415832100a601dc10480bb0f2a10a425a823d0696076c2294081863a0c641db8647001a01d405d821a80fb0994057805f035e05ac000836b0a6a028c74285690ace158475e80cd0a7214d46888e4f035e05ac02380bb0f2a07fc01e815d0c56040c013842907d6114a000c5690ace15841c18f251e7e0be417b831d0001017e13285670ac2002c02f80bb008e00344f1405f8baa0994275805f0b26002c0d7834b017d017e13281af0a72062402f80be80df2d9c02fc13703e1013e3578099000d011e10b89e2806f05b40a5827880670d0448989068057042c17a894680471d7c01c402180c6030200fc87300a1003e0f8807700561664716800f008e08b400f400f8066011c0078037004602f405d841303e200ac2cc8597041a01d403b820f07321014010882f040e061c55f8c910fba1e04027825504b215441128219012a0d1410e8eb5018e12f454a8e9d1575013e2e08047803e0c1c4bc404194760bec493400f801e00ea01bc00f006e00ee01d85d7157900ee0d681a8806f00cc2df801f0046162c01b830712ca16fc2098ba90bc2249a01bc413157e2ea401b85e1124500de20987d10bc22912019c00f04d1007e01181f1041e00ac2cb859900ea07940578033003e0c442a080370cda000402f881b107900060008b75171a20fc5da40378046007c03e802b0a8225041d8803303e2083c209800f00ea01dc2c580631e5a19dc37b870d04d2294c61581dd012e1e542ec854d1849007e01981f1041a083c0158599003e079405780408067011c01d80330de63d84025403383e20794027820f0056165c2cc8023003e01dc03a8047007600cc0588455037e003c03786e507be100c3ad855b0c022eb400b4033837e0fe40578001195a00cc03785e5080636a428a85031b621cec2898767006e20e2037c1bf00960bb404a85bd12361f3c2c380270b121a4414f84488077013c0df8023008e07c41fc820f0056165c2cc801f00ea02bc188854100fa00ec0008cad1b5207ac019851500de36c201dc07d005615040f8807506220ec40df84130b32165c0078077041e07942c580630abe0e5c1d0803b0ece1cec1ed87a50fc632c40578d490136140c0a4808517ca1534013826903d60504287406f84ee0542027c1f1041e34ba023c023001e10a2020cd2f1ade0104294855f195a357c6d3808900dd01060dd8cad193e32bc01d8575028d00de2ae855f1b65007e1188c951792007a011c02b03e2083c1068f19040e0e240118bcf0b32165c2c58041006e011c23d804f03e207940408d2f1b5a1abc1d04081813a032a027c2f3055a30ac301813b0a8a09aa023c1f1041e0834007802b0046010478c8207179e01dc02784150a12011c76a82ac809f0bcc20a80478a123b540f94041805607c4107820d1e32081c023804103e2083c106800f0056008c5e78047071223cc2cc8597009e02042fa808f185605bc7a082b10271023e011800f082a07c4107802b179e0834023804f011e175435f811e811f008c0f8820f041a003c0158bcf008e) (q (ReplayFast.packedGroup 6 0x184529401180022ad40048f87157e09a4383807b008a178449f81f103ca006c4d2801118060054540400d8016191c46e8677001e003200dc04500022ad405280091f0e2afc134870700f600ec2f0887718560dfc0f8801b00ee294c21480611c8a2ae41d1853e803724fc43b8b3f143e01bc05480a706ce03e454a801f096612fc55d87a1026a0ec4394804a80232b0c052803b127e21d405789a510761fac078874d02ae11d401287a106b62a5404383dd157604b40978e8b0d2e3a7c349846f157211cc678833d00c200d40244001957e0024134870700f600ec02285e1127e21e443a80af185607c435780ab0022294c4198c630fbe1a1c000858b0b2e166403487cd134a16fc078801b158620ec3f5833d02ae054c075806500ce021c38e401b8e1a189c00d840d068a07dc55d4001927e1c1c63187e10e8602ac01d802700c6000456180050e1a189c4d288dd01e23a3c55c40018016018c49f870710ee0cf44d28919026e00043ca834506ce04246ff8537059203a43ba84b3097e06547734027927e2cfc4d28c0315020c5c10b4011956e01ec0558abf001209a4383893f10ee30ac0f8883318c61f843ef87430d0e00ac54083170c9200cc017859900d2003c48989a500da2a540088a1f02860fb401e4011822e004402180268023004414c876480670c5c04184a3035e2cfc0268484805f07c40048269156e01ec49f8833157e1c1c63187e10e8600ac54083170fba1e0407a803b1a02085c0058649062e02ac49f887700c602f4091804d0212121423582eb0fb6152c0038289157600b42568a94801301ec388881100f6093403d8a53036624fc615804506fe07c455a80a5005e00e4540822d0216002400282d50836269455b81f915750026388807b1cfa191c0228ab5014a140449f8abf185607c403e8ac300122adc01980f50c36013c029805109ba020c68786711a15014e02787110c8e22d4029808b0ce9014e0058634809f002c38882870cfa16e42fd4039862e0d82004cac30e2239f425f893f1e1a002441d89a5157603c40ce813306920df43088a81062e3c42017cab5014a24fc55c810d00720ecc08882570f6a0c5c02e874b10421f2c5fc84910d9e1b440278ac300a63c34004883b134a2aec06a802e80a710c40d98ab7070a10cc4d28abb09ba04f40e584a302cd013e00282d5010603dc67b404b91a22ae2022ca4500f6249c0d38a650e12294c3578a0f060e01141c5878d09620af413481b3009e29a4002804b131d013e38883070e12069c1c587890fe2012c4c78f0d14ba186c263880b14c1012e13684bf119501161ac835714d200144c7404181d20a0a01fc00f018500f63248117040e0bac14c808480471f9c39a401f800e1ada00ec0231af9006e00d8668802b0c5c1f240138366106a004c1b309b2232a000c25900020942002ce8506da0012003c13716cd001612c800504a1000600080130b66093c00485d100b203740098015000a16cc00485d100b2034c0668203042e0ebc0d980bf015212041df889f04ee093c11881bf000e34742b78079120a0c3c4718852800f03340418455061e001c073811a801316cc00a800503661c8450f83fd045e02fc5b3824f00263a142e7841b0fca1a3472983a700a200240418042801318341d380a9036606fc29f85510eb204fc13387330012214a00ac0050366004c0078001049e07c403b887300a2014c0e28045002a3a1476987e50176041406e4015801e0004439805300a2001412781b3002616cc2408015017607c40e2804500ea06fc3e181e3030a0b9441a401583e201d403b81b31c6e031478c86db03c6029c4218a6c800300142ea80011da5001600985b3000a005400788731856093c0708053019a007c2e884811a22047c00781f11d5610540558055019a00747a383d91c9e1544406401f83e23aac02a8f19049e16cc0df85cf003e0764173811f09de04fc3098eb5082a14fc1ec840a803f015408f84151efe3d2c495401581860016000824f0b6600142e88059011100160008013000a005412782330b9e16cc0df801f0aee01040e1401f8de602342f3804e802b1bac00781f1076e0062002c0010b9e093c00985b3037e07c400a800f00ea00fc00f842900a60714022806b007a012c2338004807b02ec05e807500ee00f441a406b838a011405d80bd00ea01dc2d981bf0d6601ac20880950b0e024c24280e3020101ae0df89b707221f0c0354015837e16cc00981f10e42013c00682110afa0052046c70d0b121cc433b808b801e011a044c013038500060008bc8800f001c4ff83571305021614d846503b20a9203cc4dd00f22722009c5b30ace174404481f1001e159c2d981bf0d62021423280130116071400c8284811702242b381bf0b6602142ef83ad001e014c5e440858d621aa4044800f03da02144398052811302242d981bf01161aa43588721052a004c423408b8f3602262b38bc90112085c0f840899d42159c2d981bf00a20a2c14b83a70d5210240b2862c810b159c5e4405380a2014a03ec07d0e121bfc599407d957e1bec561407b9eb23d7c192406b801e1e54381805280af0034190404f801a085a020c6b3009d00f60e08f61012a1fa201bc30100d900b61a78357068e267a00bc1c508090026102857d03d1001e1b183591301001613f80048007) (ReplayFast.packedGroup 5 0x127c0958063143d003e000800f02990026000814d001200444d2800f802a1a6c0008631001d006e49f86631c76008455a4015927e067437c869b074a1f5c07887230a5e163c55d876115010046000814d14a601ec004893f157e163443b86f90d3607c400380c3074a018c3eb833b025601043b94009801a01ec000814d185607c44bc80110c3a39147c78007018602a4053806300121dcc07c8282802300040a68979034e0c4c37c807b015e1abc1ae8f2700b61dcc3c687890ea61e9c3f880110a3e12fc26c8ed9164a03bc09986811de612ac0118154802325e4000814d14a61634353400d801a2afc52285e10d3612042df807b0002053461583a50fae00441d78015018600fc4398b4114a603843be4015882600c45294011957e29142f08001029a09a401d819a801f1a6c00087d7074a24fc0a686f90292067407887230a5e343c2c78abb15021d84041400d8b7e00040a6800d00761dda006c5bf00f600040a681b3074a00341ae8c870f121fc413e8773002209bc49382730c2a06dc3918a5f01f612fc0078a60802325941398615036e1c8c58f80fb097e2c94007c437087e19fc434400d80f606cc34d80a10b7e00040a68c2b03e200341378965138e185440380fb097e001c341816b06ce2a7a006c927131e185440380fb097e001c341816b06ce2902004cf011c420c32001c78b0f1a1d0c22787b9024e19841ff806700e10006615807b0006001403d8045000209bc4b28009163e043427f8003034e0c1c615837f138e03c41ab800d04d20b540418ced1a1a11a41b486cd0e7e2a7c3c081310e4e0974195400d821a1c2c68640098006000403d804504de25940d38c2b03e2002458a80f5000a271c041835708be33b413483690366093401c8a9f08362a2c2d08b2480131c34313800c800701ec022800104de259418381f100fa2ccc780878b0f1a1d0c25887530f72000c58f800904d2003c4e3881f100a0482007c26912ca0204631400992ca06cc3888527049a00e473e841316162a2c3d5810b0762253446880df031e02fc031800f07e6241c4e3847110160a3a001c001008a09bc03d896516663c043c5874306b201f40d38307021a000c13481251a1a03d44e38f0d1629000e4b2850b00fe1b2c07485c28003011455f893f001209a438380011f0e2ad40088ab718c61f843ee87430f8a1ecc0158ec30f562a041ee83b100062b0c0e8835108da2a542188ba30d2617ca001c00904d2004455b893f157e1c1c0008f8718c61f843a1802b150207c418b8ab5008a1f743d987ab076200ec6158003134a00dc54a83690d1a0b2c00a8ab9080a08dc2c08c22802b))) (q (ReplayFast.packedGroup 4 0x19fc345868d15762a5401684c902a61d3c3a5844f06520bc430c827a8023000403d8a45001a000c56180131d0a269449f81b30fca1dcc079819d06fe004455d84fd02660e9471a4013836602941938ab4802301ec0018ac300260032007c58d127e3a144d2819d0e020e9400d400d8016000403d83a5007609a40a68abf0e0229142f08003158624fc43c887518561abc5298833000a39642c68c9104a62f7c342805f134a1f74540863b0c722ae4308861701e21c5c125881d03aa169c031817700ae005c12f4003801a24fc55f800304d21a6c000814d074a1f5c52988330b1a017a006c00304d200040a68979062624d430e835901022a1a001c001029a003c4bc81a7000601cc004cb1f04de297a001c001029a01ec0048a53001e25e42138413091a000c30e805b0f1a1ee43c5844f06261be430a86a7119a09ec1e78a650f562c2a001c001029a01ec0048a53001e25e40d38313084e104c00680af185607c40f28f8f06b218543bb86a71e020c242f687890da21b545328b0b0fe2391c05284bf000603a400f400f80f600245298427082600040a686f90d3607c443b8a45157e24fc55a85e10b1a029400e8ab9001e269400383a50fae198440c87b907fe0ec400887730c620cec07a8d0f00c60ea4023862e80230a0c21c80e90db6) (q (ReplayFast.packedGroup 3 0x3dc43b94003801a0014004800312f201ec000814d185607c400382730c390016001800d000205344bc83130e0a01ec61581f1000a1dcc16a826900161874003c1af06da13ac0148f8f000e05aa005c357119a20145434005801a25e40d38001029a1c14002800f0c7e042c7b740058006003403d8c2b0016001430e400f82be0032005c00b000600340f880010032194c00784cf099209a438781930d1617e2001c00d000602e2007c001029a00344bc870504d90036005800300f600040a681f10032291455f893f158600340d98e850e1e26940ce8a53001e2ae43f2877301e6004c008817502f2042c54086530326) (ReplayFast.packedGroup 0 0x20534006870512f2069c00280090006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22522 : (runProg 6 (evenMask 217) (s22522,get4 s22522 0) p22522).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h38 h44 h70 h76 h82 h87 h88 h90 h96 h100 h102 h108 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s22522 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z986,(R (R (R Z5282 u38 38) u102 102) u120 120),Z986,Z986⟩,⟨Z2004,Z6534,Z2004,Z2004⟩,⟨(R u113 Z2946 113),(R (R Z7790 u44 44) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z4546 u96 96),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u24 Z1201 24),(R (R (R Z5599 u38 38) u96 96) u102 102),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2182,(R (R Z6864 u44 44) u108 108),Z2182,Z2182⟩,(R u63 Z3127 63)⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4902 u120 120),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1403,(R (R Z5787 u100 100) u120 120),Z1403,Z1403⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7153 u44 44) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z744 79),(R Z5062 u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6130,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2633 113),Z7581,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3873,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1057,(R (R (R Z5364 u38 38) u96 96) u102 102),Z1057,Z1057⟩,⟨Z2049,(R (R Z6584 u44 44) u108 108),Z2049,Z2049⟩,Z2994⟩,⟨⟨(R Z273 u38 38),(R Z4712 u120 120),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R Z1282 u90 90),(R (R Z5679 u38 38) u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2241,(R (R (R Z6927 u44 44) u70 70) u108 108),Z2241,Z2241⟩,Z3200⟩,⟨⟨Z586,(R (R Z4949 u76 76) u120 120),Z586,Z586⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z5806 u38 38) u102 102),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R Z2503 u108 108),(R Z7217 u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3324⟩,⟨⟨(R u15 Z761 15),(R Z5135 u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1735 u38 38),(R Z6220 u82 82),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2699 u100 100) u120 120),(R (R Z7638 u44 44) u108 108),(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4110 u76 76) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1086,(R (R (R Z5445 u38 38) u87 87) u102 102),Z1086,Z1086⟩,⟨Z2113,(R (R Z6678 u44 44) u108 108),Z2113,Z2113⟩,(R u63 Z3037 63)⟩,⟨⟨(R Z401 u70 70),(R Z4800 u87 87),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u26 Z1300 26),(R (R (R Z5723 u38 38) u96 96) u102 102),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2349,(R (R (R Z7028 u44 44) u70 70) u108 108),Z2349,Z2349⟩,Z3224⟩,⟨⟨(R u79 Z657 79),(R (R Z5004 u76 76) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1497,Z5852,Z1497,Z1497⟩,⟨(R u113 Z2533 113),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3433⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5159 u38 38) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1815 u100 100),Z6406,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2768,Z7670,Z2768,Z2768⟩,Z3701⟩⟩,⟨⟨⟨Z139,(R (R Z4328 u87 87) u96 96),Z139,Z139⟩,⟨(R u24 Z1183 24),(R (R (R Z5476 u38 38) u87 87) u102 102),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2146,(R Z6751 u82 82),Z2146,Z2146⟩,(R Z3095 u44 44)⟩,⟨⟨(R u65 Z449 65),(R Z4852 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1375,(R Z5752 u96 96),Z1375,Z1375⟩,⟨Z2381,(R (R Z7102 u44 44) u108 108),Z2381,Z2381⟩,(R u127 Z3252 127)⟩,⟨⟨Z713,(R (R (R Z5024 u38 38) u76 76) u102 102),Z713,Z713⟩,⟨(R u26 Z1518 26),Z6008,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2568 113),(R (R Z7338 u44 44) u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3488⟩,⟨⟨Z967,(R (R Z5199 u38 38) u102 102),Z967,Z967⟩,⟨(R Z1893 u38 38),Z6454,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2815 63),Z7729,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3831,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1004,(R Z5315 u87 87),Z1004,Z1004⟩,⟨Z2016,Z6542,Z2016,Z2016⟩,⟨(R u113 Z2955 113),(R (R Z7809 u44 44) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4578 u100 100) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1235,(R (R Z5618 u38 38) u102 102),Z1235,Z1235⟩,⟨Z2187,(R (R Z6877 u44 44) u108 108),Z2187,Z2187⟩,(R u127 Z3152 127)⟩,⟨⟨Z512,(R (R (R Z4912 u38 38) u76 76) u102 102),Z512,Z512⟩,⟨(R u26 Z1407 26),(R (R Z5792 u38 38) u102 102),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7163 u44 44) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z748 79),Z5087,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u24 Z1623 24),(R Z6182 u82 82),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨Z2645,(R (R Z7592 u44 44) u108 108),Z2645,Z2645⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3879,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1071 u87 87),(R (R Z5379 u100 100) u120 120),(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R Z6612 u44 44) u108 108),(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,Z3005⟩,⟨⟨(R u79 Z331 79),(R (R Z4740 u76 76) u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1287,(R (R Z5709 u96 96) u100 100),Z1287,Z1287⟩,⟨Z2318,(R (R (R Z6966 u44 44) u70 70) u108 108),Z2318,Z2318⟩,Z3208⟩,⟨⟨(R Z590 u44 44),(R (R Z4962 u76 76) u87 87),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1470,(R (R Z5810 u38 38) u102 102),Z1470,Z1470⟩,⟨(R u49 Z2510 49),(R Z7226 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3333⟩,⟨⟨(R u15 Z765 15),(R Z5141 u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6256,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2713 49),Z7644,(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4164,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1093,(R (R Z5458 u87 87) u96 96),Z1093,Z1093⟩,⟨Z2128,(R (R Z6686 u44 44) u108 108),Z2128,Z2128⟩,(R u127 Z3051 127)⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R Z4806 u87 87),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R u26 Z1304 26),(R (R Z5735 u96 96) u120 120),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2355,(R Z7040 u82 82),Z2355,Z2355⟩,Z3228⟩,⟨⟨Z671,(R (R Z5008 u76 76) u96 96),Z671,Z671⟩,⟨Z1502,(R Z5870 u120 120),Z1502,Z1502⟩,⟨(R u113 Z2537 113),(R Z7274 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3439⟩,⟨⟨Z934,(R (R Z5163 u38 38) u102 102),Z934,Z934⟩,⟨Z1822,Z6414,Z1822,Z1822⟩,⟨(R Z2778 u38 38),(R (R Z7679 u44 44) u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3716⟩⟩,⟨⟨⟨Z159,(R Z4362 u87 87),Z159,Z159⟩,⟨(R u24 Z1187 24),(R (R (R Z5480 u38 38) u87 87) u102 102),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2156,(R Z6763 u82 82),Z2156,Z2156⟩,Z3101⟩,⟨⟨Z459,(R Z4857 u96 96),Z459,Z459⟩,⟨Z1389,(R (R (R Z5756 u38 38) u100 100) u102 102),Z1389,Z1389⟩,⟨Z2390,Z7115,Z2390,Z2390⟩,(R u127 Z3256 127)⟩,⟨⟨Z720,(R (R (R Z5028 u38 38) u76 76) u102 102),Z720,Z720⟩,⟨Z1535,Z6018,Z1535,Z1535⟩,⟨(R u113 Z2573 113),Z7411,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3496⟩,⟨⟨Z972,(R (R (R Z5213 u38 38) u87 87) u102 102),Z972,Z972⟩,⟨Z1911,Z6466,Z1911,Z1911⟩,⟨(R (R Z2855 u87 87) u120 120),(R (R Z7754 u44 44) u108 108),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5320 u87 87),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2029,(R (R Z6552 u44 44) u108 108),Z2029,Z2029⟩,⟨Z2965,Z7829,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4606 u38 38) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1242 26),(R Z5651 u120 120),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R Z2211 u44 44),(R (R Z6902 u70 70) u82 82),(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u15 Z531 15),(R Z4920 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1412,(R (R Z5797 u38 38) u102 102),Z1412,Z1412⟩,⟨(R Z2477 u44 44),Z7169,(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z752 79),(R Z5098 u87 87),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6194 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2669,(R (R Z7613 u44 44) u108 108),Z2669,Z2669⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3992 u87 87),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1076,(R (R (R Z5387 u38 38) u102 102) u120 120),Z1076,Z1076⟩,⟨Z2083,(R (R Z6636 u44 44) u108 108),Z2083,Z2083⟩,(R Z3014 u90 90)⟩,⟨⟨Z360,(R Z4769 u87 87),Z360,Z360⟩,⟨(R u26 Z1292 26),(R (R Z5715 u96 96) u100 100),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2339,(R (R (R Z6977 u44 44) u70 70) u108 108),Z2339,Z2339⟩,Z3214⟩,⟨⟨(R u15 Z621 15),(R (R Z4981 u76 76) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1481,(R (R (R Z5814 u38 38) u102 102) u120 120),Z1481,Z1481⟩,⟨(R u113 Z2525 113),(R Z7235 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3357⟩,⟨⟨(R u79 Z788 79),(R Z5146 u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1765,Z6280,Z1765,Z1765⟩,⟨(R u113 Z2732 113),Z7650,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4210 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R Z5463 u87 87) u96 96),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨Z2134,(R Z6713 u70 70),Z2134,Z2134⟩,(R u127 Z3062 127)⟩,⟨⟨(R u1 Z424 1),(R Z4811 u87 87),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u26 Z1308 26),(R Z5741 u96 96),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2364,(R Z7046 u82 82),Z2364,Z2364⟩,(R u63 Z3237 63)⟩,⟨⟨Z691,(R (R (R (R Z5012 u38 38) u76 76) u100 100) u102 102),Z691,Z691⟩,⟨(R u26 Z1507 26),(R Z5954 u70 70),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2544 49),(R (R (R Z7283 u44 44) u82 82) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3455⟩,⟨⟨Z939,Z5176,Z939,Z939⟩,⟨Z1830,Z6428,Z1830,Z1830⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z7692 u44 44) u108 108),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3724⟩⟩,⟨⟨⟨Z164,(R (R Z4514 u96 96) u100 100),Z164,Z164⟩,⟨(R u24 Z1192 24),(R (R Z5503 u87 87) u120 120),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2168,Z6817,Z2168,Z2168⟩,Z3112⟩,⟨⟨(R u26 Z471 26),(R (R Z4871 u38 38) u102 102),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1394,(R (R (R Z5760 u38 38) u100 100) u102 102),Z1394,Z1394⟩,⟨Z2397,(R (R Z7132 u44 44) u108 108),Z2397,Z2397⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z727 15),(R (R Z5044 u76 76) u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z6050 u70 70),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2597 49),Z7433,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3519⟩,⟨⟨(R u24 Z977 24),(R Z5236 u96 96),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R Z1919 u102 102),(R (R Z6476 u44 44) u108 108),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u24 Z2878 24),(R (R Z7762 u44 44) u108 108),(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3863,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,(R (R Z5343 u38 38) u102 102),Z1023,Z1023⟩,⟨Z2038,Z6566,Z2038,Z2038⟩,⟨(R u26 Z2981 26),(R (R Z7845 u44 44) u108 108),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z268,Z4660,Z268,Z268⟩,⟨Z1273,(R (R Z5660 u96 96) u120 120),Z1273,Z1273⟩,⟨Z2230,(R (R (R (R Z6912 u44 44) u70 70) u82 82) u108 108),Z2230,Z2230⟩,Z3175⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4928 u38 38) u76 76) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R Z5801 u38 38) u102 102),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2495,(R Z7190 u82 82),Z2495,Z2495⟩,Z3319⟩,⟨⟨(R u79 Z757 79),(R (R Z5118 u38 38) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6204 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2688,(R (R Z7626 u44 44) u108 108),Z2688,Z2688⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4040 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1080 24),(R (R Z5433 u87 87) u100 100),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2104,Z6660,Z2104,Z2104⟩,(R u63 Z3019 63)⟩,⟨⟨(R u24 Z372 24),Z4786,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u26 Z1296 26),(R (R (R Z5719 u38 38) u96 96) u102 102),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2344,(R (R (R Z7017 u44 44) u70 70) u108 108),Z2344,Z2344⟩,Z3220⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4993 u38 38) u76 76) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1491,(R Z5840 u120 120),Z1491,Z1491⟩,⟨(R u113 Z2529 113),(R Z7244 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3375⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5153 u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1789,(R (R Z6330 u44 44) u108 108),Z1789,Z1789⟩,⟨(R u113 Z2743 113),Z7657,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4244 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R Z5471 u87 87) u100 100),(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,⟨Z2142,Z6735,Z2142,Z2142⟩,Z3082⟩,⟨⟨(R u65 Z440 65),(R Z4835 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1364,(R Z5748 u96 96),Z1364,Z1364⟩,⟨Z2375,Z7081,Z2375,Z2375⟩,(R u127 Z3248 127)⟩,⟨⟨Z703,(R (R Z5019 u76 76) u100 100),Z703,Z703⟩,⟨(R u26 Z1513 26),Z5990,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2548 49),(R Z7289 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3462⟩,⟨⟨Z952,(R Z5191 u120 120),Z952,Z952⟩,⟨Z1841,Z6438,Z1841,Z1841⟩,⟨(R (R Z2805 u102 102) u120 120),(R (R Z7723 u44 44) u108 108),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,Z3746⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R (R Z4519 u38 38) u96 96) u102 102),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u24 Z1197 24),(R (R Z5507 u87 87) u120 120),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2172,(R (R Z6834 u44 44) u108 108),Z2172,Z2172⟩,(R Z3121 u108 108)⟩,⟨⟨Z492,(R Z4886 u120 120),Z492,Z492⟩,⟨Z1399,(R (R Z5776 u100 100) u120 120),Z1399,Z1399⟩,⟨Z2401,Z7141,Z2401,Z2401⟩,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z737 15),(R (R Z5051 u76 76) u120 120),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z6082 u44 44) u70 70) u108 108),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2622 113),Z7567,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3547⟩,⟨⟨(R u24 Z982 24),(R Z5261 u96 96),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1977,Z6512,Z1977,Z1977⟩,⟨(R u49 Z2921 49),(R (R Z7777 u44 44) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3828,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z987 24),(R (R Z5283 u38 38) u102 102),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2006,Z6536,Z2006,Z2006⟩,⟨(R u113 Z2947 113),Z7793,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z4548 u96 96),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u24 Z1202 24),(R Z5604 u96 96),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2183 u108 108),(R (R Z6874 u44 44) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u63 Z3128 63)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4906 u76 76) u87 87),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1404,(R Z5788 u100 100),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7154,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z745 79),Z5072,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6150 u44 44) u108 108),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2634 113),(R (R Z7583 u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3874,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1058,(R (R Z5370 u96 96) u120 120),Z1058,Z1058⟩,⟨Z2050,Z6598,Z2050,Z2050⟩,Z2997⟩,⟨⟨(R u15 Z309 15),(R Z4722 u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1283 u90 90),(R Z5699 u120 120),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2295,(R Z6934 u70 70),Z2295,Z2295⟩,Z3201⟩,⟨⟨(R Z587 u44 44),(R (R (R Z4955 u76 76) u87 87) u96 96),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1447,(R (R Z5807 u38 38) u102 102),Z1447,Z1447⟩,⟨Z2504,(R Z7218 u82 82),Z2504,Z2504⟩,Z3325⟩,⟨⟨(R u15 Z762 15),(R (R Z5138 u96 96) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1736,(R Z6222 u82 82),Z1736,Z1736⟩,⟨Z2700,Z7640,Z2700,Z2700⟩,Z3652⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R (R Z4112 u76 76) u120 120),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R u24 Z1088 24),(R (R (R Z5454 u87 87) u96 96) u100 100),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2115,(R (R Z6680 u44 44) u108 108),Z2115,Z2115⟩,(R u127 Z3045 127)⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R Z4802 u87 87) u96 96),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u26 Z1301 26),(R (R (R Z5724 u38 38) u96 96) u102 102),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2351,(R (R (R Z7029 u44 44) u70 70) u108 108),Z2351,Z2351⟩,Z3225⟩,⟨⟨(R u79 Z658 79),(R (R Z5005 u76 76) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1499,(R Z5857 u120 120),Z1499,Z1499⟩,⟨(R u113 Z2534 113),(R Z7264 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3434⟩,⟨⟨Z887,(R (R Z5160 u38 38) u102 102),Z887,Z887⟩,⟨Z1817,Z6408,Z1817,Z1817⟩,⟨Z2775,Z7672,Z2775,Z2775⟩,Z3703⟩⟩,⟨⟨⟨Z141,(R (R Z4332 u87 87) u100 100),Z141,Z141⟩,⟨(R u24 Z1184 24),(R (R (R Z5477 u38 38) u87 87) u102 102),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2153,(R Z6752 u82 82),Z2153,Z2153⟩,(R Z3096 u44 44)⟩,⟨⟨(R u65 Z450 65),(R Z4853 u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1376,(R (R (R Z5753 u38 38) u100 100) u102 102),Z1376,Z1376⟩,⟨Z2384,Z7106,Z2384,Z2384⟩,(R u127 Z3253 127)⟩,⟨⟨Z716,(R (R (R Z5025 u38 38) u76 76) u102 102),Z716,Z716⟩,⟨(R u26 Z1519 26),(R (R Z6010 u44 44) u108 108),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2569 113),Z7342,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3489⟩,⟨⟨(R Z969 u87 87),(R Z5205 u120 120),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z1894 u38 38),Z6458,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2826 63),(R (R Z7736 u44 44) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3832,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1005,(R (R Z5316 u87 87) u96 96),Z1005,Z1005⟩,⟨Z2025,Z6546,Z2025,Z2025⟩,⟨(R u113 Z2956 113),(R (R Z7823 u44 44) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4580 u100 100) u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 Z1236 26),(R (R (R Z5622 u38 38) u102 102) u120 120),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2188 u108 108),Z6880,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u15 Z518 15),(R Z4916 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u26 Z1408 26),(R (R (R Z5793 u38 38) u102 102) u120 120),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2454,(R (R Z7164 u44 44) u108 108),Z2454,Z2454⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z749 79),(R (R Z5091 u87 87) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1629,(R Z6184 u82 82),Z1629,Z1629⟩,⟨Z2647,Z7596,Z2647,Z2647⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1072 u87 87),(R (R Z5383 u38 38) u102 102),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6616,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,Z3008⟩,⟨⟨(R u79 Z335 79),(R (R Z4748 u76 76) u120 120),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1289 26),(R (R Z5711 u96 96) u100 100),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2319,(R Z6967 u70 70),Z2319,Z2319⟩,Z3211⟩,⟨⟨(R Z591 u44 44),(R (R (R Z4963 u76 76) u87 87) u120 120),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1471,(R (R (R Z5811 u38 38) u102 102) u120 120),Z1471,Z1471⟩,⟨(R u49 Z2514 49),(R Z7227 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3341⟩,⟨⟨(R u15 Z767 15),(R Z5142 u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6264,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2719 49),Z7645,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4176,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1094,(R (R Z5460 u87 87) u96 96),Z1094,Z1094⟩,⟨Z2130,(R (R Z6688 u44 44) u108 108),Z2130,Z2130⟩,(R u127 Z3056 127)⟩,⟨⟨(R u1 Z414 1),(R Z4807 u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1305 26),(R Z5736 u96 96),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2358,(R Z7042 u82 82),Z2358,Z2358⟩,Z3229⟩,⟨⟨Z688,(R (R (R Z5009 u76 76) u96 96) u120 120),Z688,Z688⟩,⟨Z1503,Z5871,Z1503,Z1503⟩,⟨(R u113 Z2540 113),(R Z7276 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3451⟩,⟨⟨Z935,(R (R Z5164 u38 38) u102 102),Z935,Z935⟩,⟨Z1824,Z6420,Z1824,Z1824⟩,⟨(R Z2779 u38 38),(R (R Z7680 u44 44) u108 108),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3719⟩⟩,⟨⟨⟨Z160,(R Z4426 u96 96),Z160,Z160⟩,⟨(R u24 Z1189 24),(R (R Z5491 u87 87) u120 120),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R Z2157 u44 44),(R (R Z6774 u44 44) u108 108),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3106⟩,⟨⟨(R u26 Z465 26),(R Z4858 u96 96),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1390,(R (R (R Z5757 u38 38) u100 100) u102 102),Z1390,Z1390⟩,⟨Z2393,Z7121,Z2393,Z2393⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z721 u70 70),(R Z5032 u76 76),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1536,Z6028,Z1536,Z1536⟩,⟨(R u113 Z2575 113),(R (R Z7418 u44 44) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3498⟩,⟨⟨Z973,(R Z5214 u87 87),Z973,Z973⟩,⟨Z1912,(R (R Z6473 u44 44) u108 108),Z1912,Z1912⟩,⟨Z2871,(R (R Z7759 u44 44) u108 108),Z2871,Z2871⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3860,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z5324 u87 87) u120 120),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2030,Z6558,Z2030,Z2030⟩,⟨Z2977,(R (R Z7833 u44 44) u108 108),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4610 u38 38) u102 102) u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1248,(R (R Z5653 u96 96) u100 100),Z1248,Z1248⟩,⟨(R Z2212 u44 44),(R (R Z6904 u70 70) u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u79 Z550 79),(R Z4924 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1413,(R (R Z5798 u38 38) u102 102),Z1413,Z1413⟩,⟨Z2478,(R Z7176 u82 82),Z2478,Z2478⟩,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨(R u79 Z753 79),(R Z5100 u87 87),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6196 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2670,Z7617,Z2670,Z2670⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4006 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1077 24),(R (R Z5388 u38 38) u102 102),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2084,Z6648,Z2084,Z2084⟩,(R Z3015 u90 90)⟩,⟨⟨(R u24 Z365 24),(R Z4773 u96 96),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u26 Z1293 26),(R (R Z5716 u96 96) u100 100),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2340,(R (R (R Z6987 u44 44) u70 70) u108 108),Z2340,Z2340⟩,Z3217⟩,⟨⟨(R u15 Z622 15),(R (R Z4988 u76 76) u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1482,(R (R (R Z5815 u38 38) u102 102) u120 120),Z1482,Z1482⟩,⟨(R u113 Z2526 113),(R Z7237 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3359⟩,⟨⟨(R u79 Z793 79),(R Z5147 u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1770,Z6298,Z1770,Z1770⟩,⟨(R u113 Z2733 113),Z7651,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4212 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R (R (R Z5464 u38 38) u87 87) u100 100) u102 102),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2135,(R (R Z6714 u70 70) u82 82),Z2135,Z2135⟩,(R u127 Z3063 127)⟩,⟨⟨(R u1 Z426 1),(R Z4812 u87 87),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1311 26),(R Z5742 u96 96),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2367,(R (R (R Z7048 u44 44) u82 82) u108 108),Z2367,Z2367⟩,(R u63 Z3238 63)⟩,⟨⟨Z694,(R (R Z5013 u76 76) u100 100),Z694,Z694⟩,⟨Z1509,Z5958,Z1509,Z1509⟩,⟨(R u49 Z2545 49),(R (R (R Z7284 u44 44) u82 82) u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3456⟩,⟨⟨Z940,(R Z5187 u120 120),Z940,Z940⟩,⟨Z1831,(R (R Z6430 u44 44) u108 108),Z1831,Z1831⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R Z7700 u44 44) u108 108),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,Z3735⟩⟩,⟨⟨⟨Z165,(R (R Z4516 u96 96) u100 100),Z165,Z165⟩,⟨(R u24 Z1193 24),(R Z5504 u87 87),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2169,(R (R Z6824 u44 44) u108 108),Z2169,Z2169⟩,Z3115⟩,⟨⟨Z472,(R (R Z4872 u38 38) u102 102),Z472,Z472⟩,⟨(R u26 Z1395 26),(R Z5772 u100 100),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R Z2398 u102 102),Z7133,(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u15 Z728 15),(R Z5047 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z6052 u70 70),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2598 49),(R (R Z7439 u44 44) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3524⟩,⟨⟨Z978,Z5245,Z978,Z978⟩,⟨(R Z1920 u102 102),Z6482,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2880,Z7765,Z2880,Z2880⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3864,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1044,(R Z5349 u120 120),Z1044,Z1044⟩,⟨Z2039,Z6568,Z2039,Z2039⟩,⟨(R u26 Z2984 26),(R (R Z7846 u44 44) u108 108),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R Z270 u38 38),Z4672,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1274,(R Z5661 u96 96),Z1274,Z1274⟩,⟨(R Z2236 u108 108),(R (R Z6913 u70 70) u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3177⟩,⟨⟨(R u79 Z557 79),(R Z4935 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z5802 u38 38) u102 102),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2500,(R Z7201 u82 82),Z2500,Z2500⟩,Z3320⟩,⟨⟨Z758,(R Z5124 u120 120),Z758,Z758⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6212 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2694 u100 100) u120 120),Z7629,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4070 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1081,(R (R (R Z5434 u38 38) u87 87) u102 102),Z1081,Z1081⟩,⟨Z2107,Z6672,Z2107,Z2107⟩,(R u63 Z3023 63)⟩,⟨⟨Z386,Z4787,Z386,Z386⟩,⟨(R u26 Z1297 26),(R (R (R Z5720 u38 38) u96 96) u102 102),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2345,(R Z7020 u70 70),Z2345,Z2345⟩,Z3221⟩,⟨⟨(R u79 Z647 79),(R (R Z4999 u76 76) u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1494,Z5845,Z1494,Z1494⟩,⟨(R u113 Z2530 113),(R Z7247 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3378⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5154 u100 100) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1812 u100 100),(R (R Z6332 u44 44) u108 108),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2744 113),Z7659,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4266,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1130 24),(R (R Z5472 u87 87) u100 100),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2143,(R (R Z6743 u44 44) u108 108),Z2143,Z2143⟩,Z3086⟩,⟨⟨(R u65 Z441 65),(R (R Z4840 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1369,(R Z5749 u96 96),Z1369,Z1369⟩,⟨Z2377,Z7096,Z2377,Z2377⟩,(R u127 Z3249 127)⟩,⟨⟨Z707,(R (R Z5020 u76 76) u100 100),Z707,Z707⟩,⟨Z1515,Z5994,Z1515,Z1515⟩,⟨(R u49 Z2549 49),(R Z7291 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3463⟩,⟨⟨(R Z964 u87 87),Z5192,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R Z1843 u44 44),Z6442,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2806,(R (R Z7724 u44 44) u108 108),Z2806,Z2806⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z4520 u38 38) u96 96) u102 102),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u24 Z1198 24),(R Z5508 u87 87),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2179,(R (R Z6843 u44 44) u108 108),Z2179,Z2179⟩,(R Z3122 u108 108)⟩,⟨⟨Z503,(R Z4891 u120 120),Z503,Z503⟩,⟨Z1400,(R (R Z5783 u100 100) u120 120),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7142,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z741 15),(R Z5053 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z6084 u44 44) u70 70) u108 108),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2623 113),Z7571,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3564⟩,⟨⟨(R u24 Z983 24),(R (R Z5265 u96 96) u120 120),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z1978,(R (R Z6514 u44 44) u108 108),Z1978,Z1978⟩,⟨(R u49 Z2932 49),(R (R Z7787 u44 44) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3829,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u24 Z988 24),(R Z5295 u120 120),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2009,Z6538,Z2009,Z2009⟩,⟨(R u113 Z2952 113),(R (R Z7803 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z194,(R Z4550 u96 96),Z194,Z194⟩,⟨(R u24 Z1203 24),(R (R Z5605 u96 96) u120 120),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2184 u108 108),(R (R Z6875 u44 44) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u63 Z3140 63)⟩,⟨⟨(R Z510 u90 90),(R (R Z4910 u76 76) u96 96),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u26 Z1405 26),(R (R Z5789 u38 38) u102 102),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7157,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z746 79),(R Z5077 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u24 Z1617 24),(R (R Z6152 u44 44) u108 108),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2635 113),Z7584,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1059,(R Z5372 u96 96),Z1059,Z1059⟩,⟨(R Z2053 u38 38),Z6608,(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z3002⟩,⟨⟨(R u15 Z320 15),(R Z4724 u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1285 u90 90),(R Z5702 u120 120),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2300,(R (R (R Z6941 u44 44) u70 70) u108 108),Z2300,Z2300⟩,Z3202⟩,⟨⟨(R Z588 u44 44),(R (R (R Z4956 u76 76) u87 87) u100 100),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1452,(R (R (R Z5808 u38 38) u102 102) u120 120),Z1452,Z1452⟩,⟨(R Z2505 u108 108),(R (R (R Z7222 u44 44) u82 82) u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3326⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5139 u38 38) u96 96) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1737 u38 38),(R Z6226 u82 82),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2706 49),Z7642,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3656⟩⟩,⟨⟨⟨Z88,(R Z4116 u76 76),Z88,Z88⟩,⟨(R u24 Z1089 24),(R (R (R (R Z5455 u38 38) u87 87) u96 96) u102 102),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2116,(R (R Z6682 u44 44) u108 108),Z2116,Z2116⟩,(R u127 Z3049 127)⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R (R Z4803 u87 87) u100 100),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨(R u26 Z1302 26),(R (R Z5729 u96 96) u120 120),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2352,(R Z7033 u70 70),Z2352,Z2352⟩,Z3226⟩,⟨⟨(R u79 Z659 79),(R (R Z5006 u76 76) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1500,(R Z5863 u120 120),Z1500,Z1500⟩,⟨(R u113 Z2535 113),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3436⟩,⟨⟨Z917,(R (R Z5161 u38 38) u102 102),Z917,Z917⟩,⟨Z1819,Z6410,Z1819,Z1819⟩,⟨(R Z2776 u38 38),(R (R Z7673 u44 44) u108 108),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3710⟩⟩,⟨⟨⟨Z150,(R (R (R Z4334 u38 38) u87 87) u102 102),Z150,Z150⟩,⟨(R u24 Z1185 24),(R (R (R (R Z5478 u38 38) u87 87) u102 102) u120 120),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2154,(R (R (R Z6759 u44 44) u82 82) u108 108),Z2154,Z2154⟩,(R Z3097 u44 44)⟩,⟨⟨(R u65 Z452 65),(R Z4855 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1381,(R (R (R Z5754 u38 38) u100 100) u102 102),Z1381,Z1381⟩,⟨Z2386,Z7111,Z2386,Z2386⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z718 u70 70),(R (R (R (R Z5026 u38 38) u76 76) u102 102) u120 120),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1520,(R (R Z6012 u44 44) u108 108),Z1520,Z1520⟩,⟨(R u113 Z2570 113),(R (R Z7365 u44 44) u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3491⟩,⟨⟨Z970,(R Z5210 u87 87),Z970,Z970⟩,⟨(R Z1896 u38 38),Z6462,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2846 127),(R (R Z7743 u44 44) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3847,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1006,(R (R Z5317 u87 87) u100 100),Z1006,Z1006⟩,⟨Z2027,Z6548,Z2027,Z2027⟩,⟨(R u113 Z2958 113),(R (R Z7824 u44 44) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4588 u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1239 26),(R (R Z5624 u38 38) u102 102),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2189,(R (R Z6884 u70 70) u82 82),Z2189,Z2189⟩,(R u127 Z3154 127)⟩,⟨⟨(R u15 Z519 15),(R Z4917 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u26 Z1410 26),(R (R Z5795 u38 38) u102 102),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R Z2475 u44 44),(R (R Z7165 u44 44) u108 108),(R Z2475 u44 44),(R Z2475 u44 44)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z750 79),(R (R Z5092 u87 87) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6186 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2664,(R (R Z7600 u44 44) u108 108),Z2664,Z2664⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1074,(R (R Z5385 u38 38) u102 102),Z1074,Z1074⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),Z6624,(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,Z3012⟩,⟨⟨(R u79 Z341 79),(R Z4757 u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1290 26),(R (R Z5713 u96 96) u100 100),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2326,(R Z6972 u70 70),Z2326,Z2326⟩,Z3212⟩,⟨⟨Z618,(R (R Z4964 u76 76) u87 87),Z618,Z618⟩,⟨Z1478,(R (R Z5812 u38 38) u102 102),Z1478,Z1478⟩,⟨(R u49 Z2518 49),(R Z7231 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3351⟩,⟨⟨(R u15 Z768 15),(R Z5144 u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1762 u100 100),(R (R Z6274 u44 44) u108 108),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2727 113),(R (R Z7647 u44 44) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4194 u87 87),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1095,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1095,Z1095⟩,⟨Z2131,Z6700,Z2131,Z2131⟩,(R u127 Z3057 127)⟩,⟨⟨(R u1 Z415 1),(R Z4809 u87 87),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1306 26),(R Z5739 u96 96),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2360,(R Z7043 u82 82),Z2360,Z2360⟩,(R u63 Z3232 63)⟩,⟨⟨Z689,(R (R Z5010 u76 76) u96 96),Z689,Z689⟩,⟨Z1504,Z5910,Z1504,Z1504⟩,⟨Z2541,(R Z7277 u82 82),Z2541,Z2541⟩,Z3452⟩,⟨⟨Z936,(R Z5169 u120 120),Z936,Z936⟩,⟨Z1825,Z6422,Z1825,Z1825⟩,⟨Z2788,(R (R Z7681 u44 44) u108 108),Z2788,Z2788⟩,Z3721⟩⟩,⟨⟨⟨Z162,(R Z4470 u96 96),Z162,Z162⟩,⟨(R u24 Z1190 24),(R Z5492 u87 87),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R Z2159 u44 44),(R (R Z6788 u44 44) u108 108),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3108⟩,⟨⟨(R u26 Z469 26),(R (R (R Z4859 u38 38) u100 100) u102 102),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1392,(R (R (R (R Z5758 u38 38) u100 100) u102 102) u120 120),Z1392,Z1392⟩,⟨(R Z2395 u102 102),(R (R Z7123 u44 44) u108 108),(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u127 Z3258 127)⟩,⟨⟨(R Z722 u70 70),(R (R Z5033 u76 76) u120 120),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1546,(R Z6030 u70 70),Z1546,Z1546⟩,⟨(R Z2593 u82 82),Z7422,(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3500⟩,⟨⟨Z974,(R Z5215 u87 87),Z974,Z974⟩,⟨Z1913,(R (R Z6474 u44 44) u108 108),Z1913,Z1913⟩,⟨(R u24 Z2872 24),(R (R Z7760 u44 44) u108 108),(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5326 u87 87),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2035,Z6562,Z2035,Z2035⟩,⟨(R u26 Z2978 26),(R (R Z7836 u44 44) u108 108),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4611 u38 38) u102 102) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1251,(R (R (R Z5654 u38 38) u96 96) u102 102),Z1251,Z1251⟩,⟨(R Z2214 u44 44),(R (R Z6905 u70 70) u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u79 Z551 79),(R (R Z4926 u76 76) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1414,(R (R (R Z5799 u38 38) u102 102) u120 120),Z1414,Z1414⟩,⟨(R Z2479 u44 44),(R (R (R Z7183 u44 44) u82 82) u108 108),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3317⟩,⟨⟨(R u79 Z754 79),(R Z5101 u87 87),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6198 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2671,(R (R Z7623 u44 44) u108 108),Z2671,Z2671⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4008 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1078 24),(R (R Z5389 u38 38) u102 102),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2086,(R (R Z6654 u44 44) u108 108),Z2086,Z2086⟩,(R Z3016 u90 90)⟩,⟨⟨Z366,(R Z4781 u120 120),Z366,Z366⟩,⟨(R u26 Z1294 26),(R (R (R Z5717 u38 38) u96 96) u102 102),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2342,(R (R (R Z6996 u44 44) u70 70) u108 108),Z2342,Z2342⟩,Z3218⟩,⟨⟨(R u15 Z634 15),(R Z4989 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1483,(R (R Z5816 u38 38) u102 102),Z1483,Z1483⟩,⟨(R u113 Z2527 113),(R Z7241 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3372⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5148 u38 38) u100 100) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1783,Z6302,Z1783,Z1783⟩,⟨(R u113 Z2738 113),Z7653,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4220 u38 38) u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R Z5469 u87 87) u100 100),(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨Z2136,(R (R (R Z6726 u44 44) u70 70) u108 108),Z2136,Z2136⟩,Z3068⟩,⟨⟨(R u65 Z434 65),(R Z4827 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,(R Z5745 u96 96),Z1341,Z1341⟩,⟨(R Z2373 u38 38),(R Z7052 u82 82),(R Z2373 u38 38),(R Z2373 u38 38)⟩,(R u63 Z3241 63)⟩,⟨⟨Z695,(R (R Z5017 u76 76) u100 100),Z695,Z695⟩,⟨(R u26 Z1511 26),(R Z5962 u82 82),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u49 Z2546 49),(R (R (R Z7285 u44 44) u82 82) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3458⟩,⟨⟨Z941,Z5188,Z941,Z941⟩,⟨Z1834,(R (R Z6432 u44 44) u108 108),Z1834,Z1834⟩,⟨(R (R Z2803 u102 102) u120 120),(R (R Z7707 u44 44) u108 108),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,Z3739⟩⟩,⟨⟨⟨Z173,(R (R (R Z4517 u38 38) u96 96) u102 102),Z173,Z173⟩,⟨(R u24 Z1195 24),(R Z5505 u87 87),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2170,Z6826,Z2170,Z2170⟩,(R Z3118 u108 108)⟩,⟨⟨(R u26 Z475 26),(R (R (R Z4873 u38 38) u102 102) u120 120),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1397 26),(R Z5773 u100 100),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R Z2399 u102 102),Z7136,(R Z2399 u102 102),(R Z2399 u102 102)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u15 Z731 15),(R (R Z5048 u76 76) u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z6054 u70 70),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2610 49),(R (R Z7456 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3525⟩,⟨⟨Z980,(R (R Z5258 u96 96) u100 100),Z980,Z980⟩,⟨(R Z1922 u102 102),Z6494,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2912,Z7767,Z2912,Z2912⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3866,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1046,(R Z5360 u120 120),Z1046,Z1046⟩,⟨Z2047,Z6574,Z2047,Z2047⟩,⟨Z2986,(R (R Z7847 u44 44) u108 108),Z2986,Z2986⟩⟩,⟨⟨(R Z271 u38 38),(R Z4684 u120 120),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1277,(R (R Z5675 u38 38) u102 102),Z1277,Z1277⟩,⟨(R Z2238 u108 108),(R (R Z6916 u70 70) u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3194⟩,⟨⟨(R Z562 u76 76),(R (R Z4937 u76 76) u87 87),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z5803 u38 38) u102 102),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R Z2501 u108 108),(R Z7215 u82 82),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3321⟩,⟨⟨(R u15 Z759 15),(R Z5127 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1712,(R (R (R Z6214 u44 44) u82 82) u108 108),Z1712,Z1712⟩,⟨(R (R Z2696 u100 100) u120 120),Z7633,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4078 u76 76) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1082,(R (R Z5440 u87 87) u120 120),Z1082,Z1082⟩,⟨Z2108,(R (R Z6674 u44 44) u108 108),Z2108,Z2108⟩,(R u63 Z3024 63)⟩,⟨⟨Z397,(R Z4788 u96 96),Z397,Z397⟩,⟨(R u26 Z1298 26),(R (R (R Z5721 u38 38) u96 96) u102 102),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2347,(R (R (R Z7022 u44 44) u70 70) u108 108),Z2347,Z2347⟩,Z3222⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5002 u76 76) u96 96) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1495,(R Z5847 u120 120),Z1495,Z1495⟩,⟨(R u113 Z2531 113),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3380⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5157 u38 38) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1813 u100 100),Z6402,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2745 113),(R (R Z7662 u44 44) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4270 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1132 24),(R (R (R Z5474 u38 38) u87 87) u102 102),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2144,Z6744,Z2144,Z2144⟩,(R Z3092 u44 44)⟩,⟨⟨(R u65 Z446 65),(R (R Z4849 u96 96) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1370,(R (R Z5750 u96 96) u120 120),Z1370,Z1370⟩,⟨Z2378,Z7097,Z2378,Z2378⟩,(R u127 Z3250 127)⟩,⟨⟨Z709,(R (R (R Z5022 u38 38) u76 76) u102 102),Z709,Z709⟩,⟨Z1516,Z5998,Z1516,Z1516⟩,⟨(R u49 Z2550 49),Z7320,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3465⟩,⟨⟨(R Z965 u87 87),(R Z5193 u87 87),(R Z965 u87 87),(R Z965 u87 87)⟩,⟨Z1871,Z6446,Z1871,Z1871⟩,⟨(R u63 Z2808 63),(R (R Z7725 u44 44) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3758⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4542 u96 96) u120 120),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u24 Z1199 24),(R (R Z5589 u38 38) u102 102),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2180,(R (R Z6851 u44 44) u108 108),Z2180,Z2180⟩,(R Z3123 u108 108)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4898 u120 120),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1401,(R Z5784 u100 100),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7144,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z742 79),(R (R Z5054 u76 76) u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6102 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2624 113),(R (R Z7573 u44 44) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3575⟩,⟨⟨Z984,(R Z5266 u96 96),Z984,Z984⟩,⟨Z2001,(R (R Z6516 u44 44) u108 108),Z2001,Z2001⟩,⟨(R u113 Z2940 113),(R (R Z7788 u44 44) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3830,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z989 24),(R Z5314 u87 87),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2010,Z6540,Z2010,Z2010⟩,⟨(R u113 Z2953 113),(R (R Z7808 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z199 1),(R (R (R Z4556 u38 38) u100 100) u102 102),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u24 Z1205 24),(R Z5606 u96 96),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R Z2186 u108 108),(R (R Z6876 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u127 Z3151 127)⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4911 u76 76) u100 100),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u26 Z1406 26),(R (R Z5791 u38 38) u102 102),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7158 u44 44) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z747 79),(R (R Z5079 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u24 Z1621 24),(R Z6174 u82 82),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u113 Z2636 113),Z7587,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3878,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1070 u87 87),(R (R (R Z5373 u38 38) u100 100) u102 102),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2065,(R (R Z6610 u44 44) u108 108),Z2065,Z2065⟩,Z3003⟩,⟨⟨(R u79 Z328 79),(R (R Z4736 u76 76) u87 87),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1286 u90 90),(R (R (R (R Z5708 u38 38) u96 96) u100 100) u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2301,(R Z6944 u70 70),Z2301,Z2301⟩,Z3203⟩,⟨⟨(R Z589 u44 44),(R (R (R (R Z4957 u38 38) u76 76) u87 87) u102 102),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1468,(R (R Z5809 u38 38) u102 102),Z1468,Z1468⟩,⟨(R u49 Z2509 49),(R Z7223 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3327⟩,⟨⟨(R u15 Z764 15),(R Z5140 u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z6230 u82 82),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2707 49),Z7643,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3658⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4146 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1092 24),(R (R Z5457 u87 87) u96 96),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2125,(R (R Z6684 u44 44) u108 108),Z2125,Z2125⟩,(R u127 Z3050 127)⟩,⟨⟨(R Z404 u88 88),(R (R (R Z4804 u38 38) u87 87) u102 102),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u26 Z1303 26),(R Z5730 u96 96),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2354,(R Z7038 u82 82),Z2354,Z2354⟩,Z3227⟩,⟨⟨(R u79 Z660 79),(R (R Z5007 u76 76) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u26 Z1501 26),(R Z5869 u120 120),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2536 113),(R (R (R Z7273 u44 44) u82 82) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3437⟩,⟨⟨Z922,(R (R (R Z5162 u38 38) u102 102) u120 120),Z922,Z922⟩,⟨Z1821,Z6412,Z1821,Z1821⟩,⟨(R Z2777 u38 38),(R (R Z7678 u44 44) u108 108),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3713⟩⟩,⟨⟨⟨Z156,(R (R Z4360 u87 87) u120 120),Z156,Z156⟩,⟨(R u24 Z1186 24),(R (R (R Z5479 u38 38) u87 87) u102 102),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2155,(R Z6761 u82 82),Z2155,Z2155⟩,Z3099⟩,⟨⟨Z455,(R (R Z4856 u96 96) u120 120),Z455,Z455⟩,⟨Z1388,(R (R (R Z5755 u38 38) u100 100) u102 102),Z1388,Z1388⟩,⟨Z2387,(R (R Z7113 u44 44) u108 108),Z2387,Z2387⟩,(R u127 Z3255 127)⟩,⟨⟨(R Z719 u70 70),(R (R (R Z5027 u38 38) u76 76) u102 102),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1534,Z6016,Z1534,Z1534⟩,⟨(R u113 Z2572 113),(R (R Z7378 u44 44) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3495⟩,⟨⟨(R u24 Z971 24),(R (R Z5211 u87 87) u96 96),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1897,Z6464,Z1897,Z1897⟩,⟨(R u127 Z2849 127),(R (R Z7749 u44 44) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1016,(R (R (R Z5318 u38 38) u87 87) u102 102),Z1016,Z1016⟩,⟨Z2028,(R (R Z6550 u44 44) u108 108),Z2028,Z2028⟩,⟨Z2961,(R (R Z7826 u44 44) u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4596 u38 38) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1241 26),(R Z5647 u120 120),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2203,(R (R (R Z6896 u44 44) u70 70) u108 108),Z2203,Z2203⟩,(R u127 Z3162 127)⟩,⟨⟨(R u15 Z525 15),(R (R Z4918 u76 76) u120 120),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1411,(R (R Z5796 u38 38) u102 102),Z1411,Z1411⟩,⟨(R Z2476 u44 44),(R (R Z7166 u44 44) u108 108),(R Z2476 u44 44),(R Z2476 u44 44)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5093 u38 38) u87 87) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6192 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2666,Z7604,Z2666,Z2666⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1075 u87 87),(R (R Z5386 u38 38) u102 102),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),Z6628,(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,(R Z3013 u90 90)⟩,⟨⟨Z353,Z4767,Z353,Z353⟩,⟨(R u26 Z1291 26),(R (R (R Z5714 u96 96) u100 100) u120 120),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2327,(R Z6973 u70 70),Z2327,Z2327⟩,Z3213⟩,⟨⟨(R u15 Z619 15),(R (R Z4980 u76 76) u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1479,(R (R Z5813 u38 38) u102 102),Z1479,Z1479⟩,⟨(R u49 Z2524 49),(R (R (R Z7233 u44 44) u82 82) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3352⟩,⟨⟨(R u79 Z786 79),(R (R Z5145 u96 96) u120 120),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1763 u102 102),(R (R Z6276 u44 44) u108 108),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2731 113),Z7649,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4196 u87 87),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1111,(R (R Z5462 u87 87) u96 96),Z1111,Z1111⟩,⟨Z2133,Z6706,Z2133,Z2133⟩,(R u127 Z3061 127)⟩,⟨⟨(R u1 Z421 1),(R (R Z4810 u87 87) u120 120),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u26 Z1307 26),(R (R Z5740 u96 96) u120 120),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2361,(R Z7044 u82 82),Z2361,Z2361⟩,(R u63 Z3233 63)⟩,⟨⟨Z690,(R (R Z5011 u76 76) u96 96),Z690,Z690⟩,⟨(R u26 Z1506 26),Z5915,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2542 49),(R (R (R Z7278 u44 44) u82 82) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3454⟩,⟨⟨Z937,(R Z5175 u120 120),Z937,Z937⟩,⟨Z1828,Z6426,Z1828,Z1828⟩,⟨Z2797,Z7686,Z2797,Z2797⟩,Z3722⟩⟩,⟨⟨⟨Z163,(R Z4502 u120 120),Z163,Z163⟩,⟨(R u24 Z1191 24),(R (R Z5496 u87 87) u120 120),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2167,(R (R Z6813 u44 44) u108 108),Z2167,Z2167⟩,Z3110⟩,⟨⟨Z470,(R (R Z4865 u100 100) u120 120),Z470,Z470⟩,⟨Z1393,(R (R (R Z5759 u38 38) u100 100) u102 102),Z1393,Z1393⟩,⟨(R Z2396 u102 102),Z7127,(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R u127 Z3259 127)⟩,⟨⟨(R Z723 u70 70),(R Z5038 u76 76),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z6034 u70 70) u82 82),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2594,(R (R Z7429 u44 44) u108 108),Z2594,Z2594⟩,Z3517⟩,⟨⟨(R u24 Z976 24),(R (R Z5219 u87 87) u120 120),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R Z1918 u102 102),(R (R Z6475 u44 44) u108 108),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u24 Z2877 24),(R (R Z7761 u44 44) u108 108),(R u24 Z2877 24),(R u24 Z2877 24)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3862,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z5341 u96 96),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2036,Z6564,Z2036,Z2036⟩,⟨(R u26 Z2980 26),(R (R Z7843 u44 44) u108 108),(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R Z244 u70 70),Z4656,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1254,(R Z5659 u96 96),Z1254,Z1254⟩,⟨Z2229,(R (R Z6910 u70 70) u82 82),Z2229,Z2229⟩,(R u127 Z3166 127)⟩,⟨⟨(R u79 Z555 79),(R (R Z4927 u76 76) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1429,(R (R Z5800 u38 38) u102 102),Z1429,Z1429⟩,⟨Z2494,(R Z7189 u82 82),Z2494,Z2494⟩,Z3318⟩,⟨⟨(R u79 Z755 79),(R Z5116 u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6202 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2682,(R (R Z7624 u44 44) u108 108),Z2682,Z2682⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4038 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1079 24),(R (R Z5432 u87 87) u96 96),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2096,(R (R Z6656 u44 44) u108 108),Z2096,Z2096⟩,(R Z3017 u90 90)⟩,⟨⟨(R u24 Z369 24),(R Z4784 u87 87),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u26 Z1295 26),(R (R (R Z5718 u38 38) u96 96) u102 102),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2343,(R (R (R Z7004 u44 44) u70 70) u108 108),Z2343,Z2343⟩,Z3219⟩,⟨⟨(R u79 Z645 79),(R (R Z4991 u76 76) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1490,(R Z5825 u120 120),Z1490,Z1490⟩,⟨(R u113 Z2528 113),(R (R (R Z7243 u44 44) u82 82) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3373⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5149 u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1788,Z6310,Z1788,Z1788⟩,⟨(R u113 Z2739 113),(R (R Z7655 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4242 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1126 u70 70) u88 88),(R (R (R Z5470 u87 87) u100 100) u120 120),(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨Z2141,(R Z6731 u82 82),Z2141,Z2141⟩,Z3071⟩,⟨⟨(R u65 Z437 65),(R (R Z4829 u38 38) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1343,(R (R Z5747 u96 96) u120 120),Z1343,Z1343⟩,⟨(R Z2374 u38 38),Z7069,(R Z2374 u38 38),(R Z2374 u38 38)⟩,(R u63 Z3247 63)⟩,⟨⟨Z697,(R (R (R Z5018 u76 76) u100 100) u120 120),Z697,Z697⟩,⟨(R u26 Z1512 26),Z5978,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2547 49),(R (R (R Z7286 u44 44) u82 82) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3460⟩,⟨⟨Z951,(R Z5190 u120 120),Z951,Z951⟩,⟨Z1837,Z6434,Z1837,Z1837⟩,⟨(R Z2804 u102 102),Z7717,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3745⟩⟩,⟨⟨⟨Z179,(R (R (R Z4518 u38 38) u96 96) u102 102),Z179,Z179⟩,⟨(R u24 Z1196 24),(R (R Z5506 u87 87) u120 120),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2171,Z6828,Z2171,Z2171⟩,(R Z3120 u108 108)⟩,⟨⟨(R u26 Z478 26),(R (R Z4875 u38 38) u102 102),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1398 26),(R Z5775 u100 100),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2400 u102 102),(R (R Z7140 u44 44) u108 108),(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3264⟩,⟨⟨(R u15 Z735 15),(R Z5050 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1553,(R Z6062 u70 70),Z1553,Z1553⟩,⟨(R u113 Z2621 113),(R (R Z7469 u44 44) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3536⟩,⟨⟨(R u24 Z981 24),(R (R (R Z5259 u38 38) u96 96) u102 102),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1923,Z6504,Z1923,Z1923⟩,⟨(R u49 Z2920 49),(R (R Z7771 u44 44) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3868,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1048,(R (R Z5363 u96 96) u100 100),Z1048,Z1048⟩,⟨Z2048,(R (R Z6582 u44 44) u108 108),Z2048,Z2048⟩,⟨Z2992,Z7852,Z2992,Z2992⟩⟩,⟨⟨(R Z272 u38 38),(R Z4710 u120 120),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1280,(R (R (R Z5677 u38 38) u102 102) u120 120),Z1280,Z1280⟩,⟨(R Z2240 u108 108),(R Z6920 u70 70),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3199⟩,⟨⟨Z579,(R (R (R Z4943 u38 38) u76 76) u102 102),Z579,Z579⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R (R Z5804 u38 38) u102 102) u120 120),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R Z2502 u108 108),(R Z7216 u82 82),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3322⟩,⟨⟨(R u15 Z760 15),(R (R Z5129 u38 38) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1733 u38 38),(R (R (R Z6216 u44 44) u82 82) u108 108),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R (R Z2698 u100 100) u120 120),Z7636,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4080 u76 76) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1083,(R (R Z5444 u87 87) u100 100),Z1083,Z1083⟩,⟨Z2110,(R (R Z6676 u44 44) u108 108),Z2110,Z2110⟩,(R u63 Z3025 63)⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z4796 u120 120),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R u26 Z1299 26),(R (R (R (R Z5722 u38 38) u96 96) u102 102) u120 120),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2348,(R (R (R Z7027 u44 44) u70 70) u108 108),Z2348,Z2348⟩,Z3223⟩,⟨⟨(R u79 Z656 79),(R (R (R (R Z5003 u38 38) u76 76) u96 96) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1496,Z5848,Z1496,Z1496⟩,⟨(R u113 Z2532 113),(R Z7256 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3432⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5158 u38 38) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1814 u100 100),Z6404,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2753,(R (R Z7668 u44 44) u108 108),Z2753,Z2753⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4302 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1155,(R (R (R Z5475 u38 38) u87 87) u102 102),Z1155,Z1155⟩,⟨Z2145,Z6747,Z2145,Z2145⟩,(R Z3094 u44 44)⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4850 u38 38) u96 96) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1371,(R (R Z5751 u96 96) u120 120),Z1371,Z1371⟩,⟨Z2380,Z7098,Z2380,Z2380⟩,(R u127 Z3251 127)⟩,⟨⟨Z710,(R (R (R Z5023 u38 38) u76 76) u102 102),Z710,Z710⟩,⟨(R u26 Z1517 26),Z6002,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u49 Z2551 49),Z7333,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3467⟩,⟨⟨(R Z966 u87 87),(R Z5197 u96 96),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1887,Z6452,Z1887,Z1887⟩,⟨(R u63 Z2814 63),(R (R Z7726 u44 44) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3759⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4544 u96 96) u120 120),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u24 Z1200 24),(R (R Z5598 u96 96) u100 100),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2181,(R (R Z6858 u44 44) u108 108),Z2181,Z2181⟩,Z3124⟩,⟨⟨(R Z507 u76 76),(R Z4901 u120 120),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1402,(R (R Z5786 u100 100) u120 120),Z1402,Z1402⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7147 u44 44) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z743 79),(R (R Z5055 u76 76) u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6110,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2632 113),Z7577,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3578⟩,⟨⟨Z985,(R Z5267 u96 96),Z985,Z985⟩,⟨Z2002,Z6520,Z2002,Z2002⟩,⟨(R u113 Z2943 113),(R (R Z7789 u44 44) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3817⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22522 ok22522)
