import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s18363 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 8264961085922410414108) (lf 1106053) (lf 1106053)) (node (lf 90068884532266470469812234) (lf 105014769811498) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14832804037) (lf 8117513256112264724548) (lf 14832804037) (lf 14832804037)) (lf 3457297)) (node (node (lf 86321394720901) (lf 1116985074618269736) (lf 86321394720901) (lf 86321394720901)) (node (lf 7718002739) (lf 9002839845076273135624) (lf 7718002739) (lf 7718002739)) (lf 12986944728738600452128) (lf 3482023)) (node (node (lf 14429642887) (lf 123156980039726) (lf 14429642887) (lf 14429642887)) (node (lf 103916399648923) (lf 846758101054357524) (lf 103916399648923) (lf 103916399648923)) (lf 16175194343) (lf 11544059948)) (node (node (lf 2214830097) (lf 1117024657037197384) (lf 2214830097) (lf 2214830097)) (node (lf 98531217821732469624815622) (lf 6936777503711955402790) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 17249018041) (lf 756683907067609104))) (node (node (node (lf 4630618117) (lf 123155772080156) (lf 4630618117) (lf 4630618117)) (node (lf 59926403964965) (lf 107764958199876) (lf 59926403964965) (lf 59926403964965)) (node (lf 16711950551) (lf 990907373722501202) (lf 16711950551) (lf 16711950551)) (lf 3522871)) (node (node (lf 11745222795) (lf 783720897994670124) (lf 11745222795) (lf 11745222795)) (node (lf 7852154901) (lf 990866691792273416) (lf 7852154901) (lf 7852154901)) (lf 1990887) (lf 3408255)) (node (node (lf 1269787) (lf 1080963973643763766) (lf 1269787) (lf 1269787)) (node (lf 4094124077) (lf 9003001981259928535060) (lf 4094124077) (lf 4094124077)) (lf 17181843664) (lf 1135014320159031342)) (node (node (lf 1368227) (lf 860268901815189512) (lf 1368227) (lf 1368227)) (node (lf 15772377291) (lf 93465736970282) (lf 15772377291) (lf 15772377291)) (lf 139105067049149) (lf 8264925050528321617936))) (node (node (node (lf 13355786375) (lf 8043555127638289121320) (lf 13355786375) (lf 13355786375)) (node (lf 3154468903) (lf 7305541231908302716936) (lf 3154468903) (lf 3154468903)) (lf 138003407790235) (lf 3293509)) (node (node (lf 114909770817673) (lf 1080958476085690412) (lf 114909770817673) (lf 114909770817673)) (node (lf 93696104730989123407855638) (lf 828739304229896204) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7852564517) (lf 1080971122617221136)) (node (node (lf 85837127663781805736280084) (lf 136351925076026) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139100906021037) (lf 891810587452260388) (lf 139100906021037) (lf 139100906021037)) (lf 8389566549) (lf 138549404860480)) (node (node (lf 8486322024707295297670) (lf 105013292859412) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62128917192777) (lf 846777891995222072) (lf 62128917192777) (lf 62128917192777)) (lf 2105583) (lf 9664266256))) (node (node (node (lf 11342585993) (lf 837761893963087912) (lf 11342585993) (lf 11342585993)) (node (lf 4362461201) (lf 74773770305544) (lf 4362461201) (lf 4362461201)) (lf 68725718556701) (lf 3408225)) (node (node (lf 5704491029) (lf 102266258800686) (lf 5704491029) (lf 5704491029)) (node (lf 66524279136297) (lf 990873288056274964) (lf 66524279136297) (lf 66524279136297)) (lf 66527500509225) (lf 837761900606865448)) (node (node (lf 8117414157133615939724) (lf 1008923970718318656) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 96718788228421268288241696) (lf 945863679390810148) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16577880279) (lf 1080981571400237142)) (node (node (lf 57728185999397) (lf 105015708942372) (lf 57728185999397) (lf 57728185999397)) (node (lf 1744981) (lf 1098979471933669432) (lf 1744981) (lf 1744981)) (lf 8658034753) (lf 6420223628153316507676)))) (node (node (node (node (lf 1597573) (lf 9297996768450533867548) (lf 1597573) (lf 1597573)) (node (lf 102815948431499) (lf 891817741525762098) (lf 102815948431499) (lf 102815948431499)) (node (lf 14295802005) (lf 9003002007648207601732) (lf 14295802005) (lf 14295802005)) (lf 3178789)) (node (node (lf 6346382602072256233604) (lf 131952670539816) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1089971177395601554) (lf 846751503716155400) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 15101305041) (lf 3449251)) (node (node (lf 12416376969) (lf 8855392014166615818286) (lf 12416376969) (lf 12416376969)) (node (lf 138001260109995) (lf 8117450179329202356244) (lf 138001260109995) (lf 138001260109995)) (lf 16040943791) (lf 1116987276527599660)) (node (node (lf 6509830161) (lf 138552693194836) (lf 6509830161) (lf 6509830161)) (node (lf 1035945575395639430) (lf 9002839861568947552294) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 8255135803) (lf 9150341744470226436112))) (node (node (node (lf 9463472261) (lf 8265105201110486532124) (lf 9463472261) (lf 9463472261)) (node (lf 7315234853) (lf 108864469794886) (lf 7315234853) (lf 7315234853)) (node (lf 1843413) (lf 134148204101736) (lf 1843413) (lf 1843413)) (lf 3506491)) (node (node (lf 1433743) (lf 819749695013699628) (lf 1433743) (lf 1433743)) (node (lf 3825508373) (lf 846753699786424332) (lf 3825508373) (lf 3825508373)) (lf 1925315) (lf 756694357259911184)) (node (node (lf 10537361555) (lf 131953610063926) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860061) (lf 91266444738596) (lf 68723570860061) (lf 68723570860061)) (lf 16846332147) (lf 1135014320695902262)) (node (node (lf 88255274378863047984037892) (lf 882810539452432392) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16040730827) (lf 8117414167024857743410) (lf 16040730827) (lf 16040730827)) (lf 139104664395965) (lf 100065222246416))) (node (node (node (lf 13355901063) (lf 9297933724652820332584) (lf 13355901063) (lf 13355901063)) (node (lf 131403384938639) (lf 6567707497755597504520) (lf 131403384938639) (lf 131403384938639)) (lf 1126020867820175514) (lf 3342663)) (node (node (lf 936836693155233928) (lf 131952938975276) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 100617327796375) (lf 882782499758440460) (lf 100617327796375) (lf 100617327796375)) (lf 1892455) (lf 878297595318222876)) (node (node (lf 103914386186381) (lf 123151745351744) (lf 103914386186381) (lf 103914386186381)) (node (lf 138551150198956) (lf 846777889042399268) (lf 138551150198956) (lf 138551150198956)) (lf 139104933028053) (lf 131954482479176)) (node (node (lf 22542605918217) (lf 860288693830090772) (lf 22542605918217) (lf 22542605918217)) (node (lf 16175079633) (lf 7674728341350577111096) (lf 16175079633) (lf 16175079633)) (lf 2056383) (lf 117657408552976))) (node (node (node (lf 10403029131) (lf 92363809095720) (lf 10403029131) (lf 10403029131)) (node (lf 3020234769) (lf 747672311913824264) (lf 3020234769) (lf 3020234769)) (lf 121510733455517) (lf 3514795)) (node (node (lf 14295474325) (lf 954858784151830574) (lf 14295474325) (lf 14295474325)) (node (lf 66524816023593) (lf 7231925398996240449556) (lf 66524816023593) (lf 66524816023593)) (lf 7315742763) (lf 11275624488)) (node (node (lf 221207) (lf 1117012562409111616) (lf 221207) (lf 221207)) (node (lf 1630403) (lf 1098986069003108388) (lf 1630403) (lf 1630403)) (lf 2039929) (lf 1080987068958376032)) (node (node (lf 7046766601) (lf 111063492804644) (lf 7046766601) (lf 7046766601)) (node (lf 64327135158341) (lf 882808888305942588) (lf 64327135158341) (lf 64327135158341)) (lf 17249050873) (lf 8855193845887406506012)))) (node (node (node (node (lf 1597575) (lf 1008892084880932892) (lf 1597575) (lf 1597575)) (node (lf 8633859947400709554314) (lf 1098983324385181746) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12618104422856248672278) (lf 9002947965552190685254) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3326245)) (node (node (lf 774704907278172292) (lf 9150539916047970631720) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3825623077) (lf 8117450172732132589576) (lf 3825623077) (lf 3825623077)) (lf 1153045214430625952) (lf 3219847)) (node (node (lf 12416360585) (lf 9150593962542034059310) (lf 12416360585) (lf 12416360585)) (node (lf 9224227824150620029082) (lf 891794097059708948) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 7584194665) (lf 107214061174830)) (node (node (lf 15100813469) (lf 136354475212896) (lf 15100813469) (lf 15100813469)) (node (lf 57729796874311) (lf 9002839863767970807850) (lf 57729796874311) (lf 57729796874311)) (lf 16980598971) (lf 7822194185559232315408))) (node (node (node (lf 13221601413) (lf 9298239962830412316700) (lf 13221601413) (lf 13221601413)) (node (lf 59926403915789) (lf 1098993770618060882) (lf 59926403915789) (lf 59926403915789)) (lf 1794139) (lf 3408193)) (node (node (lf 5435957261) (lf 94562832351276) (lf 5435957261) (lf 5435957261)) (node (lf 7852236837) (lf 76972793561100) (lf 7852236837) (lf 7852236837)) (lf 1876069) (lf 89619861864464)) (node (node (lf 12550627475) (lf 12482773050) (lf 12550627475) (lf 12550627475)) (node (lf 35738221912093) (lf 891806189405683748) (lf 35738221912093) (lf 35738221912093)) (lf 16577880243) (lf 1008913531397734458)) (node (node (lf 96218610196615) (lf 105012488142856) (lf 96218610196615) (lf 96218610196615)) (node (lf 16040730767) (lf 9002893911361545863218) (lf 16040730767) (lf 16040730767)) (lf 1153060609606779068) (lf 79169669562384))) (node (node (node (lf 9740205138888510980100) (lf 7822203205952626606120) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1071961176664227982) (lf 9002677715489687502856) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 68725987057755) (lf 3408215)) (node (node (lf 12013707411) (lf 8855392013067104190508) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 76973062553612) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16577781959) (lf 981891931620196380)) (node (node (lf 103914654638221) (lf 14227767360) (lf 103914654638221) (lf 103914654638221)) (node (lf 532543) (lf 882808885621522468) (lf 532543) (lf 532543)) (lf 1135043461982863572) (lf 14631329882)) (node (node (lf 7046766631) (lf 945860935041040404) (lf 7046766631) (lf 7046766631)) (node (lf 50033618231379) (lf 7674737348549831868472) (lf 50033618231379) (lf 50033618231379)) (lf 1153058960071049406) (lf 136349106503696))) (node (node (node (lf 11476885643) (lf 1008898681950699560) (lf 11476885643) (lf 11476885643)) (node (lf 7583670289) (lf 765686710691774472) (lf 7583670289) (lf 7583670289)) (lf 1135030266232520916) (lf 3228003)) (node (node (lf 5838921751) (lf 1080959575597252654) (lf 5838921751) (lf 5838921751)) (node (lf 16711622825) (lf 9002812830075578630164) (lf 16711622825) (lf 16711622825)) (lf 16846250155) (lf 1080956280485314600)) (node (node (lf 1564833) (lf 1117024657037197376) (lf 1564833) (lf 1564833)) (node (lf 97926681115941660810297348) (lf 114356189265956) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 13872528070710259515448) (lf 1135039060579942512)) (node (node (lf 12349415590) (lf 12818677796) (lf 12349415590) (lf 12349415590)) (node (lf 51132995510293) (lf 1098981670956924988) (lf 51132995510293) (lf 51132995510293)) (lf 17248952545) (lf 7822194192156302082076)))) (node (node (node (node (lf 1597587) (lf 10469572636) (lf 1597587) (lf 1597587)) (node (lf 3020251173) (lf 882810542942093372) (lf 3020251173) (lf 3020251173)) (node (lf 14430036119) (lf 108858899759174) (lf 14430036119) (lf 14430036119)) (lf 3424565)) (node (node (lf 9731956875) (lf 9298167911833444024360) (lf 9731956875) (lf 9731956875)) (node (lf 4094058517) (lf 891787499989942280) (lf 4094058517) (lf 4094058517)) (lf 1990885) (lf 3441021)) (node (node (lf 1319049) (lf 100060390490166) (lf 1319049) (lf 1319049)) (node (lf 4362575931) (lf 8117513229723985657876) (lf 4362575931) (lf 4362575931)) (lf 17181843694) (lf 963877534318641198)) (node (node (lf 303139) (lf 138555109113976) (lf 303139) (lf 303139)) (node (lf 44535120437257) (lf 882798992432857130) (lf 44535120437257) (lf 44535120437257)) (lf 68726792364093) (lf 783705504831881232))) (node (node (node (lf 4764803079) (lf 774711499716657192) (lf 4764803079) (lf 4764803079)) (node (lf 11611226252) (lf 134153237332076) (lf 11611226252) (lf 11611226252)) (lf 121510733373595) (lf 3547567)) (node (node (lf 114908697059465) (lf 1116987273641459756) (lf 114908697059465) (lf 114908697059465)) (node (lf 11363716799950966112276) (lf 765688909715030028) (lf 11363716799950966112276) (lf 11363716799950966112276)) (lf 7852630117) (lf 963877532305375248)) (node (node (lf 14698373275) (lf 12482838586) (lf 14698373275) (lf 14698373275)) (node (lf 8389107757) (lf 1098971775351734308) (lf 8389107757) (lf 8389107757)) (lf 2007157) (lf 1597504)) (node (node (lf 6715398561535624495238) (lf 860285394758287372) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 130855844003982) (lf 7231970454783723536440) (lf 130855844003982) (lf 130855844003982)) (lf 1007735) (lf 981863889644290064))) (node (node (node (lf 9731907719) (lf 819747495990444072) (lf 9731907719) (lf 9731907719)) (node (lf 7583686701) (lf 828737101985251336) (lf 7583686701) (lf 7583686701)) (lf 68725718605853) (lf 3490139)) (node (node (lf 12013756563) (lf 7822239238048180518958) (lf 12013756563) (lf 12013756563)) (node (lf 3825655849) (lf 882786895388770324) (lf 3825655849) (lf 3825655849)) (lf 66528037642341) (lf 774711505823563816)) (node (node (lf 121508719730829) (lf 16107044928) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564859) (lf 103361072824356) (lf 1564859) (lf 1564859)) (lf 8121147479) (lf 16644595832)) (node (node (lf 3825541157) (lf 1098983322371915796) (lf 3825541157) (lf 3825541157)) (node (lf 8043744303020015894674) (lf 936849884542795832) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8658067553) (lf 8855401004873196158992))) (node (node (node (lf 9887652990688889487364) (lf 11274879016) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7583834129) (lf 7305739390291907379208) (lf 7583834129) (lf 7583834129)) (lf 778331) (lf 3228009)) (node (node (lf 1761431) (lf 1080959575597318190) (lf 1761431) (lf 1761431)) (node (lf 94905178124558541550665754) (lf 828743702276407316) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 13429788191944845590572) (lf 1135014319756378152)) (node (node (lf 1237135) (lf 16643981384) (lf 1237135) (lf 1237135)) (node (lf 125357547602052) (lf 7248609316) (lf 125357547602052) (lf 125357547602052)) (lf 16712130805) (lf 8855139796094808195088)) (node (node (lf 12349415560) (lf 1098983323579875366) (lf 12349415560) (lf 12349415560)) (node (lf 14295916741) (lf 891820485607211076) (lf 14295916741) (lf 14295916741)) (lf 3211529) (lf 9150368772665060474908))))) (node (node (node (node (node (lf 1138821) (lf 837755296893321244) (lf 1138821) (lf 1138821)) (node (lf 102816082665643) (lf 1098983323848310826) (lf 102816082665643) (lf 102816082665643)) (node (lf 16443482325) (lf 945863680867319876) (lf 16443482325) (lf 16443482325)) (lf 3391773)) (node (node (lf 95117487743109) (lf 1134999473396187176) (lf 95117487743109) (lf 95117487743109)) (node (lf 102816619585683) (lf 7231970428395444469768) (lf 102816619585683) (lf 102816619585683)) (lf 12987084341976450695200) (lf 3252619)) (node (node (lf 14429905047) (lf 131953073193006) (lf 14429905047) (lf 14429905047)) (node (lf 103916399583387) (lf 9002857866071852417044) (lf 103916399583387) (lf 103916399583387)) (lf 1974511) (lf 1008900885470511148)) (node (node (lf 4362346525) (lf 119860995244116) (lf 4362346525) (lf 4362346525)) (node (lf 15503909063) (lf 6936804525309719674918) (lf 15503909063) (lf 15503909063)) (lf 1153058410315284664) (lf 92368640737296))) (node (node (node (lf 2483200005) (lf 131951865233436) (lf 2483200005) (lf 2483200005)) (node (lf 59927477723179) (lf 1098986074036666436) (lf 59927477723179) (lf 59927477723179)) (node (lf 1843415) (lf 9003002015344788996178) (lf 1843415) (lf 1843415)) (lf 3359035)) (node (node (lf 1171595) (lf 95669054717996) (lf 1171595) (lf 1171595)) (node (lf 4094107685) (lf 9003001974662858768392) (lf 4094107685) (lf 4094107685)) (lf 1892547) (lf 3506559)) (node (node (lf 3959660571) (lf 1116992771199598646) (lf 3959660571) (lf 3959660571)) (node (lf 4094124061) (lf 1098959680724336660) (lf 4094124061) (lf 4094124061)) (lf 1990771) (lf 13087719478)) (node (node (lf 1400995) (lf 105012487553032) (lf 1400995) (lf 1400995)) (node (lf 14698504331) (lf 6936804531906789441586) (lf 14698504331) (lf 14698504331)) (lf 141304224719069) (lf 8855220860888101011472))) (node (node (node (lf 11208351879) (lf 8264916056523206393896) (lf 11208351879) (lf 11208351879)) (node (lf 7449468971) (lf 630578721601978376) (lf 7449468971) (lf 7449468971)) (lf 1126020867820241098) (lf 3342661)) (node (node (lf 720655664502898824) (lf 1116987273641525292) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93696104730989123407757334) (lf 9002839847275296391180) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 6778560549) (lf 1116999919636250640)) (node (node (lf 85837127663781805736280076) (lf 138550948364346) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 139100906021021) (lf 936846584397053988) (lf 139100906021021) (lf 139100906021021)) (lf 139104933028083) (lf 1597512)) (node (node (lf 1384489) (lf 860278798225293332) (lf 1384489) (lf 1384489)) (node (lf 53331750363153) (lf 846777892263657528) (lf 53331750363153) (lf 53331750363153)) (lf 2105535) (lf 954842291477479440))) (node (node (node (lf 756683911430455428) (lf 102265856147496) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7583834159) (lf 74774038741000) (lf 7583834159) (lf 7583834159)) (lf 139103322218715) (lf 3440993)) (node (node (lf 10537312403) (lf 8855274920576303972398) (lf 10537312403) (lf 10537312403)) (node (lf 4362543145) (lf 81370840072212) (lf 4362543145) (lf 4362543145)) (lf 108807751488355205487820840) (lf 92369916002344)) (node (node (lf 8117414155484147122316) (lf 1080981565829988416) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 565315) (lf 990899676335603748) (lf 565315) (lf 565315)) (lf 16577781975) (lf 1135024766928781398)) (node (node (lf 57727112224777) (lf 105015977410596) (lf 57727112224777) (lf 57727112224777)) (node (lf 51132995625029) (lf 7305793462074738245692) (lf 51132995625029) (lf 51132995625029)) (lf 8657969249) (lf 756690503600504860)))) (node (node (node (node (lf 1138823) (lf 85766739329052) (lf 1138823) (lf 1138823)) (node (lf 102816082649227) (lf 990896933328093234) (lf 102816082649227) (lf 102816082649227)) (node (lf 16443416725) (lf 107759388131396) (lf 16443416725) (lf 16443416725)) (lf 3195173)) (node (node (lf 702640716170477700) (lf 136350717116456) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1089973376418857106) (lf 846751503984590856) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 17248821469) (lf 3506553)) (node (node (lf 1237129) (lf 8855401021365870575662) (lf 1237129) (lf 1237129)) (node (lf 138001260044443) (lf 882786897804951572) (lf 138001260044443) (lf 138001260044443)) (lf 1958119) (lf 1116999921515298860)) (node (node (lf 6510092321) (lf 136353804124246) (lf 6510092321) (lf 6510092321)) (node (lf 44535120453701) (lf 9002857875967457067046) (lf 44535120453701) (lf 44535120453701)) (lf 16980599027) (lf 6420241635954756255760))) (node (node (node (lf 10000343173) (lf 8265123215508996046876) (lf 10000343173) (lf 10000343173)) (node (lf 4094009357) (lf 108864469827654) (lf 4094009357) (lf 4094009357)) (lf 2040021) (lf 3522875)) (node (node (lf 1187857) (lf 100067101294636) (lf 1187857) (lf 1187857)) (node (lf 7852204069) (lf 882782497342259212) (lf 7852204069) (lf 7852204069)) (lf 1990851) (lf 878294295977984016)) (node (node (lf 10537361547) (lf 138550679928886) (lf 10537361547) (lf 10537361547)) (node (lf 4362575917) (lf 828755793682972708) (lf 4362575917) (lf 4362575917)) (lf 16443662547) (lf 102265520652346)) (node (node (lf 1368103) (lf 891817738707189768) (lf 1368103) (lf 1368103)) (node (lf 14027415695) (lf 846774593460338738) (lf 14027415695) (lf 14027415695)) (lf 1153060609606975708) (lf 8855256889685120040976))) (node (node (node (lf 13356032135) (lf 783718698434543656) (lf 13356032135) (lf 13356032135)) (node (lf 855780147877691534) (lf 7231790284410349322248) (lf 855780147877691534) (lf 855780147877691534)) (lf 1126020317460381850) (lf 3375433)) (node (node (lf 936836693155217544) (lf 136350985551916) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 7010591510958326464662) (lf 882782500026875916) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7047274567) (lf 89620667170844)) (node (node (lf 121506572230797) (lf 131948912115776) (lf 121506572230797) (lf 121506572230797)) (node (lf 138551150198940) (lf 101162049536036) (lf 138551150198940) (lf 138551150198940)) (lf 139104664461525) (lf 138551552344136)) (node (node (lf 57727112241189) (lf 860290892853379092) (lf 57727112241189) (lf 57727112241189)) (node (lf 15101206673) (lf 7748515317645549535288) (lf 15101206673) (lf 15101206673)) (lf 2023663) (lf 119856431841296))) (node (node (node (lf 11476770955) (lf 11274813480) (lf 11476770955) (lf 11476770955)) (node (lf 7583670313) (lf 7231889363602151653384) (lf 7583670313) (lf 7583670313)) (lf 139103053766813) (lf 3539297)) (node (node (lf 14295408773) (lf 963865983540789294) (lf 14295408773) (lf 14295408773)) (node (lf 12416639145) (lf 7305712375291212873748) (lf 12416639145) (lf 12416639145)) (lf 16040943819) (lf 13087604776)) (node (node (lf 1319067) (lf 1080987063388209216) (lf 1319067) (lf 1319067)) (node (lf 1663171) (lf 108858631045156) (lf 1663171) (lf 1663171)) (lf 66528306077753) (lf 1117015865977405536)) (node (node (lf 57728185999369) (lf 115461539381284) (lf 57728185999369) (lf 57728185999369)) (node (lf 46734814781461) (lf 891816087292264508) (lf 46734814781461) (lf 46734814781461)) (lf 17249050865) (lf 9150341751067296202780)))) (node (node (node (node (lf 1204363) (lf 1080949679992602652) (lf 1204363) (lf 1204363)) (node (lf 8633913990596238000266) (lf 882810542673657912) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12618104422856248573974) (lf 8117513257211776352326) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3162407)) (node (node (lf 774704907479523460) (lf 9298113868637915480104) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3825623061) (lf 882780300735184904) (lf 3825623061) (lf 3825623061)) (lf 106994141370981130044981282) (lf 3375485)) (node (node (lf 1220745) (lf 9150666020136072118318) (lf 1220745) (lf 1220745)) (node (lf 9224227824150619963546) (lf 9002902902068126203924) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 7584194641) (lf 107214061240366)) (node (node (lf 1319057) (lf 138553498501216) (lf 1319057) (lf 1319057)) (node (lf 44535120453641) (lf 846770195682263082) (lf 44535120453641) (lf 44535120453641)) (lf 16846119099) (lf 8855211853688846254096))) (node (node (node (lf 13221666949) (lf 6420241649148895789096) (lf 13221666949) (lf 13221666949)) (node (lf 103915460059277) (lf 120959097700444) (lf 103915460059277) (lf 103915460059277)) (lf 51133398278219) (lf 3440961)) (node (node (lf 82209907356971112272592904) (lf 11543248940) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 7852236821) (lf 76973061996556) (lf 7852236821) (lf 7852236821)) (lf 7315726437) (lf 107212047908880)) (node (node (lf 14698111123) (lf 1008908577555349562) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311917) (lf 936842186350477348) (lf 68723839311917) (lf 68723839311917)) (lf 16846315731) (lf 1080971125435793466)) (node (node (lf 127005338443943) (lf 1098983321566609416) (lf 127005338443943) (lf 127005338443943)) (node (lf 16040648847) (lf 9002902918560800620594) (lf 16040648847) (lf 16040648847)) (lf 1139548161054572732) (lf 9664200720))) (node (node (node (lf 79791760605864921497911300) (lf 8264925063722461151272) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3154485289) (lf 747672307484622856) (lf 3154485289) (lf 3154485289)) (lf 53332555816989) (lf 3424599)) (node (node (lf 14161191059) (lf 9150666019036560490540) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 801722100888141844) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16577781927) (lf 1008913529384468508)) (node (node (lf 121506840682637) (lf 14362001472) (lf 121506840682637) (lf 121506840682637)) (node (lf 516155) (lf 891816085010481188) (lf 516155) (lf 516155)) (lf 1117027414004498644) (lf 15033983072)) (node (node (lf 31338833174537) (lf 990896931314827284) (lf 31338833174537) (lf 31338833174537)) (node (lf 120410953392339) (lf 7748524324844804292664) (lf 120410953392339) (lf 120410953392339)) (lf 2105473) (lf 138548129792016))) (node (node (node (lf 13624369291) (lf 1080956277062369320) (lf 13624369291) (lf 13624369291)) (node (lf 4362412049) (lf 9002812823478508863496) (lf 4362412049) (lf 4362412049)) (lf 1008927827197329564) (lf 3309923)) (node (node (lf 1237139) (lf 1116988373153087534) (lf 1237139) (lf 1237139)) (node (lf 136351858475176) (lf 6936804515414115024916) (lf 136351858475176) (lf 136351858475176)) (lf 15772246187) (lf 1080971124227833896)) (node (node (lf 1269911) (lf 1135039055815114816) (lf 1269911) (lf 1269911)) (node (lf 11953940565910645915652) (lf 114356457701412) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 13872496543863466164280) (lf 1135043458626453624)) (node (node (lf 11342758024) (lf 134153237332004) (lf 11342758024) (lf 11342758024)) (node (lf 64327672045589) (lf 7674737355146901635140) (lf 64327672045589) (lf 64327672045589)) (lf 1157563659344281824) (lf 783712101364776988)))) (node (node (node (node (lf 7158066364012550996100) (lf 1080949679992668188) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4094009387) (lf 891817742196850748) (lf 4094009387) (lf 4094009387)) (node (lf 1108003719927611542) (lf 1098987168515031110) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3359031)) (node (node (lf 9731956871) (lf 9150666016837537234984) (lf 9731956871) (lf 9731956871)) (node (lf 7852236851) (lf 891787500258377736) (lf 7852236851) (lf 7852236851)) (lf 1876163) (lf 3539325)) (node (node (lf 1515681) (lf 12214337590) (lf 1515681) (lf 1515681)) (node (lf 35738222026797) (lf 945837292588253204) (lf 35738222026797) (lf 35738222026797)) (lf 16175186128) (lf 1008913530592428078)) (node (node (lf 319523) (lf 8855446078252865290324) (lf 319523) (lf 319523)) (node (lf 57729259970569) (lf 891806191687614506) (lf 57729259970569) (lf 57729259970569)) (lf 114852675792889672658288700) (lf 95667175669776))) (node (node (node (lf 9597689991) (lf 94569274638376) (lf 9597689991) (lf 9597689991)) (node (lf 103365704237196) (lf 630578717038575624) (lf 103365704237196) (lf 103365704237196)) (lf 138003542139035) (lf 3178821)) (node (node (lf 88520417976457) (lf 11543314476) (lf 88520417976457) (lf 88520417976457)) (node (lf 1499191) (lf 6789203536828359393292) (lf 1499191) (lf 1499191)) (lf 7315693637) (lf 981891930814890000)) (node (node (lf 8043618171440365453450) (lf 119859250413626) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8389107741) (lf 828760191729549348) (lf 8389107741) (lf 8389107741)) (lf 68727597867093) (lf 123158389325888)) (node (node (lf 8486322024707362447522) (lf 882810539720867852) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 130855843971214) (lf 7453331383668640809016) (lf 130855843971214) (lf 130855843971214)) (lf 115457138689183988937637950) (lf 1008885487811166224))) (node (node (node (lf 11342520455) (lf 7896026211044618059816) (lf 11342520455) (lf 11342520455)) (node (lf 4362461225) (lf 846751500763168776) (lf 4362461225) (lf 4362461225)) (lf 68725987057749) (lf 3539291)) (node (node (lf 14161240211) (lf 8855256906177794457646) (lf 14161240211) (lf 14161240211)) (node (lf 8120639543) (lf 891794094777729044) (lf 8120639543) (lf 8120639543)) (lf 66528037642313) (lf 783718705078321192)) (node (node (lf 6936696433977169445004) (lf 16643981376) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564855) (lf 103361341259812) (lf 1564855) (lf 1564855)) (lf 8121147447) (lf 16913031292)) (node (node (lf 2751766537) (lf 105014500835364) (lf 2751766537) (lf 2751766537)) (node (lf 8929188018558074372242) (lf 9002947957855609290808) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 8658067521) (lf 8855446040869469945872))) (node (node (node (lf 86321394720907) (lf 963862685005971496) (lf 86321394720907) (lf 86321394720907)) (node (lf 1466419) (lf 7674674271766769500168) (lf 1466419) (lf 1466419)) (lf 778327) (lf 3244397)) (node (node (lf 12282159251) (lf 1116988373153153070) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550600218) (lf 9002839851673342902292) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1957999) (lf 878297596391964716)) (node (node (lf 1564823) (lf 16912449608) (lf 1564823) (lf 1564823)) (node (lf 1026937276495052932) (lf 134148204068900) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16712130745) (lf 6346436645261274316816)) (node (node (lf 1400875) (lf 860285396771553322) (lf 1400875) (lf 1400875)) (node (lf 16443416787) (lf 9002902928456405270596) (lf 16443416787) (lf 16443416787)) (lf 3326217) (lf 9297942725255005323292))))) (node (node (node (node (node (lf 1204357) (lf 8264979100320919928860) (lf 1204357) (lf 1204357)) (node (lf 96218878664843) (lf 860290894866645042) (lf 96218878664843) (lf 96218878664843)) (node (lf 14832803989) (lf 9002956971651933814852) (lf 14832803989) (lf 14832803989)) (lf 3490077)) (node (node (lf 95118293082253) (lf 116559507521576) (lf 95118293082253) (lf 95118293082253)) (node (lf 837769598262853778) (lf 7305757404690416893960) (lf 837769598262853778) (lf 837769598262853778)) (lf 106390194929471084095471648) (lf 3375481)) (node (node (lf 10134659209) (lf 136351119769646) (lf 10134659209) (lf 10134659209)) (node (lf 138001394393259) (lf 7305793440084505690132) (lf 138001394393259) (lf 138001394393259)) (lf 16175194287) (lf 1008913530458210348)) (node (node (lf 6509830173) (lf 123159530176596) (lf 6509830173) (lf 6509830173)) (node (lf 14430036103) (lf 7674674288259443916838) (lf 14430036103) (lf 14430036103)) (lf 8389615707) (lf 8264898028930557345808))) (node (node (node (lf 4630683653) (lf 136349911810076) (lf 4630683653) (lf 4630683653)) (node (lf 4094009381) (lf 909835989198389318) (lf 4094009381) (lf 4094009381)) (node (lf 2040023) (lf 1098993765584797778) (lf 2040023) (lf 2040023)) (lf 3391803)) (node (node (lf 11745222791) (lf 8855220876281263800364) (lf 11745222791) (lf 11745222791)) (node (lf 4094107669) (lf 74774039298056) (lf 4094107669) (lf 4094107669)) (lf 1892515) (lf 3539327)) (node (node (lf 6107144219) (lf 1116992771199664182) (lf 6107144219) (lf 6107144219)) (node (lf 8389107771) (lf 828753594659684388) (lf 8389107771) (lf 8389107771)) (lf 7718199347) (lf 1008913531129298998)) (node (node (lf 1466531) (lf 860280996443275272) (lf 1466531) (lf 1466531)) (node (lf 1053962173196812426) (lf 828760194950823986) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 141304224719037) (lf 9150368766067990708240))) (node (node (node (lf 13355835527) (lf 8855211866882985787432) (lf 13355835527) (lf 13355835527)) (node (lf 96218744414351) (lf 630578721870413832) (lf 96218744414351) (lf 96218744414351)) (lf 990912328639266970) (lf 3162439)) (node (node (lf 936828446616682632) (lf 1135001672419442732) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101717107957927) (lf 846753703007846412) (lf 101717107957927) (lf 101717107957927)) (lf 16443547845) (lf 878294296783290396)) (node (node (lf 86322065875085) (lf 8855419042361449857082) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100905906333) (lf 97863514603556) (lf 139100905906333) (lf 139100905906333)) (lf 139104664576213) (lf 117660831105096)) (node (node (lf 2751782949) (lf 860280997248581652) (lf 2751782949) (lf 2751782949)) (node (lf 62127843385361) (lf 9002857885863061717048) (lf 62127843385361) (lf 62127843385361)) (lf 2056439) (lf 1080943082922901520))) (node (node (node (lf 2885787659) (lf 8264979106917989695528) (lf 2885787659) (lf 2885787659)) (node (lf 7583686673) (lf 1098953083654012936) (lf 7583686673) (lf 7583686673)) (lf 123709890977949) (lf 3473761)) (node (node (lf 14295408787) (lf 95662343979054) (lf 14295408787) (lf 14295408787)) (node (lf 8120705081) (lf 1098959680723779604) (lf 8120705081) (lf 8120705081)) (lf 108807456308923179341512744) (lf 107213658521640)) (node (node (lf 8117414157133615890572) (lf 1135024762163740736) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 581699) (lf 107759119400996) (lf 581699) (lf 581699)) (lf 16577650871) (lf 1008926176385433690)) (node (node (lf 3825541129) (lf 107764957872164) (lf 3825541129) (lf 3825541129)) (node (lf 64327672045651) (lf 8117450201319434911804) (lf 64327672045651) (lf 64327672045651)) (lf 8657969217) (lf 92369446043676)))) (node (node (node (node (lf 1204359) (lf 10469507100) (lf 1204359) (lf 1204359)) (node (lf 6862972516324592599178) (lf 105015306682418) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 9003002017000365523092) (lf 1098986069003403332) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3227941)) (node (node (lf 774698310208405636) (lf 138549740404776) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8929061901273685835922) (lf 7305793433487435923464) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 17248821457) (lf 3539321)) (node (node (lf 1515671) (lf 8855419035764380090414) (lf 1515671) (lf 1515671)) (node (lf 7010609527555859234970) (lf 9002893894868871446548) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1958063) (lf 1135001675037114412)) (node (node (lf 1319069) (lf 123159932829786) (lf 1319069) (lf 1319069)) (node (lf 57729259987013) (lf 6789203553321033809962) (lf 57729259987013) (lf 57729259987013)) (lf 16980599019) (lf 774698305040252944))) (node (node (node (lf 13221568645) (lf 9298167905236374257692) (lf 13221568645) (lf 13221568645)) (node (lf 7315365933) (lf 1098987173548294214) (lf 7315365933) (lf 7315365933)) (lf 2040033) (lf 3350935)) (node (node (lf 1140957193) (lf 9150404810258172526636) (lf 1140957193) (lf 1140957193)) (node (lf 7852204053) (lf 891789696731217932) (lf 7852204053) (lf 7852204053)) (lf 1990819) (lf 878296495001272336)) (node (node (lf 12550643867) (lf 8265096208204882935862) (lf 12550643867) (lf 12550643867)) (node (lf 4362575901) (lf 846770192460890148) (lf 4362575901) (lf 4362575901)) (lf 16443662515) (lf 12483584058)) (node (node (lf 88859811084653856798556166) (lf 909832137216704520) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040730823) (lf 846774593728774194) (lf 16040730823) (lf 16040730823)) (lf 1153060609606975676) (lf 837748699823554576))) (node (node (node (lf 7305658333200028598407) (lf 783718698971414568) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071961176664260774) (lf 7305577260705321746440) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1810525) (lf 3424585)) (node (node (lf 10134659219) (lf 138550008840236) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 891789699013197836) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7047274535) (lf 107212853280796)) (node (node (lf 121508719730843) (lf 136347495497792) (lf 121508719730843) (lf 121508719730843)) (node (lf 1135011022429847708) (lf 101162317971492) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 9298276040563618513108) (lf 14228676692)) (node (node (lf 3825541159) (lf 882810540257738772) (lf 3825541159) (lf 3825541159)) (node (lf 16174948497) (lf 882806689014251576) (lf 16174948497) (lf 16174948497)) (lf 2023615) (lf 123154966773776))) (node (node (node (lf 13624254603) (lf 954855485616947240) (lf 13624254603) (lf 13624254603)) (node (lf 4362444817) (lf 7305676339897124077576) (lf 4362444817) (lf 4362444817)) (lf 139103322218653) (lf 3162467)) (node (node (lf 954848892909928580) (lf 981880382318706734) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136901614297257) (lf 7674647256766074994708) (lf 136901614297257) (lf 136901614297257)) (lf 16040943787) (lf 1008898686447255592)) (node (node (lf 1319063) (lf 1117015860944044096) (lf 1319063) (lf 1319063)) (node (lf 1728707) (lf 108858899480612) (lf 1728707) (lf 1728707)) (lf 13872528070710259515496) (lf 1135030264486920288)) (node (node (lf 101716168335497) (lf 120959097602084) (lf 101716168335497) (lf 101716168335497)) (node (lf 64327135158293) (lf 990895279094595644) (lf 64327135158293) (lf 64327135158293)) (lf 17249050849) (lf 774704902646890524)))) (node (node (node (node (lf 1335435) (lf 1116978477548437532) (lf 1335435) (lf 1335435)) (node (lf 8633913991695749628042) (lf 105015709335608) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14430134471) (lf 990900776652734534) (lf 14430134471) (lf 14430134471)) (lf 3162411)) (node (node (lf 1171471) (lf 8855446054063609479208) (lf 1171471) (lf 1171471)) (node (lf 7852204083) (lf 882780301003620360) (lf 7852204083) (lf 7852204083)) (lf 1892581) (lf 3391869)) (node (node (lf 1515669) (lf 9298239972726016966702) (lf 1515669) (lf 1515669)) (node (lf 9224227823600260169882) (lf 936830093333495828) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7584161873) (lf 11678277678)) (node (node (lf 1843361) (lf 136355548954736) (lf 1843361) (lf 1843361)) (node (lf 57729259986953) (lf 9002857878166480322602) (lf 57729259986953) (lf 57729259986953)) (lf 2072701) (lf 6715398548333900709904))) (node (node (node (lf 1105927) (lf 6862963506918730334248) (lf 1105927) (lf 1105927)) (node (lf 103365704237196) (lf 12818677864) (lf 103365704237196) (lf 103365704237196)) (lf 104576584825608357357961242) (lf 3506497)) (node (node (lf 79724190736521) (lf 954857684640202796) (lf 79724190736521) (lf 79724190736521)) (node (lf 7852040213) (lf 6789149493632830849036) (lf 7852040213) (lf 7852040213)) (lf 7047258181) (lf 107212047974416)) (node (node (lf 12550627467) (lf 1080966172667019322) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311901) (lf 93465468026916) (lf 68723839311901) (lf 68723839311901)) (lf 16846315699) (lf 1135014320964337722)) (node (node (lf 100616656707719) (lf 860268902083624972) (lf 100616656707719) (lf 100616656707719)) (node (lf 130855844004038) (lf 9002947954557074407474) (lf 130855844004038) (lf 130855844004038)) (lf 1153060609204125884) (lf 954842291477413904))) (node (node (node (lf 9740205152082650513412) (lf 8855220874082240544808) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4362461229) (lf 765686706262540296) (lf 4362461229) (lf 4362461229)) (lf 68725718605909) (lf 3359067)) (node (node (lf 12013723795) (lf 819750793988456494) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 828743699055018004) (lf 1515577) (lf 1515577)) (lf 15503777959) (lf 1080971123422527516)) (node (node (lf 103914386137229) (lf 14630469696) (lf 103914386137229) (lf 103914386137229)) (node (lf 516151) (lf 936852081955274788) (lf 516151) (lf 516151)) (lf 1135041812513980628) (lf 16107462768)) (node (node (lf 57728185999399) (lf 105013293416468) (lf 57728185999399) (lf 57728185999399)) (node (lf 120410819158163) (lf 891813888269008952) (lf 120410819158163) (lf 120410819158163)) (lf 8658067577) (lf 8265096187314162008080))) (node (node (node (lf 13624500363) (lf 1116985074618204200) (lf 13624500363) (lf 13624500363)) (node (lf 7583834153) (lf 6936804508817045258248) (lf 7583834153) (lf 7583834153)) (lf 1135030266232471708) (lf 3342691)) (node (node (lf 1237127) (lf 1135002771931004974) (lf 1237127) (lf 1237127)) (node (lf 33539064487979) (lf 7231952420594004721684) (lf 33539064487979) (lf 33539064487979)) (lf 110016824881924623630630956) (lf 1116985077504344104)) (node (node (lf 1269903) (lf 1135043453861691456) (lf 1269903) (lf 1269903)) (node (lf 125358554259650) (lf 1098992666072973348) (lf 125358554259650) (lf 125358554259650)) (lf 13872528070710259417144) (lf 702640711002193936)) (node (node (lf 101166412513416) (lf 860285396503117862) (lf 101166412513416) (lf 101166412513416)) (node (lf 64327135043605) (lf 8117459212916736180292) (lf 64327135043605) (lf 64327135043605)) (lf 3187075) (lf 95667980976156)))) (node (node (node (node (lf 2483101701) (lf 116558702215196) (lf 2483101701) (lf 2483101701)) (node (lf 3020251149) (lf 891820491177246788) (lf 3020251149) (lf 3020251149)) (node (lf 15101255893) (lf 945870277937086544) (lf 15101255893) (lf 15101255893)) (lf 3408183)) (node (node (lf 11745239183) (lf 9298275998224501112872) (lf 11745239183) (lf 11745239183)) (node (lf 3422855189) (lf 936823496263729160) (lf 3422855189) (lf 3422855189)) (lf 1876131) (lf 3359103)) (node (node (lf 1515657) (lf 954863182198341686) (lf 1515657) (lf 1515657)) (node (lf 35738222026781) (lf 9002956945263654748180) (lf 35738222026781) (lf 35738222026781)) (lf 140753663541456) (lf 1080971124630487086)) (node (node (lf 352291) (lf 9150666041026793046100) (lf 352291) (lf 352291)) (node (lf 57729796874249) (lf 891806191956049962) (lf 57729796874249) (lf 57729796874249)) (lf 139105067245789) (lf 7822203192758487072784))) (node (node (node (lf 10134560903) (lf 7822194198753371848744) (lf 10134560903) (lf 10134560903)) (node (lf 12617883788) (lf 6789032397843495747592) (lf 12617883788) (lf 12617883788)) (lf 138003407855819) (lf 3195205)) (node (node (lf 114908697043081) (lf 954857684640268332) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339772796967) (lf 7231952416195958210572) (lf 31339772796967) (lf 31339772796967)) (lf 7315693605) (lf 1008913528579162128)) (node (node (lf 51131384602653) (lf 123157785346106) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570745373) (lf 846774590507466788) (lf 68723570745373) (lf 68723570745373)) (lf 8389599349) (lf 131952334995520)) (node (node (lf 8486285992611741450374) (lf 891817738975625228) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 130855441318030) (lf 7748479288848530505784) (lf 130855441318030) (lf 130855441318030)) (lf 2105595) (lf 1080943082922835984))) (node (node (node (lf 9731907717) (lf 8264961092519480180776) (lf 9731907717) (lf 9731907717)) (node (lf 3154452497) (lf 882780298319003656) (lf 3154452497) (lf 3154452497)) (lf 53332555767837) (lf 3318163)) (node (node (lf 14161436819) (lf 9150404811357684154414) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558569) (lf 936830091722522644) (lf 35737953558569) (lf 35737953558569)) (lf 66528037642281) (lf 878297596123529256)) (node (node (lf 8117288054694580748428) (lf 16912449600) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564847) (lf 1098981670956531748) (lf 1564847) (lf 1564847)) (lf 7986667575) (lf 1080980471888609364)) (node (node (lf 7046766629) (lf 105014769303588) (lf 7046766629) (lf 7046766629)) (node (lf 8929206032956583854226) (lf 945857083797553208) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 8658034801) (lf 9150666003643397701648))) (node (node (node (lf 95117487743115) (lf 1008898681950765096) (lf 95117487743115) (lf 95117487743115)) (node (lf 3959873587) (lf 7748461248061741924360) (lf 3959873587) (lf 3959873587)) (lf 1843297) (lf 3309933)) (node (node (lf 14429642899) (lf 116559910174766) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124557991190806554) (lf 8117414150532183326740) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 7584210991) (lf 837764099630121004)) (node (node (lf 1564815) (lf 1008922871206674504) (lf 1564815) (lf 1564815)) (node (lf 1630279) (lf 134148204101668) (lf 1630279) (lf 1630279)) (lf 17249018101) (lf 6420223621556246741008)) (node (node (lf 32438747504683) (lf 860288695306485802) (lf 32438747504683) (lf 32438747504683)) (node (lf 14295916693) (lf 936856481612562500) (lf 14295916693) (lf 14295916693)) (lf 3178765) (lf 819740898383806492))))) (node (node (node (node (node (lf 1335429) (lf 8855274910680699322396) (lf 1335429) (lf 1335429)) (node (lf 129204361732267) (lf 882810542271004722) (lf 129204361732267) (lf 129204361732267)) (node (lf 16443416773) (lf 990899677141106756) (lf 16443416773) (lf 16443416773)) (lf 3522845)) (node (node (lf 95118293049477) (lf 123156577386536) (lf 95118293049477) (lf 95118293049477)) (node (lf 1089973376620322978) (lf 8117414143935113560072) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 12987084341976450596896) (lf 3424633)) (node (node (lf 1237141) (lf 138550143057966) (lf 1237141) (lf 1237141)) (node (lf 102816351084699) (lf 7748515297854340235284) (lf 102816351084699) (lf 102816351084699)) (lf 1958123) (lf 1080958479508570156)) (node (node (lf 4362346513) (lf 136353669906516) (lf 4362346513) (lf 4362346513)) (node (lf 15503777927) (lf 828753597881057318) (lf 15503777927) (lf 15503777927)) (lf 8389615675) (lf 8855193839290336739344))) (node (node (node (lf 4630814725) (lf 138548935098396) (lf 4630814725) (lf 4630814725)) (node (lf 3020201997) (lf 945864786217418822) (lf 3020201997) (lf 3020201997)) (node (lf 16711950549) (lf 1098999263142936668) (lf 16711950549) (lf 16711950549)) (lf 3440955)) (node (node (lf 1171591) (lf 819749694476828716) (lf 1171591) (lf 1171591)) (node (lf 7852236857) (lf 765688905285795852) (lf 7852236857) (lf 7852236857)) (lf 1990891) (lf 878287698908119056)) (node (node (lf 6107389979) (lf 123157516910646) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860077) (lf 846767993437601828) (lf 68723570860077) (lf 68723570860077)) (lf 16577896691) (lf 1116999922186387510)) (node (node (lf 3020234789) (lf 860285394489851912) (lf 3020234789) (lf 3020234789)) (node (lf 14027415751) (lf 9002839868166017318962) (lf 14027415751) (lf 14027415751)) (lf 141304224522429) (lf 819734301314039824))) (node (node (node (lf 11208417415) (lf 9150359772062875484200) (lf 11208417415) (lf 11208417415)) (node (lf 131403384971431) (lf 666607514057605128) (lf 131403384971431) (lf 131403384971431)) (lf 1126020867820241050) (lf 3211591)) (node (node (lf 936836693155233932) (lf 123156845821996) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 135802102669479) (lf 7305793435686459179020) (lf 135802102669479) (lf 135802102669479)) (lf 16376438980) (lf 774708756574732316)) (node (node (lf 103914386186389) (lf 589888) (lf 103914386186389) (lf 103914386186389)) (node (lf 103916332482716) (lf 1098976173398310948) (lf 103916332482716) (lf 103916332482716)) (lf 139104933028069) (lf 119859854393416)) (node (node (lf 31338833174565) (lf 860285395295158292) (lf 31338833174565) (lf 31338833174565)) (node (lf 62128917192721) (lf 7305793459875714990136) (lf 62128917192721) (lf 62128917192721)) (lf 2056431) (lf 116557896908816))) (node (node (node (lf 9597722763) (lf 8855274917277769089064) (lf 9597722763) (lf 9597722763)) (node (lf 4362444841) (lf 6789149491433807593480) (lf 4362444841) (lf 4362444841)) (lf 139103053766869) (lf 3490145)) (node (node (lf 10537312389) (lf 11677466670) (lf 10537312389) (lf 10537312389)) (node (lf 8120639529) (lf 6936777493816350752788) (lf 8120639529) (lf 8120639529)) (lf 7315742795) (lf 92369916067880)) (node (node (lf 270359) (lf 1080983764853276736) (lf 270359) (lf 270359)) (node (lf 1614019) (lf 107759387836452) (lf 1614019) (lf 1614019)) (lf 9150697582724241866934) (lf 1080983770423492698)) (node (node (lf 7046897705) (lf 108864469516324) (lf 7046897705) (lf 7046897705)) (node (lf 51132995624981) (lf 882808888037507132) (lf 51132995624981) (lf 51132995624981)) (lf 8657838145) (lf 8264898035527627112476)))) (node (node (node (node (lf 1335431) (lf 963856087936139292) (lf 1335431) (lf 1335431)) (node (lf 8633913991695816810658) (lf 105015306715186) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1761367) (lf 936857581124190278) (lf 1761367) (lf 1761367)) (lf 3309861)) (node (node (lf 774704907479523466) (lf 8855392010868080934952) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 4094107699) (lf 7674728314962298044424) (lf 4094107699) (lf 4094107699)) (lf 15101206689) (lf 3187075)) (node (node (lf 10805747849) (lf 8855446057362144362542) (lf 10805747849) (lf 10805747849)) (node (lf 9224227824150620029098) (lf 8117459186528457113620) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1974385) (lf 878304193596047406)) (node (node (lf 10805813393) (lf 131956428636256) (lf 10805813393) (lf 10805813393)) (node (lf 40136939708425) (lf 6936777505910978658346) (lf 40136939708425) (lf 40136939708425)) (lf 16980599003) (lf 94567664025616))) (node (node (node (lf 10000375941) (lf 9150666010240467468316) (lf 10000375941) (lf 10000375941)) (node (lf 7315234829) (lf 114362027933776) (lf 7315234829) (lf 7315234829)) (lf 136354475983060) (lf 3375425)) (node (node (lf 44531361882121) (lf 102266124582956) (lf 44531361882121) (lf 44531361882121)) (node (lf 4093943829) (lf 936825693676011532) (lf 4093943829) (lf 4093943829)) (lf 8929278100447367282850) (lf 878297594512916496)) (node (node (lf 14698127515) (lf 8265105215404137693238) (lf 14698127515) (lf 14698127515)) (node (lf 8389140541) (lf 882798990016725028) (lf 8389140541) (lf 8389140541)) (lf 16577880275) (lf 13087752250)) (node (node (lf 100617059377319) (lf 105012488110088) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027382927) (lf 9002857882564526833714) (lf 14027382927) (lf 14027382927)) (lf 9445872513900345000124) (lf 102264245534736))) (node (node (node (lf 1122313) (lf 95668786282536) (lf 1122313) (lf 1122313)) (node (lf 1071961176664260750) (lf 666607518621007880) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 53332555817045) (lf 3457353)) (node (node (lf 10403094675) (lf 8265096202707324796972) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 891789699281633292) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16040911015) (lf 13087506460)) (node (node (lf 88521223348365) (lf 138546787188800) (lf 88521223348365) (lf 88521223348365)) (node (lf 138551150084252) (lf 1098979471933243428) (lf 138551150084252) (lf 138551150084252)) (lf 1135043461982863588) (lf 14362894422)) (node (node (lf 2751782921) (lf 891817739512496148) (lf 2751782921) (lf 2751782921)) (node (lf 131956429430928) (lf 9002893914660080746552) (lf 131956429430928) (lf 131956429430928)) (lf 1958079) (lf 131951059927056))) (node (node (node (lf 11476787339) (lf 963862685005905960) (lf 11476787339) (lf 11476787339)) (node (lf 7583834157) (lf 765686710423339016) (lf 7583834157) (lf 7583834157)) (lf 139103053717661) (lf 3195235)) (node (node (lf 3691175943) (lf 1008901980485582894) (lf 3691175943) (lf 3691175943)) (node (lf 16711622839) (lf 801722104512135188) (lf 16711622839) (lf 16711622839)) (lf 16846250187) (lf 1008913530189774888)) (node (node (lf 1319055) (lf 1135030259721961536) (lf 1319055) (lf 1319055)) (node (lf 11953940559313576148996) (lf 1098987168514752548) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 113643749955258445950943288) (lf 1117024662070427760)) (node (node (lf 101166412513416) (lf 12818645028) (lf 101166412513416) (lf 101166412513416)) (node (lf 64327672045637) (lf 103361341620284) (lf 64327672045637) (lf 64327672045637)) (lf 17249018097) (lf 94568469331996)))) (node (node (node (node (lf 1597579) (lf 1134992876326354972) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 105015709368376) (lf 1417261) (lf 1417261)) (node (lf 16577650899) (lf 9003002008747719229510) (lf 16577650899) (lf 16577650899)) (lf 3309867)) (node (node (lf 3154255887) (lf 9150593959243499175976) (lf 3154255887) (lf 3154255887)) (node (lf 4094058533) (lf 7674737322161552801800) (lf 4094058533) (lf 4094058533)) (lf 1925349) (lf 3416479)) (node (node (lf 12416458889) (lf 102266795671606) (lf 12416458889) (lf 12416458889)) (node (lf 1548349) (lf 9002947938064399990804) (lf 1548349) (lf 1548349)) (lf 111225898279995991999184976) (lf 13087653934)) (node (node (lf 15100813457) (lf 138554572243056) (lf 15100813457) (lf 15100813457)) (node (lf 57729796874309) (lf 7305793452179133595690) (lf 57729796874309) (lf 57729796874309)) (lf 68727329366077) (lf 783705504295010320))) (node (node (node (lf 2617319431) (lf 774711499179786280) (lf 2617319431) (lf 2617319431)) (node (lf 12617883818) (lf 134153237332072) (lf 12617883818) (lf 12617883818)) (lf 121510733439131) (lf 3522881)) (node (node (lf 114908697059469) (lf 1080958476085624876) (lf 114908697059469) (lf 114908697059469)) (node (lf 11363716799950966112292) (lf 6936741460621285212172) (lf 11363716799950966112292) (lf 11363716799950966112292)) (lf 7047258149) (lf 13087408144)) (node (node (lf 14698111115) (lf 1135009369000771642) (lf 14698111115) (lf 14698111115)) (node (lf 4094009373) (lf 93465736462372) (lf 4094009373) (lf 4094009373)) (lf 16309182643) (lf 1335360)) (node (node (lf 100617059360903) (lf 105012755988492) (lf 100617059360903) (lf 100617059360903)) (node (lf 114362766901390) (lf 1098976173398753330) (lf 114362766901390) (lf 114362766901390)) (lf 1056887) (lf 963849490866372624))) (node (node (node (lf 9740205152083120300038) (lf 819747495453573160) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3154485265) (lf 801715503818375176) (lf 3154485265) (lf 3154485265)) (lf 51133398294557) (lf 3391835)) (node (node (lf 14161207443) (lf 100067235512366) (lf 14161207443) (lf 14161207443)) (node (lf 4362543159) (lf 846758097832935444) (lf 4362543159) (lf 4362543159)) (lf 66528037642343) (lf 1135014318951071772)) (node (node (lf 121506572181645) (lf 15033172032) (lf 121506572181645) (lf 121506572181645)) (node (lf 516143) (lf 990895278289027108) (lf 516143) (lf 516143)) (lf 1135043461982748884) (lf 16107724912)) (node (node (lf 57727112241161) (lf 105013293449236) (lf 57727112241161) (lf 57727112241161)) (node (lf 133605092909203) (lf 9002902921859335503928) (lf 133605092909203) (lf 133605092909203)) (lf 8658067569) (lf 8855391997673941401616))) (node (node (node (lf 1155085) (lf 1134999473396121640) (lf 1155085) (lf 1155085)) (node (lf 7583637521) (lf 7231952413996934955016) (lf 7583637521) (lf 7583637521)) (lf 794719) (lf 3211625)) (node (node (lf 1499287) (lf 11677532206) (lf 1499287) (lf 1499287)) (node (lf 94902964506261946789871642) (lf 7305739396888977145876) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 13429734148749317144620) (lf 1116999921246863400)) (node (node (lf 1564827) (lf 16107044936) (lf 1564827) (lf 1564827)) (node (lf 116561454579844) (lf 990907372917112868) (lf 116561454579844) (lf 116561454579844)) (lf 13872528070710125199416) (lf 85771570872336)) (node (node (lf 101166412513416) (lf 860288695038050342) (lf 101166412513416) (lf 101166412513416)) (node (lf 14832804051) (lf 891820485338775620) (lf 14832804051) (lf 14832804051)) (lf 3219847) (lf 8855220867485170778140)))) (node (node (node (node (lf 4630585349) (lf 119857237147676) (lf 4630585349) (lf 4630585349)) (node (lf 7315234859) (lf 107764958167108) (lf 7315234859) (lf 7315234859)) (node (lf 1761493) (lf 1098992666073170000) (lf 1761493) (lf 1761493)) (lf 3424567)) (node (node (lf 1187983) (lf 783720897457799212) (lf 1187983) (lf 1187983)) (node (lf 7852154917) (lf 8117513223126915891208) (lf 7852154917) (lf 7852154917)) (lf 1925351) (lf 3383707)) (node (node (lf 828750302433935496) (lf 1008906378532094006) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 68723839311931) (lf 990873288862040084) (lf 68723839311931) (lf 68723839311931)) (lf 140753663541456) (lf 1116999921649516590)) (node (node (lf 417827) (lf 9150666047623862812768) (lf 417827) (lf 417827)) (node (lf 12101532530700077023240) (lf 936842188229836842) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 139105067245757) (lf 7895990169053459496976))) (node (node (node (lf 11208302727) (lf 7895981175048344272936) (lf 11208302727) (lf 11208302727)) (node (lf 1433647) (lf 7231754255613330292744) (lf 1433647) (lf 1433647)) (lf 120410684874907) (lf 3227973)) (node (node (lf 114909770817677) (lf 1008900880974020652) (lf 114909770817677) (lf 114909770817677)) (node (lf 93696104730989123407855654) (lf 7674674273965792755724) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 7852564549) (lf 1080953530431176720)) (node (node (lf 85835946946058649289785356) (lf 131953878499386) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 103916399599773) (lf 882803388063301668) (lf 103916399599773) (lf 103916399599773)) (lf 8121131093) (lf 131954482479168)) (node (node (lf 8486322021408760414342) (lf 105012756545548) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1712209) (lf 8117414170323392626744) (lf 1712209) (lf 1712209)) (lf 2105591) (lf 1116971880478670864))) (node (node (node (lf 11342520453) (lf 9150404808059149271080) (lf 11342520453) (lf 11342520453)) (node (lf 7583686697) (lf 891787497707962376) (lf 7583686697) (lf 7583686697)) (lf 68725987057693) (lf 3375457)) (node (node (lf 7748434236364146507923) (lf 837765192497971246) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023607) (lf 945837291111481364) (lf 66524816023607) (lf 66524816023607)) (lf 62129453998121) (lf 819747502097350696)) (node (node (lf 8117414157133615939732) (lf 1080980466318344256) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4362575929) (lf 891820483057057828) (lf 4362575929) (lf 4362575929)) (lf 16712130743) (lf 1008923977362178134)) (node (node (lf 31338833158153) (lf 105015306240036) (lf 31338833158153) (lf 31338833158153)) (node (lf 8929206034056095482002) (lf 1098979471933636664) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 8658034785) (lf 6346436651858344083484))) (node (node (node (lf 95118293049483) (lf 1080956277062434856) (lf 95118293049483) (lf 95118293049483)) (node (lf 7717969971) (lf 828737105206640648) (lf 7717969971) (lf 7717969971)) (lf 12987084341976450695248) (lf 3441009)) (node (node (lf 12282159239) (lf 117659421818926) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648939) (lf 846758100785922068) (lf 103916399648939) (lf 103916399648939)) (lf 16175194347) (lf 94568939257900)) (node (node (lf 855771900466610318) (lf 1080980466318344264) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 12027736542807803314182) (lf 6789203551122010554406) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16712114361) (lf 756683906530738192)) (node (node (lf 90068884532267570048622626) (lf 990896932791222314) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 134704470319253) (lf 9002947964452679057476) (lf 134704470319253) (lf 134704470319253)) (lf 3293453) (lf 100066027552796))))))
set_option maxRecDepth 524288 in
private def p18363 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14346214c658d1e198201ec03b007a05fa629c5030775313e282824c989b18ac3354c2b81ba14dc14545b5805e16d2124c35d04911a960178c4c8d07002c341463f86c618fa127c1a1049d10462ac84108d470d6c63d44838bbe120a34fc26719391a5e23c8c948c2b007c30a46958b1a314a344c35d18fd1a0613b8c6686a30d44636467786c631c2334c36318c9032e1b580ca8cbb0d9433b4659896e313a0ffc19d03fd121623b848487030d941c042c386aa0b0a0d6c19b03590afe1aa82be8c730d44615436186a20d821b7c36306dd0dce1b1837286ff0d941bf46378c7218da315c6390c55188631c86208c0b19a4302462d8cd21962308c62d0c2117ee31685fa8bff19742ff464f8d02193a30cc6890c31194e34486528c9b1a24326468f8d2e1a5232bc6970cad189634b86248ce31a7c33846558d3e1952311c69f0c45186e34f861a8cdb1a3c33645bb8d4a16ea350c6a10b751a7635185ba8ce31a742dd44938ce2124a337c66f092519b633684928ceb19d424946738ce6124a301c18508ee121433086970c06048c0a086950b0e166c32f869f0c460a8417c42fd86a60bf217bc35305ed0be61a982f885f70d4c17d443588f210d2209c47b082532c623b848288ff11dc23f448188ee120264fc18b193d2d861ac8b60990706846414ae186b22b82642c36d190931ae0c48c6a98b70dac62d4a3b86c628ea62ac35318a914861ae8520995f00c461e4ba388d62e8a61fc033187d09361ae824c841b068c106421183460842107c1a3041d0dde1b3837686eb0d9c1ba42cd86b60b32168c35b05a10b4e1ad82d2862b0d6418a430f86b20c3a186c359061906fe0d081be837706840dd41c183420702109c1a304250a160d282848513069414443df86da0f7a1ecc36d07b106e60d081b887130da41c442cb86b60b2a167c35b059d155e0508556851b06941464287834a0a1a145c1a5051508560d18214874b0dac1d243dd86da0f72650c2ef194131de0d18c7682cb06940b24c4b86b6312a656c0c9008606f2127c1b9037e133c1274147828e05fa30fc6890c3d32ae28285189953064c0644ca7825a056a124c5d1049205fa652c0a50142006a1b8c36306e1328e2518011037932861ad855f01ee0b3a64fc4770bce120a64ec26904d61ef264dc35d013a148264cc3ed1801300e1fa83ed1805194609b809902fd10462ef847b192a0f4432a86570d3e1a5c32f86510906059c2084c978bbe117464781850cd60504303c6390c0d3256093858907a210d25b1c193023d2d862c8830e95bf2b7c5b08ad907ce2d8a243c477090d140628084ff095d324e1ad80f70595324633186878d121a1a647c477030a11742414c8d964230241f58c22991716fc2e285aa86230d641884c8982d605cc08f4c87831a05cc0af4c8581a60f72641c03f037d320626984cf0ba131fe101830e96ef063408f48f384ca23ca570c59106212b7e5bb8adf07c62b825bbc3f107d62dda63ec95b104a0c744a04c538bd6314a1edc36d07b531ee07b82d086270d641894c7986b216441894161825a058263bc4f300ea084a63ac5d50a7a166a639c18f010a031a128c35d04a108060ce8065040118561cd84b506e117f630a85fc98e312ec1b946418cba1902551c5a90806154254fca9f15460fa4548485f89aa217a637c0e1028131b62ed836098d711dc2f183c7090916d6042807f0b6a010c00d4c69832e024a065c205040e0e92062c0cb02de0312633c25f04ea1e5a160c355058117e62fc863c98cb007c1b74c399872318e00d812902fd318634b860298bf16342c584ae81270274064408f811e000c04941bd834206f242fc1a110bd31762c7846b0b6131160548c4498b701b41d24c598c6a199e334866698af00bc066801a98ab162409382f898a713fc2e841658a6e0374144416382c605ac0b246918c1617e634885f88a3b141428e4c518b221742627c1dd04320662626c089028a053c0bf4683807a00ec0008c4d060605fa31fc36f09f218fc33dc6830cf531360a880bb0111312e2b28103059d31260cc84df09ed0de600b800306f1311e087810502fd28ee25f802507ea0dca290c50504a1146e28d8229044e291228dca3b045e298a067c51b0b821482066c0cf019a05fa622c50d0771310e1ae824e985f14341de45b5828a053c03f817f019a30ba2d9c5b30b7a16d2617c1a10116006c0a2814f185d1916619817e8beb17d432246158d1e1852620c0f902fd19de265837e8bef17dc33b46478bee191a61fc36708120dda125c35d04950dee1b3837a8c271a3c3094c3d86ce0de21fec0d307fa03b261dc6650c031a043004c3981fa040400d4c3781fe03ec00d4c3381ea03cc00d4ba38b1e248e097844690bf012c0df45578b861704102824e8aa3155c24c855085b30b6417282d705c6217a16ccba312460b6443a4ba385b60b9c42b4ab98452089c10c8ab8835305bc0ba8160833306640d44b3b96762e8c6198b5d05222eba59dcb3b054e0a3c1518b46986b1d441e8874e98670a541558b3c8d671b0439f86b304ca1c42360cc350e3a09843604ba798661ce25d1cba316772e9c14d82b116752e9e5a78297174d2e8e5a48ba3053e2f1261ac26304f21aba619c71704c61d5a618c043185f011c0bf47a584c609e43d24c2d805e03b2615c18b06c1) (ReplayFast.packedGroup 6 0xbd450342319aba0d641ad838d033f282417a8a2c80f30d641ad8a3705ea283200ec01d143e27bc03c89af1aba28a41c789ef004e28d40ed82290332183c320866880f3009c51a85cf0b8635240e185190452066430785ff0c8219dc1b78d5d14520e2c5178079091228cc1f8811313a901e62e7817d079e0ef405580bd1a5e26fc500806580ca01e200ec01d0462067c4d48d4903da0a44509419f833e26c46a481ed0522285a0cfc27f050234bc0cf84e9134a35240f6829113f9067e13f8281033e148c29284928503009c1408d5d135a28941148d49071a070c4d94493804e357427181c31a92124c4d585f5071a18ec1b744e39a5e009c6ae84e3135626941c682210332183c320836e89c7009c1408d5d06b60d7401f81c1092a08a40cc860d0c1619ec2fb851109ca138c27a838d0ad216545168a2707f615320cfc02706c60a040cf866f0cea191c3088493038613261148198892735741ad835d0372352401a89ab071a197213fc02706c60a040cf84e7045209fc339867509261904308867b18920dba140cd5d06b60d7426484cb038200fc4d5427f86b20d6c140827f122d08c600e8d5d0b9e170c1ae89e51346279c4f8838d1a92132c0e185190a22139433c867b046227a427389591206095427b42319a5e2774274821f09ed00766ae835b06ba00740e181e3037227944f38035073619742fa863b0cd100766ae8359003a28744f38a2b004e0e6c1b786430c22066414e8297042e08c44e78a1b13ee26f200ec01d13ca0d9600f836486eb007c348401d872a00e400e83751442185430485f50cb918561ac8199053a0a5c10b89cd14320d1c11881551375015602a86148d230e5401c86909a5f0d641ae8a3189e601d410a49b3833212c630585f70a2213921bac02706cb0e6c01c828d8cd2015632185fb00a906764e18d5d06ea12c4262835d06b612540dd81c3038200fc1ac849700161264006828d136600041bb8365033a279c504829f14590d964f78a3708120ad44ea419d86b20d7410a819d13ba280c14f89fa833b06744f989df08120a844e0419d833a132c1b2801d1ace284451c83f909d2088451881990a4a34ba6b3c29f08120ad44e349b39366268c14f89a69acb09e413288e691fb23f413089509ac71ecc3cd82630f9d0dd64e18d5d0b9e05f41ad835d187a0dd40008003088e070424f83a507791a4634880549ac308344fd4d5f841e27ea223c5c902ee0fe420084469abb0d6c1ae8d5b89aa012c0e04d598016022a6abc2370121355602083889aa713141ba4d5186b20d6c06e8537051927e61e680c893b70d641ae8d509387270c4ed49f782aa0d1a4fac17b02e2047a17ac52d050d080617a84e90401270e4fc89f5053a270c14889f69aa301ac1064381872a132c01c838093f30d641ad82871a2214b44e182b513f1352e6a582f29a9f00b461e4d4d8a5632126a5c5c30b9a04542c149f7822a27da6a4c35b06ba351e01f81b898a70f346294d45865e0d426a1c3530b0e19c2669ccd3033135060d181a104990f5e1eb841a8a6b17bc28c45318a6a14c269fc55b04fa0b6c15f4d01803632946804d3d898a32ba69dc5bf0b96146269cc4510b0a17640c28cdd06763192687c5d91a1d026604c809b003534de09581291a6b017402c801a9a67179c698c1890786121a078c55d01e20b0a350c6250d4134be30886749a5b34b40f481db169534b653f81dd14b1315e03581a318ad34ae1178229156134a65bc822715a1349e081841a9a4b15642b840d781b6035c0bf4d2389be0e7a4a2c5870b0a2512690c0010016024268fc359025a05fa68ec12d0625341628680a9077531e60788d0495c30efc0674191825a2b820b0c46d032205820d9c12d18f1032e2868c670152094406581b10366346e1c483bc9a3302940db825081cb0394075801a811300a40444d078a1a341a68bc4f10425345607d82ca9a2709f462a4d0d81e23432688c0d10509343e6588c6598ca166a686c47b06a6157413e82c11a1718842dd43df87be1032684cca504a111161b6836b0889341e05482509a0b15741604d03826605fa303c6070285180e22f86029a030814621444982ea112267fc1af049a092c2e5817905a133f61018c678152319a31ec5f70c7933ee2e485b099f305d40644cf7805a0dda67ac099018d33ce24b84a70aa533a61048ce88caf195c33046358c0a18d265dc5ed197533c60c6815a99df17ac28e4ced8b8e1a6a675c0f9083533a6141801a98f3080c63c4ce7810230e266cc12319b13396094812b003533661948cd899c716fc2e285b099c315842e845318a62174266dc12d19b5337e101869b02ea31e2326c6630c9a0e7a66ec45f0bb2121266dc2030d36171c1894cd98b0e0bea1bdc4c506f518c634786308c9f193c3324cd781ce038c00d4cd580620dda284c24b04a214241094cd38c22190a668c179023d333e0ca8490999b164c2254ccb810601f400d44138aba03c42094cc980c2331e0c980c2998b03dc167469b8406310a303c6070d35330e04f80c8812b02540bf4cc1842a08e265fc1fb047132f601f81bc997706442368490997304bc2244cb789aa0e2265ac18d01d20572659c2fb03f6310a64ec635192b199c2434c7f813a310a63dc06d012131c6085817e886b04942c283d1086931b62828c4298cf)) (q (ReplayFast.packedGroup 6 0x314a46cc03118f51a0e69681d903ce298201dc06b046600ec01f868311af142410646a1819a03b21e9c46907a51a462ad82c08cfb01ac0338c4287a70f4c491467982e605b40ae4045808a05fa33bc67707860f043e746778f9a0f144c74669836a0b4232ec3ef07ea2c7a32cc6770cb219a41ca865c8cb319dc32c8a8f07222a4a33bc6790cd219dc32e46798cb22a3233bc669073a2fca32ec65d17f919a61cc86688ceb19d41c6838b183d19d660d8397182119ce339829d056a2ed2339cb17053e2bb2337c66f053e0a74589466f95d60ad45d9466d8cda2edc15a8aee8cdb0a7c14e8b228cd30e6c1c78c0e8cbb0e741c98bf68cb3196454e838d152d19661cb838b1531195e00e81cb038e2852328c1c50039191e298828a8c87027c0bf464188a632c231fc507095d18f60398439074918ee03582128c6317042e385aa8c2f064c3288d031a691856619811e8c2704840ba8cb289031a5c32b8480828706140a146118bbe3492307c52d0521182e16282f28bff07e40df45f980d608421bac3e306e917de16282868beb0a2418a45a984c2238a2a4c93504ca237a292c55b0ce1148e29684f981a20a2a27bcc910ae913d6296828a89d31a1c2ba44e7868a16c2272c5890d42344a271c68b0d0a06ac333861b0586059c24344cb8316179c2c28451065e3514318859a898306840f844b9809632da241c47708b614ec24184b1992215c2249c5eb18a111d617582d0886718f427243fd87fa0a7c1508a4687fb292415a8a5686ff163c22143758866260a1b9c4f307490d8e1a2823c85eb046c086817e857b11c40978474852b132c1ca837e85230b14144428f8aca349a0b0c34302c106760098090804b009402a819d05220a5c1474291938e0abc502419d804a01541488025052a067402a837507c20bd4261802706e6190c30882bd138a08841b142bd853a27ec11082bc852b009402a8294833b009402a819d052b281c14e89cc84ff004c046419d84fe009402a819d052326e414e89b4833b067414889c707e20fd4505829514210a460ce83fd0522124c1f889d489270a742494291853a0a44249c9d3053e0a544ec429187de276424982911391124e26180270afe154408e859513ae268411084e9073618fa1fec375138a0fc41fa89ff052a280a0cec375033a27141ba829d13f50dd611989da833b067417ac9d7053a283a0cec4c3004e088417a819d06c7130c013801d0332072c4ea42f584420a7415ec4c3004e00741b986430c2206640e58a0c852b0d640ac85a9069509fe012805504fe2814147c29d139509fe0128055052e0abc4e341ff89d213e20cdc6370d19009602a89df004a066c4e0829913c5066e02a89e5033604544f0402580aa277c4f2819b13c226dc1ac81ff068e055401289c083ff277c4db801d06b20d7411989dd04820a3c470402584fe009433e835903fe276c1a489dd0b2a27c425d84e9043e13e20ffc617003a085c11989f113ba13a412081ff051f007411989dd04820d6c1ae827d11ad009601286410cee27c213fc28f13d60f841ac827f13da05641a585a913e60fd44e080d318590a3e1f581151381066e4db835903360a5414782bd13d60fac4e0815506950af6147829506b209fc1a5815913d90a3e14789de852b277c14a828f851e278a14ac9df057a27ac13f89ed0b520a544f9427f87e22704017827e857b0fa41f189f30b5227b213fc15507f9066e4ef819b136e270400e82bd06b20d6c1ae828f052a278c4f9815506960d1c11989dd0482235446c82e50a9223720cdc29313bd015602a827f13ca0d641ad835d050a344414380131382148c253852d042a27cc4ee89f109d20bd41b1801d033619cc26689ee85eb190451d41ad8c2606b213fc27f097e12e4510427f86b20d6c24984bb05ea28e202ac27b00aa130c260827e80ab0dd402a89d5056a12c451b44c980160232258c35906b60bd2249c27b04fd0dd61ac835b1a2101561ac835b1a22124c6a8835906b612c44e8805507d2132202ac02706c600740e58375134200dc1cd805486eb0d641ad837509930bd44ec4375823a0dd2258c493004e0074266835906b60d7415a8285050e004c29184a70a5a0854501865906c600740cd86090cda13a451c449384f60d641ad8d1104fe0ad44e6437f80720dfa1edc25704da23c21bac2ab056a27221b2c5f906e10676307864106e5014e00f83710bf2014a00ec19d003a0d9425b84b513c90d9650f84c313dd00760ce801d13850a064198261106d08c613c826511d107b625081ba833f129c2a740798a56034c1ff83da803b0074140819f00f227bc14f8a0c80f30a0429c8d5d06b607b44f389f113be0e3414a82a100f227844e089a306ca070c6a541ed850235741ad835d053e009c5048a0f071a0dd40dc81c3096213220cfc9e5053e281a03cc5390b9e170c2e68d4903da14644f085830a2215ac4c0401d803a01e41188d5d06b20d6c1ae819f04fe0a044ef8a0f004e124c24f83750372070c2588199042e08846af44b18386132c25843758926127c013835906ba002c01f8215134e27ec0f1837504420662249c02706b20d6c1ae81bb0382070c005803f134e0dd40cc821704423582140c35906b60d741438285094200340e0419f86b20d6c0cf427f86b20d6c13f423186b20d6c118827f9446) (q (ReplayFast.packedGroup 6 0x2d7a0d3c35f118100ee24e81a7134e0184286849d0076277411382190452269c24b89fb138217e406283ad138527065388ba1072a27045ce83ad173d2796183817e93c703640bf49dd919214344ee49d7865a179a30ac49d093618524e4c13902620f723c9c793114a098445b42d182060b42304c11d03e106b60d68608938f2b44565838d159d270e5688a45072a2b3a4e0c39d174126fe1e185df135126be5528c0b071e30624d3c9d5134d26a60c48487187602ca4d3c9e3116e1e4c130850d114922e60c1833506a11a3645388331089069e4e1803b034e19164e189bf11110ff61fe8a51053a29ca301c023033115ae0708c96898b089411482271589092e34f89c7108a26a43c941e78bb2180a032c50d140500ee01d89ff00c227f2029c26f04e21ed201dc9ff00a6019401d85cf0d3e229c04e89eb134e092c0f380c118e1079e34f88a7013a064c063403b80ca014c34689ff0052126c2e7869f114e02f405a80bb007613144e0824b00d619120e6c1e7039a2ca2262c497134e27944f9856b098a22e41cb89de8ad727cc2e085cb0b0626bc4eb856b139100ee014849b0b9e2d3410f8b2b134e01ac01d824b003603cc0bf49ff8d1a07e44ff43db87b609bc13887b293ef2de4531839b16cd26be4d7826704d625c24f5c9eb13ed28364ac8255120528262008376940b2dbc56d82a1168122e65028b66914322e413782710f61144e4508641071a144c1178aaa91432ab41178b6c8d3f228434f826f04e21dfa346c11d0d19281e137825911cd281610f8b2e93f7281c137825911c9229e453826f04b209ac42549df93be09bc135886893bf21fc133894a8d1b27f4029806513fe17f450282d5062e282434683ad077e125c45689bd129627ec4ef85f9045e190428d8395155928260f985fd075a281412389f112ed281e47c82551295281612c826f0a1a239a4ffc9ff140a014a4f9c9f316f1281628688a7914e21cc12a88549407012c0de4a0194a6074453049ff937e014a4fec9d500a527ee4fe894a93ab27ec4ea49fd875a27c64f889df043e2cd41ca8b3093f709c412c850d0f3527de59b821d156527ce10f8b349393087c59c40a1814227224f8ca63043e29524f5c22f043e2a9a4f4c3fd14c927965b989e5045e091c2fc8aae93cb2dcc10f8b3293ab14341ed44b18a7a12c424349cb8ab6120a125c17513aa092a20cc04908320e2245cc7c504da252a456c96b04aa243a1edc3db0f7a09543d148a784ce094c47848a193961a7c3c3468d87961a3232ecb0b0cba2c8a33fc5d50a7a15c2124c2ff05a5014e464824900a5145645388ad05ae22e2289cb7916da0e345b3405393ca07e428680528493019408e89e30a2a144c2888b7114c219fc0f983ad16d622841c78b6513ba131424c82488a2b2de428a8b730a1a0eb44ef835e8493027466480310491279e30f80f0914322c4131850d11412796286883293c7143418749df96f22734531405380c20c3a01cc03900a5277645989d984c6228a4ebcb790ad62df2327c64f090d1a360cb8cc285871a14346861b0c6e0b0c0b3836093ab0c0c0388508939f0c0c10949cd872a2db2274c36109d218ca453c2db05ca229a4e4c06b049520ce4e4826304ea20ca4e4c83704be227a4dec18b0b2d26d60bc80c293430e541cd8bf88bfb027c65445f5813a32a22f3cc9f18b218e22cbc5e7193a18e21afc8b104c62282124c5c70b8206bc12382490b5605641a38091002601a42fa4249848e171c2e085cb06920d3c096815106be0922219c2790f1d0d7e4da8314861f0c3c13282630f190c3e44f82790f15019621989bd00ca08b45ac4065886601944de40ad89ee121a032cb5900ca02b45a54201835e11d2056c35f116501965ac822d119227342cb8b59139e0194030822d139101962628b65156200845ac822d0932125c53081f3015a0c3c2fb89a1168a2cd403285fd0401273e4e6851316e22d6411689cf116607cc1878319115d27364e68b58939f02f44e4c9c90f1d165e5ac8b7b0b2e273a4e8c55b0ae9273e11685c70b8216b446649cd845a19fa4e5c26d04d221ca4e4c2791165271e4e3878d04ea1dea33fc67f1165271e13b8279106d27166488486938722cc464867f84ea20ea28bc5170aea1a1c33f49c1813a092a4dfc26f04d621aa4dec43316f126ce29e8994935f226c13788749177211442384db107110ce24b8433135e08b410f822b11762cb2219c49708662d6c115821b166e22ee035850d042110ce4d984c516ce10cc5b983ad16da0e3445d44338a2a10ca4ddc06b01190c3e24c8497092a171c18782c50512003409881c1048e0c4a4d9c9b316b526e60b58175018526de4668325115d26ce2e385c10b5a26ca4dac0d5051126ce466832f116526c605e8029011926be28888c8935b2124197883688670e5c460436f88660dba115c9ad045a08ac55949ad955208bc5ad49a7892e12544d349ab831e030a4d4c273116d269e12381bd134b002c108430f8b8e0c3c188824700e208424d0c247041d16d60d085b48cd335046804481889e1202241c5d5090519066958d288c070c943014493830a1902111c3590925080611182008ac30cfc66d443588ae10d207fc0ff0cd111d607b847487af15841eb41b3868206ca470c18519b918e62f3863887ff0ffc6a648dd813e) (ReplayFast.packedGroup 6 0x138e04f83b6886f201c49a83231025103e2ef85e112d5100e2f084e887f7026c02643a9808e22b21c0c4ed04290a560018cc082f3004c145416d82da26d20b2c319065a0cbc404413f82da05e209ec1a3047103c64bb826311ed015e12981931526021402b85cb027e03c409e413f85d603dc662811f01a230b209ec2531526015c28180850326259414a82d5027e0594211813d12b505961298a9300ae020c1bb850314ae256c0b2865911f6098c4c0416580ae0f2c217413f875225942e582531526108c52b841b081e015c5478193010a259414a8165022a01dc05581c30b9e171c2e0817f01ae0484524803507021544295855307ba10dc384813e8753015c50d842e852b047c0fb88ad001a30b209ec13d065a20c209ec7f904c620ba02bc19300ae03c61df85fa80af07e427182d50852140c1298a93010a17042e3809f19520ea402b80f10a720fec20185b1088624442ae40f185aa094c04285c70b8216b4488895a80af094c549809f19520ea452b84e305d60b5420f84290a0602142e085c709f6015c1fd84030b62110c09e85390ff603c40d581f2827b17042e385b11a7a14e427d829503e606ac078813d10220cec4b7413d8bbe203c528855909b629c428b80ad0b3204f440b405794ae04342e781930c86141c271811504a62a4c03e80ab038608dc5248215006a0c1c02b45fb951e0322271ca9304a60c5c086811505d60b5420f84290a0601f404281930156070c2e784fb03e629240d584b9006a003404d8ca902fe0ea4271834b060204e402b853901e2267c546855d92ea25b44b48d39102903c607885e1137a15744e086330d0e15c4692855b125d03c64ac829509b615cc34586850cce186c2fd880f114a061407887fc8bf72584078891e852b202c4a78a2f1291015e33683fd0cde015c14a44e38b8e0d0409d846708860fec31843818cda0ff4337838100af0e5432485fb00ad0e0633683fd070219ba09fc63105d60b5427189570bc22894496880101c204fa271c9bd09c61ff42b5891c8abb20a44158801105a11ec2ae413f83060cb44e08635027d259607a810d12c92a4e6648a8f81362922488c7fb106326f4488899e900f0cb418c88068ff720c4131832d065e1fea418c32d065e20c2524c5cf0b8e170452448ad8b9e171c2e088ac951b26f4488499f933e26f44b84a739812309c1c68c1694e3136c5508c15071e301a488c263122129260fc81f305d622b24b2ca491469203e4b28a2f101d29962e78a2180d2019c0bf425981b20c04142425384a60964510850513ba099c1378888944309641298a2113b9094e129850d04b21a3252bc09f075a32a24f8c9f1043208a45d08b9d072a29c2129c25904a52756038817e84a7141412989dc84b32774281825913a9286e0c98a1b0796295a12cc50d0326018450d825914af173c2e385c1019207cc04d88ad9902070212cc3cb0a1a277412c826f00c2140c4568a1b13ba09bc12a85031226236c16f8061032622dc52ac3bf198529464b98a2f1025096628682590a06277450388f09493133c0fb42598a06277412c8958942315645084a47823205fa522c219044a28ee1148b92938f0514048416b82d633e2289c513044e271a51cc21f16591e2e0cd863889ef1e2c2ac84f68ce7069416943938ce60ff41c9866e8f1b1e343c749c183060cb41b046758cea270251bc1a103dd277628189dc940b116c50249d785ca275a1a8c183066a0d440cd88328df7098437d417982f20322517c5d5145d28d60e081f6946703e42174a2f830a1a3a516c31f137928ae091832318dd28a62a285aa859b06840d282cc944f13b42fc4a15992215ca347c33b08be14f43478cb09423350c2c383290d271a4c2cd463f8a1618fa419c5d50a7615c2385cc3318c51c2618b85b087b70b5c1ed47058e121c2c25747038e061c14257468390660ff22dbcb6b071e2d922bbc4db09c221122b9c5770b6e15ca0f2c68303ca34b212bc25704aa285212bc8e504ae1ec2129ca1104a621aa512c55b0bc207cc0d582c30ae214e43188495098e07e40f9840105d60ddc00081c09447095c4734a2184aa284250fc12f02b900ee281803a89c7156c2ef85390ae2138c0f94a1d85aa07e250dc2eb03f128660c28774942f0c644de4a1591ca09b43cc4a138ab6274413e80ad0d0a059c30d8690912714fc29e88928d1f198c33086870d1e15c42dc8c749423239c133884e941f283c133825311c9283e426825510d1281619785e693d707740e28a6893d32f645e8838d179119d633a8c0d07222fea2aec5850ab9228e65e8cac83b707a40e781db1651227e55c89ea8f2f11ac65c478d91660984451478b8bbe121a140c281113e1e2c13382530f2d1e2e3c6825b0f15227e140877b0efa09543bf4281850209a4139825d113d0a06140826d04ae212a284c10305a51396336866f072a0ff2050c0a10a110d561aa84e4906707a40ed88328cdb19b4419c833140a2dea339c67316ea2b741508b4287fb0ff44f44a0585420ad45a2455d86aa157468580f093ff176422d8cb093fb117c19a85e693e711bc2d749c18cea2ffa4d3cb6503b62a4a45bc32b137922962f18486906719b457147938b123432337c66f1409145e2ee851687b70cb44de430f87b60c3c3c9468d8d1a229c41988b704b622921afc39b072a)))) (q (q (ReplayFast.packedGroup 6 0x50c0ca80570f26188202bc05704a6025446a40578c02050c0ca80570d66094c04a813d0b5e05e440b862100ae1c242e384fb01f203dc14a879f0f2a08241d1873a841311ec2ea86650f3a251417c85a9126905e604a825302f20d2c11e41798c02015c38485af0a7a025412981790462154411c860100ae1c243ca82db0286094c04a813d04120a540ca85cf047a0bfc181817f07660ec4324835517b602c45614355823a04541c9429580ae1acc61983a900be04340f742318852050a0bcc5cb05d620c20a1c0570b821c2404a82530b8e1e842ef860103121a3c0a18179031a0d142d685b104761edc29c844d0b76121407c80f70cc61e7c3ca868705b618420bcc25300ae025438486010d1e050c3d085df0d66172c26588150a92048c191856b04620d541758cc501fe08e413d8189027a07ec27682f7052a18a40bc86670c6a11343db848486ab1a3c02b87090c02094c04a81430f42132c3ca84fb0a92205419184770bbe156c1aa81230ad608c4313828704fa0b6c0c4823903f60e0417b8abb0c5202c464a462789f61fe420f89670cca1e7a1c0c27d0e120b6c2e781fb09da08541c082f700de189c30f8c790fb2046c62044cb8b96098413c82e5100e238c3fb8639024618cc317856b0c3e188c48484cb0f2a0bac662827b197e0bda265c27d18f2107c3ec41438f42177c23b84fb0b5e050c0c684cb0a920c942c382f90f2a03dc310c5bb047108c6118895e8b77173c2768215070201bc0bf42f986a6156c16d827d0b76188431581698d2205a417c44cb8a7a06242e3826104f20cbc17284cb11c6161c40787a51211050e2d787a106961eac11d85490f3207ec0a1468f80ae1acc1298095027a205c34788d5868208f240bc5c7031a04b419f8d1d02b608240738cd71866029c68f468f8c02094c04a85cb102e1a3c418ccc504720bfc11e468f80ae1c243d085af0f5606243ca82db0d1d205e02b87090f4218042d787ab03120b5434747ab84c209e41728a2f0fed16be2d782790f55181623385aa82871e8440a845f0a92336409186290cce181447080b10285203e29d845b1a1d1fee19289308ff3119c31a419b833619fa3d2c2610ef224341e987d88f3b0cbc40747958ff61e5204ac50301291e661918325102d1cee2328cb88c9f1af438d82610e75025604a805704a61e843cc84e700ae02543d081950c9e29943c9c0f702162592332c2db04f2177413288ed0f26237a327c64f0cca022a3ccc057012a1e843008d650e1216bc211879f12b21de629e85d5030e0b946a2819b1a49199602f8a488c03015c3e780570f4a1e6a2cbc2310b2e257a2dac6850cfd16be3d582611229165e130890888fb1ed43eb82630f39059e17289c08167062c24340958a0623542ef807700ae094c2e786b302ce130423e80b3010e01fc0c685b518661edc027805b003626a40948094816711f43db847d0312059c46a85df00ee121c2cb86650c0216bc17288f1012e02cc02781f88b5f11f40b38597031223542ef84870cca1804335863700ee07e402780b3012e23c44e087f68b2f359423ec1670982015c35988d508fa094c2e78779010e01fc0c68c330b6a016c3cc801b19ae04a40bf83b30cee11f41e787990b5e1ef4172818b0b2e27a418b8a0902bd16be1e787990b5e136c58a82a916e116d604384c100fe30cc2e785b48ef3015c46a877905ca1eca3bcc05708fa236c02b87f911aa177c243866b0c6e1de402b88d502ce11f42d7c799079e136c5ec416791aa015c12982d505d6059c3fd855b031217042ef85c710621edc24386630d0e274433f85710a7214fc47588f312be1eac23783450b5d23ce0c485c70b8209842cb8909122a0c5c4f948318f6e06242ef8077090e198c33286870c02274447588f311e2025c059804f106123ce13083db0fed23ae13c826509b623920b3c05702ce11f446dc6770f31059e46a805704a623ac3e782eb0f2a0b542ef85c711b61a2c34286670c3622940b3818b0d2209ec13e87ad025a0cfc18848db85d61e5416a88da91d7235402b87f905d61e5416a85df090e19ac47586370ef123ae331868711b7274426d87989063193c524480f864a24d23fdc80f04f21fea347c5df102a1a3c3d545b590622ddc0fb800d0b69235602b85030e1113de2ef84f6906301fc66b8b76905b03741ee482b85ca0b6c48d48299002256a407c80f1241205640982650fe51eae4b9826511e91e9e2ad82df08051e563d387950f55203e13288d48ffb06243fe48098ab21ff2400c26112091ff62ef83c301591afe35f82630d611fee13088da8f2b098c3ca404d870a01323dbc3c70cdb240c13089588c9319b432447998f621e643e2479f8fb21edc3cf47a584c61eca3d0c7a50f411f663ec826504c2258a3d2c7a504f21fea3ecc8eb04f2242a3d0c7a10fb51ede3db82630fb11e964b58261121d1e6613187988e131c243d2897104c2244a3d2c7a511e51c2638487dc8ef31ef44e087788ff7099447747f9831628623d0c7a104c61eea384c7a50f7d19b613c826511c9193e0008d588c9323e4130894a8c6b171c2e08a2880af018402b45fb871a2bd22ccc0dd051d139e2e385c108da139a2aec197013e0f2c063452b8bca0d821c0c07107010e7e327839e8a2f17841b040f181e2251a0bccce902f20e02274c52d0511) (ReplayFast.packedGroup 6 0x1c400d8d35005a076420781210f7a0f1a090c12104ea09dc26e87b10f5a1eec3268855030a192c3ba8623025e0bf42c487b88f7b103c3ed87d70f7a1f1417484e115f22f341f58bdc8faf09cc0c4894b0786220a1e3c3c713361f5c4ce897f0312220a46fc8df07ae0732449c89311ce09743d9452f8a5e0f7246fc7ab109f213c3c148db85ca179a46ac2e51379234619f8ca68fcb1f944fe888c89a313442b28d54873f178c26d839e910713841cf47ab8e3a1b8e1e680ce839b0474007c00f039a220a30dc7ab0c351b6e37886db04c61b8a44ec89d0d19213e4358261109d1aa637186a904c21b6a261c0d900350dc62618370914b143c3df82790f052276125825310d9226e41d826d10d51f6e3ed827312d50b2616489e48fbb09d413987ce8f7f1ecc44d886a833f125c0cf46298696022c11e44d58c5213545b384b316c9151e2a18547095d0dc60138cd306e1065e0cb80c683b307643ee827704ea1efa3eec7dd04e625c2448c33b126d19b633687ce8e131c24474825f12bd1e8e571829916891a0634088910f45226e13b8958912709cc12d879a9123097412d87bc8f471e8c13988f080430084447c4b5099a0dba441c00f164a07445a54881907621fe45982730f1d003e0ee800e90f7141402b486d813a094242cc09f0a060f341dc464d8782193445248558782348a429c5eb195521461e4842309723412426c317044a08aa284c5650a11186e30d8b688b27136c2c9411782fe045c167484b86e6319a416c29f05620ad4573482990520a741578bae90532c0c14b8af0902f06bc128479d8abe1e722bac5590ae9155624b84a70aa9200e2118d54828f05943cc880281db16541a540cd819a03b408381468f87063c0af45938bc60f0450943c78b260f1c1e183c10fad0f1e3e183c712fd073e00e81cf1345205624a84a10aa905a619281688ebb083434ac06f13a914fe29f8694896312c414747378e721cdc00d471d8e3a21ac473825f12b11c763ae871d11110c6e18d88cd063e22ba18dc3330636250a30dc7ab17620a7458644bb897612d425f8c288b6b12541c442b985ca0cbc29e82b881f70d6c07d89e30abe0b3a1bccce502b506b624b8378826704cc06f4199835a06620b4c2db04fa156c2c385b50c36188c0b4480781520f5a3eac4550d2d04de09b88068c0f181c2cd459392fa266c1e287d486a30b7c1a843118272164c18848078266006a224c3b5076e171c22445418272333229fc53f0a8226621ddc09f07751fe603983a48fc7173c1dd47e1813e31ca3ecc00d036a0a123dbc5430a8e18fa1b9c07506e509fe002827e8f6b30c40e047ab8f560ad414f8ae88b6f2e5c5cc839514d50d7e3da835f0b6d139608e811509c91ed65308a5d071a297a182c3051a2d1eae56c82a1167d14ce119808e8a5f14cc29785d08d2b262429e89868a531a5410945278a52149c2e847a58b220c523d0c5d908b615042c38c6508fd1e7e28285348f3b0bbc351479785e207c2100c55f04011e561e485030be2147a243c5e3090d0e8e1d183bc8bd317a42d5448783120f1c243478782ba1df603b80248b2f1df442a878704c221ca23ec59708f91e2644987888efb1e5413c82630ef91e5642582650efd01e65d1858f00f216aa3c9cd410036329401f82508cbb1c44601865c8f1322442a0889c83b321d43c482791135003e0e281d9170d001e003800f00c51a3e34788828f2311541e88c228ecf03dc08f40538ece014c13c826d11a11d9e3da87d704de1e422bac4db0ae9014e45a805312bd1c463888c0c8ec30cac19c894e8d1f21ec44087810ef221a204ac1a501e603dc04a43778082018a019c03306ed18d62e385bd0a3118863f087e904c61f8a308c7e310ee0ca443043938c4218421c5c9e907262f341c58bd48823113c20844d5898618d2207c5dd081d133e2c7879685a3159416843d789aa280a07ec0fd07ad06461a1819085bb1a3c16e82e105d22462032c4cf00c90b7649282dd12991d7613a8263109d12460cb84908e7f02f4067473b8ec21d9c1e8875c8b5f16bc39d88f904b6252a39dc25f04ea239238ec25b120510fe039843f02751c4661283eb16451c2612d827512111b9604e80c28377133c0dd46218c42096c13a890e8d1f21a444082df10b11846308887084d7099c13589588ccb062c0c287e28c9329041c68a428c4f068c11b41eb98662d8a0edc1db13d628020f0c85110da098c44741d383a6071c5308a5303aa29620e3c1eb03c2071c53441eb8c4e29fa0e9c64903d6074c0ef8b288c9307240f1cb2503ae2d2a0e4c1e303922e1a31ac4bb096a2de2314c4b7097a130c60546278396299a0cec005033918864b5825f11dd184644a826310a5180630086110e7e097c388461184ea096c38e46018de61b7413186e48b5f2134434826310fd16b6675842e8b532f645c281d714f515262838c5b09c513b65e48a7b07362f62265c4e109be2652258c5371059121644f89dc8767114c4c143a99466047a1c9c9e9072e0e445e34015800e0054048438196320fa458443558ab60afa189c38f15990be6101812d067e0c4a14ac203068208da118c8e1189a3362104c05f03f1066e41487d080af140c02b4195868a31720bcc19b1a89050e2ad82db0bbe12c209ec5df138a184204ac289095630ca02bc09504a6)) (q (ReplayFast.packedGroup 6 0xa4e36883c10ee10256149841f08520b0c04a8759083e15643a2843906ae19ac31b84c3065e0b9431c443986d20dac1df83c309c61ae204ac293083e10a4161875908b21a2c3338357077e13f404a8487078610e43a44095812a327c26144fd877e0da41b584e286af176405984c285870d5c3b5875f0caa175423d84fd05861a1422cc4590cfd13f63b5836909fa1da446e86bd0ef2130a161c36b06da19c46a185850d4d0a4e161841f08520a4c22f84c30a7a175419783ed0e321c6c3c58d24852712ac00c82d508b21c7c39c82e305ae1bdc149872688b30b9426142c385860cbc26142c3898612ac24d854f085200641b3836b06da0b0c2e9844d081a1b740748459069e15041458b3a8ba71bbc12a871b11b61c7a161c2530956126c2a784290ba61bbc133826d05851bbe255849b0952128c38188db0e09174e00b84a906ce0dac1b6844d081a03a422c85410426174a161c2c30bce0b9416b86f70d861c9c04e88168587176c3b586bd0dde1954172809d10da205c33f81ab05861c9236ec36706da045420646d38022128c0c980610ece28d2368c3bf08711aee0308b628c030da41f688dd0c011abe17489fc8cab0da41b685590ab61952356c36906d60f3c355c09f07791a9e3b285410e6113f627e83ed0e351a6e096830c8d2713f41f6871688bf0fb438f4293835e33fc649820305150256226845f08a20a4a004c18f002e00240c880951a3d10e61b4836b08710ed61b4836b0a060f241da446388c60dfa33bc82d10511956392828f0ebd1936147872285271a9c14986ba8c27184c3b585e30edd184e2ee85df0ed1174e1b5836d088a110c0ba85c718850dfe1b5836d06fd11662e9845908be1d922e9c6d308a21b42232c4650525130e00c8011002e002439b43ed8a1a0da41b580a907790fae1f5827304b61aba1f5c6ab04c21b720a0c3eb153e0fb40a083e9071e304a1f6c36706d2130a1f5c36706d229cc089836706da0fac60083ed16110fae1b4836d0a520e3460983eb161d14a661083eb163d130e60b838f1811124e2f585b10b8e146221cc503076910d62e285ac878f108c3a74293825e11120a0c36706d2301c548839517e9048609086ad04aa1aba090c26d0df5045e0548c2e81db048c0c285df0926198c32f86610d0e188c6308c5502820a4c1508d248083161421a85d50a761954349400591be03b40908503022e0ddc6a0804106d2001404e8c9b078e217a0e6c7e5110d001646f80ed02320012076c4d10057217c68340058082018c00181cd11be04842818117000a0d7401580ed044614a2076c77b0a060ddc42480ed0872210a076c8371072045c69980a90cd618dc32f862301f20d742908c4110be03b441a82c91a3e0b3c3ef82d5117103b618f86128057237c1ae81210a0600140208063005207341bb8d07015203b44288c410ba2174c2f584c310d221c43bf88771a62197c311802b10c22134309c5870c2500ae1ae837710be03e4281802b022d130e0e6826d0f0500ae164802a887317c465542fd906e0b9442341d9831a347a0e6c1210a06130c40388df10be13440028377022e35040208369078e21fc0a6c26904ce1eca076c85f09a2140c08b84f10a06045c1bb8d4106ba03b208bcc4f0207201c62140ed900e217c08181d904260c241858116805704741674005824201040158439000a0f3418b8063005208f2015c8df0242130c4038c6d10be13441bb85031a8201041b483c70c9a237c1bb8121084a013c1be802b074e33bc4ae82730fa500ae62283bf079210f4015827305fa177c4ad402b8fa21f043d985e10316220a002c14d0c9a048428188df0986201c34d885f06ee1094020804f06fa10e41df83cd0792018c0028029005600b411e843d0bb203b40e682d505fa26f43d942fd84e606244a3888312b507360c68c6d06ba312c17e84f5083e0734325c7c704e6254221cc595029a237c09084c3100e31b4103885f09a20ddc2818d4103b21a6c02083b90872018c014802b047a0e941a5818d143d10f63e6827312ad10e6281837718da13446a0843c829b237c09084c3100e31b442f84d106ee140c6a0804106d20f1c46f81210986201c281869b06ee0d740208063005208f432583b90232310421c814c8c97201c1bb885f06ba0f2465585eb0c96107c15e464d91be048465588df06ee107c020836911be04842818d410986201c1bb885f09a231b41e3864c8cbb0c7c407464d91be0484261804100c600a440385030d3608f42f585f1062e033c1df888510c622343d088868987341c46f43778972341a0ecc04106d2000c1e383768243237c683812109860762325c103148d05360028003029a04ea0ecc4b911be0194403804f06fa108c0ec439f914a22220ecc39f084a07621cfc67710f10766125869b03b222543c2827910e107660ec864d0c961e043bf818b073d1936439886705ca285a325c18904f20e7c43444c38972217c26888df18ce201c0d0843d80820da41e3440f96022d6c15a8bf085330a64158882885330a64572829b15a50a6614c82b3168d0f1e1ae819300ba310408e80710986331217ec2c9185509de2e8843d0a5d073656f81dd0cb9048646f81cd18ce07ec25c885f0206134440381a106ba0104027837d06d2044c08e84250846046420a841f198a05fc13d82c901b2) (q (ReplayFast.packedGroup 6 0x1caa10ec2d305e5085638a82018342341a0c8ca3916b503160d180c51552087459640c58432089c55b409b8012064c04d80591a6a332c67a409b80120314654809b19950616004806103d505ce04f89f8827b15e42be85d080c712e426886a2805b00b40314125865e209a090c6810b2d01063df87dd073d00460088a83072a2f9a008c38f071a2a22004c0410022002409e842d098622dc3a940118e860104216801107820482004c0090e86061409e836706d204741c54121878a13f435e4009808210b43a980110a1e00241f686b2802f0e545e3400989860efc008813d137a098c197832d0632005c09083ed0d92002438741218e421b5c39a809d0ac1005e008850f13ba1ab2008c4c3024a010409080170022128c17883ed14690496092804106d60db408e8425085a05cc0c887690a82090c18c8732824b048400b80410022128c10081c105e2130c0fb8061024908063a4879f0081048600b81210022128c0df800f023a005c0908011094606fc0ed418586ce0da432c41218de6130c1b583ed10b20faa058ca79071a29fa00cc38f07362f5200bc01900821e7400b83ed1945005e020842b19420bbc2af836906da0a3c1b580b1002e044c29185410e9a1d3c3a8874307a2061200bc04105de03dc35d874300820bbc2618201024204f41b4836700820bbc1c583bf19421e74261842d0402193c4de83170bde07e408c82370082157c1ad80170952085418482c907621742090c6d3024100663a4804105de0da41b6828f0032064609e804106ce0da41b6842b0e762f4c5e5838d17b900660208ca1095600641b5836d0321090e09e836906d626f42f383bf089a11220c8c5410515061609e836706d20db45e98bcb071e29f209ec4c307da04f43608173824e010209ec60100c22872093c5030a69049635a83ed04c21c4a058c5ef0b0502561cd8b9a808305cc020809506d20dac1b681270e5e1b3c2a08473016203e420d85bf0249049e0c280410e5e06440b98095095600641b4836d027904961618125030a0104397859102e61d4c04a874d024e16c2058c0b102e7108c121817306d20dac1da84e30eae1adc3a1875906da136c1e28c1c82e702540b9874c8527156c16d8832830b0af43ac818505261d4c3ad829b058701041b5836d0e5e15043a8429b857a116c14984310956126c04a854d06ce0da43a1847114e50a4e15e84ab093602542a6875906ce0da43a182930eb614ec33a42938e860af4255849b012a1534020875906ce0da41b5836d0e5e1d6c2a0853b0ea211542448a7282e705cc61a41858a761d6a0b9c04106d60db42a0872e827b04f414441418ab60b7c2b8413d851e10ba093c759062e15aa058c095085d01063ac813d0baa161c255849b012a049c2a6835306d20db40a0804108ca1d343a8853b08f202c4147874f0ab21e443ea862d0912122c14d869d0eae13ec28f404180821b3a0a0c0950eb204f43a68753015a130a058c759027a05a439140ad8b0e062c32e4041812a049c3ac80b1015a04f42c383290ea21d340a08041078d04f6093875a815b049c05685870eb502c63ad84610e9902b609e836906d60db405880ad0b8a172c2258175077902c61b5836d0b7a122c22140ad827a0dac1b680ad088a112c2e382c3089a048c255849b012a049c2a6875906ce0da43ad874d0d6e1754194853b0b36060434c86070d0e108c3a78489016215645ff8c110e860e342b640ad86d20db40b9841b02ee02b4226843b0ba213ec0938759012a1d6c3a6874f0baa14ec23d8a10815b12ac24d8095024e15343ad874d0e861184056413d824e02541b4836d027905063ac80950ea61d6c3a68185101d049e093836d17461b3c093837f089a118c3ac82bd0ea6177c0c28c8f0cc231845154127824e0504121c3cb07da0ed43594127828217b4667814119761d443ac844d05260af43ab86cf19de1c5c261831d078e1784093858908f20d4c2ac86970cb618b4315869d04860bea15ec0950e990a4e14984c2853717741b4836d0d261a742ac855b0c9a1d3a149c29304f21ada149c1410a1e2e9c13a8c6900c21baa0a0c75102821d4c26180950536162423c85eb06a61d641b4836d0e9a10443a7828f05261c8a14dc44f0e990a4e2ad85df193e197c33884fb0a31050630983530eb202541b4836d02821d343a987570d261d4435b841108ee113c2c48c6b0e9e0a3c32f85250e45050604a836906da0b0c2e585ac8013027c004413d886a0dac1b6844b057a110a056c36706d20db40a04095898602b404a813d05261bdc13a825b0ede214c38f429387da015c161413d815a1b0c130845e815b107c056874e8167138417087fc815b02cc09e8743015a0f0c35b41678a06146209ec36906d604f41df84e2827b02b4059c4290ea502b604a82930986059c2ef80b30cc61a1c0c58559012a0b9409e8575015a14e4270829b0daa1b142f5835790f6146214dc36706da03a4237840c82cf177c059866b0c6e059a076c32308a603b2149c29b0e8e0d5c14986cc86af0d9c1b680e908de103429c84c3027b062c172813c85870da41b586aa8537119c1bf429388a6275c2614095812a1dcc26182e50bc2107c3b1855906ce0da4214876d0e96062c14989bd016604f4056832d0cc60acc14d84e10dae187c63c86f901d21ca417585fb15ed) (ReplayFast.packedGroup 6 0x85c4ef81530102023a0a9c06b002a0284048408980ea341c0a78153005206440358075002a085c1228247007e0224067814f02a602ec1128153007e064403a8245029e00a4115806b008e0d7400a821704de08b45ac839707222d441348b5284df00fc014835d16f20e5c1c88b6716da09a61bb836711b23112112c15300c2277a0a9c22502a6033c0f9869e8457011c5aa822d16e50896067822b008e0894450422b832209a403a4225844a08b42558b58844b298c5b9839d16f1054e2fa80748297054c0a5817e8323011c257819084331f3c13787b2829f011c115408f811e09bc19b880a811f206c198894a8113023c044404780ea341c0238229044a08645c98075044e2b1410b824506ba053c05f836d005e0c821b6cb01081e0aa414e8bc3175a0b14296828705120c1c231432188b210e4618414f829e09a61228ca8829f09141ae803f01760db4580811d05522f0a047c18d0641011e1148225042e089c5628219172601d4122835d011e09fc134806b0d4a053c023836c84d32c0420782a9053a2f0c3078bac84cf099c13487b089472fac1cd8a84856b2f1415a8af28937226c3c1448b90d209b43c042578666076210fca071419086e01889ba80eb128c10b822b00ea087c10d822d166e289c2fc8497195e27dc4fd85190bd61d8210fc4a30456085c5ad821f165a17e424b807504ae32bc5a884ad0dc627ea12bc4a30456085c5ad821f165a17e424b807504ae12b424d4075894608ac25a821b045a2cdc10b8a2700ea130410b848a896b128c115821716b6087c5968a2700ea12d4260c0bd05bd12d6251822b042e2d6c10f848b165912be10d822d166d0dbe25a836e895b2d641cd8a5a89572d541ce8a5a84ab1ecc12a879a894708941148bef0946131425580bd1516085c10c8b930bf2125c6578be907360f344fd44ab898a128c1148219044a085c5c98bef0bf201ac24b8caf17d2085c12b839b13622a2a251c4c5042e128c5228075144e0b7a254c2eb1ab5128e10b80cf061d126e6578b50891700a44dd42ad855a2d72243c10b1442023223dc11918e111e62f5851888ef0fac0bf446781a2006a096c18f025a05721a9c3530b5511960b8817d018d118e06a817e88c314c4144410384460d3a045c1350262006a01ec02f020a043c51081030116051401e40a1831e027405080c288bf05bc668445d86b603dc0bf43ef831e347a1bfc193013a05fa150c67705422b5a081c007144200bc1bf808a81bb037429b829080cb019408183d687cb1a840a2817e87c70b5c31c438187020f8c58e83ef160d0f8e1f183e516190e061c08b208593030405c80f705de32840bf83c501f60b241d880710275116605f836c8143020403d8333010a06341ae809d02fe07641f581b101410886250855283ff08840ff444f89b6137c3f543b388560bca0bcc18b0ab205e214fc7d308a21f2a132c26508ba0eca132c81f089e207212ec0010991075632b81d484830c7c2f34007800e085411f825c800f001c22c845f042a06940d0826504822c945c4829f16fd117e00381a508be045408e83fc88bf068402781f288b706940d082eb1925116616a84c0857b06940d082bc84cb06940d18b8d16560a7c5c8400784ca140c00a84ad08b6001c24e854f0b4a1462003c00708b1116e12186e888b306840f942db85b6164a12ec25d0d52096c358425d842a08fc12e86a8800f06843cb8006809305dc0b88786808b0124022445587d6057203ac07509e60842229c3a509de16c2225c18d1912056a150cb5d05422cf2224c189101d111603d8081066510ee62283d6887301a44e344358b9617042c14431868a058a0bcc2e502f100260048546882300246844137801204da1bcc00906f11036004879287db002467343eb801233921e8c0090f6d07ae00481ea878f002431f43c58012185a1dac0091a690ec60048d36873f00243344099801202621bfc00919ad039600480e486db002462b436b8012332a1b4c0090a010d9e0048c3886a7002462f433d801230da199c0091865006e004801a86530024257432180120d7433e870b0111075600e89ef03aa2782184c1770ba102ce2ad80b2818b031436d42fb8682337a14cc317053107262c78604838f07240e341cf8ca2073a170c4071aa5098e004823f042a32920efc549077507260ef81c883fb0c643cc4015842a068c131801503fa068c11b870083fb07f451d8b2c84cb0854170826104ca1cf2170c6bf042900560d281a3002a2d8439642df813e0ee2131c2630632098c31383210dfd0b0e1e48cba84c706940d1801516c21cac313832b0df9090e0d0800f023a076a062c21504b6097c39e4015842a098c00a81fd0486068c0628b92802b0054131821504aa1caa062c1a304c6090c10a81fd04522cb200ac0c5034a068c186812d04c6085c00a40c58486031413142438586098c10b81a503460ccc19e82430d361b2a161c263042a09543a04263834a068c16186270e1a0b7c1318335061a04b436342df85be0c2417884ad093a153c17082fa8613130416f42fb842a06840d182fa85c30b8410a81a103460a7c5968241164d0bee5c5824117290b8610a81a50342068c5c7824117010b7e161821504b61ba2131c2630dfd0b0e31386fe857b324c36f429b8f4a0d1a131c31f0df9090e37f8741064e))))) (q (q (q (ReplayFast.packedGroup 6 0x221a201c38918fe1a320c7c18f11a10b7e6aa850b05bd0e76270839d12e10ff61ce887287330e2463f425b84b60e6413a862087eb319c63b811683c31c240f04311877a0dcc1888a3084b7096c40943f190f2251c13a8976818b080406243ef889e20bc27087e887db21e44bc84dd12ed0f9e68c839e873b137c26d887484b7188412d87f68733188412f87f2849f352401f8d47013a093a14bc399055e0a5c577439997560a7457f4395805622021c8c8cd118e1fbc0f388ae86f300541bc40a180c202820ffc4bd03fd05062f08140871f3504208437f86ba0dfa124c1ab04910c9619287a080f311ac03c43898056277219ec893109d0ac615782b115f501be0378071188d0b9e1398946859b0b3c166833c85c70b9c17282e311150b9e43582e712b50ca61f3832918090db61e28ca886cf256c29e895c86a3221c4de886a838b071400e41318262023a1a7c32f11190d3616c8313137a0cc643a885710c205a443b432785b20732190c321065a0c8c499432190220c64402431b83061e9c201855910b50c4e42e8899112e05a443243038baa14f42b741fd83fa224217fc8251332079c4a04255991a095464c838084df059430840c1818202e40bf422f916209bc117425784ae17420f1c1ab003a00fc0b58c30838f071c0f18a5885db0d7c13882af00210b4e46582e9116507160e289e0858f01ec040801a85370d3c1f7834884df0cb43f6426d8b8e16c2135c0d707b9099609883b484a70a6c1a7425188ba01cc1da422786b2089a124c01d190108be45889bd117d08a624f8c5a80eb00a403a801a844f022c23d40d986b60cf400d817f01b20b4a111c1370ff1086e620821a843f09944c6898508ae20820e6c1cd10d5083e01786a0839713b40e5839d07322f320e5ca77072e29fa013c027099a072c1b7420d89e217420d6c20f035a0832109c217063624c4193895c82e7044c0b9421180e2273a0b9c11503dd054e038821282371a8c16c4047813232a201cc66f0c360ff401c802d8cde186c1c783fc8057085c015811b0502011c08d802d00561cfc4534075866601d205dc0b5017600a41d8807b04d9011e08d802b042e0a0408d802b114e085c023802b005a064c44f822b019e02e4085847b06061d7208dc11b00c200b20a7ca21012100b6016811b8056054a081c4bb0c3500ee08d811502b900b60a7802d031e05ca016c14f0056011c10b8103019e087c01d84ff044612141088003187a0eb40168a0e8447085c023814f043e033c0158a27075a27c45074103808e085c1118347029e085c023821f09fe00ac44f89a50205088e10b80471a42040c1a3421f8a3217ac1a74103829e00ac023821703e607e408182c705da0d3c12982228207070445684d30205086e02283888433149c2a984950acd053e015821e829b063c0ae40bf8ab60d42052c5a10661023e05f80b702fd00ae0158c66805b089c1b6864907360c4a015c14f043600ac0a685050432094464d80a5000a023c0168513045e08a41b3414d843209140a6802b029e32ac2f580cf047e08541ae8047042e0174060826f069a0ec423d402b829e32ac2f585bf008e085c01580f7069e0d2417f839103b1053610b814c8057086410d82490056023c32083950a3505360a6849a8493086c0a78cab0bd6011c10b809d13560d3a10dc14f195617ac2df80cf06ba011c10b806b064226c410d80f706fe14cc0c6845d06920914124421b9a0e085c0a786e30432086c42f826b011d0f3643489bd10f9053e10c814e872b089c1ca89c304522ab2113c227045e19044e6851a87230914169436786ce2aaa1b6cac715920e5451f4369858e174210cc21918cd0ca61f8838084ab0e041fa8c8c84330864429825484af33842b1832884ab09540238217069e0d2402f82570c110d9e556838d15610cde0c484490b72120a12ac21910a6085c02381f3048a07e41ae825506910cc62d385d086430c0c0a4834c84e309c45858a4f071e2c42138c27107360e34526427194960e54582426f847e08541ae820b060609b6199817e84d313bc2e8421984320184134426b86be08a4112426984d207e410b82f104a509a60238c7f03f2027411f821506ba085c0508255068d095e11f8215048a082c12b426786060d1a12ac30305e908b62bd85810ba105c60b8817d019108ae2e185cf0a3108964d789a1152a0e3454d40958b6e089404a8a6c844b0e341c78a6e802300442518be284330864136827112b106462f585190076094c1b485430869054e12a826d1445053e10b826b0c8902260d5801d02fe0cf43da4075826205fa023c217008e053c0c8806b011201d40a98225045a086c5a889b10959089610b8047029e0644035808900ea086c0a989b113ed054e03a87c104da251a047c267091501d6044814f008e01d410b809d017a023c128803b195e054c112822d095a2d42112c153029e022410b8075013a023c128803b195e02f402389f682a7053c0448075011e326c05e81f313bd023e04483cd029e022403a809d032201ac023835d042e023c11280bd14b602fc00a8b59095a0e545a88b530062054a112c08f029e022403a809d032201ac023835d002a085c11680bd14c602fc5bc89f7072a00c45b68153812212e402583ec811f011c0478b5b16b214444bb408f829e022405e80750322) (ReplayFast.packedGroup 6 0x1b82079c0e9023e100433c40ed81e603b405e80b5083e353c24a849d1aaa05b40ef40ed832603b40d6c09f018d03b607980ed047202e46a7849d092a017402c8193083e042c113816d1aaa0dcc0dc82d281db03cc05c8d4f093a1254030805d00b200ec20f84290856089c0b68d5507ea06f40d6800f113e20fc42088350fbe210c076884682db042c22383c482670d6c22e80d503d103d616c829c81e705b409981930076047c07a80f306d61274657416d8266064c01d811f027e2364657849508320e240fe4133832600ec0b6811f8812047a01dc11d0075011e12186d8807704cc07481930076011c0d28445080232bc24c809f01130764044815f02ee0a2a044c14908ba0a1a023c133007603a4203810d07f232bc24e8089053202040a480df008d0226099803b195e125c24a810d0852021403d808101d2101c0c980b703b218ec6338299080205440a485c30b92111c0e78265005602242d581f3073500ee0998401137200ea099c115026507a603883ba826704cc08e85fc826704cc0e1811d080e07a41d94147836e04dc0dc4133880e100420f842908560fe419d83bf021a064c1e48031195e02dc24c849d05120d741bb8c670406341c28681b904660a2c09985b307ce075c0a3834c85131b8c38e86e3016e04740c982eb03e605bc0d5801d05121394078439d873a0cb41f743c9823a0eba19dc11d021a064c19d8380853b0a741e643af83260e0604f80c2853b0a7433289bd07010eae37180930d190e7e2b38308870321bc43a839d09ed0a7614e887c867723640188caf016e12540488d2114ca346a18dc11d198d0a7644b87e710e2225426d831a82af190c04f838102ae0ef2132c9ed14160a744e9415380c2351c641824f06fe127c0a94135826a099219ac33506750e6e420884308a221220ddc1bb134d0dc61c4830f06ba1742146c28d08c10d2645a89bd119d0cc64ab87cd04c22402154c5870b0a24ea0eec2a9169207745e0429f853e1f32037c06f01c90cae57e8b57053a2ea20c8c46f03210b2623483d4831f02140c742b5834a119a159c0070dc61d52158c0070dc61bc203ac35900e908662df8218855b0b243ce425183260942044c1a101110aae01783e480db01b422942a7916610cc46442a585d61d9a151c2ab05460a941568ad6854b0a9c1528ae485570ad41588b4f05662b52154c37116910a8e15482a305562c0a0ebc20503ad0a1606a8284864f1f4c4ae8279132d010e42f811700850c7613c880c862706c41cf42fd891a17ca169c5bb07790a361ac828482630d6409842698bda124212bcc671ab5092e20e83de83fb02dc1de41e983b60b1434140fd8bee03f414241d78362006a0e5c93d02d2264a0e3c1b705e506ee0f481dd14b906e66338373022d05be25481f28207040c01c415b82ea05bc0ad4165835600720a3c14702ca07f2021c3d7037206ec02183bc832303a42184107820e251a0abc63d0655046e2668198820f206418e893882032a1c5f2839b17d903462df85c50b96095a022c0db087d00de16982fc8043049c01040278e22300c58d83e9161500860fb811b020200dc193836303a607dc193802101d2143c0134037864e008407186e3000e039c080807f003605540a2815701d20634249822b008a005c01b40278aa21e245e78bdf17122a045a7839b004d00860e38101064e1b8c00380d108960d1418b83ab089a06343b388d103ee0cc42f380210625040608086e3000e0642080c1f702360c9c12581d7031a072c00b810702020d241d78d1e820307dc0e982690201092e22f86e303ea092a0ebc3c9064e118c07480378aa214fc0eb8be1179e2f7c5c48a810966007c01b828c88c71b8c193818d191227d422f8c4103a607d43474327864e11662f581668793251c1728978864f07dc22c82d908c611640fb81c703960f24193446388b207dc16e81f7038e21e222ccd3b0d45115e1e1888680431224010406780ce0ef208dcd3b02350eae0c68c8901a205721b7cc9306990346043807f06662dda058c82b12b500660688646802f005c00c80b0869f00ac3c64277882e09da19cc7c1128e098447b432b875605fa09ec59f027909a619589ac8203143c5e08bb914ea0e6c22b40a784d2316a026c101014e0132106c9db041a18ea00bcbcd002e29da010c6e30a1e072c01040af869e21aa010c4590f060dbc19c80af14ee00845334339947a2af400f833915690dbe53f80af15810ce62668ac106de2af2195c339065621da0ebcbdf1712075c54044598b522f645e48b8500422afa109c213136d115e5e08a7517722e0c00f888e87ab0f54491444f90d60c6443143fd8a0a0f9a1f9c4df11a50a2606a828886e30dc45dc424d82aa0054222413b8a1a0932005c00b027630c2028c01f00a10eee183813a856b0ad45a4428b81aa0a2a19dc7fb12b90cd618c832f12850a864bd8947066a206214cc29905410496092895d06762032092c32d02490ede14b8b5887030edc1dd85070c790856015821486531b8c346838910d90a060d283ea82a305440a4817e84bf0d6c06a8d14842b085436c825f0e0d035606a89e28497092c290828084ab09541c083f306510e761ce83fc887320e446184dd118110d657c8b4b053a2e921f6c3ed0996222426d888a88230e94134c4eb04d1103e43c88890782)) (q (ReplayFast.packedGroup 6 0x20f4421883f106a21040c58480800b009c05e855d004e01840028d49065100160138061000210bc085811d0652030405c80610002068409a83c502a6001401ac4b11895009e2fe8035004e05b201ac1f9004f00041d78cd5077e009c216807705aa045408682f105de00940158329045e217c01a4027804e01bc0b640278326330c08a83af000201bc08682d505e600ac1e586e300e201dc66a8025011e0efc217822f012620ec2b2803503b601941d683a7082a037c01385bd05fa168c0dd8443043e14a201cc255007101be03781f881270d2445a832d0fe101be1758115075e00040c981f3035600740378423097203ac06e80930cb2078c0e088ad09a6011c05f82690bda0674052828d053102fe01580be81bb0f2c037c19305d601bc04983bf0056231c45587ef07b622ca037c3af05d607cc000842f03560074086811502de34840e088ad093e12842b180470bf2106c06e806f02d6094c14c406f800210bc20d808f139201ba075c00119a9037e06f830881cb168c2ce830881bf0c2c10640bf917a22a445888c30fda02fc46240d98342012c00d409187f6005a035c2190ba10156168879d085d011e24a822080771104208401f87a204f2000c00100761f8400f80610856042c2148001007601640c980e900ba02141bc8317031e064404883bf0172011c1d882810342090c1b7404788ba05fc16c81c5069900ee023801f00b20004074803b0216036400a83b101760b1c3e1805500d5036600f810b008e02d400080e900760564024815081970ddc0dc4047803e018406581a3113e011a065c01f0216000403086e307620dfc3464091823a007a035c3f701bd0146042815902a20a6c2e185c90b55007e00083af00f6020407480910326330c00083af0102007c00a810d007601dc0748025011e0fac3718051010a0ecc0358075836e1a32035c0510002018e1d7808506510146000801f002a02840b7803b075e03a404280378dc600ac17681a6803f0004086803b075e01dc07480250326052432140178ce60362000c037002e02f405a806100ba016400080f703260d6c510841f023a018c00f81a100360354682813a803f018415d819304be003c15e83b4802f007c028801703ca21e200bc051083e10ac00f803b05c6005a028c115006e01ac000842b003e03dc01d81930ece107c2148cc30dc6020c1ad808f00a221e403a801503b612e40a385ae80eb08cc63385ae80a31b8c1df82d500ea014437181db1a0e0d441c9825b0cca0cb41ce886f09ee21d203ac23318ce1c72035c00101ee0d6c01b819300d603ac0a7406b806e007c000819301ee10a43b382d5083e0d6c01d8329097200d408883bf075500d6371865907121a3405b808f1886099c176401f800203dc0c9803706b6288417586bb08b603940da81ee800300dc00f80bd016a018402e80590002005403b803b07c2064c0658035042e01f403a80e50666107c215806b05ba041c0ee406b804a05fc08482d9071500d601b801f016a017402c8001002a064c07a806b00ea0ccc01a40f5803e018412783288197047400f403582a6235a00fc037025a020c03e8001002a00ec1f080ab083e10ac06581eb080a102c072803501ea0b6400f80178dc6005c1bb871c81eb032c0fc401f803e16cc150401f94ea2ee45e284bf003d032e1d98193198600dc09686e3016e03d401d81150856107c03e8001002a020c1998077032608dc012817f039e08dc00a81df097204fc0658d0303ad077e68380f0839f0c1c14240f581ea0eca0cfc5c319f503d601d8115083e000407a413f80ae0c42096c12d022a05b408a81f8825b04b409f816d83ca00ac41d413f876604b60fc803b0852107c000819305aa03d452a8111805608ba07ac1f300a312e4176400180a2044c21584290002107c18b86e30222079407a4111800207e2028c051000200dc03e80830122018401b8233049e000418b86e3083e10a4215800f01e904266aa82df093e129411140f5881e03d2048c6e303d628dc062405180a2018401b80b500ba0164015812c80a300045b1813f077e0004215841f08520c5c37181f903ca03d2000c1150001007e028801f06c901be02281fc800304741d985fd000200dc01d8077004a043404782590466319c17880ab02de01bc1a581390122067c62d805703f902460e183e1020501be01b81f3034200ec03b8025021a023c178841f00de16942cf854b0a8a09241e3839e80df00dc1198c6702de00ec03b8025021a023c12c81c307c202ac0814001813e00dc03b803b03260004088810900ba01a6012814e8003000401b806b00d200ec129805505e900061d9834706b2064c17a82670272032401b80910002319c0b781f3115a070411481fc806f027c01b806f047900de371842b198e01840378113079200ac038803715f22f041578b4a82770b2c16784d3114501be1d7806100de042c1bf87aa80e322ec21c857707e501be21589b900c201640bb81750792064c37180c5026a0d1c11c806f00e20ed406a82e307da10d2096c347008e089a08fc2970f460eda079c4b9027503b60bb817501aa13a201dc0ed01e601ec04080e90076064c20f8caf092a127430a8d55017602d405e87e281e7064c01d80ed01e6018402e805901d21004214842b025a115412186ed0dce0ac415e86f505b6) (q (ReplayFast.packedGroup 6 0x740668263069d008601081f503a60fb4320883a8033133c2f6846d0b6616c46718017033e102c1ff8591003230fc662802b0a2a22cc4578319005b2eec5de8bbf06ea2ee2013c5b3060a17a2012c5510b3e01aa00bc5c104d9005629d8a1513fd00463fa877704c22032007c38906d22272006c5b51879001601588b313b22322000c0010226003c0068005003a06ac031400f80c2003400e81ab03ee0454000c005001a05dc0078cf100ee000466a8024801f00340008015001e01dc67b8024801f003400a8061003a06ac1948005068a00340bb814d002a000400b8aa3102a155421684251aaa00140068177029a173c0be835d000200440074017802a00141a2800d02ee053418b811d00c200341ac85c306b6173423281d5077e12242c1834c802b00340028001075e01dc0408015001a05ec0be8051000900561bd802480230e8c238400d800a003400880b5017600540a4847a8023064c0d68005001a02e403086e308f603141d8400f831e3302006c19319860ebc05b80050002064c00b800f075e02dc002807b0102064c00681eb1912129410d400d801e00341d780b7000a01ec0408001021a15fc17a81d902a2052c2a8812909ea009c67180d90439003e1d780b7000a00040c9801700220ebc002808500f6020437181f9001d00460068005075e02140008cd5016e04342bf82f502a204a400a82c707f600dc05081c6801b00441d780b705ea0034002807b010a04a404080d90652009e0028129010201ec06c81f280230ebc00281f9016e021403d80810002064c0088017849a0aaa008c6e3001f08540f5400d821a0ebc00280b705ea04a40a88015058e0fec09781d9022a003400782ef0af616040538042801f00141d78085001a1b8c03a82f2801b1f6414c400b85c60d42002c00d001600140bd801102e2044c3be8464800b002c0028193001e027410080c90136042c681884b18890046000803319ee2d8a005c00b0dc6009c00880170172042c212800f04020f14065401780161b8c00b802786ba1c7200bc09f001600340028193070201f40418001041e1b8c06281ea80230f2c00b80b9002203dc1ad800d001600040c9842f00aa312c0d083c5006a04cc0324017801a064c008876701ee0d6c0008381013e0aaa008c00b0022042c05c800f06ba08046338d07078a0dcc0214011801a07941e5800b10f20004002800d03260ea41c08c3f085e03e4005800f06ba0dfc6338d070a1a08cc103820310be010c0ab8011008a09bc67185ac801f1b8c005871c801b0034212810d022a0474005800103261b8c1c0809f00ee335400b81770e3a0ddc286800e802f064c012817e801f16042bd83bd045a01cc01d400d823a064c66183cb000210bc005800d000a0f24041807d0dc60b840168d57022a01dc01280b7021a04740c982f30aca003c1478091004e035c12383e6801f0efc005800d000a0f24041802d000210bc1798565008e1544371807d05c20054086811500ee009404780b70a72047416a8193070a0eb409b8017037a0bec072821f001e0fc2016c3c9001a0b8400580050dc600042a885a50b3e0f2c1798233022a01dc012811d085e159463385d1075a009a006c0010792335403b810d001a04540c980250c85009e2d781e104b60384138400d82ea064c0bb800d01aa002c0028027034a04740c986e506d60004016842f009a0e1463382c5040603f2016c1a5023a064c372836b021a108c1bb860b07f5009e0ba819302ee003406a81a5023a002c0028001137205ac1b583cb085e013416281ed052100360058115023a00140008027001a05ac1e5802d18ce08cc14c402d885e1b8c179850907ae00b42d7402782ea0474000819319aa030a006c1750635002e04f800500c2331c041807d0002064c00582f1146e07dc0c28165041d002e0308ca9079600140308cc7195207e4086800119aa01dc08a8025011e07cc0d082eb0dc60b541df80830386064c055800b06d604dc09880d501b611cc10f800d0a72011c0e08c670466003c083832a801f040419084370bc611fc331868718fa136c2b9400d84aa0a6411982570205002e00286e300c232a466381f9021a000466a8077022a009404782eb03e6070c10b81930362012c00580ed0aa21654006805703fa28c407884d504e208941af80950c06183433d81fe801b0d0409f82368017001403081f3009606c40068ca9000210bc66381f9021a335403b8115004a023c0d08193098e003c005805703fa01141d080d10b59003e0f9804b0362003426a807d038602ac09c847300ae07f41b983a5046e129c18083dd0071001604f80050326031c03b8069005610b421280270226042c08e806100ba016400086e300e2089c049802514420db41da80fb02a6003c422884310720f040374093800a064c07580c680d3009c03086e300d2027434640718342024a034c071000a065c03b80270226042c02e819300d201c400280eb032d01c60138061000a042c08e8001085e01c41944093801e1b62038c06100ba064c0d08071013a02644038d470b3204ea038c0611a92068402c83c5012606fc42f84a109a601c420d409380c235240d080010326312c01a80d504a210ea038c00103260f141354005804e02e4085806100ba01640028329034235241138153055a1b8c201406f906e) (ReplayFast.packedGroup 6 0x66006827d1a7e0bdc0d581fb0002313c1934017923609e4494401190460c743bb4009801607e40058011001a1e7c00b81af1956033c00c85eb077e319c00d8008804f24c4406895704622572012c9170ffe249c118892a80430bfc4c8401d805a063423b401b801a00ac2ab820b11661454463821313790026008800b019e0efc0068cab0bd61e7c00c805f00b60004100802b0036002401781290c520e42004c02d0012003200bc1f1001500561968319104606cc49f4011801607e4000800b00be016c018800d0402319c2868205040e10341998119005a02a42868001040205fc681822301960ee421183ce801f0c4c1c7400b801e1b8c005800d072a319c1018795087a004400a851d077e005c00e8459066a26f44ae401d803a16542c38335137a1ecc01484490c95002e3718795002215a43c1888710f20f0c0058459015d005601280170dc60e543ca8011002a008200bc0170021005601386e3087a00a4371843d0f6606242f5895d0c960054270803280531ecc0c4841f0066254c2708808804f1b8c21e85eb0b7a003417482730fa61abc3bb82f9003a02b4120864b089a0a7c164812f07fa021c65a4025801a1b8c1ca8795002215a417186e30f0617ac446886b0b7a073417c8863063e0d4422b8878804317ac2de86e3072a1e540088569001a0b64010878310d6221c44681cd05f221e443183c3145900862f585bd0dc6003421e8021004a062c13987d30f521f2435789cb0eee192c17c83d3003a0a7c12040218bd616f43718021004b1ecc48d80b300650086006818b04e61f4c3d486af0eee0be400e831f0a2e1e9c31981d113cd00760148930802f15a41714011802e222c00887d104e6256a008c01711161b8c0088994802f00040938040802309d44ad400f80020102006c00f003a00dc02b86e308f2005c371803500220034214833102f2107c01d87c880231b8c006842906621ecc00883c300490046371803d0bd6005c2df87b3001a009c00884290662239c04b8035069e143c1598037003a0d9c012818901d206340a1891b05d603fc1528209009e0fac4df845d00ee056c01088d1062e11342348038807b007401b80570a31009e00686e3007a003420f86e3006a177c01287b31a62198c329802706fa00744a984b91a76104c23a891a804f34ec3718035003a00dc02b8479002e00940068027007b10a419840278dc61ecc1e1850f056611e41b38a2f1a72079c16a882b12aa24c410480ff198a0a0c013801a8077098447f400d803a00dc02b8479001900d601b819a801b1b8c01a87b3006e256c01d8017003a00f4198818913fe198c343829312360bac006403d806e006400e40358dc600ec01b8017003a00d41728a0500320cc201dc8fd0f8d003601680370aa21b8c1a7801d041207c40fc803f00762cec151800d056900ee00e81f9004a33dc0f880370aa214fc3718317007600d41728bcf17be0e341cb8bd711aa12e41c18803066100ee18b86e3002e254401b895b003a07e401286e30f66239c04b804f069e34ec00c80cf06620efc19b89bf064a20ac03b8831126100360068105021e1a5411a40398552343a01bc127001f0004007403590021f42019c2e70f8100c601582a6800f080c1868175000d00be02d805f011500b6000835d0b9e170c28c800e805309cc3d7402781460e8a012c001067100860c68454803f007c2f285db132d007e4ac85d712b9005e00b87d2803b000419e40198be20d5a00bc90704c22572006c00d0079003e6b18d650cd90036115801d03560d74000817302410026054847a800f33b434440058586001465d848f0bda11b41e5800902c60574218812b000e0b842d5830518ce0c3a003c00508da32ec247800902ba04a4097812b02ee058c21883cb000e17b400b84270842007c1ec8c8b004e1044006800e802f10a4002846d197600240b1843102c20f2c00385ed005a0a9c00c889e801f095423e400d81e6045a004ccbb0796001c002848f0bda11b4006802f0042003c0ca834509ce021c643815f0b6201b4293817507d616341de8387070a012c6aa80090112047c0f983ec801f11b40078017000a32ec2f6848f02be338c06f8c6719760f2c187400f871210a4017859f0bda108c65d848f0796001c00f8029000a00943b382a5001d00be0068cbb079600142f6846d0b6618c42d583450042163c2c5827f049614bc12a8052801b32ec1e585ed08da00bc1708cd500620d143188c8b0b5610740e4808d04ba172400680a700cd00be002846d02c634f42d94019800a32ec247846d068a0062016c49f092e33cc1a940198c760062014c48f005202f42434021800a11b4024401984220572002c019004200b40028345010a08ea002c6e307320012010c019004200b62f6837318ba06541a18c76804300642f6846d00422e8c016819f19c6005c05381a90476310c1a7402d868a319c1a74021885217b4236802d00423172016c3ff190a162c2d54021868a0e240698429003217b42c78079082e09dc1158370803332ec00c802d187e01fc0a2802f085a04541a284cf091e17b423684e7033e16cc2d88ce308160ffc02385270b2213e41668113004230c42ff402183ea074c16c8020805b0d8c00c4021889e00b200cc115085a00642148155197630fc247800101ce044c07180210356)))) (q (q (ReplayFast.packedGroup 4 0x44004801b001a00a400082d5003e0d840c387d1064e1ea40b487af00430cfc1018236802b005413c87ae803314ac31c898e800f0044006827b04fa009419f8006802300040108011004e165400c40278042002400583270036009c00b802d05e2256c0b48037126100b6004800b05e20084193802704f2006c00b899502d200dc49f40278042006c193800900161ea417887d102d200dc3d74025805a1eba010c00d19fa059c2f5834b004207ec11b402182ce17ac00481250be20b5400d8127019e0efc0108027004a26f40e5403799fa0032017c59506ce14f44d982790fa10066006802f052a00040178019001a24c43d7827910a624fa017c029005e0064092895d128626640c185170c66187c01b8001064d00de00682030016313c63681ab035e05d4495835504f60c542de8caa805b09e449f4019803200b4006800100361ea44298016805f0b54004402d857600a4017802d05ae02c2017c181030600043d9402d82460c8c13e800d005e18bc311802c805f09f40918323005e31e401b83e30a2e2644211898a806f00344ad80359a7e00ce0d58d06805f09f4006861d0c4a00b617b81fb18cd00a600482f100150066005801913320bc4004401992ba060c19181230bc20b941b086330c5e187c31180191256006e00582eb0011) (ReplayFast.packedGroup 3 0x4419a863505f10016006800b0052002400082d5038608fc015801b002a001431986190c3e1a1c00c8327005e007c00b8279000e265434882b906aa0adc2ad80ef00460c0c25b811a803f00a4006800b0012000400c8327005e005400286330d0e187c30c801b05aa070c11f802b0fa21f3c3d4855b000e0c0c16082bf05720adc26b84d901de008c0cc4019801a00440148001002a0014319861f003606cc00c87d10f5200d43d74019801200340148001002a0014319861f00360b5400b8279000e26540198354802b0034008800106320cbc19381b300290016008800900020b5431c801f000a00640c387cc803f)) (q (ReplayFast.packedGroup 2 0x246c01081691261000e006850d001a002c0018006801f00a44ad40038006004c00740078022003400583450402001c0d8823d046e021c12283330039001e683800c800b0034002850508f2006c004800d000a32ac014800d000e0b5400280110b7a17c417c801515c226f200ac9910396249a003c00d000a) (q (ReplayFast.packedGroup 1 0xc2002c02b000600a4465802b00061b8c3c788b3030e002416a8459119a35143198687003622ac29e814080070014007800500062574008800d0036) (ReplayFast.packedGroup 0 0x280030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18363 : (runProg 6 (evenMask 217) (s18363,get4 s18363 0) p18363).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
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
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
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
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h38 h76 h82 h88 h90 h96 h100 h102 h103 h108 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u103 (R u79 Z2447 79) 103) 127)
  have good : Claims4 f s18363 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z5123,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1048,(R Z6338 u116 116),Z1048,Z1048⟩,⟨(R u108 Z2173 108),Z7755,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3395⟩,⟨⟨Z284,(R Z5275 u100 100),Z284,Z284⟩,⟨(R u26 Z1242 26),Z6828,(R u26 Z1242 26),(R u26 Z1242 26)⟩,(R Z2476 u44 44),Z3830⟩,⟨⟨(R u79 Z556 79),(R (R Z5477 u38 38) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1479,(R Z7126 u118 118),Z1479,Z1479⟩,(R u127 Z2837 127),(R (R Z4278 u38 38) u102 102)⟩,⟨⟨(R u15 Z760 15),(R Z5786 u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1789,Z7321,Z1789,Z1789⟩,(R u108 Z3116 108),(R Z4774 u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5161 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1083,(R Z6562 u118 118),Z1083,Z1083⟩,⟨(R u108 Z2274 108),(R Z7837 u116 116),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3579⟩,⟨⟨(R u79 Z340 79),(R Z5317 u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1298 26),(R Z6878 u116 116),(R u26 Z1298 26),(R u26 Z1298 26)⟩,(R u113 Z2531 113),Z3882⟩,⟨⟨Z618,(R Z5605 u96 96),Z618,Z618⟩,⟨(R u26 Z1505 26),Z7169,(R u26 Z1505 26),(R u26 Z1505 26)⟩,(R (R (R Z2911 u88 88) u116 116) u118 118),Z4368⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5958,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u103 Z1911 103),(R (R Z7486 u116 116) u118 118),(R u103 Z1911 103),(R u103 Z1911 103)⟩,Z3213,Z4809⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5203,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1130 24),Z6722,(R u24 Z1130 24),(R u24 Z1130 24)⟩,Z2341,Z3639⟩,⟨⟨Z397,(R Z5379 u100 100),Z397,Z397⟩,⟨Z1364,(R Z6979 u116 116),Z1364,Z1364⟩,(R u49 Z2550 49),Z4040⟩,⟨⟨Z694,(R (R Z5678 u38 38) u102 102),Z694,Z694⟩,⟨Z1535,(R Z7218 u82 82),Z1535,Z1535⟩,(R u26 Z2984 26),(R Z4550 u96 96)⟩,⟨⟨Z969,(R Z6102 u82 82),Z969,Z969⟩,⟨Z2047,(R Z7640 u116 116),Z2047,Z2047⟩,(R u127 Z3250 127),(R (R (R Z4859 u38 38) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z5247 u96 96),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u24 Z1190 24),(R (R Z6761 u82 82) u116 116),(R u24 Z1190 24),(R u24 Z1190 24)⟩,Z2367,Z3759⟩,⟨⟨(R u26 Z478 26),(R (R Z5445 u38 38) u102 102),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1403,(R Z7049 u82 82),Z1403,Z1403⟩,Z2667,Z4206⟩,⟨⟨Z721,(R Z5739 u96 96),Z721,Z721⟩,⟨Z1629,(R Z7251 u82 82),Z1629,Z1629⟩,(R u127 Z3056 127),Z4684⟩,⟨⟨Z985,(R Z6186 u82 82),Z985,Z985⟩,⟨Z2136,(R Z7687 u118 118),Z2136,Z2136⟩,(R u63 Z3271 63),Z5058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5137,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1057,Z6414,Z1057,Z1057⟩,⟨(R u108 Z2177 108),Z7765,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3488⟩,⟨⟨Z294,(R (R Z5282 u38 38) u102 102),Z294,Z294⟩,⟨(R Z1285 u90 90),(R Z6836 u116 116),(R Z1285 u90 90),(R Z1285 u90 90)⟩,(R u108 Z2491 108),Z3861⟩,⟨⟨(R u76 Z599 76),Z5491,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1491,Z7133,Z1491,Z1491⟩,(R u127 Z2847 127),Z4306⟩,⟨⟨(R u15 Z767 15),(R (R Z5801 u38 38) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1815 u100 100),Z7342,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u63 Z3140 63),Z4782⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5179,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1089 24),(R Z6590 u116 116),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R (R Z7852 u116 116) u118 118),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3595⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R Z5342 u100 100),(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨(R u26 Z1302 26),(R Z6906 u82 82),(R u26 Z1302 26),(R u26 Z1302 26)⟩,(R u113 Z2535 113),Z3982⟩,⟨⟨(R u79 Z645 79),(R (R Z5622 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1510,(R (R Z7185 u82 82) u116 116),Z1510,Z1510⟩,(R u113 Z2943 113),Z4468⟩,⟨⟨Z887,Z5990,Z887,Z887⟩,⟨(R u103 Z2006 103),Z7584,(R u103 Z2006 103),(R u103 Z2006 103)⟩,Z3222,(R (R Z4829 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5207,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1174,Z6735,Z1174,Z1174⟩,(R Z2345 u111 111),Z3651⟩,⟨⟨(R Z404 u88 88),(R (R Z5387 u38 38) u102 102),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1381,(R Z6998 u116 116),Z1381,Z1381⟩,Z2594,Z4132⟩,⟨⟨Z705,(R (R Z5713 u96 96) u100 100),Z705,Z705⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z7227 u82 82),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,Z3003,(R Z4580 u100 100)⟩,⟨⟨Z973,Z6122,Z973,Z973⟩,⟨(R u103 Z2064 103),Z7645,(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R u127 Z3256 127),(R (R Z4870 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5258 u96 96) u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1194 24),(R Z6776 u116 116),(R u24 Z1194 24),(R u24 Z1194 24)⟩,Z2381,Z3763⟩,⟨⟨(R u76 Z498 76),(R Z5457 u96 96),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1412,Z7097,Z1412,Z1412⟩,(R u49 Z2707 49),(R (R Z4218 u38 38) u102 102)⟩,⟨⟨(R u15 Z731 15),(R Z5745 u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7256 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z3071,Z4712⟩,⟨⟨(R u24 Z989 24),(R Z6202 u82 82),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2144,(R Z7695 u118 118),Z2144,Z2144⟩,(R u127 Z3291 127),Z5070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5144 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1072,Z6446,Z1072,Z1072⟩,⟨(R Z2212 u44 44),Z7781,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3496⟩,⟨⟨(R Z298 u102 102),Z5296,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u26 Z1290 26),Z6844,(R u26 Z1290 26),(R u26 Z1290 26)⟩,(R Z2504 u111 111),Z3868⟩,⟨⟨(R u76 Z605 76),Z5504,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1496,(R Z7142 u116 116),Z1496,Z1496⟩,(R u24 Z2872 24),(R Z4328 u96 96)⟩,⟨⟨(R u79 Z788 79),(R (R Z5812 u38 38) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1824,Z7433,Z1824,Z1824⟩,(R u127 Z3154 127),Z4792⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5191,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1095,Z6670,Z1095,Z1095⟩,Z2295,Z3615⟩,⟨⟨(R u24 Z369 24),(R (R Z5363 u96 96) u100 100),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u26 Z1306 26),(R (R Z6914 u82 82) u116 116),(R u26 Z1306 26),(R u26 Z1306 26)⟩,Z2541,(R Z4006 u96 96)⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5654 u38 38) u96 96) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1514,(R Z7193 u82 82),Z1514,Z1514⟩,(R u113 Z2953 113),Z4500⟩,⟨⟨Z949,(R Z6022 u118 118),Z949,Z949⟩,⟨(R u103 Z2013 103),Z7596,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R Z3227 u118 118),(R (R Z4849 u96 96) u100 100)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5215,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1180 u88 88),Z6747,(R Z1180 u88 88),(R Z1180 u88 88)⟩,Z2351,Z3718⟩,⟨⟨(R u65 Z440 65),Z5400,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1392,(R (R Z7034 u116 116) u118 118),Z1392,Z1392⟩,(R u113 Z2634 113),Z4172⟩,⟨⟨Z711,(R (R (R Z5718 u38 38) u96 96) u102 102),Z711,Z711⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z7238 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R Z3014 u90 90),(R (R Z4604 u38 38) u102 102)⟩,⟨⟨(R u24 Z977 24),Z6146,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2084,Z7653,Z2084,Z2084⟩,(R u127 (R Z3263 u111 111) 127),(R (R Z4874 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5264 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1198 24),(R Z6791 u118 118),(R u24 Z1198 24),(R u24 Z1198 24)⟩,(R Z2395 u102 102),Z3769⟩,⟨⟨(R u15 Z531 15),(R Z5461 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u76 Z1440 76),Z7106,(R u76 Z1440 76),(R u76 Z1440 76)⟩,(R u113 Z2744 113),Z4242⟩,⟨⟨(R u79 Z745 79),(R Z5750 u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1736,(R (R Z7275 u82 82) u116 116),Z1736,Z1736⟩,(R Z3094 u44 44),Z4728⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R Z6226 u82 82) u118 118),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2154,(R Z7732 u118 118),Z2154,Z2154⟩,(R u127 Z3298 127),Z5081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5148 u38 38) u100 100) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1077 24),Z6494,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u108 Z2224 108),(R (R Z7794 u116 116) u118 118),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3566⟩,⟨⟨(R u79 Z328 79),Z5309,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1294 26),(R Z6853 u116 116),(R u26 Z1294 26),(R u26 Z1294 26)⟩,(R u113 Z2527 113),Z3876⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R (R Z5598 u96 96) u100 100),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨(R u26 Z1501 26),Z7159,(R u26 Z1501 26),(R u26 Z1501 26)⟩,(R (R (R Z2907 u88 88) u116 116) u118 118),Z4348⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5816 u38 38) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1831,(R Z7450 u116 116),Z1831,Z1831⟩,Z3197,(R Z4803 u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5198 u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),(R Z6710 u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,Z2330,Z3620⟩,⟨⟨Z386,(R Z5371 u96 96),Z386,Z386⟩,⟨(R u26 Z1311 26),(R Z6944 u118 118),(R u26 Z1311 26),(R u26 Z1311 26)⟩,(R u49 Z2546 49),Z4028⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5663 u38 38) u100 100) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u26 Z1518 26),(R Z7201 u82 82),(R u26 Z1518 26),(R u26 Z1518 26)⟩,Z2965,(R (R (R Z4520 u38 38) u96 96) u102 102)⟩,⟨⟨Z964,Z6050,Z964,Z964⟩,⟨(R (R u103 Z2027 103) u111 111),Z7633,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,(R u63 Z3237 63),(R Z4854 u96 96)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z5237 u100 100),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u24 Z1186 24),(R Z6752 u82 82),(R u24 Z1186 24),(R u24 Z1186 24)⟩,Z2358,Z3739⟩,⟨⟨(R u65 Z449 65),Z5436,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1396 26),(R Z7043 u82 82),(R u26 Z1396 26),(R u26 Z1396 26)⟩,Z2658,Z4190⟩,⟨⟨Z717,(R (R (R Z5722 u38 38) u96 96) u102 102),Z717,Z717⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z7245 u82 82) u116 116),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u63 Z3024 63),(R (R Z4616 u38 38) u102 102)⟩,⟨⟨(R u24 Z981 24),Z6166,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2131,(R Z7670 u116 116),Z2131,Z2131⟩,(R u63 Z3267 63),Z4891⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R (R Z5268 u38 38) u100 100) u102 102),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u24 Z1202 24),Z6820,(R u24 Z1202 24),(R u24 Z1202 24)⟩,(R u63 (R u15 Z2417 15) 63),Z3795⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z5470 u100 100),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1470,(R Z7115 u116 116),Z1470,Z1470⟩,(R Z2778 u38 38),Z4252⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5759 u38 38) u100 100) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R (R Z7290 u82 82) u116 116) u118 118),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u108 Z3100 108),Z4765⟩,⟨⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z6290,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨(R u108 Z2164 108),(R Z7739 u118 118),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3352,Z5100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5127 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1051,Z6346,Z1051,Z1051⟩,⟨(R u108 Z2174 108),(R Z7756 u116 116),(R u108 Z2174 108),(R u108 Z2174 108)⟩,Z3452⟩,⟨⟨Z285,(R Z5276 u100 100),Z285,Z285⟩,⟨Z1273,Z6829,Z1273,Z1273⟩,(R Z2477 u44 44),Z3854⟩,⟨⟨(R u79 Z557 79),(R (R Z5478 u38 38) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1481,Z7127,Z1481,Z1481⟩,(R u127 (R u103 Z2840 103) 127),Z4298⟩,⟨⟨(R u15 Z761 15),(R (R Z5797 u38 38) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u103 Z1808 103),Z7332,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R Z3119 u116 116),(R (R Z4775 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5162 u38 38) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1085,Z6566,Z1085,Z1085⟩,⟨(R u108 (R u76 Z2275 76) 108),Z7839,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z3589⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R (R Z5318 u38 38) u102 102),(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨(R u26 Z1299 26),Z6880,(R u26 Z1299 26),(R u26 Z1299 26)⟩,(R u113 Z2532 113),Z3885⟩,⟨⟨(R u15 Z621 15),(R Z5606 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u26 Z1506 26),(R Z7171 u116 116),(R u26 Z1506 26),(R u26 Z1506 26)⟩,Z2912,(R (R Z4436 u38 38) u102 102)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5962 u82 82),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u103 Z1912 103),Z7567,(R u103 Z1912 103),(R u103 Z1912 103)⟩,Z3215,Z4810⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5204,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1133 24),(R Z6728 u116 116),(R u24 Z1133 24),(R u24 Z1133 24)⟩,(R Z2342 u111 111),Z3641⟩,⟨⟨(R Z400 u88 88),(R Z5380 u100 100),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1366,Z6981,Z1366,Z1366⟩,(R u49 Z2551 49),Z4044⟩,⟨⟨Z695,(R (R Z5679 u38 38) u102 102),Z695,Z695⟩,⟨Z1536,(R Z7220 u82 82),Z1536,Z1536⟩,Z2992,(R (R (R Z4556 u38 38) u100 100) u102 102)⟩,⟨⟨Z970,Z6106,Z970,Z970⟩,⟨Z2048,(R Z7641 u118 118),Z2048,Z2048⟩,(R u127 Z3252 127),(R Z4861 u100 100)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z5249 u38 38) u102 102),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u24 Z1191 24),(R (R Z6762 u82 82) u118 118),(R u24 Z1191 24),(R u24 Z1191 24)⟩,Z2377,Z3760⟩,⟨⟨(R u76 Z486 76),Z5451,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u26 Z1405 26),(R (R Z7050 u82 82) u116 116),(R u26 Z1405 26),(R u26 Z1405 26)⟩,Z2669,(R Z4210 u96 96)⟩,⟨⟨Z722,(R Z5740 u96 96),Z722,Z722⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7253 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u127 Z3061 127),Z4692⟩,⟨⟨Z986,(R Z6190 u82 82),Z986,Z986⟩,⟨Z2141,Z7688,Z2141,Z2141⟩,(R u63 Z3272 63),(R Z5062 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5138 u96 96) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1063,Z6434,Z1063,Z1063⟩,⟨(R u108 Z2178 108),(R (R Z7766 u116 116) u118 118),(R u108 Z2178 108),(R u108 Z2178 108)⟩,Z3489⟩,⟨⟨(R Z295 u102 102),(R (R Z5283 u38 38) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1286 u90 90),(R Z6837 u118 118),(R Z1286 u90 90),(R Z1286 u90 90)⟩,(R u108 Z2492 108),Z3863⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z5496,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1493,(R Z7134 u116 116),Z1493,Z1493⟩,(R u127 (R u103 Z2849 103) 127),Z4308⟩,⟨⟨(R u15 Z768 15),(R (R Z5805 u38 38) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1819,Z7352,Z1819,Z1819⟩,(R u127 Z3151 127),Z4784⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5183,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1090 24),(R Z6594 u118 118),(R u24 Z1090 24),(R u24 Z1090 24)⟩,(R u108 (R u76 Z2284 76) 108),Z3596⟩,⟨⟨Z353,(R (R Z5343 u38 38) u102 102),Z353,Z353⟩,⟨(R u26 Z1303 26),(R Z6907 u82 82),(R u26 Z1303 26),(R u26 Z1303 26)⟩,(R u113 Z2537 113),Z3984⟩,⟨⟨(R u79 Z646 79),(R (R Z5624 u38 38) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u26 Z1511 26),(R Z7190 u82 82),(R u26 Z1511 26),(R u26 Z1511 26)⟩,(R u113 Z2946 113),(R Z4470 u96 96)⟩,⟨⟨Z917,Z5994,Z917,Z917⟩,⟨(R u103 Z2007 103),(R Z7585 u116 116),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R Z3224 u118 118),Z4835⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5211 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1176 u88 88),Z6738,(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R Z2347 u111 111),Z3652⟩,⟨⟨(R Z405 u88 88),(R (R Z5388 u38 38) u102 102),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1388,(R Z6999 u118 118),Z1388,Z1388⟩,(R u49 Z2597 49),(R Z4146 u96 96)⟩,⟨⟨Z706,(R (R Z5714 u96 96) u100 100),Z706,Z706⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z7235 u82 82) u116 116),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,Z3008,(R Z4588 u100 100)⟩,⟨⟨Z974,Z6126,Z974,Z974⟩,⟨(R u103 Z2065 103),Z7646,(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u127 Z3257 127),(R (R Z4871 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R Z5259 u38 38) u96 96) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1195 24),Z6783,(R u24 Z1195 24),(R u24 Z1195 24)⟩,Z2384,Z3764⟩,⟨⟨(R u76 Z500 76),(R Z5458 u96 96),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u76 Z1428 76),Z7098,(R u76 Z1428 76),(R u76 Z1428 76)⟩,(R u113 Z2738 113),(R (R Z4220 u38 38) u102 102)⟩,⟨⟨(R u79 Z742 79),(R Z5747 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7262 u82 82) u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z3086,Z4716⟩,⟨⟨Z990,(R Z6210 u82 82),Z990,Z990⟩,⟨Z2145,(R Z7702 u116 116),Z2145,Z2145⟩,(R u127 Z3292 127),Z5071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5145 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1074,Z6454,Z1074,Z1074⟩,⟨(R Z2214 u44 44),Z7783,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3498⟩,⟨⟨(R Z299 u102 102),Z5297,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u26 Z1291 26),(R Z6845 u116 116),(R u26 Z1291 26),(R u26 Z1291 26)⟩,(R u49 Z2524 49),Z3873⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z5506,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1497,Z7144,Z1497,Z1497⟩,(R u24 Z2875 24),(R Z4332 u100 100)⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z5813 u38 38) u102 102),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1825,(R Z7442 u118 118),Z1825,Z1825⟩,(R u127 Z3166 127),Z4796⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5193,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1110,(R Z6690 u116 116),Z1110,Z1110⟩,Z2300,Z3616⟩,⟨⟨Z375,(R (R (R Z5364 u38 38) u96 96) u102 102),Z375,Z375⟩,⟨(R u26 Z1307 26),(R (R Z6915 u82 82) u118 118),(R u26 Z1307 26),(R u26 Z1307 26)⟩,(R u49 Z2542 49),(R Z4008 u96 96)⟩,⟨⟨(R u79 Z657 79),(R Z5659 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1515,(R Z7195 u82 82),Z1515,Z1515⟩,(R u113 Z2955 113),Z4504⟩,⟨⟨Z950,Z6026,Z950,Z950⟩,⟨(R u103 Z2022 103),Z7604,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R Z3228 u118 118),(R (R (R Z4850 u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨Z164,Z5218,Z164,Z164⟩,⟨(R u24 Z1183 24),(R Z6748 u82 82),(R u24 Z1183 24),(R u24 Z1183 24)⟩,Z2352,Z3719⟩,⟨⟨(R u65 Z441 65),Z5415,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1393,(R Z7040 u82 82),Z1393,Z1393⟩,(R u113 Z2635 113),Z4176⟩,⟨⟨Z712,(R (R (R Z5719 u38 38) u96 96) u102 102),Z712,Z712⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7239 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R Z3015 u90 90),(R (R Z4608 u38 38) u102 102)⟩,⟨⟨Z978,Z6154,Z978,Z978⟩,⟨Z2110,Z7654,Z2110,Z2110⟩,Z3264,(R (R Z4875 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5265 u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1199 24),Z6817,(R u24 Z1199 24),(R u24 Z1199 24)⟩,(R Z2396 u102 102),Z3773⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5462 u96 96),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R (R Z1442 u90 90) u96 96),Z7107,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,(R u113 Z2745 113),Z4244⟩,⟨⟨(R u79 Z747 79),(R Z5751 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1737 u38 38),(R (R Z7276 u82 82) u118 118),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R Z3095 u44 44),Z4732⟩,⟨⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z6230 u82 82),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2155,Z7734,Z2155,Z2155⟩,(R Z3316 u96 96),(R Z5091 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5154 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1078 24),Z6498,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R Z2241 u111 111),(R Z7795 u116 116),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3572⟩,⟨⟨(R u79 Z331 79),Z5310,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1295 26),(R Z6854 u118 118),(R u26 Z1295 26),(R u26 Z1295 26)⟩,(R u113 Z2528 113),Z3879⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R (R (R Z5599 u38 38) u96 96) u102 102),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1502,(R Z7160 u116 116),Z1502,Z1502⟩,(R (R (R Z2908 u88 88) u116 116) u118 118),Z4356⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5847,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1834,(R Z7458 u116 116),Z1834,Z1834⟩,Z3200,(R (R Z4804 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5199 u38 38) u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z6714 u82 82),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,Z2331,Z3632⟩,⟨⟨Z390,(R (R (R Z5373 u38 38) u100 100) u102 102),Z390,Z390⟩,⟨Z1341,Z6959,Z1341,Z1341⟩,(R u49 Z2547 49),Z4032⟩,⟨⟨Z669,(R (R Z5675 u38 38) u102 102),Z669,Z669⟩,⟨(R u26 Z1519 26),(R Z7215 u82 82),(R u26 Z1519 26),(R u26 Z1519 26)⟩,Z2977,(R Z4540 u96 96)⟩,⟨⟨Z965,Z6062,Z965,Z965⟩,⟨(R (R u103 Z2028 103) u111 111),Z7635,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,(R u63 Z3247 63),(R Z4855 u96 96)⟩⟩,⟨⟨⟨(R u76 Z175 76),Z5241,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u24 Z1187 24),(R Z6753 u82 82),(R u24 Z1187 24),(R u24 Z1187 24)⟩,Z2360,Z3741⟩,⟨⟨(R u65 Z450 65),Z5440,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1398 26),(R Z7044 u82 82),(R u26 Z1398 26),(R u26 Z1398 26)⟩,Z2664,Z4194⟩,⟨⟨Z718,(R (R (R Z5723 u38 38) u96 96) u102 102),Z718,Z718⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z7246 u82 82) u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u63 Z3025 63),(R (R Z4620 u38 38) u102 102)⟩,⟨⟨(R u24 Z982 24),(R Z6170 u82 82),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2133,Z7672,Z2133,Z2133⟩,(R u63 Z3268 63),Z4898⟩⟩,⟨⟨⟨Z275,(R Z5271 u100 100),Z275,Z275⟩,⟨Z1235,Z6822,Z1235,Z1235⟩,(R u63 (R u15 Z2420 15) 63),Z3813⟩,⟨⟨(R u79 Z550 79),(R Z5471 u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1471,Z7117,Z1471,Z1471⟩,Z2806,Z4256⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5760 u38 38) u100 100) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1762 u100 100),(R (R Z7291 u82 82) u116 116),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u108 Z3107 108),Z4768⟩,⟨⟨Z1023,Z6298,Z1023,Z1023⟩,⟨(R u108 Z2165 108),Z7740,(R u108 Z2165 108),(R u108 Z2165 108)⟩,Z3359,Z5101⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5134,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1052,Z6406,Z1052,Z1052⟩,⟨(R u108 Z2175 108),Z7758,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3456⟩,⟨⟨Z287,(R (R Z5278 u38 38) u102 102),Z287,Z287⟩,⟨(R Z1282 u90 90),Z6830,(R Z1282 u90 90),(R Z1282 u90 90)⟩,Z2478,Z3858⟩,⟨⟨(R u76 Z593 76),(R (R Z5479 u38 38) u102 102),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1482,Z7128,Z1482,Z1482⟩,(R u127 Z2841 127),Z4300⟩,⟨⟨(R u15 Z762 15),(R (R Z5798 u38 38) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u103 Z1809 103),Z7336,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u63 Z3127 63),Z4780⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5163 u38 38) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1087 24),Z6570,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z7841 u116 116),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,Z3591⟩,⟨⟨(R u79 Z343 79),Z5324,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1300 26),(R (R Z6881 u116 116) u118 118),(R u26 Z1300 26),(R u26 Z1300 26)⟩,(R u113 Z2533 113),Z3886⟩,⟨⟨(R u15 Z622 15),(R Z5615 u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u26 Z1507 26),(R Z7176 u82 82),(R u26 Z1507 26),(R u26 Z1507 26)⟩,(R u49 Z2932 49),Z4456⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5970,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1922 u102 102),(R Z7575 u116 116),(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z3216,Z4811⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5205,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1167,(R Z6729 u118 118),Z1167,Z1167⟩,(R Z2343 u111 111),Z3642⟩,⟨⟨(R Z402 u88 88),(R Z5381 u100 100),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1369,(R Z6990 u118 118),Z1369,Z1369⟩,(R u113 Z2575 113),Z4124⟩,⟨⟨Z702,Z5699,Z702,Z702⟩,⟨Z1546,(R (R Z7224 u82 82) u116 116),Z1546,Z1546⟩,Z2997,(R Z4568 u100 100)⟩,⟨⟨(R u24 Z971 24),Z6110,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2049,Z7642,Z2049,Z2049⟩,(R u127 Z3253 127),(R Z4865 u100 100)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5254,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1192 24),(R Z6763 u82 82),(R u24 Z1192 24),(R u24 Z1192 24)⟩,Z2378,Z3761⟩,⟨⟨(R u76 Z489 76),(R (R Z5454 u96 96) u100 100),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u26 Z1407 26),(R Z7052 u82 82),(R u26 Z1407 26),(R u26 Z1407 26)⟩,Z2670,(R Z4212 u96 96)⟩,⟨⟨Z723,(R Z5742 u96 96),Z723,Z723⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7254 u82 82) u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z3063 127),Z4696⟩,⟨⟨(R u24 Z987 24),(R Z6194 u82 82),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2142,Z7693,Z2142,Z2142⟩,(R u63 Z3273 63),(R (R Z5064 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5139 u38 38) u96 96) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1070,(R Z6438 u116 116),Z1070,Z1070⟩,⟨Z2187,(R Z7767 u116 116),Z2187,Z2187⟩,Z3491⟩,⟨⟨(R Z296 u102 102),(R (R Z5284 u38 38) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1287,Z6839,Z1287,Z1287⟩,(R u108 Z2497 108),Z3864⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z5500,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1494,Z7136,Z1494,Z1494⟩,(R u127 (R u103 Z2852 103) 127),Z4310⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z5807 u38 38) u102 102),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1821,Z7411,Z1821,Z1821⟩,(R u127 Z3152 127),(R Z4788 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5189,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1091 24),Z6598,(R u24 Z1091 24),(R u24 Z1091 24)⟩,(R u108 (R u76 Z2287 76) 108),Z3613⟩,⟨⟨(R u24 Z365 24),Z5350,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u26 Z1304 26),(R Z6908 u82 82),(R u26 Z1304 26),(R u26 Z1304 26)⟩,(R u113 Z2538 113),Z3988⟩,⟨⟨(R u79 Z647 79),Z5634,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u26 Z1512 26),(R Z7191 u82 82),(R u26 Z1512 26),(R u26 Z1512 26)⟩,(R u113 Z2947 113),(R (R Z4478 u38 38) u102 102)⟩,⟨⟨Z940,Z5998,Z940,Z940⟩,⟨(R u103 Z2009 103),(R Z7586 u118 118),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R Z3225 u118 118),(R Z4838 u96 96)⟩⟩,⟨⟨⟨Z139,(R Z5212 u100 100),Z139,Z139⟩,⟨(R Z1177 u88 88),Z6739,(R Z1177 u88 88),(R Z1177 u88 88)⟩,Z2348,Z3654⟩,⟨⟨(R u65 Z434 65),(R (R Z5389 u38 38) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1389,(R Z7006 u116 116),Z1389,Z1389⟩,(R u49 Z2598 49),(R Z4152 u100 100)⟩,⟨⟨Z707,(R (R Z5715 u96 96) u100 100),Z707,Z707⟩,⟨(R Z1550 u96 96),(R (R Z7236 u82 82) u118 118),(R Z1550 u96 96),(R Z1550 u96 96)⟩,Z3012,(R (R Z4596 u38 38) u102 102)⟩,⟨⟨(R u24 Z975 24),Z6130,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u103 Z2066 103),(R Z7649 u116 116),(R u103 Z2066 103),(R u103 Z2066 103)⟩,(R u127 Z3259 127),(R (R Z4872 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5261 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1196 24),Z6784,(R u24 Z1196 24),(R u24 Z1196 24)⟩,Z2390,Z3765⟩,⟨⟨(R Z510 u90 90),(R Z5459 u96 96),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1429,Z7100,Z1429,Z1429⟩,(R u113 Z2739 113),Z4238⟩,⟨⟨(R u79 Z743 79),(R Z5748 u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7263 u82 82) u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z3092 u44 44),Z4720⟩,⟨⟨Z1004,(R Z6218 u82 82),Z1004,Z1004⟩,⟨Z2146,(R Z7727 u116 116),Z2146,Z2146⟩,(R u127 Z3293 127),(R Z5078 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5146 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1075,(R Z6482 u116 116),Z1075,Z1075⟩,⟨(R u108 Z2217 108),(R Z7791 u116 116),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3517⟩,⟨⟨Z300,Z5307,Z300,Z300⟩,⟨(R u26 Z1292 26),(R Z6846 u118 118),(R u26 Z1292 26),(R u26 Z1292 26)⟩,(R u113 Z2525 113),Z3874⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z5507,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1499,(R Z7155 u116 116),Z1499,Z1499⟩,(R u24 Z2878 24),(R (R Z4334 u38 38) u102 102)⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z5814 u38 38) u102 102),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1828,Z7443,Z1828,Z1828⟩,Z3177,Z4800⟩⟩,⟨⟨⟨Z88,Z5196,Z88,Z88⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R Z6702 u116 116) u118 118),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,Z2318,Z3618⟩,⟨⟨Z380,(R Z5366 u96 96),Z380,Z380⟩,⟨(R u26 Z1308 26),Z6920,(R u26 Z1308 26),(R u26 Z1308 26)⟩,(R u49 Z2544 49),(R Z4012 u100 100)⟩,⟨⟨(R u79 Z658 79),(R Z5660 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1516,(R (R Z7199 u82 82) u116 116),Z1516,Z1516⟩,(R u113 Z2956 113),Z4512⟩,⟨⟨Z951,Z6030,Z951,Z951⟩,⟨(R (R u103 Z2024 103) u111 111),Z7617,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,(R Z3229 u118 118),(R Z4852 u96 96)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z5219,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u24 Z1184 24),(R Z6749 u82 82),(R u24 Z1184 24),(R u24 Z1184 24)⟩,Z2354,Z3733⟩,⟨⟨(R u65 Z446 65),(R Z5432 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1394,(R Z7041 u82 82),Z1394,Z1394⟩,(R u113 Z2636 113),Z4180⟩,⟨⟨Z714,(R (R (R Z5720 u38 38) u96 96) u102 102),Z714,Z714⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7241 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R Z3016 u90 90),(R (R Z4610 u38 38) u102 102)⟩,⟨⟨Z979,(R Z6158 u116 116),Z979,Z979⟩,⟨Z2116,(R Z7657 u116 116),Z2116,Z2116⟩,(R u63 Z3265 63),Z4885⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5266 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1200 24),Z6818,(R u24 Z1200 24),(R u24 Z1200 24)⟩,(R Z2400 u102 102),Z3774⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5463 u96 96),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1452,Z7108,Z1452,Z1452⟩,Z2775,Z4246⟩,⟨⟨(R u79 Z748 79),(R Z5752 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z7277 u82 82),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,(R Z3096 u44 44),(R Z4757 u96 96)⟩,⟨⟨(R (R Z1020 u82 82) u116 116),Z6242,(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨Z2156,Z7737,Z2156,Z2156⟩,Z3318,(R (R Z5093 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5158 u38 38) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1079 24),Z6534,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u108 Z2269 108),(R Z7820 u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3574⟩,⟨⟨(R u79 Z334 79),Z5312,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1296 26),(R Z6866 u116 116),(R u26 Z1296 26),(R u26 Z1296 26)⟩,(R u113 Z2529 113),Z3880⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R Z5601 u96 96),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1503,Z7162,Z1503,Z1503⟩,(R (R Z2909 u88 88) u118 118),Z4360⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5850,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1837,(R Z7459 u118 118),Z1837,Z1837⟩,Z3209,Z4806⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5201,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u118 118),Z6719,(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,Z2338,Z3633⟩,⟨⟨Z392,(R Z5375 u100 100),Z392,Z392⟩,⟨Z1343,Z6972,Z1343,Z1343⟩,(R u49 Z2548 49),Z4036⟩,⟨⟨Z687,(R (R Z5676 u38 38) u102 102),Z687,Z687⟩,⟨Z1520,(R Z7216 u82 82),Z1520,Z1520⟩,(R u26 Z2978 26),(R Z4542 u96 96)⟩,⟨⟨Z966,Z6066,Z966,Z966⟩,⟨(R (R u103 Z2029 103) u111 111),Z7637,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,(R u127 Z3248 127),(R Z4856 u96 96)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z5243,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u24 Z1188 24),(R Z6754 u82 82),(R u24 Z1188 24),(R u24 Z1188 24)⟩,Z2361,Z3756⟩,⟨⟨(R u65 Z452 65),Z5441,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1399,(R Z7046 u82 82),Z1399,Z1399⟩,Z2665,Z4196⟩,⟨⟨Z719,(R (R (R Z5724 u38 38) u96 96) u102 102),Z719,Z719⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7247 u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u63 Z3037 63),Z4664⟩,⟨⟨(R u24 Z983 24),(R Z6174 u82 82),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2134,(R Z7675 u116 116),Z2134,Z2134⟩,(R u63 Z3269 63),Z4901⟩⟩,⟨⟨⟨Z276,(R Z5273 u100 100),Z276,Z276⟩,⟨(R u26 Z1236 26),Z6823,(R u26 Z1236 26),(R u26 Z1236 26)⟩,Z2454,Z3816⟩,⟨⟨(R u79 Z551 79),(R (R Z5474 u38 38) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1473,Z7124,Z1473,Z1473⟩,(R u63 Z2815 63),Z4266⟩,⟨⟨(R u79 Z754 79),(R Z5770 u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1765,(R (R Z7292 u82 82) u118 118),Z1765,Z1765⟩,(R u108 Z3109 108),Z4769⟩,⟨⟨Z1025,Z6302,Z1025,Z1025⟩,⟨(R u108 Z2166 108),(R Z7751 u116 116),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3372,(R Z5116 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z5135,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1053,Z6410,Z1053,Z1053⟩,⟨(R u108 Z2176 108),(R Z7763 u116 116),(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z3458⟩,⟨⟨Z290,(R (R Z5281 u38 38) u102 102),Z290,Z290⟩,⟨(R Z1283 u90 90),Z6835,(R Z1283 u90 90),(R Z1283 u90 90)⟩,(R Z2479 u44 44),Z3860⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R (R Z5480 u38 38) u102 102),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1490,Z7131,Z1490,Z1490⟩,(R u127 (R u103 Z2846 103) 127),Z4302⟩,⟨⟨(R u15 Z766 15),(R (R Z5800 u38 38) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u103 Z1810 103),(R Z7340 u116 116),(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R u63 Z3128 63),Z4781⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5164 u38 38) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1088 24),Z6578,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u108 Z2280 108),(R Z7850 u116 116),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3593⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R Z5341 u96 96),(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨(R u26 Z1301 26),(R Z6902 u82 82),(R u26 Z1301 26),(R u26 Z1301 26)⟩,(R u113 Z2534 113),Z3980⟩,⟨⟨(R u15 Z634 15),(R (R Z5621 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1509,(R Z7177 u82 82),Z1509,Z1509⟩,(R u113 Z2940 113),Z4464⟩,⟨⟨(R u26 Z875 26),Z5978,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u103 Z2004 103),Z7577,(R u103 Z2004 103),(R u103 Z2004 103)⟩,Z3219,(R Z4827 u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5206,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1168,(R Z6731 u82 82),Z1168,Z1168⟩,(R Z2344 u111 111),Z3644⟩,⟨⟨(R Z403 u88 88),(R (R Z5386 u38 38) u102 102),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1376,Z6992,Z1376,Z1376⟩,(R (R (R Z2593 u82 82) u116 116) u118 118),Z4126⟩,⟨⟨Z703,(R (R (R (R Z5708 u38 38) u96 96) u100 100) u102 102),Z703,Z703⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z7226 u82 82),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,Z3002,(R Z4572 u100 100)⟩,⟨⟨Z972,Z6118,Z972,Z972⟩,⟨Z2050,Z7643,Z2050,Z2050⟩,(R u127 Z3254 127),(R (R Z4869 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5255,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1193 24),Z6767,(R u24 Z1193 24),(R u24 Z1193 24)⟩,Z2380,Z3762⟩,⟨⟨(R u76 Z496 76),(R (R (R Z5455 u38 38) u96 96) u102 102),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u26 Z1409 26),Z7096,(R u26 Z1409 26),(R u26 Z1409 26)⟩,(R u49 Z2706 49),(R Z4214 u100 100)⟩,⟨⟨(R u15 Z727 15),(R Z5744 u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7255 u82 82) u118 118),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z3068,Z4700⟩,⟨⟨(R u24 Z988 24),(R Z6198 u82 82),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2143,(R Z7694 u116 116),Z2143,Z2143⟩,(R u63 Z3274 63),Z5069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5142 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1071,(R Z6442 u118 118),Z1071,Z1071⟩,⟨Z2189,(R Z7779 u116 116),Z2189,Z2189⟩,Z3495⟩,⟨⟨(R Z297 u102 102),Z5295,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u26 Z1289 26),Z6841,(R u26 Z1289 26),(R u26 Z1289 26)⟩,(R u108 Z2498 108),Z3866⟩,⟨⟨(R u76 Z602 76),Z5503,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1495,Z7141,Z1495,Z1495⟩,Z2859,Z4324⟩,⟨⟨(R u79 Z786 79),(R (R Z5811 u38 38) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1822,Z7412,Z1822,Z1822⟩,(R u127 Z3153 127),(R (R Z4790 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5190,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1092 24),(R Z6642 u116 116),(R u24 Z1092 24),(R u24 Z1092 24)⟩,(R u108 (R Z2289 u100 100) 108),Z3614⟩,⟨⟨Z366,(R (R Z5354 u38 38) u102 102),Z366,Z366⟩,⟨(R u26 Z1305 26),(R Z6910 u82 82),(R u26 Z1305 26),(R u26 Z1305 26)⟩,(R u113 Z2540 113),Z3992⟩,⟨⟨(R u79 Z648 79),Z5639,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u26 Z1513 26),(R Z7192 u82 82),(R u26 Z1513 26),(R u26 Z1513 26)⟩,(R u113 Z2952 113),(R (R Z4480 u38 38) u102 102)⟩,⟨⟨Z948,(R Z6018 u116 116),Z948,Z948⟩,⟨(R u103 Z2010 103),Z7587,(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z3226,(R (R Z4840 u38 38) u102 102)⟩⟩,⟨⟨⟨Z141,(R (R Z5213 u38 38) u102 102),Z141,Z141⟩,⟨(R Z1179 u88 88),(R Z6745 u116 116),(R Z1179 u88 88),(R Z1179 u88 88)⟩,Z2349,Z3656⟩,⟨⟨(R u65 Z437 65),Z5399,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1390,(R Z7007 u118 118),Z1390,Z1390⟩,(R u113 Z2633 113),(R (R Z4156 u38 38) u102 102)⟩,⟨⟨Z708,(R (R Z5716 u96 96) u100 100),Z708,Z708⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z7237 u82 82),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,(R Z3013 u90 90),(R (R Z4600 u38 38) u102 102)⟩,⟨⟨(R u24 Z976 24),Z6134,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R (R Z2082 u100 100) u102 102),Z7651,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,(R u127 Z3261 127),(R (R Z4873 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5262 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1197 24),(R Z6790 u116 116),(R u24 Z1197 24),(R u24 Z1197 24)⟩,Z2393,Z3767⟩,⟨⟨(R u15 Z529 15),(R Z5460 u96 96),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u76 Z1430 76),(R Z7104 u116 116),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u113 Z2743 113),Z4240⟩,⟨⟨(R u79 Z744 79),(R Z5749 u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1735 u38 38),(R Z7264 u82 82),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z3093,Z4724⟩,⟨⟨(R (R Z1017 u82 82) u88 88),(R (R Z6222 u82 82) u116 116),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2153,(R (R Z7730 u116 116) u118 118),Z2153,Z2153⟩,(R u127 Z3295 127),(R (R Z5079 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5147 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1076,(R Z6486 u118 118),Z1076,Z1076⟩,⟨(R u108 Z2218 108),Z7793,(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3524⟩,⟨⟨(R u15 Z308 15),Z5308,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1293 26),Z6849,(R u26 Z1293 26),(R u26 Z1293 26)⟩,(R u113 Z2526 113),Z3875⟩,⟨⟨(R u76 Z608 76),(R (R Z5589 u38 38) u102 102),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1500,Z7157,Z1500,Z1500⟩,Z2880,(R (R Z4336 u38 38) u102 102)⟩,⟨⟨(R u79 Z793 79),(R (R Z5815 u38 38) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1830,Z7444,Z1830,Z1830⟩,Z3195,(R Z4802 u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5197 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R Z6706 u116 116),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,Z2328,Z3619⟩,⟨⟨Z383,(R Z5370 u96 96),Z383,Z383⟩,⟨(R u26 Z1310 26),Z6935,(R u26 Z1310 26),(R u26 Z1310 26)⟩,(R u49 Z2545 49),(R (R Z4016 u38 38) u102 102)⟩,⟨⟨(R u79 Z659 79),(R Z5662 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u26 Z1517 26),(R (R Z7200 u82 82) u118 118),(R u26 Z1517 26),(R u26 Z1517 26)⟩,(R u113 Z2958 113),(R (R (R Z4518 u38 38) u96 96) u102 102)⟩,⟨⟨Z960,(R Z6034 u82 82),Z960,Z960⟩,⟨(R (R u103 Z2025 103) u111 111),(R Z7631 u116 116),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,(R u63 Z3233 63),(R Z4853 u96 96)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5236 u96 96),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u24 Z1185 24),(R Z6751 u82 82),(R u24 Z1185 24),(R u24 Z1185 24)⟩,Z2355,Z3735⟩,⟨⟨(R u65 Z447 65),(R (R Z5434 u38 38) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1395 26),(R Z7042 u82 82),(R u26 Z1395 26),(R u26 Z1395 26)⟩,Z2652,Z4188⟩,⟨⟨Z715,(R (R (R Z5721 u38 38) u96 96) u102 102),Z715,Z715⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7244 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R Z3017 u90 90),(R (R Z4612 u38 38) u102 102)⟩,⟨⟨Z980,(R Z6162 u118 118),Z980,Z980⟩,⟨Z2125,Z7659,Z2125,Z2125⟩,(R u63 Z3266 63),Z4886⟩⟩,⟨⟨⟨Z247,(R Z5267 u96 96),Z247,Z247⟩,⟨(R u24 Z1201 24),Z6819,(R u24 Z1201 24),(R u24 Z1201 24)⟩,(R u63 (R u15 Z2411 15) 63),Z3794⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R (R Z5464 u38 38) u100 100) u102 102),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1468,Z7109,Z1468,Z1468⟩,(R Z2776 u38 38),Z4248⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5758 u38 38) u100 100) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z7279 u82 82),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R Z3097 u44 44),(R (R Z4759 u38 38) u102 102)⟩,⟨⟨(R (R Z1021 u88 88) u116 116),Z6246,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u108 Z2163 108),(R Z7738 u116 116),(R u108 Z2163 108),(R u108 Z2163 108)⟩,Z3320,Z5099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5160 u38 38) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1080 24),(R Z6558 u116 116),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z7831 u116 116),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z3575⟩,⟨⟨(R u103 (R u79 Z335 79) 103),(R Z5316 u96 96),(R u103 (R u79 Z335 79) 103),(R u103 (R u79 Z335 79) 103)⟩,⟨(R u26 Z1297 26),Z6870,(R u26 Z1297 26),(R u26 Z1297 26)⟩,(R u113 Z2530 113),Z3881⟩,⟨⟨(R u76 Z612 76),(R Z5604 u96 96),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1504,(R Z7167 u116 116),Z1504,Z1504⟩,(R (R Z2910 u88 88) u116 116),Z4364⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5869,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1843 u44 44),(R Z7472 u118 118),(R Z1843 u44 44),(R Z1843 u44 44)⟩,Z3210,Z4807⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5202,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1129,Z6721,Z1129,Z1129⟩,Z2339,Z3635⟩,⟨⟨Z394,(R Z5378 u100 100),Z394,Z394⟩,⟨Z1363,Z6975,Z1363,Z1363⟩,(R u49 Z2549 49),Z4038⟩,⟨⟨Z692,(R (R Z5677 u38 38) u102 102),Z692,Z692⟩,⟨Z1534,(R Z7217 u82 82),Z1534,Z1534⟩,(R u26 Z2981 26),(R Z4544 u96 96)⟩,⟨⟨Z967,(R Z6090 u116 116),Z967,Z967⟩,⟨Z2030,Z7639,Z2030,Z2030⟩,(R u127 Z3249 127),(R Z4857 u96 96)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z5245,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u24 Z1189 24),(R Z6755 u82 82),(R u24 Z1189 24),(R u24 Z1189 24)⟩,Z2364,Z3758⟩,⟨⟨Z455,(R Z5443 u96 96),Z455,Z455⟩,⟨Z1401,(R Z7047 u82 82),Z1401,Z1401⟩,Z2666,Z4202⟩,⟨⟨Z720,(R Z5735 u96 96),Z720,Z720⟩,⟨(R u24 Z1617 24),(R Z7248 u82 82),(R u24 Z1617 24),(R u24 Z1617 24)⟩,(R u127 Z3051 127),Z4680⟩,⟨⟨Z984,(R Z6182 u82 82),Z984,Z984⟩,⟨Z2135,(R Z7686 u116 116),Z2135,Z2135⟩,(R u63 Z3270 63),Z5057⟩⟩,⟨⟨⟨Z281,(R Z5274 u100 100),Z281,Z281⟩,⟨(R u26 Z1239 26),(R Z6826 u116 116),(R u26 Z1239 26),(R u26 Z1239 26)⟩,(R Z2475 u44 44),Z3828⟩,⟨⟨(R u79 Z555 79),(R (R Z5475 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1478,(R Z7125 u116 116),Z1478,Z1478⟩,(R u127 Z2834 127),(R Z4270 u96 96)⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z5771 u100 100),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R Z1788 u39 39),Z7320,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u108 Z3113 108),(R Z4773 u96 96)⟩,⟨⟨Z1045,Z6334,Z1045,Z1045⟩,⟨Z2172,Z7753,Z2172,Z2172⟩,Z3378,(R (R Z5118 u38 38) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18363 ok18363)
