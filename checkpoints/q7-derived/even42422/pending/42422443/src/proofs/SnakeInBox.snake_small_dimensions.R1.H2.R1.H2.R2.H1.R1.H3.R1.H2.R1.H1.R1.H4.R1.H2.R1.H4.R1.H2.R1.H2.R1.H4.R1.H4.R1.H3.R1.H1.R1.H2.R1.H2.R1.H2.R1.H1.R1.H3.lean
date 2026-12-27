import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s30201 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16711950529) (lf 8560289170271767347292) (lf 155653)) (node (lf 106113677910173) (lf 1026916381881040942) (lf 106113677910173) (lf 106113677910173)) (node (lf 1581121) (lf 8412616109902717845544) (lf 1581121) (lf 1581121)) (node (lf 1099008067021611172) (lf 1062934181702746124) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 1400971) (lf 3244337) (lf 1400971) (lf 1400971)) (node (lf 128104447402149) (lf 1117009268907638868) (lf 128104447402149) (lf 128104447402149)) (node (lf 761869) (lf 7896161336625625464904) (lf 761869) (lf 761869)) (node (lf 9150666052579048063144) (lf 108861181181966) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14429659287) (lf 3342703) (lf 14429659287) (lf 14429659287)) (node (lf 1466515) (lf 8265042148516679974936) (lf 1466515) (lf 1466515)) (node (lf 66526426882073) (lf 999897533499818004) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056437) (lf 127553684439066) (lf 2056437) (lf 2056437))) (node (node (lf 51129505521677) (lf 963856091493089308) (lf 51129505521677) (lf 51129505521677)) (node (lf 94905178124558541550665770) (lf 8412616103305648078876) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1135030266232471708) (lf 693629111150673928) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 16980599019) (lf 1062958370958917680) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1335443) (lf 3260681) (lf 1335443) (lf 1335443)) (node (lf 11208532131) (lf 1080962875944468532) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 8855464068462118993960) (lf 1630279) (lf 1630279)) (node (lf 131407143526599) (lf 120952453464076) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1310862) (lf 3309885) (lf 1310862) (lf 1310862)) (node (lf 11745452195) (lf 1117015862219309152) (lf 11745452195) (lf 11745452195)) (node (lf 14430134419) (lf 8265105231896812109908) (lf 14430134419) (lf 14430134419)) (node (lf 16175177957) (lf 693635711844433940) (lf 16175177957) (lf 16175177957))) (node (node (lf 84122774184073) (lf 3375485) (lf 84122774184073) (lf 84122774184073)) (node (lf 9002857885867424759956) (lf 7895918118056491204636) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136904298930391) (lf 12013830180) (lf 136904298930391) (lf 136904298930391)) (node (lf 8389599349) (lf 8117414157129253093408) (lf 8389599349) (lf 8389599349))) (node (node (lf 121508719730837) (lf 783713205909569566) (lf 121508719730837) (lf 121508719730837)) (node (lf 35738222026781) (lf 8855446047466539712540) (lf 35738222026781) (lf 35738222026781)) (node (lf 9371954918370892693662) (lf 738665111048454152) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 114852565098911132447113276) (lf 129754989428796) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4764803079) (lf 3375385) (lf 4764803079) (lf 4764803079)) (node (lf 125906229436579) (lf 1135014320964337722) (lf 125906229436579) (lf 125906229436579)) (node (lf 57730333745223) (lf 8265042160611307880494) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500754985) (lf 15972810764) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 46732801187861) (lf 3178833) (lf 46732801187861) (lf 46732801187861)) (node (lf 26941189316623) (lf 1135033563021803622) (lf 26941189316623) (lf 26941189316623)) (node (lf 1098999269854716114) (lf 81371846574092) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 8855513644349823500462) (lf 120956211920916) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7969822190145161576596) (lf 878297595049787416) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1564823) (lf 9297915703657241051164) (lf 1564823) (lf 1564823)) (node (lf 8265118743802991411352) (lf 2023504) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 16980549813) (lf 103365099356196) (lf 16980549813) (lf 16980549813))) (node (node (lf 122606352326811) (lf 1116979578335592478) (lf 122606352326811) (lf 122606352326811)) (node (lf 12685107357) (lf 8486258965512056012830) (lf 12685107357) (lf 12685107357)) (node (lf 15101321433) (lf 972852292208951304) (lf 15101321433) (lf 15101321433)) (node (lf 9335178535360133824700) (lf 14898937936) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 9740205143286557491204) (lf 3178789) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11745419427) (lf 1008916280780783688) (lf 11745419427) (lf 11745419427)) (node (lf 1044953874296258696) (lf 9298167918430513791028) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 128108608659625) (lf 1062977062656868364) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 117110136316053) (lf 3293535) (lf 117110136316053) (lf 117110136316053)) (node (lf 1071961176664260750) (lf 9150341748868272947224) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 122609976533143) (lf 135799215882254) (lf 122609976533143) (lf 122609976533143)) (node (lf 13577312605488242360368) (lf 738675006653104154) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 8043618172539877081226) (lf 1144021517937393688) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8120639513) (lf 8264952078723155656732) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057749) (lf 15973376110) (lf 68725987057749) (lf 68725987057749)) (node (lf 13872496543863466033208) (lf 127554758180906) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 8191210140077751713934) (lf 1026913083346157608) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523358271) (lf 9371729708147047514152) (lf 8523358271) (lf 8523358271)) (node (lf 64328745918501) (lf 738671705165299724) (lf 64328745918501) (lf 64328745918501)) (node (lf 17114833137) (lf 129757942218856) (lf 17114833137) (lf 17114833137))))) (node (node (node (node (lf 286739) (lf 1144052860462039232) (lf 8781713156148537688168) (lf 286739)) (node (lf 15100813471) (lf 1116999921649516590) (lf 15100813471) (lf 15100813471)) (node (lf 11806208975238779568160) (lf 9298059825442386935848) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 61029942616135) (lf 87966299193356) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 148437156880390) (lf 3391797) (lf 148437156880390) (lf 148437156880390)) (node (lf 128104447385737) (lf 1026938372113596502) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893165199) (lf 8412679177889687191624) (lf 13893165199) (lf 13893165199)) (node (lf 15906726115) (lf 127552879132686) (lf 15906726115) (lf 15906726115))) (node (node (lf 14429708439) (lf 3359091) (lf 14429708439) (lf 14429708439)) (node (lf 93091568025198314593337380) (lf 7896161310237346398232) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 66526426865737) (lf 135800021188634) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056439) (lf 8707755000186771390490) (lf 2056439) (lf 2056439))) (node (node (lf 51131384569877) (lf 1026927927893983260) (lf 51131384569877) (lf 51131384569877)) (node (lf 103916399583387) (lf 9298059818845317169180) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825498701855) (lf 891787497707765768) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114816731) (lf 129749620490288) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1089541) (lf 3195149) (lf 1089541) (lf 1089541)) (node (lf 15235113123) (lf 1144021519816441908) (lf 15235113123) (lf 15235113123)) (node (lf 1468229558448218118) (lf 9298194933431208296488) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 9076870068535266394278) (lf 12616957964) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1812111379) (lf 3440961) (lf 1812111379) (lf 1812111379)) (node (lf 12684976293) (lf 1035953267949748324) (lf 12684976293) (lf 12684976293)) (node (lf 64327672078421) (lf 9150593984532266614870) (lf 64327672078421) (lf 64327672078421)) (node (lf 1957999) (lf 8117288049742616723476) (lf 1957999) (lf 1957999))) (node (node (lf 119307280507017) (lf 3539325) (lf 119307280507017) (lf 119307280507017)) (node (lf 516135) (lf 9150296715071022415900) (lf 516135) (lf 516135)) (node (lf 136903762043033) (lf 16576544816) (lf 136903762043033) (lf 136903762043033)) (node (lf 8389566565) (lf 118757993938976) (lf 8389566565) (lf 8389566565))) (node (node (lf 990895282853224602) (lf 837756401438113822) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 68723570860061) (lf 8855464061865049227292) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690051153) (lf 8707709954294892953608) (lf 53332690051153) (lf 53332690051153)) (node (lf 16980598973) (lf 8191327249606954909756) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 10134560903) (lf 3490073) (lf 10134560903) (lf 10134560903)) (node (lf 125906229469349) (lf 1008911878976176192) (lf 125906229469349) (lf 125906229469349)) (node (lf 48933703852041) (lf 9371846805035894243374) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129454227497) (lf 1062958370958917644) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 83418980840614172431630340) (lf 3293521) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 61026049810447) (lf 1135039060579942512) (lf 61026049810447) (lf 61026049810447)) (node (lf 1098999269854716052) (lf 417804) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 62129856946281) (lf 990873288056635412) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 32437673631771) (lf 878307490654584856) (lf 32437673631771) (lf 32437673631771)) (node (lf 2023575) (lf 7822203199355556839452) (lf 2023575) (lf 2023575)) (node (lf 9150593986187708924056) (lf 16577658968) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 9298276040562678857908) (lf 122056797306916) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 122606352326799) (lf 1144001176099864606) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115557138589) (lf 8264952079822667284510) (lf 106115557138589) (lf 106115557138589)) (node (lf 15101304993) (lf 8560289124092278980616) (lf 15101304993) (lf 15101304993)) (node (lf 14093884496544902398014) (lf 120960775323736) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13490004103) (lf 3309861) (lf 13490004103) (lf 13490004103)) (node (lf 1384489) (lf 1080973871060746312) (lf 1384489) (lf 1384489)) (node (lf 1794255) (lf 8265006138411358617658) (lf 1794255) (lf 1794255)) (node (lf 136904835915945) (lf 693632413309550606) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7822122132367603810436) (lf 3490145) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62126769446959) (lf 7084333434206809341976) (lf 62126769446959) (lf 62126769446959)) (node (lf 9076798002144061472918) (lf 1112507864746491918) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16175177961) (lf 990876586591256602) (lf 16175177961) (lf 16175177961))) (node (node (lf 33537319477275) (lf 878294296783290396) (lf 33537319477275) (lf 33537319477275)) (node (lf 16711622837) (lf 7084387479601361141788) (lf 16711622837) (lf 16711622837)) (node (lf 68725718556701) (lf 1112507868504588358) (lf 68725718556701) (lf 68725718556701)) (node (lf 16712114393) (lf 990895278289027120) (lf 16712114393) (lf 16712114393))) (node (node (lf 35736342749209) (lf 1116999921246863400) (lf 35736342749209) (lf 35736342749209)) (node (lf 8523341871) (lf 8855247895680004816936) (lf 8523341871) (lf 8523341871)) (node (lf 13134604257418583777316) (lf 81369229328396) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 17114800353) (lf 8707854103567829532742) (lf 17114800353) (lf 17114800353))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 15100813469) (lf 878304193998700596) (lf 15100813469) (lf 15100813469)) (node (lf 106115691421857) (lf 9150539916047970631720) (lf 106115691421857) (lf 106115691421857)) (node (lf 61029808136231) (lf 11006148620) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 11745353871) (lf 3359031) (lf 11745353871) (lf 11745353871)) (node (lf 1044928033423917192) (lf 1117010368419266646) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1071978770998018190) (lf 9150593976835685220424) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846282987) (lf 999877188910710798) (lf 16846282987) (lf 16846282987))) (node (node (lf 18143619751945) (lf 3408249) (lf 18143619751945) (lf 18143619751945)) (node (lf 101716973625493) (lf 9150548914451132366872) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287234073) (lf 135800021450778) (lf 53332287234073) (lf 53332287234073)) (node (lf 2056419) (lf 8191327230915257237530) (lf 2056419) (lf 2056419))) (node (node (lf 88521223397525) (lf 1116978478823964700) (lf 88521223397525) (lf 88521223397525)) (node (lf 138001260044443) (lf 9150539909450900865052) (lf 138001260044443) (lf 138001260044443)) (node (lf 12913288357932668993566) (lf 1044909887320064008) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 2072701) (lf 1062977062656868400) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1409392645) (lf 3162383) (lf 1409392645) (lf 1409392645)) (node (lf 10773348921001831055364) (lf 954870335869190202) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8486466157489772093634) (lf 7084360467899201519662) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 62129454243941) (lf 1062952873400696844) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10403094675) (lf 3547567) (lf 10403094675) (lf 10403094675)) (node (lf 12617859236) (lf 1117018061242564708) (lf 12617859236) (lf 12617859236)) (node (lf 12544308436063486623764) (lf 9298240002412830916708) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 69826438291503) (lf 1044916484390125588) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 101715094446217) (lf 3441023) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564857) (lf 7084306414808068325404) (lf 1564857) (lf 1564857)) (node (lf 136903762026697) (lf 12617932860) (lf 136903762026697) (lf 136903762026697)) (node (lf 7852564533) (lf 129753110380576) (lf 7852564533) (lf 7852564533))) (node (node (lf 18144022454295) (lf 954870333990141982) (lf 18144022454295) (lf 18144022454295)) (node (lf 68723570810909) (lf 9150620974244193681436) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332689952801) (lf 120955406614536) (lf 53332689952801) (lf 53332689952801)) (node (lf 16980549853) (lf 118760544075846) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 11208351879) (lf 3277083) (lf 11208351879) (lf 11208351879)) (node (lf 125906229436549) (lf 1035935129564659776) (lf 125906229436549) (lf 125906229436549)) (node (lf 12101532535098593320968) (lf 8264979113515059462196) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 66528037642313) (lf 127550328799244) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 117108257235091) (lf 3490133) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015105904783) (lf 1144052856904466556) (lf 105015105904783) (lf 105015105904783)) (node (lf 52232641470535) (lf 108863664209932) (lf 52232641470535) (lf 52232641470535)) (node (lf 62129856913457) (lf 8560289130689348747284) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1270046982769172498) (lf 1008889888743620632) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 3825639465) (lf 8486285986010308657180) (lf 3825639465) (lf 3825639465)) (node (lf 14832853147) (lf 14899634270) (lf 14832853147) (lf 14832853147)) (node (lf 974935) (lf 999889283538616356) (lf 974935) (lf 974935))) (node (node (lf 122606218076303) (lf 878304193193394216) (lf 122606218076303) (lf 122606218076303)) (node (lf 16980091061) (lf 8265042151815214858270) (lf 16980091061) (lf 16980091061)) (node (lf 6913040483) (lf 78068546912268) (lf 6913040483) (lf 6913040483)) (node (lf 17114718431) (lf 130856380121176) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 92919001325701) (lf 3195179) (lf 92919001325701) (lf 92919001325701)) (node (lf 57727649128485) (lf 1135017070347386952) (lf 57727649128485) (lf 57727649128485)) (node (lf 1925339) (lf 9298167921729048674362) (lf 1925339) (lf 1925339)) (node (lf 136904835899593) (lf 93468018163726) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7822230220957885309060) (lf 3359079) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1369155863667154990) (lf 9371729699350954491928) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 48934106603593) (lf 806229005626982420) (lf 48934106603593) (lf 48934106603593)) (node (lf 958547) (lf 103364428267546) (lf 958547) (lf 958547))) (node (node (lf 51129237069845) (lf 837755301926486044) (lf 51129237069845) (lf 51129237069845)) (node (lf 12416524441) (lf 8412553052910864777244) (lf 12416524441) (lf 12416524441)) (node (lf 139103322218709) (lf 127555362160720) (lf 139103322218709) (lf 139103322218709)) (node (lf 16712016057) (lf 13288128560) (lf 16712016057) (lf 16712016057))) (node (node (lf 53328528777241) (lf 837765197531136046) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953575583) (lf 9150422822457658785832) (lf 12953575583) (lf 12953575583)) (node (lf 134706081112293) (lf 720660604922314764) (lf 134706081112293) (lf 134706081112293)) (node (lf 17114603713) (lf 1062968266563715152) (lf 17114603713) (lf 17114603713))))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (node (lf 15101075617) (lf 963877534721294388) (lf 15101075617) (lf 15101075617)) (node (lf 869299194305118368) (lf 8486511172588747358248) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 128108608643271) (lf 393228) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 10805698697) (lf 3522871) (lf 10805698697) (lf 10805698697)) (node (lf 163830319898658) (lf 1026943873429831776) (lf 163830319898658) (lf 163830319898658)) (node (lf 5839167571) (lf 9371972920119112007752) (lf 5839167571) (lf 5839167571)) (node (lf 1941613) (lf 8707908115977032499214) (lf 1941613) (lf 1941613))) (node (node (lf 84628054252200188107210772) (lf 3506553) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 134702859460757) (lf 6420178592157042720796) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441764553) (lf 1044933530176258074) (lf 119311441764553) (lf 119311441764553)) (node (lf 1859763) (lf 10737811488) (lf 1859763) (lf 1859763))) (node (node (lf 121508719730843) (lf 1144000076588236828) (lf 121508719730843) (lf 121508719730843)) (node (lf 9224218816401005428890) (lf 8855401011470265925660) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9371954918371161194702) (lf 8707529810309797806088) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 14020088513050675347548) (lf 118759872987196) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 11074084997) (lf 3326223) (lf 11074084997) (lf 11074084997)) (node (lf 99517145063587) (lf 1035935129162006586) (lf 99517145063587) (lf 99517145063587)) (node (lf 1646665) (lf 8412580084404233699374) (lf 1646665) (lf 1646665)) (node (lf 66528037642343) (lf 14764703756) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1220629) (lf 3293511) (lf 1220629) (lf 1220629)) (node (lf 15839232164) (lf 1144039659006836836) (lf 15839232164) (lf 15839232164)) (node (lf 134705007239381) (lf 12013600776) (lf 134705007239381) (lf 134705007239381)) (node (lf 132507192058031) (lf 8560136008302017871892) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 119307817394313) (lf 878287699444989976) (lf 119307817394313) (lf 119307817394313)) (node (lf 1564851) (lf 8412471988117571960860) (lf 1564851) (lf 1564851)) (node (lf 123709622395033) (lf 13288128563) (lf 123709622395033) (lf 123709622395033)) (node (lf 16712114389) (lf 8191345248612301635616) (lf 16712114389) (lf 16712114389))) (node (node (lf 52228882915351) (lf 1026907585788018718) (lf 52228882915351) (lf 52228882915351)) (node (lf 12953559227) (lf 9298275991627431346204) (lf 12953559227) (lf 12953559227)) (node (lf 12986944728738600517664) (lf 130851011411976) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 16980353213) (lf 129755660517446) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 7305658333200028598407) (lf 3178785) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 6912548903) (lf 1135014321366990912) (lf 6912548903) (lf 6912548903)) (node (lf 128107668906121) (lf 8412616116499787612212) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807751488355205487820872) (lf 999920069864292364) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 99516339658901) (lf 3162463) (lf 99516339658901) (lf 99516339658901)) (node (lf 131404458745999) (lf 7084306412609045069848) (lf 131404458745999) (lf 131404458745999)) (node (lf 122610110881991) (lf 118759269007372) (lf 122610110881991) (lf 122610110881991)) (node (lf 62129722499121) (lf 87971265249306) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 6862900449933387776138) (lf 1035935126880305176) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362543129) (lf 9371729701549977747484) (lf 4362543129) (lf 4362543129)) (node (lf 14698569883) (lf 15570231400) (lf 14698569883) (lf 14698569883)) (node (lf 2023639) (lf 93463857463338) (lf 2023639) (lf 2023639))) (node (node (lf 8191075032088930599054) (lf 954870334661230632) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1564735) (lf 9298239963929923944478) (lf 1564735) (lf 1564735)) (node (lf 8634112179769926238370) (lf 1044913185854963724) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 140204578824383) (lf 130856648556636) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 110512261243017) (lf 3326251) (lf 110512261243017) (lf 110512261243017)) (node (lf 89464347826477860678582308) (lf 1026937272601968724) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 761937) (lf 8855337980866691924032) (lf 761937) (lf 761937)) (node (lf 136905372803241) (lf 1044913185855242254) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5838725143) (lf 3162479) (lf 5838725143) (lf 5838725143)) (node (lf 417811) (lf 8265006119719660945432) (lf 417811) (lf 417811)) (node (lf 66526963769431) (lf 891811142442729492) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007667) (lf 108861986488346) (lf 1007667) (lf 1007667))) (node (node (lf 18143888187405) (lf 900805696709787676) (lf 18143888187405) (lf 18143888187405)) (node (lf 1531963) (lf 9371783744745506291740) (lf 1531963) (lf 1531963)) (node (lf 1135030266232520916) (lf 1062968271328608344) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8523849851) (lf 14898937904) (lf 8523849851) (lf 8523849851))) (node (node (lf 10625756950164884652056) (lf 954870335063883822) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 17114325179) (lf 9371810772940340330536) (lf 17114325179) (lf 17114325179)) (node (lf 1099008067021611234) (lf 84667764260876) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 16980517057) (lf 1062977062656868432) (lf 16980517057) (lf 16980517057)))))) (node (node (node (node (node (lf 286725) (lf 16175079617) (lf 8781650099156684619868) (lf 286725)) (node (lf 10805829785) (lf 1026927929101942830) (lf 10805829785) (lf 10805829785)) (node (lf 35738356162593) (lf 8486403086197690269736) (lf 35738356162593) (lf 35738356162593)) (node (lf 1892455) (lf 87964151709708) (lf 1892455) (lf 1892455))) (node (node (lf 147336437276676) (lf 3260721) (lf 147336437276676) (lf 147336437276676)) (node (lf 128104447402121) (lf 1135023667417153620) (lf 128104447402121) (lf 128104447402121)) (node (lf 892941) (lf 8855392028460266979400) (lf 892941) (lf 892941)) (node (lf 9150666052579047833768) (lf 9530114062) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10671546515) (lf 3457393) (lf 10671546515) (lf 10671546515)) (node (lf 1482805) (lf 8412616101106624823320) (lf 1482805) (lf 1482805)) (node (lf 53332287332425) (lf 1044933529773604884) (lf 53332287332425) (lf 53332287332425)) (node (lf 2007267) (lf 129752707727386) (lf 2007267) (lf 2007267))) (node (node (lf 51131384602653) (lf 1008892087766876188) (lf 51131384602653) (lf 51131384602653)) (node (lf 94905178124558541550665754) (lf 8486403079600620503068) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826911) (lf 738665108095467528) (lf 1826911) (lf 1826911)) (node (lf 16980599003) (lf 120952453726256) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1597587) (lf 3293449) (lf 1597587) (lf 1597587)) (node (lf 11476967587) (lf 1080971125033140276) (lf 11476967587) (lf 11476967587)) (node (lf 56630687899719) (lf 9150611973642008690728) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143526567) (lf 122052099309580) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10738581640) (lf 3350935) (lf 10738581640) (lf 10738581640)) (node (lf 12550791339) (lf 1117015865977405536) (lf 12550791339) (lf 12550791339)) (node (lf 14698569875) (lf 9150548947436481200212) (lf 14698569875) (lf 14698569875)) (node (lf 16980517101) (lf 8117261028144852451348) (lf 16980517101) (lf 16980517101))) (node (node (lf 119307280507029) (lf 3391869) (lf 119307280507029) (lf 119307280507029)) (node (lf 9002839869819446395028) (lf 8264852999531353325596) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509721) (lf 135802302988336) (lf 123709622509721) (lf 123709622509721)) (node (lf 8121131109) (lf 8707709967489032486944) (lf 8121131109) (lf 8121131109))) (node (node (lf 846764701413228692) (lf 878297595452440606) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 68723839311931) (lf 9150593952646429409308) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371950412022486253726) (lf 74772159791112) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 14020088509751603462204) (lf 130854501072956) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1543626759) (lf 3408153) (lf 1543626759) (lf 1543626759)) (node (lf 12148088997) (lf 900827140743299136) (lf 12148088997) (lf 12148088997)) (node (lf 48933166964745) (lf 8412616113201252728878) (lf 48933166964745) (lf 48933166964745)) (node (lf 57731273269289) (lf 108857020432396) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 83417800140907063963435012) (lf 3211601) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 61026184060967) (lf 1144040762276560998) (lf 61026184060967) (lf 61026184060967)) (node (lf 990910679573217428) (lf 98416625664012) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 9372026984762365821102) (lf 122055723565076) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 7969822186296669536392) (lf 878300893584719896) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 2023615) (lf 9371702679952213475356) (lf 2023615) (lf 2023615)) (node (lf 9150593986187843240088) (lf 14496235571) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 16443547861) (lf 108862657576996) (lf 16443547861) (lf 16443547861))) (node (node (lf 88521357582479) (lf 1116999920575774750) (lf 88521357582479) (lf 88521357582479)) (node (lf 16980091067) (lf 8855193846986918133790) (lf 16980091067) (lf 16980091067)) (node (lf 15101321377) (lf 999873890375827464) (lf 15101321377) (lf 15101321377)) (node (lf 2089087) (lf 15570108496) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9740205152082650513412) (lf 3195173) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15503515811) (lf 1026930675532202056) (lf 15503515811) (lf 15503515811)) (node (lf 1044953874296258696) (lf 8855464075059188760628) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 136905372803303) (lf 81373390077966) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 117110136348821) (lf 3318163) (lf 117110136348821) (lf 117110136348821)) (node (lf 1071961176664227982) (lf 9297915701458217795608) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798002144061571270) (lf 12013649934) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132507192107241) (lf 846761396367917082) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1286173) (lf 711654512359882780) (lf 1286173) (lf 1286173)) (node (lf 12953526453) (lf 8855247889082935050268) (lf 12953526453) (lf 12953526453)) (node (lf 53332555767837) (lf 16577839214) (lf 53332555767837) (lf 53332555767837)) (node (lf 113643491687329514818043960) (lf 130853293113386) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1318945) (lf 1026927928699289640) (lf 1318945) (lf 1318945)) (node (lf 4228341807) (lf 7084360464600666636328) (lf 4228341807) (lf 4228341807)) (node (lf 13134604257418583777378) (lf 81367081844748) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 17114833121) (lf 130857453863016) (lf 17114833121) (lf 17114833121))))) (node (node (node (node (lf 1106053) (lf 1144052859925168320) (lf 1106053) (lf 1106053)) (node (lf 10805813401) (lf 1135014320159031342) (lf 10805813401) (lf 10805813401)) (node (lf 11806208975238779502624) (lf 9371846801737359360040) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 61029942616103) (lf 990879885126008844) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 148437157003279) (lf 3424565) (lf 148437157003279) (lf 148437157003279)) (node (lf 128105521160329) (lf 1026938375871692886) (lf 128105521160329) (lf 128105521160329)) (node (lf 16040845519) (lf 8855401035659521736776) (lf 16040845519) (lf 16040845519)) (node (lf 16846266603) (lf 129751902421006) (lf 16846266603) (lf 16846266603))) (node (node (lf 14429642887) (lf 3391859) (lf 14429642887) (lf 14429642887)) (node (lf 93091568025198314593337364) (lf 8265096191712208519192) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972287513) (lf 846775146571595802) (lf 48933972287513) (lf 48933972287513)) (node (lf 2023651) (lf 990876586591518746) (lf 2023651) (lf 2023651))) (node (node (lf 51131384569869) (lf 1035935127148740636) (lf 51131384569869) (lf 51131384569869)) (node (lf 138001394393259) (lf 9371846795140289593372) (lf 138001394393259) (lf 138001394393259)) (node (lf 69825364418591) (lf 74772159496200) (lf 69825364418591) (lf 69825364418591)) (node (lf 17114816699) (lf 999920069864292400) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 872488965) (lf 3244301) (lf 872488965) (lf 872488965)) (node (lf 1351717) (lf 864793392365174842) (lf 1351717) (lf 1351717)) (node (lf 1468229559387742214) (lf 9150666016837537234984) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 9076843046387410583718) (lf 972880879511109644) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1812127763) (lf 3473729) (lf 1812127763) (lf 1812127763)) (node (lf 15906201765) (lf 1035953271707844708) (lf 15906201765) (lf 15906201765)) (node (lf 51133264076821) (lf 8855473108646722584676) (lf 51133264076821) (lf 51133264076821)) (node (lf 69826572574823) (lf 90169885884436) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 88520954912905) (lf 3359103) (lf 88520954912905) (lf 88520954912905)) (node (lf 516119) (lf 9297870667660967264284) (lf 516119) (lf 516119)) (node (lf 123709622493385) (lf 118759269007408) (lf 123709622493385) (lf 123709622493385)) (node (lf 8389566549) (lf 120957017227296) (lf 8389566549) (lf 8389566549))) (node (node (lf 990895282651873428) (lf 864777999202385950) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 35738221977629) (lf 9150611967044938924060) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332690051105) (lf 108860778528776) (lf 53332690051105) (lf 53332690051105)) (node (lf 139105067180253) (lf 8560262131081817030716) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 11208302727) (lf 3522841) (lf 11208302727) (lf 11208302727)) (node (lf 12148056197) (lf 1008913531800387648) (lf 12148056197) (lf 12148056197)) (node (lf 57729796874249) (lf 8855464071760653877294) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500738633) (lf 118753162035212) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 83418980840616371454885892) (lf 3342673) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 91277957943850287122169894) (lf 1144046259834699888) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1761367) (lf 1466380) (lf 1761367) (lf 1761367)) (node (lf 62129856946257) (lf 1044916484390387732) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1270031589472165906) (lf 900827138058944536) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 9076653869361316282518) (lf 7895990175650529263644) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967087323) (lf 14764703795) (lf 14967087323) (lf 14967087323)) (node (lf 991351) (lf 127554355527716) (lf 991351) (lf 991351))) (node (node (lf 122608365609119) (lf 1144021518340046878) (lf 122608365609119) (lf 122608365609119)) (node (lf 139101174472885) (lf 8855247890182446678046) (lf 139101174472885) (lf 139101174472885)) (node (lf 15101272225) (lf 8707863076682223829000) (lf 15101272225) (lf 15101272225)) (node (lf 17114816751) (lf 122060286967896) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 92919001325703) (lf 3424553) (lf 92919001325703) (lf 92919001325703)) (node (lf 26940786663461) (lf 1080973874818842696) (lf 26940786663461) (lf 26940786663461)) (node (lf 1695883) (lf 8265042167208377647162) (lf 1695883) (lf 1695883)) (node (lf 128108608430249) (lf 8707556835206096961550) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7822230220957885309074) (lf 3514795) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 62126769446953) (lf 7895990173451506008088) (lf 62126769446953) (lf 62126769446953)) (node (lf 9076798001593970114710) (lf 1044933529370951694) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 132507124990184) (lf 999883785980215322) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 51129505521691) (lf 878297595318222876) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953526441) (lf 7379535384781250838556) (lf 12953526441) (lf 12953526441)) (node (lf 139103053766869) (lf 999907980940656710) (lf 139103053766869) (lf 139103053766869)) (node (lf 16712114361) (lf 999902477677985840) (lf 16712114361) (lf 16712114361))) (node (node (lf 53328528793625) (lf 1135014319756378152) (lf 53328528793625) (lf 53328528793625)) (node (lf 8523341855) (lf 9150395800859894513704) (lf 8523341855) (lf 8523341855)) (node (lf 130307766132963) (lf 990873288056143884) (lf 130307766132963) (lf 130307766132963)) (node (lf 17114800321) (lf 8560289158177139441734) (lf 17114800321) (lf 17114800321))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 12953329817) (lf 878307492533633076) (lf 12953329817) (lf 12953329817)) (node (lf 12953575585) (lf 9298113868637915480104) (lf 12953575585) (lf 12953575585)) (node (lf 108203214782563847118798886) (lf 90165322481676) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13892837519) (lf 3408183) (lf 13892837519) (lf 13892837519)) (node (lf 1044936279962468488) (lf 1135024766928781398) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7584096337) (lf 8486529204579442917448) (lf 7584096337) (lf 7584096337)) (node (lf 16040943787) (lf 1044913185855504398) (lf 16040943787) (lf 16040943787))) (node (node (lf 48930482233365) (lf 3424633) (lf 48930482233365) (lf 48930482233365)) (node (lf 134702591025317) (lf 9150593950447406153752) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526963769369) (lf 972875936138199066) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056403) (lf 8191345245313766752282) (lf 2056403) (lf 2056403))) (node (node (lf 121506840682651) (lf 1116999920441557020) (lf 121506840682651) (lf 121506840682651)) (node (lf 7010609527555859234970) (lf 9298113862040845713436) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 140202833862871) (lf 1062924286097981448) (lf 140202833862871) (lf 140202833862871)) (node (lf 68727732019293) (lf 1071984262045827120) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 2483134469) (lf 3211535) (lf 2483134469) (lf 2483134469)) (node (lf 10773348927598900822020) (lf 1008908580441292858) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7896134315035445444742) (lf 9371756733043346669614) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500755045) (lf 13288128524) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14161191059) (lf 3162439) (lf 14161191059) (lf 14161191059)) (node (lf 129754989936804) (lf 1117018065000661092) (lf 129754989936804) (lf 129754989936804)) (node (lf 12544308438262711230484) (lf 9150666050922397696102) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1648379043718676526) (lf 1062930883168043028) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 119307280490633) (lf 3473791) (lf 119307280490633) (lf 119307280490633)) (node (lf 1515687) (lf 7379454319987958022172) (lf 1515687) (lf 1515687)) (node (lf 119311307448473) (lf 972880885618245692) (lf 119311307448473) (lf 119311307448473)) (node (lf 7852433461) (lf 130852622024736) (lf 7852433461) (lf 7852433461))) (node (node (lf 52229017165851) (lf 963877533244899358) (lf 52229017165851) (lf 52229017165851)) (node (lf 11658630518499585720348) (lf 9150666010240467468316) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 53332555800657) (lf 122054918258696) (lf 53332555800657) (lf 53332555800657)) (node (lf 16980549821) (lf 120959567364166) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 13355835527) (lf 3293467) (lf 13355835527) (lf 13355835527)) (node (lf 8412526037914533249156) (lf 1080969473014235200) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128107668906183) (lf 8265006135112823734324) (lf 128107668906183) (lf 128107668906183)) (node (lf 66528037642281) (lf 130849266335756) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 99516339626131) (lf 3359063) (lf 99516339626131) (lf 99516339626131)) (node (lf 131404458746027) (lf 5829873772398985314328) (lf 131404458746027) (lf 131404458746027)) (node (lf 52232641372183) (lf 135802974158860) (lf 52232641372183) (lf 52232641372183)) (node (lf 62129856716849) (lf 8707908119275567382548) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 102815008792731) (lf 1008913529116033048) (lf 102815008792731) (lf 102815008792731)) (node (lf 3825639449) (lf 8855220867485170778140) (lf 3825639449) (lf 3825639449)) (node (lf 14967070931) (lf 16577708126) (lf 14967070931) (lf 14967070931)) (node (lf 2040055) (lf 1071946878650286116) (lf 2040055) (lf 2040055))) (node (node (lf 122606218043535) (lf 878307491728326696) (lf 122606218043535) (lf 122606218043535)) (node (lf 139100905971869) (lf 8855337962174994251806) (lf 139100905971869) (lf 139100905971869)) (node (lf 15504023779) (lf 846754799297871884) (lf 15504023779) (lf 15504023779)) (node (lf 17114718399) (lf 122060555403356) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 11342651529) (lf 3244331) (lf 11342651529) (lf 11342651529)) (node (lf 57727112224777) (lf 1144024269602144328) (lf 57727112224777) (lf 57727112224777)) (node (lf 1794187) (lf 8855464078357723643962) (lf 1794187) (lf 1794187)) (node (lf 136904835899561) (lf 9529851918) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1237015) (lf 3457383) (lf 1237015) (lf 1237015)) (node (lf 1369155863667154984) (lf 7084360455804573614104) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 66526426882133) (lf 846775146168942612) (lf 66526426882133) (lf 66526426882133)) (node (lf 958515) (lf 7969840201240773361690) (lf 958515) (lf 958515))) (node (node (lf 33537051025421) (lf 878304192388087836) (lf 33537051025421) (lf 33537051025421)) (node (lf 16711622825) (lf 8855274910680699322396) (lf 16711622825) (lf 16711622825)) (node (lf 123709890928797) (lf 999917876545306712) (lf 123709890928797) (lf 123709890928797)) (node (lf 16711884985) (lf 655408) (lf 16711884985) (lf 16711884985))) (node (node (lf 53330676293661) (lf 878304193596047406) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114341567) (lf 7379562412976084877352) (lf 17114341567) (lf 17114341567)) (node (lf 130307766132901) (lf 84665616777228) (lf 130307766132901) (lf 130307766132901)) (node (lf 16980582641) (lf 1044956066809086032) (lf 16980582641) (lf 16980582641))))) (node (node (node (node (lf 1204363) (lf 3178761) (lf 1204363) (lf 1204363)) (node (lf 8265006124671624773784) (lf 1026919680415924276) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1630403) (lf 9150593959243499175976) (lf 1630403) (lf 1630403)) (node (lf 131407277777095) (lf 108856349163532) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10738581640) (lf 3359035) (lf 10738581640) (lf 10738581640)) (node (lf 163831125229611) (lf 1035951072684589152) (lf 163831125229611) (lf 163831125229611)) (node (lf 14430150867) (lf 8855473093253559795784) (lf 14430150867) (lf 14430150867)) (node (lf 68727060930661) (lf 5903651739295679725588) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 84628054252196339615170568) (lf 3539321) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 134702322458773) (lf 6641539521041959993372) (lf 134702322458773) (lf 134702322458773)) (node (lf 136903762043093) (lf 1062947928685772826) (lf 136903762043093) (lf 136903762043093)) (node (lf 1728691) (lf 972865486348222496) (lf 1728691) (lf 1728691))) (node (node (lf 103914654638229) (lf 1144021518205829148) (lf 103914654638229) (lf 103914654638229)) (node (lf 9224227823600260169882) (lf 9371909845535072895004) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8265145767599913156766) (lf 8707556831907562078216) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 14020088513050675347516) (lf 120958896275516) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 11074183301) (lf 3195157) (lf 11074183301) (lf 11074183301)) (node (lf 125905424130211) (lf 1080971125435793466) (lf 125905424130211) (lf 125905424130211)) (node (lf 48933703852103) (lf 9298023799943902789678) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129454243913) (lf 14898937868) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 29139004497941) (lf 3457353) (lf 29139004497941) (lf 29139004497941)) (node (lf 1433647) (lf 1144039662764933220) (lf 1433647) (lf 1433647)) (node (lf 121510599237781) (lf 98415820259340) (lf 121510599237781) (lf 121510599237781)) (node (lf 140203907735727) (lf 108861583835156) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 119309428072601) (lf 711652313336627224) (lf 119309428072601) (lf 119309428072601)) (node (lf 1466535) (lf 8486258964412544385052) (lf 1466535) (lf 1466535)) (node (lf 136904298930329) (lf 13289021510) (lf 136904298930329) (lf 136904298930329)) (node (lf 16712114357) (lf 8560280130087163756576) (lf 16712114357) (lf 16712114357))) (node (node (lf 52228882915343) (lf 1035935127282958366) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557187741) (lf 9372062967922403770396) (lf 106115557187741) (lf 106115557187741)) (node (lf 123710025212121) (lf 891787498379329544) (lf 123710025212121) (lf 123710025212121)) (node (lf 139104664527069) (lf 130855172161606) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1122313) (lf 3211553) (lf 1122313) (lf 1122313)) (node (lf 6912598055) (lf 1144021520621748288) (lf 6912598055) (lf 6912598055)) (node (lf 127557845983430) (lf 8855337974269622157364) (lf 127557845983430) (lf 127557845983430)) (node (lf 108807751488355205487591464) (lf 1044956066809085964) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 117108525703317) (lf 3211615) (lf 117108525703317) (lf 117108525703317)) (node (lf 855780147877691534) (lf 7379454317788934766616) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311441649815) (lf 135804182265868) (lf 119311441649815) (lf 119311441649815)) (node (lf 62129454063665) (lf 720660608143589402) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 8043492070650799079562) (lf 1080971123154092056) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8120705081) (lf 6862999529118679597084) (lf 8120705081) (lf 8120705081)) (node (lf 16846119067) (lf 16577790056) (lf 16846119067) (lf 16846119067)) (node (lf 2039929) (lf 999892582073237546) (lf 2039929) (lf 2039929))) (node (node (lf 8191210140627843104918) (lf 963877533915988008) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592315) (lf 7084333443002902364200) (lf 4362592315) (lf 4362592315)) (node (lf 1876069) (lf 1062927584632881164) (lf 1876069) (lf 1876069)) (node (lf 140203773386943) (lf 127558247841886) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 7379454317793297612932) (lf 3457327) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 89464347826474012186542088) (lf 1026937276360065108) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 893009) (lf 9150485886046581620800) (lf 893009) (lf 893009)) (node (lf 132506789159081) (lf 1062927584633159694) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10268893331) (lf 3260783) (lf 10268893331) (lf 10268893331)) (node (lf 1482931) (lf 8412580072309605793816) (lf 1482931) (lf 1482931)) (node (lf 53332287348761) (lf 98416223453204) (lf 53332287348761) (lf 53332287348761)) (node (lf 811091) (lf 10335420442) (lf 811091) (lf 811091))) (node (node (lf 33537319477269) (lf 900827138327379996) (lf 33537319477269) (lf 33537319477269)) (node (lf 34638710399003) (lf 8265006121918684200988) (lf 34638710399003) (lf 34638710399003)) (node (lf 1008927827197329564) (lf 1044957171353976926) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8389615675) (lf 15570108464) (lf 8389615675) (lf 8389615675))) (node (node (lf 10625756967207516225564) (lf 963877534318641198) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12819226783) (lf 7822320299542938452008) (lf 12819226783) (lf 12819226783)) (node (lf 1062977070778040484) (lf 990876586591076364) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 16980385985) (lf 1071984262045827152) (lf 16980385985) (lf 16980385985)))))) (node (node (node (node (node (lf 155655) (lf 1144052860462170336) (lf 8781695135152958406748) (lf 155655)) (node (lf 106113677910169) (lf 1035935128356700206) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738221944865) (lf 8855337967672552390696) (lf 35738221944865) (lf 35738221944865)) (node (lf 61029942616163) (lf 846764694902669324) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 1171471) (lf 3309873) (lf 1171471) (lf 1171471)) (node (lf 101716168319113) (lf 1144030866671910996) (lf 101716168319113) (lf 101716168319113)) (node (lf 14966972615) (lf 9150539933640156676168) (lf 14966972615) (lf 14966972615)) (node (lf 9150666052578913616040) (lf 118756785979406) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 14429642899) (lf 3482023) (lf 14429642899) (lf 14429642899)) (node (lf 33538661720085) (lf 8855337958876459368472) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526963769429) (lf 1062947928283119636) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007251) (lf 130852219371546) (lf 2007251) (lf 2007251))) (node (node (lf 33537050976269) (lf 1008913529384468508) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178115550791936065562) (lf 8855337961075482624028) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 69825498701911) (lf 74770012012552) (lf 69825498701911) (lf 69825498701911)) (node (lf 16980598971) (lf 122052099571760) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1597603) (lf 3326217) (lf 1597603) (lf 1597603)) (node (lf 15235063971) (lf 1116999922052169780) (lf 15235063971) (lf 15235063971)) (node (lf 1468229559387750471) (lf 8855473075661373751336) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 131407143297191) (lf 127550328537100) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1310856) (lf 3375425) (lf 1310856) (lf 1310856)) (node (lf 12550758563) (lf 1135030264486920288) (lf 12550758563) (lf 12550758563)) (node (lf 8043744303020015894674) (lf 8855446078252865290324) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980484325) (lf 87970862596116) (lf 16980484325) (lf 16980484325))) (node (node (lf 88520954929289) (lf 3416479) (lf 88520954929289) (lf 88520954929289)) (node (lf 9002857884217955877012) (lf 8412426952121298173980) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136903762043081) (lf 2023472) (lf 136903762043081) (lf 136903762043081)) (node (lf 8121131093) (lf 108862389141536) (lf 8121131093) (lf 8121131093))) (node (node (lf 990879889489084564) (lf 810734803673841694) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 33539064504349) (lf 9298167905236374257692) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843297) (lf 972852292208689160) (lf 1843297) (lf 1843297)) (node (lf 16980599021) (lf 8560181066288524214332) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 4764852231) (lf 3424537) (lf 4764852231) (lf 4764852231)) (node (lf 11342749829) (lf 954870336271843392) (lf 11342749829) (lf 11342749829)) (node (lf 57729259986953) (lf 8855337970971087274030) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642341) (lf 999907975236206604) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 83418980732527781374738436) (lf 3244369) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34637904994319) (lf 1117024658312331376) (lf 34637904994319) (lf 34637904994319)) (node (lf 1098997070630109332) (lf 16576282636) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 9372022478413690945710) (lf 127553281785876) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7969822190145161576584) (lf 878304192119652376) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1368215) (lf 6862972507520915324956) (lf 1368215) (lf 1368215)) (node (lf 9150562459341049888920) (lf 14496981080) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 16443547829) (lf 11006509092) (lf 16443547829) (lf 16443547829))) (node (node (lf 122606352326807) (lf 1134993976845107230) (lf 122606352326807) (lf 122606352326807)) (node (lf 139100906021021) (lf 9150341752166807830558) (lf 139100906021021) (lf 139100906021021)) (node (lf 15101305049) (lf 1044909887320621064) (lf 15101305049) (lf 15101305049)) (node (lf 14093884496544902529118) (lf 15838576720) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 10268778631) (lf 3227941) (lf 10268778631) (lf 10268778631)) (node (lf 15503581351) (lf 1026930679290298440) (lf 15503581351) (lf 15503581351)) (node (lf 127557845983368) (lf 9150620987438333214772) (lf 127557845983368) (lf 127557845983368)) (node (lf 132506789404841) (lf 666610815545278478) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 117110136283269) (lf 3342687) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737416622121) (lf 9371702677753190219800) (lf 35737416622121) (lf 35737416622121)) (node (lf 9076798002144061571222) (lf 98415820800014) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16175194349) (lf 10335158298) (lf 16175194349) (lf 16175194349))) (node (node (lf 18143888236565) (lf 878288799225069596) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416622761) (lf 9150395794262824747036) (lf 12416622761) (lf 12416622761)) (node (lf 68725987057693) (lf 108863664291910) (lf 68725987057693) (lf 68725987057693)) (node (lf 13872496543862660726840) (lf 8191345254109859774506) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 18144022470681) (lf 1035935127954047016) (lf 18144022470681) (lf 18144022470681)) (node (lf 4228341791) (lf 7379508369780556333096) (lf 4228341791) (lf 4228341791)) (node (lf 13134568226422340206628) (lf 846758097832804364) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 17114833089) (lf 130857722298476) (lf 17114833089) (lf 17114833089))))) (node (node (node (node (lf 1138821) (lf 1144050660901912768) (lf 1138821) (lf 1138821)) (node (lf 106113677893785) (lf 1144021519413788718) (lf 106113677893785) (lf 106113677893785)) (node (lf 11806208975238511067168) (lf 7896161319033439420456) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 57731273252903) (lf 1062937480237678604) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1215997190170861574) (lf 3506485) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 828755251310133384) (lf 1035945575126450262) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14966972559) (lf 9150548940839411433544) (lf 14966972559) (lf 14966972559)) (node (lf 15906726059) (lf 130851414065166) (lf 15906726059) (lf 15906726059))) (node (node (lf 7895918115861830975622) (lf 3252619) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93091568007182266614972436) (lf 9150539907251877609496) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 66526426865689) (lf 891811142845382682) (lf 66526426865689) (lf 66526426865689)) (node (lf 2023635) (lf 1044919782925271066) (lf 2023635) (lf 2023635))) (node (node (lf 85837127663781805736280084) (lf 1080949681804935196) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138001394393243) (lf 8265096193911231774748) (lf 138001394393243) (lf 138001394393243)) (node (lf 1576312652513853470) (lf 972852292208394248) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 16846119099) (lf 1044957166320730160) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1409359877) (lf 3260685) (lf 1409359877) (lf 1409359877)) (node (lf 55528894308389) (lf 878307492936286266) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023060679) (lf 9298239969427482083368) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870067985174806694) (lf 990895278289027084) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5570256915) (lf 3506497) (lf 5570256915) (lf 5570256915)) (node (lf 15906349227) (lf 1080989264223535204) (lf 15906349227) (lf 15906349227)) (node (lf 12544308438262711230546) (lf 9150621013826612281444) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 62129856897071) (lf 9932505108) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 101715631349909) (lf 3383707) (lf 101715631349909) (lf 101715631349909)) (node (lf 93696104730989123072213014) (lf 9371657643955939688476) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 136904298930389) (lf 122057803939888) (lf 136904298930389) (lf 136904298930389)) (node (lf 8389566517) (lf 122056528871456) (lf 8389566517) (lf 8389566517))) (node (node (lf 990895282853224596) (lf 878307491057238046) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 68723839311925) (lf 9298185919634883772444) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332690018385) (lf 9127460872) (lf 53332690018385) (lf 53332690018385)) (node (lf 139105067049149) (lf 8707908141265799938108) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 13355786375) (lf 3162395) (lf 13355786375) (lf 13355786375)) (node (lf 15369412773) (lf 1026926277485690944) (lf 15369412773) (lf 15369412773)) (node (lf 57730333745161) (lf 9371972905825460846638) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500738601) (lf 120952453726220) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 83418980840616371656237060) (lf 3375445) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 96218744414351) (lf 1135043458626453624) (lf 96218744414351) (lf 96218744414351)) (node (lf 52232775721031) (lf 974860) (lf 52232775721031) (lf 52232775721031)) (node (lf 62129856946225) (lf 1062930883168305172) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1270046982769180699) (lf 954870333587488792) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1515577) (lf 8264925057125391384604) (lf 1515577) (lf 1515577)) (node (lf 14832853203) (lf 14765416540) (lf 14832853203) (lf 14832853203)) (node (lf 1040503) (lf 129753378816036) (lf 1040503) (lf 1040503))) (node (node (lf 87421577519247) (lf 878297596123529256) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953559197) (lf 8855274911780210950174) (lf 12953559197) (lf 12953559197)) (node (lf 1013431976714764448) (lf 693632409685573644) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 17114816735) (lf 127557845188696) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 11342520453) (lf 3457321) (lf 11342520453) (lf 11342520453)) (node (lf 31339370061861) (lf 1117002668079775816) (lf 31339370061861) (lf 31339370061861)) (node (lf 1794243) (lf 8855337977568157040698) (lf 1794243) (lf 1794243)) (node (lf 136905372803301) (lf 720654008926339086) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7822230218758660702340) (lf 3424613) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1369129474381430824) (lf 8264925054926368129048) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1777753) (lf 1062947927880466446) (lf 1777753) (lf 1777753)) (node (lf 1007733) (lf 1044919782925008922) (lf 1007733) (lf 1007733))) (node (node (lf 15944730714125) (lf 810733704162213916) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526425) (lf 7822257242551085383708) (lf 12953526425) (lf 12953526425)) (node (lf 121510733455517) (lf 1112518863621029958) (lf 121510733455517) (lf 121510733455517)) (node (lf 136905641107641) (lf 1044938474622779440) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 53330676293663) (lf 1144021519011135528) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575611) (lf 8486340035802906968104) (lf 12953575611) (lf 12953575611)) (node (lf 128108474425509) (lf 1044916484389896204) (lf 128108474425509) (lf 128108474425509)) (node (lf 17114734817) (lf 8707863110767084290118) (lf 17114734817) (lf 17114734817))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 15100813465) (lf 900827139937992756) (lf 15100813465) (lf 15100813465)) (node (lf 12953559201) (lf 8265105207707556298792) (lf 12953559201) (lf 12953559201)) (node (lf 108203214755541699262988326) (lf 11408850956) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 13892968591) (lf 3424567) (lf 13892968591) (lf 13892968591)) (node (lf 1044936279962452104) (lf 1144031966183538774) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 62128917192777) (lf 8855464086054305038408) (lf 62128917192777) (lf 62128917192777)) (node (lf 15772442795) (lf 1062927584633421838) (lf 15772442795) (lf 15772442795))) (node (node (lf 48929945329673) (lf 3449251) (lf 48929945329673) (lf 48929945329673)) (node (lf 103915996881045) (lf 9150620972045170425880) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526426767385) (lf 1112507865551798298) (lf 66526426767385) (lf 66526426767385)) (node (lf 2056371) (lf 8707908122574102265882) (lf 2056371) (lf 2056371))) (node (node (lf 103914386186389) (lf 1134992877333479452) (lf 103914386186389) (lf 103914386186389)) (node (lf 9224227824150620029098) (lf 9371900838335818137628) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123710025162911) (lf 8707502788712033533960) (lf 123710025162911) (lf 123710025162911)) (node (lf 68727329366077) (lf 108864268189756) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 2483200005) (lf 3244303) (lf 2483200005) (lf 2483200005)) (node (lf 10773348927599102173188) (lf 1008913531397734458) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 8486430125394151096454) (lf 8855274920576303972398) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273498697) (lf 655372) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14161240211) (lf 3227975) (lf 14161240211) (lf 14161240211)) (node (lf 15839084708) (lf 1135032459752079460) (lf 15839084708) (lf 15839084708)) (node (lf 121510599237843) (lf 9298276032309361573990) (lf 121510599237843) (lf 121510599237843)) (node (lf 1648386740367253550) (lf 103364025614356) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 119309428007061) (lf 3539327) (lf 119309428007061) (lf 119309428007061)) (node (lf 1515671) (lf 7822176177757792567324) (lf 1515671) (lf 1515671)) (node (lf 136903762026649) (lf 999902483382517820) (lf 136903762026649) (lf 136903762026649)) (node (lf 16980582645) (lf 8117540257918819696672) (lf 16980582645) (lf 16980582645))) (node (node (lf 52229017165847) (lf 1008893187278503966) (lf 52229017165847) (lf 52229017165847)) (node (lf 11658900736126696718364) (lf 9298239962830412316700) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 53332555735073) (lf 127552476479496) (lf 53332555735073) (lf 53332555735073)) (node (lf 16980484317) (lf 122059079008326) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 13355901063) (lf 3326235) (lf 13355901063) (lf 13355901063)) (node (lf 1368103) (lf 1080971125838446656) (lf 1368103) (lf 1368103)) (node (lf 119310502125705) (lf 9371810779537410097204) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129453998121) (lf 1044953867785797644) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 117108525670547) (lf 3408215) (lf 117108525670547) (lf 117108525670547)) (node (lf 131403384971407) (lf 8264852997332330070040) (lf 131403384971407) (lf 131403384971407)) (node (lf 103367511432038939215151126) (lf 12013142028) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129722695761) (lf 720660605996105754) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 120407194837147) (lf 1026904287253135384) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120639541) (lf 9150368772665060474908) (lf 8120639541) (lf 8120639541)) (node (lf 16846151899) (lf 15570108467) (lf 16846151899) (lf 16846151899)) (node (lf 2089207) (lf 8560289139485441769508) (lf 2089207) (lf 2089207))) (node (node (lf 122608365592719) (lf 900812293779554344) (lf 122608365592719) (lf 122608365592719)) (node (lf 16980091037) (lf 9150485867354883948574) (lf 16980091037) (lf 16980091037)) (node (lf 15772475619) (lf 9529573388) (lf 15772475619) (lf 15772475619)) (node (lf 17114587327) (lf 127558113624156) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 13490135177) (lf 3260715) (lf 13490135177) (lf 13490135177)) (node (lf 57727649128457) (lf 963886881576763476) (lf 57727649128457) (lf 57727649128457)) (node (lf 1925259) (lf 8265042170506912530496) (lf 1925259) (lf 1925259)) (node (lf 128108474212521) (lf 78070694674446) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 2080579607) (lf 3211625) (lf 2080579607) (lf 2080579607)) (node (lf 434227) (lf 9150395792063801491480) (lf 434227) (lf 434227)) (node (lf 48934106603545) (lf 12013699092) (lf 48934106603545) (lf 48934106603545)) (node (lf 1007715) (lf 8117414153830718210074) (lf 1007715) (lf 1007715))) (node (node (lf 51129237069837) (lf 864776899690758172) (lf 51129237069837) (lf 51129237069837)) (node (lf 16711622809) (lf 9150422815860589019164) (lf 16711622809) (lf 16711622809)) (node (lf 139103322218653) (lf 1112511168247480408) (lf 139103322218653) (lf 139103322218653)) (node (lf 9187586568371679461560) (lf 14496235568) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 53330676293657) (lf 878307492130979886) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819325103) (lf 7896071247040891846696) (lf 12819325103) (lf 12819325103)) (node (lf 134705812644005) (lf 846761396367736844) (lf 134705812644005) (lf 134705812644005)) (node (lf 16980582625) (lf 1044957166320730192) (lf 16980582625) (lf 16980582625))))) (node (node (node (node (lf 1335435) (lf 3211529) (lf 1335435) (lf 1335435)) (node (lf 1335331) (lf 1026927929504596020) (lf 1335331) (lf 1335331)) (node (lf 1728707) (lf 9298167911833444024360) (lf 1728707) (lf 1728707)) (node (lf 131407277777063) (lf 5369102348) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10738581640) (lf 3391803) (lf 10738581640) (lf 10738581640)) (node (lf 163831125205026) (lf 1080987065200279648) (lf 163831125205026) (lf 163831125205026)) (node (lf 14698586323) (lf 9150620998433449492552) (lf 14698586323) (lf 14698586323)) (node (lf 139104396091627) (lf 6936669407425293664276) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 84628054252200188107210760) (lf 3187075) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 6936804533563976614036) (lf 6862900449926877265948) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441764505) (lf 1112518860668239898) (lf 119311441764505) (lf 119311441764505)) (node (lf 9224480056518695862450) (lf 990879885126139936) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 121506840682645) (lf 756691608145297438) (lf 121506840682645) (lf 121506840682645)) (node (lf 1548349) (lf 8412724189696705167388) (lf 1548349) (lf 1548349)) (node (lf 9371954918371161194654) (lf 87970057289736) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 14020088513050675216444) (lf 122058407919676) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 90169886703749) (lf 3227925) (lf 90169886703749) (lf 90169886703749)) (node (lf 12148056227) (lf 1116999922454822970) (lf 12148056227) (lf 12148056227)) (node (lf 57729796874311) (lf 7822320302841473335342) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129454243881) (lf 15570108428) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 46731190542357) (lf 3490121) (lf 46731190542357) (lf 46731190542357)) (node (lf 26941189349391) (lf 1080990367493259366) (lf 26941189349391) (lf 26941189349391)) (node (lf 134704738771093) (lf 135799215603724) (lf 134704738771093) (lf 134704738771093)) (node (lf 140203773452463) (lf 9932767252) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 119309428007049) (lf 878288798956634136) (lf 119309428007049) (lf 119309428007049)) (node (lf 1466519) (lf 8855193845887406506012) (lf 1466519) (lf 1466519)) (node (lf 136903761928345) (lf 16577511494) (lf 136903761928345) (lf 136903761928345)) (node (lf 16980549861) (lf 8707863089876363362336) (lf 16980549861) (lf 16980549861))) (node (node (lf 88521357615247) (lf 1080950781316562974) (lf 88521357615247) (lf 88521357615247)) (node (lf 139101174472891) (lf 9372080982320913285148) (lf 139101174472891) (lf 139101174472891)) (node (lf 15101321437) (lf 7969885227341442498568) (lf 15101321437) (lf 15101321437)) (node (lf 139104664395965) (lf 14496235600) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 40134926082057) (lf 3277089) (lf 40134926082057) (lf 40134926082057)) (node (lf 11745435815) (lf 954873085252239432) (lf 11745435815) (lf 11745435815)) (node (lf 118760746303624) (lf 9298059832039456702516) (lf 118760746303624) (lf 118760746303624)) (node (lf 136904835916005) (lf 1044957166320730124) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 99516071190661) (lf 3244383) (lf 99516071190661) (lf 99516071190661)) (node (lf 1071961176664260774) (lf 8412471985918548705304) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 122609976631495) (lf 122057803939852) (lf 122609976631495) (lf 122609976631495)) (node (lf 13577312605488510992464) (lf 8117288053041151606810) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 8043618172539944263818) (lf 1116999920173121560) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 3825541145) (lf 7084360458003596869660) (lf 3825541145) (lf 3825541145)) (node (lf 9224371956933029675162) (lf 15839158380) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 13872496543863466164312) (lf 108863060230186) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 8191210140627843104910) (lf 1008898684836642856) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362592303) (lf 7379481348182792060968) (lf 4362592303) (lf 4362592303)) (node (lf 64328745951333) (lf 693635708220506124) (lf 64328745951333) (lf 64328745951333)) (node (lf 9408965512754617893054) (lf 129757271130206) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1171595) (lf 3178801) (lf 1171595) (lf 1171595)) (node (lf 89464347826477860678582280) (lf 1035944475614822484) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 663565) (lf 9298167925027583557696) (lf 663565) (lf 663565)) (node (lf 136904835670185) (lf 103363622961166) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10671562903) (lf 3285391) (lf 10671562903) (lf 10671562903)) (node (lf 1532083) (lf 9371810764144247308312) (lf 1532083) (lf 1532083)) (node (lf 66526426882121) (lf 972875935735545876) (lf 66526426882121) (lf 66526426882121)) (node (lf 111830139851395718072385586) (lf 120956614574106) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 51129505521685) (lf 954848892238331932) (lf 51129505521685) (lf 51129505521685)) (node (lf 33539064422427) (lf 9298023790048298139676) (lf 33539064422427) (lf 33539064422427)) (node (lf 1135030266232520860) (lf 1062971569863491678) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8523833403) (lf 15838576688) (lf 8523833403) (lf 8523833403))) (node (node (lf 10625756967207516209176) (lf 1008901983371526190) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 17114325167) (lf 7896107275837910876200) (lf 17114325167) (lf 17114325167)) (node (lf 1099005867797004452) (lf 999883785980035084) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 16712081633) (lf 8191345279398627213400) (lf 16712081633) (lf 16712081633)))))) (node (node (node (node (node (lf 286727) (lf 1144052860462170304) (lf 8707908159957497610334) (lf 286727)) (node (lf 12953329823) (lf 1080971124630487086) (lf 12953329823) (lf 12953329823)) (node (lf 11806208975238779568176) (lf 9150485872852442087464) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 57731273482311) (lf 10737680396) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 148436083138566) (lf 3326257) (lf 148436083138566) (lf 148436083138566)) (node (lf 128105521160357) (lf 1008923977362178134) (lf 128105521160357) (lf 128105521160357)) (node (lf 16040714439) (lf 8265105225299742343240) (lf 16040714439) (lf 16040714439)) (node (lf 16040960235) (lf 120955809267726) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671546503) (lf 3539313) (lf 10671546503) (lf 10671546503)) (node (lf 64325524299813) (lf 9150485864056349065240) (lf 64325524299813) (lf 64325524299813)) (node (lf 53332287332377) (lf 98416625844250) (lf 53332287332377) (lf 53332287332377)) (node (lf 2007219) (lf 8560181047596826542106) (lf 2007219) (lf 2007219))) (node (node (lf 51129237020685) (lf 1026906486276390940) (lf 51129237020685) (lf 51129237020685)) (node (lf 94905178124557991190806554) (lf 9150485866255372320796) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332690001951) (lf 9126903816) (lf 53332690001951) (lf 53332690001951)) (node (lf 17114816747) (lf 127550328799280) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 7158066364012550996100) (lf 3178765) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 1135014320561684532) (lf 11476983971) (lf 11476983971)) (node (lf 1468220762355195910) (lf 9150620980841263448104) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 9076870068535266394310) (lf 130849266073612) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1204243) (lf 3408193) (lf 1204243) (lf 1204243)) (node (lf 8633913991695749628042) (lf 1144037463741677664) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1744981) (lf 9150593983432754987092) (lf 1744981) (lf 1744981)) (node (lf 1135039063399416036) (lf 720657309608706068) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 119307817394327) (lf 3441021) (lf 119307817394327) (lf 119307817394327)) (node (lf 466967) (lf 8855148809891132719132) (lf 466967) (lf 466967)) (node (lf 119311441666201) (lf 12013142064) (lf 119311441666201) (lf 119311441666201)) (node (lf 8121131061) (lf 10738073632) (lf 8121131061) (lf 8121131061))) (node (node (lf 8117414157133615939732) (lf 878300893987373086) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723570860085) (lf 9371954881531346681884) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690051161) (lf 103363220307976) (lf 53332690051161) (lf 53332690051161)) (node (lf 16980599005) (lf 8117540273311982485564) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 9597689991) (lf 3473689) (lf 9597689991) (lf 9597689991)) (node (lf 15369314469) (lf 963877535526600768) (lf 15369314469) (lf 15369314469)) (node (lf 57730333810761) (lf 9150485876150976970798) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129454227529) (lf 1044943972181000204) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 83418980840616371656237074) (lf 3260753) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 61026184060943) (lf 1117024662070427760) (lf 61026184060943) (lf 61026184060943)) (node (lf 1098999269653364884) (lf 103366105989132) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1974385) (lf 129752305074196) (lf 1974385) (lf 1974385))) (node (node (lf 1269787) (lf 864774700667502616) (lf 1269787) (lf 1269787)) (node (lf 2023591) (lf 7084333436405832597532) (lf 2023591) (lf 2023591)) (node (lf 9150593986187843141784) (lf 14496489560) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16443416757) (lf 118758262374436) (lf 16443416757) (lf 16443416757))) (node (node (lf 105014166282383) (lf 1135014319085289502) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953559221) (lf 7379481342685233922078) (lf 12953559221) (lf 12953559221)) (node (lf 123709890961569) (lf 8560262102494514708488) (lf 123709890961569) (lf 123709890961569)) (node (lf 14093884496544902529086) (lf 15972810832) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 11342520455) (lf 3260709) (lf 11342520455) (lf 11342520455)) (node (lf 8486285992611741450374) (lf 1035937878545055816) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695939) (lf 9298239976024551850036) (lf 1695939) (lf 1695939)) (node (lf 136904835915977) (lf 8559955861018387841038) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 6641530511650192507012) (lf 3375457) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62125695688745) (lf 6641611576436974796824) (lf 62125695688745) (lf 62125695688745)) (node (lf 9076770979996205891734) (lf 972875935332892686) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16175194345) (lf 84667764441114) (lf 16175194345) (lf 16175194345))) (node (node (lf 18143888236557) (lf 756690508633669660) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416622745) (lf 9297969746852769595420) (lf 12416622745) (lf 12416622745)) (node (lf 8389369941) (lf 135802974240838) (lf 8389369941) (lf 8389369941)) (node (lf 16712114409) (lf 12616958000) (lf 16712114409) (lf 16712114409))) (node (node (lf 35736342749213) (lf 1080971124227833896) (lf 35736342749213) (lf 35736342749213)) (node (lf 8523341883) (lf 8486313014205142695976) (lf 8523341883) (lf 8523341883)) (node (lf 13134604255219359170596) (lf 9932275724) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 17114800369) (lf 972886377069412422) (lf 17114800369) (lf 17114800369))))) (node (node (node (node (lf 1204357) (lf 1135043461647171776) (lf 1204357) (lf 1204357)) (node (lf 12953329821) (lf 837768496066019380) (lf 12953329821) (lf 12953329821)) (node (lf 11806208974138999439392) (lf 8265096200508301541416) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 61029808365639) (lf 90163174998028) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 10671480967) (lf 3522869) (lf 10671480967) (lf 10671480967)) (node (lf 1044936279962468516) (lf 1080981571400237142) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 16040714383) (lf 8412724213885960978504) (lf 16040714383) (lf 16040714383)) (node (lf 16040943843) (lf 8707754993589701623822) (lf 16040943843) (lf 16040943843))) (node (node (lf 1253401) (lf 3375481) (lf 1253401) (lf 1253401)) (node (lf 93091568025196665124454420) (lf 8265105198911463276568) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526963769417) (lf 98416626106394) (lf 66526963769417) (lf 66526963769417)) (node (lf 2023603) (lf 1062934181703188506) (lf 2023603) (lf 2023603))) (node (node (lf 85837127663781805736280076) (lf 1080971123422527516) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138001528610971) (lf 8412670146501176623132) (lf 138001528610971) (lf 138001528610971)) (node (lf 1576329145255452702) (lf 999873890375270408) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 9372081034554964132026) (lf 1062971565098647600) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 2483101701) (lf 3293453) (lf 2483101701) (lf 2483101701)) (node (lf 10773132748219717271556) (lf 900827140340645946) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 127008023044231) (lf 9298275998224501112872) (lf 127008023044231) (lf 127008023044231)) (node (lf 1908841) (lf 1044938474622779404) (lf 1908841) (lf 1908841))) (node (node (lf 10134659219) (lf 3522881) (lf 10134659219) (lf 10134659219)) (node (lf 15906349221) (lf 1080989267981631588) (lf 15906349221) (lf 15906349221)) (node (lf 102762974726248130400632852) (lf 9150666049822886068324) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826572574767) (lf 81369229557780) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 119307817394325) (lf 3408255) (lf 119307817394325) (lf 119307817394325)) (node (lf 1515699) (lf 6420223628153316507676) (lf 1515699) (lf 1515699)) (node (lf 123709622493337) (lf 135804584968240) (lf 123709622493337) (lf 123709622493337)) (node (lf 7852564565) (lf 127554087092256) (lf 7852564565) (lf 7852564565))) (node (node (lf 1302559) (lf 900827138461597726) (lf 1302559) (lf 1302559)) (node (lf 68723839311901) (lf 9371972895929856196636) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332690018337) (lf 118756383326216) (lf 53332690018337) (lf 53332690018337)) (node (lf 16980549869) (lf 13288210502) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 10134610055) (lf 3195163) (lf 10134610055) (lf 10134610055)) (node (lf 15369281669) (lf 1026927930309902400) (lf 15369281669) (lf 15369281669)) (node (lf 12101532535098123534344) (lf 7379535397975390371892) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 57731139051561) (lf 122052099571724) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 99516071190675) (lf 3391829) (lf 99516071190675) (lf 99516071190675)) (node (lf 131403384971431) (lf 1144050657881211000) (lf 131403384971431) (lf 131403384971431)) (node (lf 52232775720983) (lf 2023436) (lf 52232775720983) (lf 52232775720983)) (node (lf 62129856913489) (lf 8707854076080038838292) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1270046982634954770) (lf 963877532842246168) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 4362543157) (lf 8412499009715336232988) (lf 4362543157) (lf 4362543157)) (node (lf 16846135515) (lf 16577691740) (lf 16846135515) (lf 16846135515)) (node (lf 974951) (lf 130852890460196) (lf 974951) (lf 974951))) (node (node (lf 105014032031887) (lf 878300894658461736) (lf 105014032031887) (lf 105014032031887)) (node (lf 12685058205) (lf 7896107270340352737310) (lf 12685058205) (lf 12685058205)) (node (lf 1859683) (lf 738668406630367244) (lf 1859683) (lf 1859683)) (node (lf 17114816703) (lf 129756868477016) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 13490004101) (lf 3162411) (lf 13490004101) (lf 13490004101)) (node (lf 26940786647049) (lf 1117002671837872200) (lf 26940786647049) (lf 26940786647049)) (node (lf 1925315) (lf 9298059835337991585850) (lf 1925315) (lf 1925315)) (node (lf 132506789388457) (lf 738668409583337486) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7822230220957683957892) (lf 3457381) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1369155862660497448) (lf 8412499007516312977432) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 53332287348821) (lf 1112518859862933518) (lf 53332287348821) (lf 53332287348821)) (node (lf 958563) (lf 1062934181702926362) (lf 958563) (lf 958563))) (node (node (lf 33537051025429) (lf 878300893853155356) (lf 33537051025429) (lf 33537051025429)) (node (lf 16711688377) (lf 8264979100320919928860) (lf 16711688377) (lf 16711688377)) (node (lf 139103053766813) (lf 122057803939920) (lf 139103053766813) (lf 139103053766813)) (node (lf 16712016089) (lf 1062952873400696880) (lf 16712016089) (lf 16712016089))) (node (node (lf 35736342732825) (lf 878300895061114926) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575599) (lf 8855274917277769089064) (lf 12953575599) (lf 12953575599)) (node (lf 130307497681061) (lf 1062930883167813644) (lf 130307497681061) (lf 130307497681061)) (node (lf 17114734785) (lf 1044953867785797712) (lf 17114734785) (lf 17114734785))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 1335431) (lf 1335431)) (node (lf 123708011454617) (lf 954870335466537012) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953526433) (lf 9150548923247225389096) (lf 12953526433) (lf 12953526433)) (node (lf 131407277777123) (lf 103358119936012) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 7600842271574514024582) (lf 3473719) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1400875) (lf 1026943869671735392) (lf 1400875) (lf 1400875)) (node (lf 1513271053890756680) (lf 9150611991234194735176) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16846250155) (lf 8560262105793049591822) (lf 16846250155) (lf 16846250155))) (node (node (lf 48930482233353) (lf 3473785) (lf 48930482233353) (lf 48930482233353)) (node (lf 134702859460773) (lf 6198817663272125448220) (lf 134702859460773) (lf 134702859460773)) (node (lf 123709622509781) (lf 999897533902471194) (lf 123709622509781) (lf 123709622509781)) (node (lf 1859795) (lf 846764694902800416) (lf 1859795) (lf 1859795))) (node (node (lf 121506572230805) (lf 1135014318951071772) (lf 121506572230805) (lf 121506572230805)) (node (lf 9224227824150620029082) (lf 8265105201110486532124) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202699579551) (lf 81372987424776) (lf 140202699579551) (lf 140202699579551)) (node (lf 68726792364093) (lf 12617121852) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 10000343173) (lf 3293455) (lf 10000343173) (lf 10000343173)) (node (lf 11342749859) (lf 1026922978950807610) (lf 11342749859) (lf 11342749859)) (node (lf 8486466157489704943750) (lf 7379562416274619760686) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273498665) (lf 14496235532) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7748434236364146507923) (lf 3260743) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15839232170) (lf 1135032463510175844) (lf 15839232170) (lf 15839232170)) (node (lf 121510330785941) (lf 74770213634056) (lf 121510330785941) (lf 121510330785941)) (node (lf 140203907735783) (lf 8117414150532183326740) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 101715631349897) (lf 702645114081869848) (lf 101715631349897) (lf 101715631349897)) (node (lf 2023609) (lf 8264898035527627112476) (lf 2023609) (lf 2023609)) (node (lf 136904298930377) (lf 1062952878165819452) (lf 136904298930377) (lf 136904298930377)) (node (lf 16712114405) (lf 8191327234213792120864) (lf 16712114405) (lf 16712114405))) (node (node (lf 52229017165839) (lf 1008913529518686238) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557187765) (lf 9372026939125384740892) (lf 106115557187765) (lf 106115557187765)) (node (lf 53332287299617) (lf 129751499767816) (lf 53332287299617) (lf 53332287299617)) (node (lf 16980484285) (lf 127556637229126) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 13356032135) (lf 3490077) (lf 13356032135) (lf 13356032135)) (node (lf 3154452519) (lf 1116999922857476160) (lf 3154452519) (lf 3154452519)) (node (lf 128106595147913) (lf 8265042163909842763828) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500509225) (lf 1062968266563715084) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 117110136283283) (lf 3424599) (lf 117110136283283) (lf 117110136283283)) (node (lf 131403384938639) (lf 6420223625954293252120) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441748167) (lf 16576544780) (lf 119311441748167) (lf 119311441748167)) (node (lf 62129722695729) (lf 6936696432321592819738) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 120409073901723) (lf 1026927927625547800) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362543145) (lf 9297942725255005323292) (lf 4362543145) (lf 4362543145)) (node (lf 14967070875) (lf 15570722920) (lf 14967070875) (lf 14967070875)) (node (lf 2023655) (lf 11408900138) (lf 2023655) (lf 2023655))) (node (node (lf 7010483411371519295630) (lf 900827139132686376) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9298023808194401697948) (lf 8855464062964560855070) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15504007331) (lf 78070694395916) (lf 15504007331) (lf 15504007331)) (node (lf 140204578824415) (lf 129757136912476) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 13490266249) (lf 3309867) (lf 13490266249) (lf 13490266249)) (node (lf 57728185999369) (lf 1008922877850550356) (lf 57728185999369) (lf 57728185999369)) (node (lf 1053962173398139018) (lf 8412616123096857378880) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 136905372803273) (lf 990869989521489934) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5838675991) (lf 3342697) (lf 5838675991) (lf 5838675991)) (node (lf 483379) (lf 7896071238244798824472) (lf 483379) (lf 483379)) (node (lf 53332287348809) (lf 16577101844) (lf 53332287348809) (lf 53332287348809)) (node (lf 1007699) (lf 8707709964190497603610) (lf 1007699) (lf 1007699))) (node (node (lf 51131384569883) (lf 878307490923020316) (lf 51131384569883) (lf 51131384569883)) (node (lf 9150449853405299277976) (lf 9297996768450533867548) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103053717661) (lf 1044953872819093592) (lf 139103053717661) (lf 139103053717661)) (node (lf 2056315) (lf 14764703792) (lf 2056315) (lf 2056315))) (node (node (lf 10625612834976808796184) (lf 900827139535339566) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12819325087) (lf 8265006128515753967656) (lf 12819325087) (lf 12819325087)) (node (lf 134706081079461) (lf 10334978060) (lf 134706081079461) (lf 134706081079461)) (node (lf 16980582593) (lf 1062971565098647632) (lf 16980582593) (lf 16980582593))))) (node (node (node (node (lf 1597579) (lf 3227913) (lf 1597579) (lf 1597579)) (node (lf 2885984291) (lf 1035935128759353396) (lf 2885984291) (lf 2885984291)) (node (lf 1859779) (lf 8486529186987256873000) (lf 1859779) (lf 1859779)) (node (lf 128108608413863) (lf 118753161773068) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1163400) (lf 3506491) (lf 1163400) (lf 1163400)) (node (lf 1342104577880973346) (lf 1080987068958376032) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 14698602707) (lf 9150666034429723279432) (lf 14698602707) (lf 14698602707)) (node (lf 16175177963) (lf 84672327663636) (lf 16175177963) (lf 16175177963))) (node (node (lf 88520954929301) (lf 3219847) (lf 88520954929301) (lf 88520954929301)) (node (lf 9002857885867424759972) (lf 7822131141761518780444) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709622509769) (lf 1112511164489383968) (lf 123709622509769) (lf 123709622509769)) (node (lf 2007157) (lf 999887084515098656) (lf 2007157) (lf 2007157))) (node (node (lf 121508719763613) (lf 878294296917508126) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738222026805) (lf 8486511165991677591580) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371954918371161129118) (lf 90169080578056) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 14020088513050138345532) (lf 127555966140476) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1006706695) (lf 3277077) (lf 1006706695) (lf 1006706695)) (node (lf 15369281699) (lf 1135009370007896122) (lf 15369281699) (lf 15369281699)) (node (lf 44535120453641) (lf 7896107279136445759534) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500755017) (lf 15838576652) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 46732801155093) (lf 3539273) (lf 46732801155093) (lf 46732801155093)) (node (lf 61026184060971) (lf 1117019164512288870) (lf 61026184060971) (lf 61026184060971)) (node (lf 134705007206549) (lf 98416222961676) (lf 134705007206549) (lf 134705007206549)) (node (lf 9372026984762366017742) (lf 118757188632596) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 6789122479188201341064) (lf 878294296514854936) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564839) (lf 9150341751067296202780) (lf 1564839) (lf 1564839)) (node (lf 9150593986187843240136) (lf 1466448) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 16980549845) (lf 93469494558756) (lf 16980549845) (lf 16980549845))) (node (node (lf 105014166282395) (lf 1080971123556745246) (lf 105014166282395) (lf 105014166282395)) (node (lf 12685107381) (lf 7379454321087469649950) (lf 12685107381) (lf 12685107381)) (node (lf 123710025212065) (lf 8560181037701221892104) (lf 123710025212065) (lf 123710025212065)) (node (lf 139104127525053) (lf 14764703824) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 9740061028098481635332) (lf 3326241) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15503532199) (lf 963880284506996808) (lf 15503532199) (lf 15503532199)) (node (lf 127556839325832) (lf 8855446060660679245876) (lf 127556839325832) (lf 127556839325832)) (node (lf 128108608659657) (lf 1062971565098647564) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 117108257235077) (lf 3277151) (lf 117108257235077) (lf 117108257235077)) (node (lf 1071952929991475342) (lf 8486258962213521129496) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 118211661586583) (lf 135804584968204) (lf 118211661586583) (lf 118211661586583)) (node (lf 13577312605488510992432) (lf 8707583863400931000346) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 8043618171440365453450) (lf 1135014318682636312) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8120639529) (lf 7379508363183486566428) (lf 8120639529) (lf 8120639529)) (node (lf 1810525) (lf 15972810803) (lf 1810525) (lf 1810525)) (node (lf 13872496543863466164280) (lf 11409162282) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 8191210140627843072142) (lf 1008913530189774888) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362592287) (lf 8412499016312405999656) (lf 4362592287) (lf 4362592287)) (node (lf 59930430971941) (lf 720657306387382284) (lf 59930430971941) (lf 59930430971941)) (node (lf 17114833145) (lf 130856782774366) (lf 17114833145) (lf 17114833145)))) (node (node (node (lf 1269899) (lf 3211569) (lf 1269899) (lf 1269899)) (node (lf 92919941079177) (lf 1080980471888609364) (lf 92919941079177) (lf 92919941079177)) (node (lf 893021) (lf 9371972915721065496640) (lf 893021) (lf 893021)) (node (lf 9150666052579048063176) (lf 8560136005003482988558) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10268893319) (lf 3309935) (lf 10268893319) (lf 10268893319)) (node (lf 1466531) (lf 7896107267041817853976) (lf 1466531) (lf 1466531)) (node (lf 48934106505241) (lf 1112507865149145108) (lf 48934106505241) (lf 48934106505241)) (node (lf 2023669) (lf 122056126218266) (lf 2023669) (lf 2023669))) (node (node (lf 33537319477261) (lf 954870333855924252) (lf 33537319477261) (lf 33537319477261)) (node (lf 67624059232283) (lf 8265042150715703230492) (lf 67624059232283) (lf 67624059232283)) (node (lf 1135028616763703452) (lf 666607512983797768) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17114833147) (lf 15972810800) (lf 17114833147) (lf 17114833147))) (node (node (lf 10805829789) (lf 1008913530592428078) (lf 10805829789) (lf 10805829789)) (node (lf 17114325151) (lf 8265042157312772997160) (lf 17114325151) (lf 17114325151)) (node (lf 1099008066820260004) (lf 1044919782924828684) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 16712081601) (lf 8707863120662688940120) (lf 16712081601) (lf 16712081601)))))))
set_option maxRecDepth 524288 in
private def p30201 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2454445875b1c423bac05c899910921c8418589a90736202473683bf134939b686c807d1e3a39b470181bb0b7a3c7a78ec07d0b86172478e81751cee06ec7c54f1d80fa37440dd8e22935338847758999132a0e740b1884921b2020403e83d7062a0ad434c87a30f36157c0ba85650ef6380c6e88a33135206ec2e18e229c4326647ad8f1d1c4211e470e4f1d82ea11f47c14e039c0605d478e4f5b82c611cc03e857d1eb616fc0504f5b88e6058c2be807f00fa08240ec4eeb9332058c86c84731dd6380c6f1817112c6388278bc33506620782775c99902da11f47574ee38b7e15f24ccc07f1331265603f89951333438c6f94995a1b2265470181731e2d0e4e1fb8392932b26540b1847312c717242be484988e6428410c820f0afa43c44248963132b26540bb81751c2d265671081731ed1258e03f8ee2909343c484990a1040e084c107821921b201f44c18995126e258c4b880f513321fac4c8874b0e420d842898761123223ac42490de9333258c4c1847300fe11ac040859f133216247b58eeb06fa3d6a878c4152141438e23e8ee6a173020403e90b89dd3018c40fc90d103d268616f89a09dc73b8c6f9818b1dd142a616d82650d7d428686c8f18a11311cc235859f03ae16624dad0a91255254603f808100fa438a4a3d0890615075e03f807d07e204240eb493b927629244da89509277428449d8946a14307d485050ef81b605021c1c2f702920e0a4cec2f70705244e03f807d066a0cc40eb47eda1da02041cd87ed0fd226a44de89c10ef60e8c3a5835b0e42101c45488af122a22c448989290ebe1e6c32986450d3226744dc8247056943b61ed83e113520e6c4e450eb925a24aa874c1bb0295439e084849b09cd439607b903ea1c70fec16d834503ad438645a890d1069437e04f805b0239437645788b11251436e48a888a913724b444d50d980fa435e0f180a0927707b449d49b583d207d44da50d584860ac2869c3fb05b543460ba8e9ea19f199486550cd8c7e192c55450cb84be18aa864c3c320d142e61f790b8a18f3a946f381671d3d431621186ab1f75430e2f5871ca1833aa418550bf87fa42e285ec37100e604fa85dc4b50e3942e612e82daa16f04bc073431f85f60d943a08243063d42d61fe86c09d6f020475b4e9b8512027a469c74b0e4a40b43b190a911a5377e0c48dfa911f3a6c6ef439b87f20e6a40bc817111d0c2e17a830aa1672444857c925119d3a6e05c807f1d3601fc85750b1a13a046a857c17902ca05f46fd50ad85f60f2c1b18741064142ae03f801b001a03a407683d3035142a6496890ea1370d7c3a5909a90db2414436439b810201fc17e878b0735429e060856302923a8a852c8a92147245448950a183d626aa84fc11d213b205448c432585f60c92849c08100fe0bf4849509b84fa1d8c84cc86d120a245a84bc2fb06c60c8275bc6a3056d3aa6444891083bb03f41ff81d683b307641a081dc9d373aa40c381711be1377e03f8ddf1d353a7674e81751d6d425640b88ae9d3701fc84a4ddf9bbe3a6a84acddf1d453aa603f8e0b1d5205b476e4845922a2112849c3ed0725424602d845e91e72414479508f817e3aaa484c9251085206640c89090df942364448842a117174c3155089914e2226492888891232064448832ca10f22a4435c91510d523c649688f0a10b211448a88a89207241448150838efe1c72840c459027201ea83fc07d014141f6086834a9d373a6c0c08ddc9bbf41f46ef816b1bd541f60ba81671d51205640a8848a0f70bf43aa878b0e3941e617d831e86470bec191507781020074006825307a20ada83ac13300f50e0617b8380a0e7016c04f507180fa027a170c92d11a50b7e16f833f05c141be1108266907f23f441f506d89361312835c55102b50c7617d831ca0d30bf43c28398a0cf0d6c1aa8be2a0cb1d64080849b09c9418e3a987371619418617e8392a0bf1d4c82f503f87ba1034196903f114930463a98c108c031d5c13185d70c5117ee2fd87030c01417e1b987390ee941763a185f898370dc41494c178fa62032264c4d9086510d620d84348987130c38284c890f71c0438984c0852b241443d429185220ccc14a4b0d86e61dd2585cb0b161a2c442778b12982b03842624c1186ea1dd2606cc0d182e306c2778c10981b303460a84f3181d303627c850518192c2e5848b0f09e62c2a584c4f90a0a2c2282dc2650ba618a282cc829123e21fa82bc371205521de222904290e324744374811902221c414c4813902621da82ac68708ed21a64718868a0a7154c38e505187f60d2a827d0330531413648f8870a0970114824c2c70111411e0449033a06621c2822c55708ed410e0208062a0830afc14c490b924a242a459c91d116540fe4968890a07b21bc48e8826a07701140444831923a20c281cc125069540de48e884ca06b213c819c91f106540c64158865921a2192817c5610e561e72474c8eb11d140b624c84d4a0571d5c12f834aa0530fe43c58396a04f123c04b502586da08340a0502386da084c0a250218eaa1af480fc2650c59407680d8cb30c92309a80dc6310c6e30aa80cc6310c6a327a80bc5272021405627184eb02021522809c20b0359404608084e4a01f015421b500d869e0e7c20346138ba2184a805c237048a009a3aec74b0eb92bd61a7835915e9) (q (ReplayFast.packedGroup 6 0x453e4138082a29b1dbc2e5880ea2971f744055149901e20348a3c77f0fb945160ff8096a18717c48615143857a40ea8a0c49b09c940e609b9038a27f1384086513d89b6043245bc58d11be22da89dc8b3103544e60018298a26f1f442cc478d8f1a0e5a89ac103020e009a899c0a9029544c60df815f072a23ac38987010afa15fc2e384c4a25f1d0c263512d843e0a62895c61b086141162459044a253444c34a5127809a009a892c5db04613ff615e90471ff917b611285eca247172c2a35121832243b288fc2c9053144761108026a01b064480647b38aae1eca88cc03b2231446e054814ea1f3182421448b98d6623fc45c50ed8162056a867c61b0d8140b608f812d0695406e24384328bdb17b430b85d8a03343743ce50158912014c04b500d816203a24e2c9c511253ff615e829a97332e842c38b989eb70a2403d4e0b837643a400280869bf7186c21a4c158102013420d911496131d6480a48d389e6234a496c48f1bf524ae04090f8924b020449549238d223ff248fc03712591ece24587b289931214264491d8e8e30523a7c5131611184e3a786128c2b1d3c30a438785ee0e1a26ac75109a924563a8902c8ec31d2c3b047658e961d923afc74b0ebd1d8e3a587628f931d343e447c58e9a1f123e3c74d0f8d0e1617b8384921b18cc80d49058c664062187c2f5061d0c2617a8308861b0bd418648f987b64032476c1911c1523ae17e90ec8d27123c349485981022162458c48b1eb5212e458884a912b245444a48a3922a23b243cc8a310f1215645188549073228c41c4863923e218a468c8eb11a122f647588bc90af23ac42b48ef920a23ba45dc9051175238e4928922913b249444e48a191c6228245ac90d1169236648e88f8912f247446c432d912e0cb244ac8950659432e03f807d03b1222e1f4888aa1171d5c865506b8eae433a457c4a1115d419e3ab908aa0cb01fc835505b86be419a586c7531619409e3ab905a82bb01fc0ae415980fe05620afc07f02bd058603f8160886f106c21b4431883610c280fc07d204d025e03e8096a01f106c8074af586b62bd21ccc2fd07311f763aa87dc872b0bf41ca42a781020a9a0adc07f02b5129620e84a48eeb1d4c3ba40b7860202da190c2fb064118ae3ab862aa02f1d5c80f462d8eae18b2313c7570c4d18a63ab86288867106c21945d9883e1762808c759202d38863ac901089c71d6427144eb8eb213aa272c75909c913a63ac84e88d2b020434a470f8e1e3882831c51d20c923f6339906291bf23f446f5119869604b418880e6a22f121c23b50578a9e415a88ac0390446009a705c07d1c153c7e234857a91ff238c47f4995891a152c2df899492170124025834a9127020478f4061805a045403048259146209237ec32d0dfa242c4495105850e0d2a87ac73d0f8107360e6834aa0af153438e5029a0521a4c83083990d2237ea790c28b06953b6e76d817f22093b6e70481731db5214e409885291330cb44588898909f247c427469385aa1a4a76bc36b08311a5634a90f49c5b152434290570cfd381634286830ba618b20b5ced71c0a37d40b58e2c9daf3b5c0b381811de93b5e79081751dad20a648f8828a213091c1484f37883a11da78ec02b22113c4e03f8f1c9cb30bf48144dfd9e2639640bb8dfc9e2705cc0c58f129c1706f479b42d185a20d2a6fdc7d305b21b0a1cbc2fd07ee0e5a6f8cdf102fe05a40c18dfa9be3382c0c581771be1382e70581731db9139e3ac849b0a32139a889c2fd072d44463ac84e6a21f1014178510d8d2e1c72443c8a3110d442e24d871ca21309d443b51078b8243f2349c6930d8543e616a869321f144160b48df8a20716bc08b81f89077247c41d510186821062873c75921cd20f6486883c91af245446b50ff8446094a42cc41f0d2a11da426c84d123a216287ec6e70ede2012771c54b1dc5217e451885e8d1f1a44347871ca1f710140fd50f9854e005c04b490986c61062467c909119d43de0118476a1eb08a415347b38b861eca879c7d10d8543c64b2820712ed43b63c28394a1c7107c38e50df86da1062850c13106953ff637387cb0d85217647e885c90df21bc48e887c9f07152c2cf4f6b808e02927adc54b0fa23d6a7b4c54b1eb716f42cf4f3980fe3cde058906a9e3f1a4c1534f1d8162155c0ad4eeb910a2322736c7590eaa1662710c33b0e3218a2701c30304a5272607483c901d9214647e8850938b088c15c49c19c0e16dc71b47b38fa2167a3d4c7a90f661c724dec5df1e8d26ae3b786e7101d26a620984170695269618082ff004d26864d085b30b6e3ce24d0cffd0b6a3cda4ccc80f0d762022442c8e3110926560e4859a925b0a2c098807a92571a3423b45a18386071c1a5459d8b4211a42ce48af820a13921b9c3730525222e3bc874d0d5e1f1a3f6c2fb01b20d9c190440f80fe02041c9c2fd0725102e4ca839d10924364040807d1c42103c45789ab138a43b44e0840b114a24b4495888b0ffa1fb44de89c90e9a1de43e386a90d5e2682445c8491c424364775899902c611cc03e888a915f3884775899902c6212486c847300fa39b4445c57d1c06086c095809e881f38844cc88490eb622bc20789ab029239b44458a2a915f38844cc8849138a05247368a3f11170e6c404440f932a0e7486c835b081e22bc45889291152) (ReplayFast.packedGroup 6 0x1af435c880481e3086c2a884150802152c23884690f6a15ac3d887f70fca1fe435f86c30eae0aec7f6854301e2188430d905705f603ac3a78d771af234cc6958d731a26339c67e86d7037605bc593474f96161d3c64084fb09ea329a640cca30a0e32a23a7c50d0e9e140465040f1843610542388417082611a43f287f90d861afc3ab84010f6a15ac3d887f705763fb41308543059e03c466182b91fe242b48d78b0b190235ac01c807704a6488632f90669ad71d5c23086172442415a67cd03b19f235ac8b58d0ca443120c6ae51af843615ac3fc847108d21f9435f86c30f6a03c420087b10fee0aec7f6854309063f3a130c46d08e6008400b8011021a09827f8c03b01d603a417d91ae9987150c3ab8cc31c3e415c30b8fcd2426120c7f85213887a3ec270fc4831af103c610d87f70ad610043da87b10ff211c423487e50d7e1b0c15d8fed0a8603c46618e3699a3334470f86550c8e308a70fccd11856193c6574cd18ca2195c3258c2099872c2c28884ff0a2a32a2642c90b00f503c610d87f70ad6100420a87b50f621fe423884690fca1afc36182bb1fda150c1678413082e152c078821b08023fb42a186030a96330c70f4c81990a32342868c80990b2c2c28084f51909330e3ab85510a96185c82b82fb01d633646688cdd1976331c65f8cc3099a05bc9094e9b9d360ae270fce55244639742668e4681e31d5c301862f0c56419c38c822906964884078922912160ae422d807b0486387a914c62f08c20a4c913d227245232543268c9ea45319243298c96a44f301460386451801387e15c825304d238cc70d8e23099a387a70dc2ed10fa20c481d8dd481e318bc078845b1c86386c36d8c8aa44b18bc2308293191a32243268bfca443003c005810c9fdb1d5c301854d0aa2152c23684730996488419e810b020a415c30b82290c42009c584806f087248947f68e3301e3489c43e80f11ba2376c36b82f0a44f22cc2124feda44e20c44598483084a3a3e7f68f0922ee3a3a913c81b09063ee47be8f1d1b6d489691184831fc1488e6ec8e4701e303c4212522189ca13ac2168548a43f153c2a8846905aa48743c689c4a43b086c8fb892aa437066c20a821aa433011421452178326419290ac4cd084f0114213521383762c82898d13102b548460208426a4070d5c90143898712057a907c30d211a046a906c67d0a622c32905c7230eb9482635c82650c51210e07b83530232210442182e111121354378830aa40f155c0ae4261804e2694130834aa40b126c28e9110a40709f4843d0870819480607a81eb0239414638a870904ca41423c0c7810f0611da8ffc2030122077a8fec3e90f8d3c6e15f829a9b4b3c6c04c8da49bf7115c0268dfaa3f720344058735161947e63be899ca3ef0fb488951f58ef21f1a8f9c7250a1a046484e8760a3e30f8420451ef87be10228f6c4f312290f4e1e987eca3d714143b051e98e821fb28f3c0bf02310e5e0a98396a3cb47946038c030c6630028f2d1e50c9a190464951e5993a18dc64b51e387be47861ad876123bf429420451dd8a96122c23b51db87fe1f728ecc5c5237d475e34386a6a23f447c87651d587ee23aa2cdc54b0b35474e2a8857aa3a31ed440751cf88e215ea8e6c75f214a101a8e5c4b5097245c28e4c55102bd471e09d8127069544de2459136a38b06440e090eca3873e5c23e8e289c071ed42e4857d08e21a9a064ce030191470641c88caa37f1ed42bc51bd843e08c28ddc8b51189166e246859aa37311ec7cb408b85de022c8dbc83110f946d600a807aa3671a1c3614f1383a23c4a8d5c745235546c6142827f201646be057834a80c7001c03151ad8f0a444a34bc5550d2e11da44cc899123546ae1269078a2870de414e44c9809a106c22a84c8a09f087c15e904f228546a61aa875ea34f114c6fd51a58152464288fc3f702bd411e1649047223d468e471879a83f306bc0fc51a18b7615e2181c303045d467e08484e89e430a0c790519d827a04a41a5519b82ce06cc2c688db11ba213c45a814b000a109a8ccc3670641465e26986fc85a30b5c16c834a859b12dc8b841d5859a0b420e9c1d303aa0d2a8cac4a12221464e0cb80b102bd09061208026a32306cc0a541cf8b8a15e2027c04f00a20d2a0e6c1cf0399463e0af81cf11d5235624c84d5095e42bc46a43f987f21e2c1ca4227844e0d2a09ac01704a5048e09a8123069540ce164911f2066022a8bdc41b22f541d601b9074a31b04841a5518b80ae0d2a8c4c0a90189461e0db8086a30b00dc25d813301d1460e343904580fe41128c0c2290bb145fe12e82dc9bf7121c6fd517d857a02228bdc687222d45e63dd84c4a2e713348b951778376022a8bac0e70e8e03a28b9c609084945c634586890e3945be07380e90e8e41e28b6c745064945ae054816d21d145a620082f2a2cf1334213511f843e447a8b2d0570e3a1a2c23b515d80fa123c37186870be645728b1c64b167d458626b84a4a19f1a1c24386e3219d457e21480f1a1c240ea075c0f1001e03aa8aec5ed0f5545662fb85ef22b13cde2ac871c8f571a9c3dd87ab20ae3cdc38e515b8be217ac8acd0570afa15ec3d590baa26705b489951578376021a8aac4cd17f9454e3d7871ca2a31ed4353503d8066087c041903d208144e615e9143106620a482691390105))) (q (q (ReplayFast.packedGroup 6 0x154420a8413082e15342a5847108da11cc234842b1616098436386e70fde1b1415d82cf16c612ec04f80370572088c06b8027182a039c033804900d20bec12689a91ab647943858d69088e359a385c43d08823ef206bc415080200540538301015e035c4d484e50e1610dc82e90ff04d232f41788c6310fa35b46958cee997b34246628d231a5e33840b98ca098c7318c2418cd298c7120c70d4bcb99e647925b1c581043615442a791f708022d8c631809f0642152c5e58cbd198e337c8bb8833106e213c442916b05e23aca66fc47d1d29331e23e8ff6997b397c6ed8e311cfa37ba5e5c54d0aa2152c2388cbd20ae242c8c082b90072091c262807b08aa2f2c178847b10fa20c42418e432076375a65eccc705e221f44188483197a45dc66f4cc788f634a2631c54d0aa211c46319057198e4602672c0550869331e04f82b9121600e4123807b098a11546838d3298c7347423d8d1096c7086c2a8854f23ee15342a5846d08e633b419e83010572027c01c8c15134a13ac034854719b233ec054848319ba32ec6bb8cc684c3086c2158b0b01e215442a7841523ee104c20b854b08e211a440286c10eaa0b3c63182611a0a2d8c2ec905706020bec5cc8ce519d9343674d868099cb120c6654b998076039a5b1c21b161611c423486c10576105c20988050eaa34142c085510a9e10548fb854d0a96093c126824719ca415c1a585ed201e2d8c05780e696c7160410d85510a9e10548fb854d0a9613142a38b99000a343423d8f971f863af47418b631df534362a8854b1987330c7814b99843610545cc4d0b8152120c7148dd51aee38ea683c4831bed2f2e6838eef1d6602a45e54d079a0e342c68680a90906378a686c4831799328e756816d19452f367118de31aee385a5ccc21b0aa2153c8fb84010a96027c034810d014e2e645e58d07179a342e2418df2979b11ec5e68eae9a0f120c6e84bcd88f63e5c5b18f8697973bbc7598f8f1ede35dc73d4b998aa2152c5cc8b1d198634ca5ccc47b1732120c6fc4b999f2e2f341788bcb10fa20c40448e911cca05bc5cc4ce588e211a436082bb0602039c683868319c9336666c8d1299cb33946764d0788da11cc4d2871900d2131482e84531a05341610d84150571339667d847b1f2e35c46728b631a1d33b66768d1a99f733ec23d8d049a0711b4239833d00b22692680cec708f63af2661cec71f423f746bb8e8a99473de46508e72979b340465186d5179a330c650816f1f2d340673a86d91cf23e347b68d771d6133f621d843f1b8d33ce6798cfd088211146e04cfd99e63f9c2268dba99e710f422584471b7933c62a8854b163a35e46b54c6b88f63c32631cb0b100a1d5420a854d0a9611c4236847318c613ac19e810b020a415c11485d9004e093c15c4c63961620143aa8581082a105c2a6854b08e211b42398c6b18c622bc272833d0216415c11485d9004e093c2fd4c6388e211a436082cf161620143aa85810aa2153c20a91f7082e152c26d84bb0a3226a4190843505fe1c64005804d0bf20a4c1298cf11a16346c6318d1899e333b423d8f9718c635c2635c47108d21b041678dfb18d61464341867f194f091c1464c6b8a9a152c23884e5067a415c2f682b8961711c423487eb0ffe1afa215c0f10b02086c2a8854f082a47dc20b854d0a961d5c6408b0b0856146c271861b0ee910ae10d841701e216042a8854f082a47dc3ab8c81161633ac35c82bb0c0610042a58e6b20ae329c27687750c3633646358d6519ca35bc81d8045099a20d445a842a98d731ac673c43b1a7531ae5c28c6b0b5a34b436c8d7c98d72dfc5e8814918d5336668b8d0f1a1a13342d6843b190d329e3ab821b0802105420b85510a9e47dc078841319020984735905705f616045858ceb0d721af416782bb0a9633646738d0f19e2342c68d8d070db2329a66cc4bb1c3e3362675c6670a621dd2673c54b0eae415c6768d3119ce43f42fc8cea99cf339c6798cfc99d71d5c82b82fb0a9611a43158433001601341b9825318c633ac6818cf382de33ca631c2fb1a02318c36b86d51a4d34062ef8d2099e734046798d351a6f02a46504d0185f62c6c0dd8d731a0243f45b18d7a99db0bec6768d371afa341473ec1bb02de2c6a735c75719022c2c35c82bb0b0215442a586170c421dd429884bb06422f6458e8cb11a6635e65c28d79106e22141788f81087a3e226bcce8f087a40ec74a4d339dde39ac6998f08963b15442a58b1d1e2a3bbc36d8f0e963b35ac58e80a91af239f40b78ca11cf61b6c74a4e7d9ede1b6c7cb4d799f1e1b6c7fb4b1d9d661b6c7664b1b96562c6c1d38b1c9ad73b4c8038fad1af23a625ecc5510a962f646588d6b1cea1b647bd4e759f2e3a4c7658ff51af302a46bbc16f194135ae77686d91e1932c67448cb11dda3c1c699c2f1236e40ea658cf7b05e221f46588d2b906240ea658cfeb1f4a2f4e0dd8bca970b31b45c2814917a52f662a8854b19622f646618e831cc63a0473e816f087a2e12661c6d50dae39d2658ccb10daa1b5c7734cb19d3e3bc4653cbcb1dfe2e640c28df698c732c463983a718c52f662a591b916c62f345e581bb1d852f3636a86d71d5d2f2e5ec8bcb074e2f325b1c0a902de32846518bb516c60e9c5b94ca38daa1b5c7c24ca1a2ee40d48744c8191261a5417f90569617) (ReplayFast.packedGroup 6 0x2fd456c8be316622fdc05d85851da12b5e1ee8ad715ba0d6408e908508112b7656e8ae315ca1ca43bc91f50f3a238c4974ad787ba0b9412b9202915b2ba44568aed15de2bc456b8aeb15ce2c062c2822d1ea922b61ac811d108e205443688ad08120ca41f08be1189a30cc116827a95d32ba461d8b4718722f6c6188729045a0d7405d920e8f431b943d04aff9f9a14462888aff16062c0427c8b069607140427d8c9095ff14446438aff0a263232288cb030a222c3c2878b108a2314542888ca8960713dc27e84ff162501be2a5855100ce11b4239806f0b021ed43dc87b10f1a02340f0833d0692041c081905704521e840134adb8b0a2452473d0eb11cd1e863d082b8811b0d0c1fd8c8080df019c2a8854b00de02340f0834307f60fdc640408d80ce18bc0378bc90ad6152c2a8846d08e611a42af80f3067a0d2408481070206415c1148b1b004e30bc4078be50a6212ec04687a18072027a046cf17005218bc0f1803d064601b404682ad07ae17ec1518bef16061e8417a8adb191631e45828c050ea20d646228b1d85ca095c81f4adb8c922fcc5998adb18120d6405d869b16c52c0e58e8c77192a30045818c5919120d64173825705ea1d4481f4b1d9896310c32a8bde811b06bc3c68893057602347cb8faf1d7a3bec71a8b1d02de453a046cbc5011a316e23e8e32985f1b94616cbed185311ec60cc47d1c7d2fc62ef8c0097df2fb421e847b1f712fb67e28beb890638d2421cc8f160631646448c990b0a210a5f3c037013d2f96407880b0eea1f4c19a81e097af0cbc3ba4bc9840e019a5e2ce6308fa373c6e68dd31ba209c40b786db167902360468833109e11f46f38df7015244cc0a5816f1c512c764189037011a39a473291331bad0236022808c963718848074ad3888a3eba486c43d089636aa3d0cc5b0c922f921d2c3b1074a31ba037c56b00ce15442a5846d08e611a425c87430e721d1c03782070aa21e3413083859012203c35d89c480df18bc20a83d71012203c15483f7054a1adc04f81e100920cd41a281090206009c147900f00de4794078c70b1f5e111c909406784361054078858100ce12e425f87430e721d1c13083850d8e1b9c680821b121a15442a791f70a961e847cc8fcb1cfa3a123d0c21b08021e8448685510a9e47dc2a58ad31f2e05bc58d8ad59f8206ec7414ad3921a02a42a5844715a6232444289c505760bc46314ad395a616b424b4ad388f63f72486c5511df6154423d8f028f43086c2a8854f23ee152c3d08ad3121a31aa569c47b1fe924364868ad303762c747cb8eb91f5616b45e480bb15a92c760b78ec495a739fc0b78e66921b24340dd8e931cfe3a5c2d68b6116de0e9c5d2490d96362ca45918ad30a263eaa3d0ced31f5a3c548038e7d1d310e16078858100ce1d0c1308739043615442a7841523ee20141c286bd138910ae6689226870b11c423486c1059e0aec078858100ce1d0c13087470e7212fc38386ff043615442a7841523ee104c20b84010a960ae45e283851a1a10ac1498b1d1d8a1b5c4868ba918e61e845eb4b1d9a16341a1c2c21b082a03c403385810e861ce41308d0d178a086c2a8854f082a47dc2388417082603c403386ff0b0212e425f87430e721d1c13082b90e0e11a436082cf06960aec20082970a96157c5e18b1d17b20a4c1c282751b9636a46ca8d9b1cfa36625ecc03900ee43fa58ec47108d21b0415d855119ca2c746788d32978b086c2a8841508e203c40338581097e11a436082bb0a962f34570cead1dca02a4651490d921a4074570864d184910ae238822308d21b04167834b057611b4239890b0072009c87f810500ee403c5ec438588560e125e1cd6b1e29098623886e50d4d019e078821b0aa2153c20a91f70826105c03386e50556035c64082cf05420aec1304bc18e4e46a25b1c72d07620c2c3d18adf902e24a23d0c1491de20ea41d28c66870b30b45e18b3d17d22fbc3bd872d075205241c2442b88562d8c3d08b3b0c722cfa3d0c14915be30bc5f5877b0e5a0ea41c2c7a1070a2e1644d892095bf18e46148c1915be0ea42898ef296c72f1431c8bc088572fc431c8bec84c315442a791f7080209842154b158ca618f464e4261813e1b9406b907908e21a9c2c085510a9e47dc2a68469170a0a3c2fe8b6304c2174c25d8b0b19a62b8657086530c7a2ec46328b1519da32d2570cae10c722f0459d8adf17da2f9c0a480bb1d3d2b8659f8c2f17d62b84676c0bb07623ad2670c63b0ca219546134bcd9be637446f180a91799334e7e18cc788fa38f2658cded1bfe38bc6ec8d771cb92e1637280d70a9a152c658442b813e1b9406b84710d4e16042a6854b08562e14658c5eb1bf6415c180833d09d62f4c262803722dd2f4e3b784590a8d2e1604f90790aa2152c2348b63196110ae04f907908e21a9c2c084690c5e0a3c2158b63809a17f438c85d3069610d421b806f08aa0414073906c885718bc04f907908e21a9c2c0854d0aa2152c2368473085612ec2fe871912162d8c5e98b85198b37dc23e8efa970b027c5c2806f004e029c63182f110fa20c481d8cbd9baa11f47414c63994638625b1cb6317a73a047da8ef917a63e525b1c43d1f2e3bec7e08bd31d0510ae3178261898a17f422d80370e32321206bc47108d201a63ab87550d7d019e07885810436)) (q (ReplayFast.packedGroup 6 0x153c014819f033a01442b6854b00ce070c32c82a1055615bc2b6819f033a058c130854b0aa2196415d89ab1baa02ae2a88df70a9615445e685db1c7645dc0dd8ca11066002400082f9015202b4055884f10c6379465f8cc11bc2053482b823304620dec1bf85cf06a20c1c13586fc93570aec4d585510a962b824d5c26113562b5c2f58ce320ad2b5e2ed847d1f2e39bc7498e65006609c41828083206208d24d5c2610bb615444d5847d1f2e3b846878ea10066415c18280830bd620bc786886904e208d24dec5eb20ad26ae15d88f7135600c413082bb11ee26ac2ed854b010620bc434847d1f2e3d446b7830520ae08d42f582711ce926ae2a58ec291ef45dc6508833000223d641480828cb31d643a985430e9e34546748cdb19fe35d4267c1bb06bb00c432c42a180ce070c014819f08e20ae415d84690aa2153c0ce805102c6027c267835d054222b46f780a91c0122b623d8e3486bb0d740008083104e20c424185510a963a3c81d8cde86bb15442a5848319850a862a8854b06ba0a846508e0108f637e2421c54d0aa2152c23885ed135619c482b84e319b2210c3d0c7a1006233d2423c105004d210e65f8cdd1a6e32ea3d0c083104e20c481b8cf919c508a617f822920ad196e111803904a5133e01c854d0aa211b42398469009a30544d280b7020a2c6c82b435d9bb611ec6eb42a19086393a13dc47d1f810916241847d1f89070e0728c8080cf11a423885510a9e00a40cf819d00a215bc2b6854d0a960bf472c911323ee202c404834106860cc416986e50dce415c19087750d8a027c2e9862109d60ae45ec854080a30b548a2800b002e014c023805111260bf472c911320521b1419886e50dce419c15c862b0526094c38183208053153c2a8846900ce0b540728029243e48743da82610f1a1be4640402980ce15342a8846d08e6078c20a87b90552086c2c08099011e06bc0e181c700521d1c25f83d7016e00f4152802680531ee42c082a9055a0e7416a80e50a9a152c2348c8105fa0de41df82a520ae00a41ae84e5070a196c1488463048a0a8467987a104f6390c7278e131c9613341398bfc84f7210c13d847b1cad09ee28885ad04f61dd46208bff18ae31d43a884cf069a0bd458e484388f6397a3d0cd8f1b12362c6c685ad0f4109162c0835d08d215342a584e5070a196c2318291048a2094679847d1b4637046e18dbb1b4209c48aa482588c637146e48dbf1b8e16b467e87a1899a321a122c4690a9a152c2c0835d09ca0e141228cd28cb711c423486e70c2e1b021c2c621086d0d762a6855108da11cc25d80b7007a009a122c54b0a9a13ac317829108e2118c679862f0bf6460435b824506ba3df436a8f7286bb1b5c36d8fc4848b30141c282751ee900a616a80e50a9a15442a5847108da11cc234869310121b1436386e70eb6180c2e986230c420a441a584eb0ee6118c01480b9048a0d746698cf3070a210c4de8fce870b11f47b98faf1f8209d48aa435d88c636d46798db71b5e36cc6cf8dab099a177c644424588c60a846798d871c7e0a44122827518162ffc5fe85851c7500a627580b7004e00a41ae8385103a196c7308e571c9237bc6c98cf30082018232dc65b0cb211f4766465b88fa3c3a32cd13302da21444168082870b20a44278385010611f4766816d1e1d0e166f787a11c010d76231829106ba33cc1c288470cb223dc4128483048a09d443b8c0b17fe2ff42c28e448cb3196432d85df04ea120c7074847908e23d432c85df0906360a423c84f090636043d0c0a902a10e161c284831afd0e161c285df04e630021c2c4831bc10d7624182a188c639746c88e551c8e1334728827b8b5a1124643424588f63872072c47108d201be3ab87550d8901b63a3832280cf01bc2a5855100ce0394036827b0f621be42c0820704c21d1c39c83d7070901b62a5855100ce01bc0728f170022091444982cf00da0a32072cf1708da11cc3c683f7054a0aa40f08345020e040c146806d004d01be03385510a9611b4239806f01ca0fdc152913503c10396037806704f61ec4072858084f715442a5846d08e602340f08349020e040c64082a1004d0396033806f0ad6081c3a386f907ae43fc13082b880df019c2a5855100220d740f0810900de039420a87b90b02153404f8be704f613145e98cd284f71ce440786e719a50396072827b00ce152c2a8801106ba07840848349067a01bc23884690f1a1e844498e030d7a0ae480791810072415c3d885810e7212e4340846115fd0396033854b0aa200441ae81e106920cf478b847108d2093c37c90570ba6211c37385eb0d820a8c15c84150f720f5c2c080e50645211e0378cd284f7152c033855100220d740f08349067a11c4234827b049e1be482b85d30d7e1b9437385fa8df31ec43a1858084f7019c2a5855100220d740f0810906920d1419e806f1e2e11c4234827b0d861afc70182bb0df215ac3dc87b120ae185c15c8ff11786120c6ff8cb1015237b237cc20710150d761fd83f7112509ee373806f0a9615440338f1703c61aa42af87a1073a10543dc82a90b02202404f8be70e721dd402d832309da0f5c1fb82a303c203cc4568ad715b209ec57d8af915e62bdc5808afc84f7095c1ae811d1082211c436827b0df231fc1168c548df343ac3a683e923fa1be44484ad997f2) (ReplayFast.packedGroup 6 0xe8450d8987161e0c948f480e312aa143453c4bc996362ad25e3c0d903452f165e38a6300f22554289850717892f1e2878503178b2ac482f8a7897871c9c1674bbf8292261a5bdc6af0efa47f2577c07f01022bba5b1c7790f912d861fa86c2968f020415a82b7003a00341299077079e2cc62058986963701fc04090c8947f07844dc4a2b8cce1afa507ca2b141e0eb451f4b158be61a9a589c87105352c464718910961f2bf471b4b0b8e424782583c5bf0435259e4b386531321075e03f807d03b211cc23581d70ff61f942cc4b058f7215f2581c77d0f912c061e382b695ff1df42c487c895fb11f47de4afb8e762bda49dc1e3219624ea13cc357210e09e257cc36906412bde1b4877495e70da439d907895e3020486a4aef87ea4182576c41b083a04da575c2f120b2020a0e5c7d50396167a574d04b008a438487c4087810e1632573c21f20810e262a8838895cb1ef438e4ae38a3641b2570c053004d2b762be857b08ee1ef43d684b721c52b6626d862506952b5e10f829c95a70af48be89c5a36e0bba4d5c2bd05dd10a630482bf085126661b8828c921b24347eb492b868a0a3248ac3670639204610f82ef102221fa300c60101111fb639d87ec921b11e47e248d5816244842ac9065117345d426080e88c0320dc47f86b4802f005c3008434885322e421448d38d66231e43c8900915b013421a48398ba6189a043c8e51072021a43bc041088a21dc89d90f8915711e47eb484386ca0c72412c1951e251e86057812101d91c662fb85ef0e39185612c85d10c291a4e24780530c4210d232dc6db092d04b603f855b071a04b2311c40505e517b60bf808288530104214456f8a2e13922b6c54b0b7a46fa2b5c54b124912ce1a991e686f703e448a43078ac21cac25942f98ef21f12167c3550ec10b2e3b79122854b01548c5429596de2dec1cf8b6084ef008400880ec846b0adc87f82b8838730647e241438836445a09dc053091210ca09bc101222104d60209166825b43dc0af400b801604d2092cea90619047e329909a81ff00ec07680fb8042094a072c1a101d5035e28687250ec1023658a8c070c72300a036c47d1a7d016617e82fb0add014622484431f5d00f67d8843f1f7900a62388059007a1ec40a180290dce17b406b40298052084c0468029007a1ee43d8806d0286088c2b5805900a20a5c2a6854f0aa2152c23481e30d52157c092809f05aa24ac07282cf012e444c72c90570c46174c310800b01fe0cc41ec8c1b09d6117c12980fb0a7e0c8405c8cd3023e489409b82e5025a04ec6d2413798022efc5fd8c0d17fe03e4397858711a90236014803d0f721ec403681430ad60164028813680db15442a5878d011a070c16a806c826f15342a88469024a027c16a809701fe039421c854d0a96415c167862109d614fc679813710490496095812500ca02dc1834143807a1ee43da82b882771d44606837b04ae0d5c17280f9196e40fa09bc37f1f9904b612b827704ea103416582951155047e63d8c770c9a2fca07dcc37187a2f1c6248c4317ba311c6208c3f06ae19342c480f911a501b607e81e080cf0384036403d825a019c02c8051005211c408f8415101e20244cc86e50dce1d543e986b7026e00f482b9181055217ea01ec54d0aa211b423984b9097e0aa4152803d024a40e448580b704ce01c4013403d807a03ec0a141378ada0f5c3a381c2823f00a402885510a9e08d4109811e825b019c02880290a9a152c2348337027604b41b68371026e3884407880913321b9437386b708ca10c417c870320ba2f2c669437f88863eda1bdcbd117aa13e45e742f98a9a13142e782cf8aa211c42348c811cb21b1207dc46d08e603fc07d802681af035c82b411f901e266437289c480b31c1c17e81c305aa41cc38382fd0e32016405581c305aa0aec014854d0aa2152c08f8cb9027237ec26285cf1a62332c67a81850f41047e0958cb880b30dfc3494051805215342a5847108da11cc234875306ea0be41148051033a04ac097811f0eea3884373837b0b02037c0688027059e196c02c861b22561b0433882d304c21a4e69f847b1ab9196e23882d5125a320417e834a859f11c4234861d059e1b021bdc6e70ea611c423487df0d261b0c35f82cf05a6186c5f38d0280a31d4c17c802906ea1544238846900a2049c29a837b20ae173c16986951cb21b0c3f9806780ce00a232cc90d15a636b2169c2cf05a60d2a2e7c19f0f7216022b7c19f082a1ee41eb437b85f2014417e80290272070c16a809e815717e415585fc80a30be42a68051033e1ee4262858080a30be401483750eea1b9c2a6854b1c421d4c238846900a219c432e86c108620dec16a80ab20ad0dee2f685eb057102ae373847108d2197435f87df0d820aec58587530a9a02ac15c8843098a058c2c040ab8a9a15442a585f3098a16040b187a1015632ea028c32108e20dec82b8301067a050c02882b906ff1ed4130437b8c2e460217cc0290f621ce4033c20b0b010146183806b0cb500a61bd806708d211c42a8854f0052067c0ce805105f10dee03388ad1c7d0c1e236847322290be60ce85510a96120c23e8e951e1e3b342678ff6854340dc4188e0a84d7214446342359cb247dc404406780ce00a42b786e504c21cdc118c20f101d02b613883050469019e23484710aa2)))) (q (q (q (ReplayFast.packedGroup 6 0xc5c276840f064e0d644aa85350a5229e4544902f15b60b84490440f86122a5c17a82c3149a2ae420791f086130b0c3c88809152e2ae452683e1062e229418490eb14f22d8c28d85851511103e03e81e303ea026c0398954861f0e741d68af114350c2655c82c3149a0f843bc88a5114e43ac4718b63205e16241ce83a31372103c51b42f58586293455c874d062e11cc23589e105ca095c1ab82f50de61c843958ab114f2146c29a852d151216644aa893b21c90bd61618a4d13c20d5c1728ab907c20c5c187898705ea078c2e5840d152e22948758b630b1207fc4dc42f5861e261c1618a4d05ca0d5c17a8ab115720f843c8831700fe01f4184839d080e2294875888b16c62ab42c187fd03b22a5c2c489b8861f0b0c52682e506ae0bd45588ab907c21de41d78407114a229c87588e311161e7455685650ffa2a5a184c47300fe06a40d185c5097615e217acab9058629341f08791062e13b403f875b0ec2202448d85cb0b8a4254203839d075e06a44c342c395721d3418b84ed061228041f482c3069a0dbc1b68363082e0dac4898ab112aa286c4f089b90e421d8417a825701ea2262184cab90ef20c5c276807f010201f485c83ef13c20c243ff8ab105be0b6c390835f0d520d143b0890f21d61f1c3e283eb0b0628fa184c3ef059f11d4235808100fa42a416f42c395721de43c8847501020fa41618aad0d4e222c4978889113a238c1848af7056e0f3415a8a3714360e744c3822b0e5a1e744ce8171061d0b0e1f487790f220c5c276807f00fa200c3ff8a9715621c8416189e106be1d8448790eb0f92160c2c4858513722a241f881e182120782161c7ff1562200c54b831709da21241618a1b059e47f449890a311ae1d843ae832706c218bc4aa8b3104be433453185330a4e29e456d8a88966301cc14942cf8d622aa4332825f04860a3a161c3e90e9a0c5c276807f00fa0bd41aa82cf121e43ac3e387c90586160c2c48891137203cc1f881e095df2bbc51b4b1da1d62dea4a8c95113712c6e48186de96030d5c329872723990c5e58e8317146e0c261cd8ab916362ad404082b7056a0e741dc83bf0456293450d83e1069e1cb41848889114e43642044af781022c0218bc317149a2c74040807d056e1054050440b8e72483218bc3db163a02042058aad056e0ad41ce831711524364204834f06ae2f7a18bcb1d01020ad411582b7073a01f486d90a3062e2ac41ad8bd114360f441218ab513c22d1c39082e50ebe280432082df0d722aa218bcb1d01020ad411582b7073a1fcc55a831713c2090c5f24317963a020415a82b7003a003403e8269168e094c172831714022bdc37382de88172c7404082b7163a2cc45f9840b1152436c1bc8be697eb1c84329875e97cf02045f382b497e70e741d1839f07422ad450d89870fc61f7c58791e9152e2ac4289895488170f6c1bc801d001a020403e82b7056a2fcc20583cf1436094c47c82e9217e28025f9c081056e0f4483f8a1b17df078c1a7840897cf08ac5f383d10fbe286c558834f17a12f9e1158ab508160f3c5f2ca1b069e1cb4184440b8802261c20583d705d6090c4f04b3180fa2cc40504be38e5a0c2a5e5c3d50aea2f12598cab916f624d484a892f113a1b1c2008b31130e084454b880b07aa2f2a598c1e307b60e845f14b1d88ea01fc0408b1d155a1a9c3db90690f6a28dc5988ab10fee1f7c3fa8a4d15722a5c1ed8bc503c62f2c4c383a116f624bc49a889d212a2f8e8fc840902920d644dc820312a92dee3be83db010201f45bd4bcb83c601fc0409069146e1df41ed820b03fe25544dc83590b121f2449a9095081a1024175839f17962f7e4f0824314352cc603f808108ea2c7435387b720d228dc3da8aad166229345e28bdf130e08441058a9712aa144c5874bdf978a078c1ed835b00fe0e8420488a9114a436c851889b17be3bd46fa899d030e1bb4185875f17c3286c3298af113c12f7e0a489b90412080c54b89550a2638ac0ba8fa6978b01fc0d48987074205aa598c07f010211d458e86a70f6e41a451b807d0ff61f940508ab9152e11cc03f846b0426083c1038955130e26e42cf8513029216247884b1d88e611ac040807d0dca028416f81e314022c745588b31178a28dc5ef8a4d0432084c10782070ff21fbc54b8955130e26e42cf8ab51572144c1d485891f512f7e1f1869917ba1a8c55a4bdd86b61c841d1877b08122f6e86e879a978b2ac40f1807f01020e6c849840f20c20e648348809149a26e41a08713156a084410a85c30e42261c4aa84e5075e2a2428091e29663020403e86e505be28040f18699073a1edc20a8ab5149a1c841ad83dd0812229c471879b0ef61de451b839b15712c76040807d0dca0b7c50080a103c6027c37486990ffe1ff43f387f3149a2ae455a83dd0e9a1de45e2839d17b62c3458e89e1146e0b941e08b3097b71c7c39d879b143624a41a78bd9a12a102258ec2f706f229340f1877515ee2c34608834d07ae27844aa81ff163a03d44dc4bc5956a0074006808105622f6451b83a3178a2bdc5868252978b2ad454b8473003a003439d873904a629e42bc8bc50ac23e9a5ecc07f010241841cc83310e021dd25eac8a521d62dee5bd87c714021aa416f4bd18e4e0c225e7c363179b1d0483c4907a12a241a5e5c39f14361d045798ab1073e) (ReplayFast.packedGroup 6 0xd1416e4c6387e231661e6841898af0eb42354c5585f60bfc129431d84860d941e7831c989b18243594c498fa23122625ceeb05dd31262e0880c988f00dc09080af01d131163dc85bd0b01310e142827f0695310622c9074832b06540af4c3f899a2f7a61ec3111731229e22c88a698770484057810c981706cc6054c398daa1b2c7c94c378da61b6c8044c338b622682618c109228130562db8496981b165c4044c0b82d243ea604c2d92029301e1fe83ef10112f162448bc497fb22bc0134bfb857e1ad25fcc00901950a0e141861d0d052fde0e6809120dd2fce3e8910697df0a048824be78aa215fa5f2c17b03f92f860b4837d1e36214c57f4bdf836616325edcb1310f92f66058819517312f562e28bce8d670afc3594bd187e2106246cc8d910f91ef65e7857b0f7a415a5e7c57d0b0212e482b41fb82fe07ea5e5c55123252f260bf81851d4d094603e804700722692120c25104812b6e0d68adb03512f163ab875900a610da5dfc1bd02b92dee28d8b478936130258ec757086d15be24d856e8b2306bc2c84b038d4e11c42bc4b018162463c8764aff83660532081c10301fa2e6257bc6c30f86163a578c55b1e6d21e643c88ca95df123404b4adb8162058255cc74520f12ad638087110bf92ac63ac810906952ab63df819f1dc522e608288b891ab064446a40ad806a02b2554c2eb16012a5e1b091f28bdb01147fe446b86aa11aa0e5c5c30395014601585ec807b014401e437f889a0dfa046cce1011900a62e4802895131c948f54a7987f647fa02ac055227d0c5e27783168f4300dc3d04a6386aa2f42526c3e116c528fe1f38b028c2b18dc30a4385890e0e1251bc73919d5173e2e485ce8f6707043d943cb87962f3a033c36700cd0f4e3a083d29437040490248af8eb222ba500c551032615f2489c7bf122522e608084db09be22e24f0c7450bf126e601b812b2019261e85a86be8d2f020434b49558b7e15ea4a8c45520e924ee0cb8f389243152c8d049138aa206642bf48a7a33a01ea44ec0a911330b1c6504859819e009a424c053234d1f8642c871c8f8b1074871478d82ca46923a6c11102ca46222abc557238911d623c8f9682af055c3c64087836e16ac04343c3878611d2379c5231c4111d615183f511d511ae5e88ea91781103e0588158877b106c02b911c87371de45ed91f0864f1dec3ce416b9be205aa18bc58706f50c3e3a380e123310bd6239846b211208142cf41dd8e4619340ebc35f0ebd035e1b080d682eb05d41ce81dd156a0c5c27682f5149a1fe43fb8aad1562075c49890a3061227845788bc314350c261af86530ec9075e03f808103ba2ad40ba839d20d2075c51b42f583ba2ad40ba839d1d6e077455a8175073a01fc0409069146e0e7c50d83a1130e47a44aa8309152e07d41ac8af113c20bd455c83e7155a0bac2068b1d11490c2603f808103ba2ad40ba839d20d228dc1d08987062e172c5e542f580fe02040ee8ab502ea0e748348a370fca1f8c3ef87e1149a2a5c5588aad07420f6c1cf839b06b6261c50d891b23d22bc484a895513c207d4175840c82eb077455a82f50f720c9c526808100fa0c2451b83db061e229444d90eb077a2ae43be91f907021f1c35482df14020b2415f8dd11cee0f540ba8986877b0bd41938a4d061228dc18788a921b6077455a87b70fc22f9c55642f5864e29340ee8ab500fe02048348a3707b60bd455c87df073641fc558891b03c60d6c5ec42f5864e293403f808103ba2ad48348a3707b601f43be83bd155a103c5ea82f4881f0ef45568327149a01fc04081dd156a41a451b83db05d6278415b8b7b15e21ed449a8a1b178a42545f743bd83ba3adc55a439b83ba2ad418b84ed0fbe1f845588aad06b61d843b2872717c10c9e0ee8ab50fca2ae41938a3707ce075c497889d23f241fc103820f177e26e2193c07f01020ef483441d783ba2ad43f28ab90ff22ab40eb83e70efa104c3e382cf0d5e2802187c3db061e2a5c0ee8ab5064e10241a783d114350c9e0ee8ab503e60f544c3430983ba2f2217ac07f0102077455a9069146e0f6c203830f06b60d6455889550fe60c220ebc1dd156a1fec3f281d7152e2ae44dc82c387ce2bfa0eec31709da0b0c0ee8a4d0fd61fbc5588aad0e420c9c17a892721461d843ae836106be18bc31c865112aa27845548a6304be01e460d432788ea1e4416181dd149a1fbc3538081073a0ada17ac2c303ba29343f58ab10e4211d43c887ef0d4e1fc454b839b146e1dec040879d0aca261c1e682b683bb0b0c1cd8a370f220c5c276847507460f6c1878a9703ba25541ac81f508122c2c4548ab121b61f9c17a8aad0d4e2f9a0eec30f152e0b0c1cd8a3707b60e8c18b84ed00fe01f41938ab11616078c0f681dd13710c9e54b82c30f220c5c23987e70a6a14f45568a790af2298c2b084951f7d0bd654b82c3073628dc1ed83a30ef60c5c3f38aad061225540fa8409114e238c8178a790a620bd2184caad152e0c5c29e82f594c612547cb42c38586293417a8a0106120e741d18aee86130bd450082c3149a1e4418b830f10121dcc3b7830906ae0d644f0895504ba2cc2184c30f06122a5c17a8a010586293455c91f103c607b44a8430f862e172c83f42f58586293418b807d05ea0c3c19385cb01410c9e161879110122a5c5268ab90ef2)) (q (ReplayFast.packedGroup 6 0x46ec24b49218972248216cc2d9203d2e163bd879b170a2672744c7110e2613ac1a2862c9cff0d945e6479f8f3e1bb43d14e7d8c8a482a73dc6bd204d198e33192089cf30ff48a34e7784862bca73ac529182139be10c84189cd70e4467f4e698e4e43045e04cb780a632dc0524e67805e09bc8214d0384de09d47a54327874e0c9a5fecbfd1a05338e36c8ce2879712ec1e54c378db230da61cc6d91871318e1008c629867078c6194bdd87b62f72112c5ef0449242e291890a9c5f02c488f430d8e660c326fac3e71c5d366601b8df499d711f46cc4c3b833a33aa024c049187531ae0298c6a96f71ce45bd4bf586be2fd253cc0fd14f10416082919495bb068456e4135888604d2732c87d05dd398e2208ae89cc31f2c35f48b7837616b445b4e5f808a1f442458e478d861afc15d860322bd37362f58dcc844b08943108e469be71b446f94e5d8e1a39246214e5787f60b8a38dc33d0e36139245ec8bd1231271671980451ba902264e2808880c3110c0208135227601822adc551032e15ea0cac55b0329258e3da89629c97070490b4bd98e721dd2577c02b0105175e0238aee84c7098c2eb862a916f133445b84269217085c1b6810102810c361a980bf0619038626180b1187a01fc3868e4910f600e44858bd901c204841a58c430442094c01387430f892f6626180b100fe1c34724887b22ea2f6426087c5093a009c0af822307291c3637f870c9c931c6c38384c09c8f1a242ec4e458a3614c421948b18a9644dc87388b09c871b4c8248e31a382125a717c77d070138ae0b980829c47128408280b69c3f17145824e1d9bc234fa70dc053091210d270bc7070e360bec18080e701de04bc2604e0b898a15e217fc2ff05f600ec1294ae180fa0bfc180841b15c137fe34391dc9beb04ac66f4df3a0820afc437c86f05dd37c63ee88049bdf3dac80f4deda0421a0a6f2c21f046700d41194ce799ce35126f1ccb9087e34ea6f0c47d1995376e17f83010836449a6ecc41b05fe0c0401b912696fb0d3c4a3c39f128e23e25b4cb7d074e2da26e9c0370266337a193c72d064d374603280269b9f03a41b380ee9b9b17c48b24d039b5e111c6da4bfd889611247e6401780a6122420d807d1a06005c5fe419581620e340ca4dcb86fa3d7a3b8c80f10161dc43ea834a9b9315f42b7857e9b8f1d1438e4dc582fa38e20fbc1af073e07da4dec5f11379370e23c8e389b8311ec71f4dbf88d215fa6dec4791b6136ee23c8ec099330d9c64c41d183a2025a6d4c47d1c0d36963da8b029b4717143da8b0323961a9a2c7c1b30b1e1e326d0c8e30bc61bd43cc4d9f891a15aa6cdc47d1b0d21de01788769b3312047df487784e621da14fc009053d07e62d281f888ff11fc7df4d9588fe3f226c9c47d1c8136462418fc490ab21543c64d8f88f611e47f44d8d88f23eba455c47b1155362e23f8fc49b1311f475e4d8390a6446a6c0cc5b1f5d35fe23e8e109afb3f8423f8fd491cb11ec7d7485597be21544724d7b888245ca469c8d322592fae23d8bea9af3120c71e4d6b806a05ec18280c291bb04042744233860a08ca46dc4cd03662f7c0b488db11ba213c45a8d6b0295163e42788db0b1d062e74e817303163a8a6bbc1a123092b962e287b510151eb63d68ae49aeb12dc05980e8993f023464f8c9b0c8230126b9c63124312546026895099e333c477b817f1dbd35be1e780ec9adb02d48bc4d6b800a459a6b4c037188e03bc180834a92ab152c0ce89549acf11c42bf4d65816206440734d3788ae10ca386c70d098134d61f986c297932f247cb4cdf8602337a699c7570ea61a0a684c4591a110e260cc83889a63057c05a871c9a5f09cc8de4d2d92762f2c8ea8be699830bec6604d2b877a0732694d0eb0f91349e0c581731e15348e19f862c9a3b1d148cc4d1b8a1a1d8a68cc021002203ba661c5c71985322e097819d0976322c6754d178e26131268ac7530eaa203256cc487101e202c3b987d3054a10cc56c84349a271ce429a8c109a232bc40b04d0f906a22d490a4d0d91d60fe44054d0ba3b6086a684c76f0d09341e2bc8d05897242ea681c053086534062a881990af92f6618a8bd897cf065c5f34cff854e1a548864c3f8b5e30fa064c009043a032267ec5af21f533ee1be8b1299f309741b94cf3832e3c4a678c17302ce3c8a622c1a1188933be0998c6699db0fd415182dc8dfb0f6c37e4ceb8b8e12ec2c043cb825e171c0ce858104360f2c0754ce984ea21da671c6cd0dae3fea670c41f044a009a66fc2fb01d9337616a901e99b719345d44cd98aa20582668c73d0bfd31264da87c691cf1f2447385b88dcf1b9c3b78c489987067c2c04cc186c60d2a65fc0b3098132ee1be8f1a996f12340e480968d771aec35e8680996b0c440754cb1a222168a654c7590eaa1672636c37d18d931ae2448c6a9947088c1534ca185460ad264cc30f06421d042c04c918e261f72647c7530a8d322e5e680ea95ff06cc645484d82d22bfc4268c0a991b1d0c2604c8b82d207da644c0211731321e24d91109903133452f4be582262f92441c85d110531fe2bc8c7b8a36201263cc625086d2bfe1be8afe98eb31d4232406380c608ba0a6c37d029931de2028c7298eb136421b4c73857e0bc2637c4990df931ae2298434987b04c461e4c67807211647ad4c658682) (ReplayFast.packedGroup 6 0x2eac445890512622cc48518b390eba090c7588e8f00f22e02436c367061e0f648d58b7f0e5221b45d98b73164e2edc5988b8716792cc63bd82f70e96095c1af81d7121e226c875889116c647d40da81b91daa0afc1c3486d86ce0c3c1ec91ab16fe21b45bc8779166121b639483d906ce0bdc3bd8b3117762cb43a58b871686095c1af81d705ce243c48b889110da03e413e8b9b00b6148c0a24b87848601cc7474b318d361ca4357888b125e24c449988e32146240c3cc86df05ce2e1c5988b3e970f157c90584ed028a17342eb80a096ff2ddc5de8b5717262eb45da8bb90efa1cbc35787c71262428c90581d709da14245a0814500f22e2259dc69b1d221b7a598c073014926d628289b4965719c457d49058e4a1cac5dc48d9841a2f1a447c77d174e2d345c68ba317422cdc39286af1892194c0eb444f9f2e369c21f8f9484c32e9459585891779077659c8b810caa2ea20b4cb3b170d05760ae864f22c505765d58657167105065cb83f11dbe0c3c1b3816908e2057410683d301b205040e7901282d30c3c0b483d301b20774130440f9fea11e480042619982404a0eec16906ce036410681410b8a404a0b4c1691006223c1b38edf172e0fc420783210e8a1cec1878159016a05742a890ad240e021c6158261164222bc27584ed0842084c85e813f00b6113c46c8ba3173a2dfc59b890503b923662c48b1f1656158446c444f97762e2c5d78b430c9607760ee88bd089d236679585b11f7d098644781690d8e380476f8b9707e205742348159002a0d9c20783210e8a1cec381871f016a24546518551215a481c0438c2b18e622bc76686031662236413086e90c51236627684010426326431790fd11b232746498f2c993b2e8c5b78ba7136b1d744da8a3e91b33e2c80188d91ec932667968c991af9309e6138b80993324147e98c938b6a3f02598c3670cca2cc2639c36706421cec187853f1217084c0a0490597462e743268b36911f3b7c5cb83f106ce103c0c4c07519b105a67008edf172e0fc40ae846902b200541b3840f06421d1439d87030aa242b461586c30d4e084c0a088050a72148c219862d0cfe060c6be4087972e0fc47008c2b1dbe0d9c0b1888f042e200c40087fb02d2103c0ac815d0642242c0a0801508d211c42a887030e8a14e436186a7086618b433f8086830724146494087a17a10ac043818303123cea0b4c30f111e085c3fd83671dbe3804401816302d6359c64c816918e6328c15c4c99a3564542639c699056d223e0b18b9707e2380476f830f06ce084c447840f02d616048e787b5179a328c15b416982d23e82619c9a1186616b479a485980ca037618d80cf01ba0bec42c8ce108da11bc5768c9c91b31acc46c8c72911f084c5cb83f11c0230ac76f836706421cec48a813f0072058c64c888f0e0a0504187807500ca14fc7068b091d2b4054050418982f63b2423d8ece830706240c18ea49c1b058c48a9207184608f4013846708da167a607cc0f0ad230726fecdfd1f3938061b383ef1dd5081610283f103b5308e1b380cf184537764c88ddd161d37ae4b5825712d131e602b848718f1377e5b68b750a0a2dba6eec97d0a0a260a678c36723553366109813e998315442bc4cb382fe05cc76c416999e205a20c5c18b1f3638a40c38eb4995f3b6c7cb437b8b160dea64fcbfd1f8530963a9875510092ec66da8fb7087e3f0a046cbb1193e023431f8657184932b61de8628995704bc0958464970716745908f9c96772e0c31f865716752e0e599864117053276252878f0e3930ae3aa83f319812ec664f808d1966190c6154b87970e2cfc3218bb09937121c361847122c21a3a482c9051dde32743228c9a992f176c7768e94992b06b466c81a282d338040b48e0c8317062c64a8ddd02ee37aa64ac16f1bbd062e0c2818a984f2ccc3268b86983f307c8f24c2386421c1405b4c1f983e18d4327864b184d307e60f863f0c86308a60fcc1f0cae32b2649cc93192a32ac3288cac992b18fc31d8cae9927325c649863919293bbe323864b19653bb6326864513cd3a564f48ac70c922aca610cc21203a32bc74a8cac9dd7084c20c4e5b8ad2159453b4e519cb6120423c8e509cb73fcc23e8e5a9dcb15848024ee38c6e193c64d4c0398063b8c31e865519253b8e6018c010c76307a601c6310c92191c6014edf87da2e5e109836708312c865908edf172e162c5d34edf8b12161c5cd4b2196462c842c28b2c9da73b447bf86cb1ee53b4636c86cd1f8d3b36808843509d5216606e88589caf09740488e5692570dc485e8073125537d63be889b21d637d415f91fc9d971dbc3414ec38d2211da75cc0211a213ade35c9014810f3e5c23d8fa0807f00fc043495589762552723c0451c8d3ace39186450ebd3ac65c7850917553abe3748d089d5309741714ea780fa123c82a4ea38b921ed42c04e9d8e4e2f04031d1a3122100be017887f1102218c40f80629d3700bc02f4e998836118263ecf6106fa3c02630cc61073e31f22cac595233d3a5e1b787749a5f00bc6974e958c7a308a610ce951d2e30843198c249d2f19343208caa9d2b194c31c8645183d19a6334908a928f1aa480b44e986b61c9c4a3437f9f9a0dfc6da442f915e009c217810b09d13a4e35786e18f8e1b84748c90312653a3e19f8331051910a636884289d17))) (q (q (ReplayFast.packedGroup 6 0x1e7a5abc2eb080d2d5604880a087ef1a9487a430d81ee0c321e2c15307ee0f125a9c5cb15f50c7e1e8831e969f0f045a74b5186c2427a106c20d21bd0f761ee840692170d8c1e3841891af0d6c20690a51d65063e07c858712160d6c27c88a92146235c0c74b4f85460e4a5a6c54b0af92d2e10782071641063e26a86f10ec1006e1528436801b006c00680e6831b06340b6818e8ec7144c84f8762809f013c04b4b49898e13040248f2118812d1606080bd12852d0e8278f4482cb431c0b68e0702ca37da3b1c5130ec51f8635f82650d851a5e34b87e09683098c315841f004d2cde34386e30d7d2cd61e082a6840b03f410246ef8dd21e9435345e58bca1bbc2f44b31857a0b1c7b14b2f8eb2323a596c687091e01a43e290571d4d2ca62348ea6964f09c45934b058b922c12310c4550c4222b23dec9630dd226f470147ad979e1ef425a87ac964f0af440844318eb21d5c218416d88fa05b477d418782da061c77e4b25866a0cc40ef4b2381820c2a58fc561064d11ce6b780e888d3153423984691b992c661aa8e68962f1e943d787c496171d041904613867e0cc4149425b84b61ac4309486da15e238c43684ac81bb141c06e4af9809a115c03d4ae38e3a02d46884a9788fa3c9a02bc0570c4a10d24c4c2bf11a521be4378ae69257111c24b492989161b9487940dd8ac207ac06e49158a2602ec08c909d178512be1d880c1095d242e1ad81e723dd241628081ef161523a60f780bd0a1a2c2c1958a9680cb019405248e786b607cc8ef8a888967126405f84b0861b0c3484684b2823b03dc08e437186e224ac03990bd04560d14235862f052523661e788d1842206b2447c73b15f10e4e0a98392908f1c8c28a87628217042c423488d81ee13d408d48178e722b8a1e2c3c5235912be395830b111a205c4688929095e21b637b879c862b03a40768315035121662b984c08ff314c4295880e8de7083c20c4695891a16fc0e48f828ccb00ac6744659807231522eac2c7011116e62b2879c894b18fc55943e58e3610da035c3c700d50e1e20e857d098d0e0e3c787c485eb1b343cd42c38e8a17fa0c0c1811c0e37146f342619bee38e40b88de684af19645d8418183023b040bc8f2a830306040c38ea48473095c11c85650ac22cd212bcc13183a158c5a04239981e2cda0eec685205619fa0d8cfcd1f8610ec7db415d8856334a032c0a100ca025a0a0cd851c4a09cc707406b86ce01ac19f8eea81bb1de42c483eb11cd021e1f2838280e316241f58b6280d73b7c187836705f630ac7008b970686021c0a08c2311b20374317806b0e762bec3ff83210fee14f409991ab0c5e0a4c03881b10baa1a5435382b680e307746018ee3167901ae06e814111b2308c043815d0c5e0d9c1478c1b00e201ac03c82490472075c10b864b132626440134217931205d401341d792f225ec013415d81ba050446c808719e2057461380750373084c05241b18c52326c31540dd81ba1fdc06e87fb215a050446c8087172e0fc41ec83431c0230ac76f82fb13521fe40d880a502663a5443641b1814a0c3c099807500ca01cc0d880a10bae37bc80a80971c0a3c7c4d08ff4836b1abc8fe41b196de223c5d340dd861e3b7c6158b9707e2021c0a088d906ce46ac0eb86f301ba2dc45928baf171e2eac5ce8589120a26d206ec30f010e050446c86f3036a06c406e41b58e461cbc5c841b1861e3b7c6158b9707b20fc4043814111b2075c70083672356085c37982f51846084c40281b104860a3c37482b8836313b418781b50362095c58f81b91651095e187825716da2c645c942578372264c4c88b7517721dec1618561125e238c3cc8699056e0ae4111824b1ba202920dcc75d136a243c5bb90eb16c506c65dd8b9516f22ef45968b430e961d741af856105ee1dec12b890f1222246444d889111c623a43cc85b90d3206c415b8297070d06d6276830f0b02098425282570cca16245dd8b9516f21d2c3ae835f0ac20bdc4878891036a06e476e4665861e2c7c59485610eba245c48888ef215e0c1c25680b90df6245411585e6894b2d0c2c48b1685eb13b41b38b8d17462dbc5d28ba70e5e1d7448790eb111647d45d086b1173e0bd4109890a85eb090c332828e81bb1bcc1878edf185638045cb83d907e2021c0a088d906ce46ac0eb82171846408c25280dd025641e415c871f100a1ba414782f51caa11f47f742f58b02377c17a890b10b22c7c5ca8b1997222cc459a490b96462e8c59b8b31174d21662b08f3b0b6e3fca17acbbd05ea2e4a252c36712150bd61308ba5136a2ee206ec30f068608f446c8ddd01ba0134402831b047a236418783f106860bec43682f50b3a3f6c37482b7054e33fc23884a485eb0d0c18788dd05ea2162436c58311ba2c82379c1d706ce050446c8087172e0fc41a18c2b1dbe0c3c17d873b15e60c8411e89a90de60514032907f01b91bce3b785290b3a2c847ed421796922c645a28b5916ae2d3c5a6872f0ef616242b08b63136a24bc5aa88e30f321a6c3ff8b5283af0d9c8d5814111b2021c5cb83f107b238046158edf061e085c401880116fe21b45a48b1916b22d545a78b530e5e2e1c59781d7121e43ac5b191f50b06162c35486ab16962d4429186f311ba1c5c21686850c5121b61b3830f07b246ac5bf886d16e22c945d78b8f1752) (ReplayFast.packedGroup 6 0x371e20f841d05f6371a5c2c3db17093b0e4a48a1314ae291c7768a44977b21ac5de4e998ea61d5440348418456090c420869b1d31315e5638a8f12b6288c7768a7e98931bc45638bfd8de22af43198aae90832af452a8ac7155e315c51146f1989218c431c8ab28ce719cc76146dd892a1b72335c41f08362ff2315c25f0cd618aa26ac0f71082212c170891b09aa1bc47714edb9db629bc27f8a909db7140428a8a5e96470cd41a282928a0f2e8c591850d0a0e2a8a591c4ed12a62c8c4ae4ed99db6253c76c894c9db73b6c76c84fb14ed3b6e543850714e9144e27687ff0fde3bbc27cc4f91db62a1c2898a9089f3254c4ae84f9129d3bbe236841d08ce106c27191110212167a776c0bf173504961aa812517853bae20e841b021213aa100c46d00460584100815e9dc70d843b04edf86c20d6452b4edd8e5a1c845124edb8a0213ec5514c578c66315a76cc4f509de254a0d8c41b03613b567f18fbb087a3f1a767c4a5197e299c3258abe9d9b1ac48fe4c0d883a106c084911109d617046064ec98836285450883a3089d3a6655b8a4f1566315c50e40798a7a01e474c4ec3848e323a75aca6f145e28541d38b189d67161c54a427d86be09f274fc6ad158528f63558a0490d70eb41d18a1086530d5c43588a916ae0ca451e827d84fa42645fa4b5786ae3a7a194c357065209645ab8eb1874628e2435d0a310d62fd413e8259157d3a7e1ed83a316ad2cee317841f0836405c32e86a914ca2cec3e34e9587b60e8c2034e93939e0eb44e94e91955e18f45554c8f883e323a5d6c3e91d250e0e1f98382974b13b45d64ba389da2e92591c5051745015605780548ddf1a2c3774b05833e2c12474c733164511161d788e8885311142144e8f8c6a3bba5fbc64b108d18862438620919f0d844674057890e015a3b8cd150ee12b6668a8ad8811f023c5fb4c7f8b8a31fa702cd331c0922c62de88b08cd3107c20d86688a73106c29c8e8d80ea117244fc41b08b515ce20e80e30ae6227a739c41d0e72131a738c46d0026008c0768579035539a610c820f130919be33786a1048e17ea1c1c46f08da0d0c1f68382976310745d84e55883a106c2c9851f09c519b6350866c9c4b10742b987390a5a13025a2c3c107f1227e3a384c690af2d1450b80bb129906360c6816d1c5205bc6fb418d9d6a3a7c0b98de68293108c54d4087945a058c236841d0292021c7788efd113e0f5c2bf8857031a07944a48bb18a5e24720b2c16308da10740c38165176215fa707ce1d0f89278620f89e08cdb107c39b866d0bf1383620d86770a6e116a701c4231579380607384c49bdf08642be4d3588de119c64bc3ef1a69236e20d8fd11f763ccc7ef8fa311b63c120b2c1870b8e059235bc41f08361ada5ddcc971775377e03d80a49bbb0fbc16e49418026008c0768a0313de25044fc822d211d374602d845c9b97107c20d86b9202d37167cb8dcb1df5369e23e8f729b0b2a5c7034d7d88de107c35382af191d35be00980192101359e39f84c09a6f13cc543484786c2211a68dcf73170f11f470c4b3188de19e433986a685932e1c68d8b3105923d5a68dce71057e39ca35bc6b70c4d33c620f841b14a2422c4e94ce98c9e195c5594cd99c3212047bb4cbf883e106c555908b13c532ce20d8f671f2a3d047cb8271087a2b144eb4c49957e19145554c03980631245634ca38c7a274a64ec6310c6e279a639c7550efe1f12252cc73094a2992639c63518e50d4e50e8a7b12ae2a2c1a9888c958b27644f5846d0026008c29b853d0af2277c562893f0ac202fc760488d817e2232321c6410c8629ba64dc5611309326620d807708bd324e20d8f7f0c123dc2647c7370bf931ce3198a6e989319044f34c4194de194c4eb4c2b88362b044f58a930c86108c7db4c2793ce08b45114c239b62307620d8fbf087e3eca60dc03d1b5636bc21d8dac982711b4011816302be32ca287cc130a1e13dc5484c1394de13e452f4c0f9296144c5374b9388da2e4a2d1c46d08ce167c60785a297732ee44db81f51359303e2918aec980718e431e89e897fb097c3164bc7a3561a9a5deca13074e28b25ddcaaf13c6194c5594bb983d607a45254bb7927e07d44ef4bb5801208ba5d8c74709892ebe517839f14292eb653084ef0a0e2ea652f8aed12952e9e392875c974b29dc5408ba3883a106c28984f9129a04dc53a4ba18e7a17e25cfcb9f152213d44ae4b9f89e614344a74b9d891a01f42aa8ec28497075402740558242015211ec23d0496009a5cdc0f706c214048588760972f013469b4b778b46167c28b911096d32da41cf83ad16ed2e5603f855122f52e4e011815b078205825c8c57901c615f22a1c0eb197e039a130c5cb0fee084c2a1418784c2061c8688ec0971f1f8483386be971b1d5c3a9808c971733ac71a45538aa61c62226cbfd1b5a11347de4b879efe2cc47464b8184f638ea579c7530a7d11d623a8f9a8ddb1bb43e44ac581da11cc5794a6d95f6417c0764a6982ea29a4323864514d929a6534864b15892dfe1588b798d1a1a9a5bac35720322d5a2dcc7210ef216e217cc3310666024459282e30b061aa417c420187e2080420c4b7387de2dc610990de8f831e143e04b6f8cbe20e2467c7251a35223624c888d119e12c25b6c7210ec12d8e0a3899c87930f2484b4b598ac2)) (q (ReplayFast.packedGroup 6 0x162c54341a786da2dc406d834107da0e0c81282010972069a203c46d08ce16642cf8eef040615221fbc6850cd619fa1eecef113c50f4e7908684856b408415c8b3505690f165668a27152613f409243c38f2e1bc21d7c41f083a3cea187c41f083618bc32b863f0ca20c3c4f3437b80e62662174c2e907b90dd620e8c8c861f422c55e41ed88da07b2031c72106b6018c3af41f3873a2b341ad87451592107c56082c3049a1a6415685fd0d0645fc50582e90d5a0f7448386de83db1d0c1c341d7879e0ada0c7c267233903f65218a6101fa29bc1ad8025002600640118809031e07cc0f681f503ae26bc4a583d3078a28545768a2f214a23e20c7ca7307c22984537835b1c3a107c20e840d1152428c5448a5d031e0c3c3ac87a91ecd0c3e45290eb1152428c5378a5f0a1e16143768760831f0c3c20340fd94861f9c53983e101fa0e743f98a7107ee0eb449a8a15212a39dc1e189d706ae103208cce1d1486298420f8a7307c20dd4537880906b60dec0c7894b181e0ebc0fa873f081204644548b2f21462c5c3b28ee30c5e1c8c2fc8a64831f2984539846d083e0094009841d0032119c011841b09aa29747878a1b03ae166452f81f30b0a063c7ce89af0f52080c68f44d586b60f8401280130032008c54488e7121e246c0eb90eb212a47c40f689af078a28bc6fa8a3f13ee160c53c437b94c229cc1ba8a6f06b63874236841d08ce106c2028407061e297469b8a89121e0b8426a83d3142a0e7c51783c50b3e26bc584837b14bd13561ce846d004a004c00c802303ae15ec1d583a1142a28bc3a086a30f810c3e1ce8025002600640118f0f061e075c1d58a14880f29bc1ad8a61083e0094009841d0032008c4a58c0f075e1cfc08c8b2f0e3a1e14517839f074228542bb81d6823329cc530841d1dde131452f80b90b0a03dc26a8118875f252c5378a7314c229742a480d71dde243c52f82e10b0a03dc8f64375804a004c00c80230fe629c407e839d075e0eb41d181d7142a28bc73b87ed111e275c4a580e305ca29744fb80dd169e26ba07ec7f314e20fdc49a9095125e238c3bc802500260064011902f14ba101c8f881e303e607b40fa81d7135e252c29a837501fa43ba203c35706b2275c4a586791a250fde52680710b0616141efc9af1dd6297a1e1c0250026006401181f303ea075c3f6894a8777107c20d86a90d56405c5334381883e107420d8335066613ac3e8862c85f30ee45b9425b94e6298412d8a5f0b0a11b4233859914e211bc1c087ff05f229ac74f865d14ca1a9c34d8fff1fee13ec2db894b04263cf21c0ca7314c2297c2c28a710ef229bc402850f06be372c5b689f7121e0fa4694425b94e229cc3bc8a611dde13b412d8a6705f229bc402835f1b962db44fb890f07d243ac3e480710b063bac4d742f98ffe1dbc74f425b9dde29cc5388a6108de11b4233860304b61ffc28d876f14d631fc35f8a5d0c7a1aac772425b9dde13b45388a730ef2298401280130032008c53786430e421d74487891121d6238c766807113ee26bc60382071dd60be420c8583073a28fc2dc8a2f0776075a0b8ca6f14d629cc31c802500260064011825b148608643fd836b14e21c843bc875f121e244444d90eb11c6222c4fb83ef08320e743ce890b07720f345178eb503ae0f9c0b8899c84b729bc5358a730c72100440383df121e244448d88f1113643ac44490950702101c3be8a2f0f0a0e74539846f004a004c00c846700460eac0eb857507860fdc36189f714ca19ac12d8a668efb0e7c203c31f14290e061f091f1080e0ba44fb831f07862854517872714c60c2c3be8a3f070226743e38ae710a61e3231cc41f083618bc31c908b14cd2d5e12385fc95532aa41618a1495530e7439e839f145e1a943e048e9804a004c00c80230ae2359c297894b03de07a40eb89af0aee0f145d743df8ebe1d9439284ed1e6e29721cbc40106be1d6c535841f004a004c20e801900461e445fa8e99100e244448d8889212a2d5c517878b20f6371c3a18a1514ba0eb455488e907be075c4d783c1072d2ea6390841f083a24bc49888e321461d842798a5d0e86130482e855f0d321e6242cc41d0e862162279c4f30a1a2ea2315c41f083618aa79dc2fb1e731d0438e4f378ae2359a79ac585151d3c8e3b7845e9dcf3b9c1be8f5895db3c3c5768bc30ec21c9450b457781c615da576c4ed15d934de276850715db2e8c57685051a6d3c7e523858514b53c56009802312fe03a40c54d67883a359a789c013083a008c26390b709813c4619b834308313c3e06d873f0aed3c3639f8c728aef10742bb84c69d3f107c20d8eed0c4d30e661c8e9f159530e635786b1157930de61b8f8719c63fe261bcc3718723e42785cab30c822aaa784c41b0dd2116a319c9e90c66278a783c41d0e8e1302782ca830d3629fa161c24d05853c0e10b8996978f11bc5e34eff88de11b420f841d08ce008c0af812d07723a6438e4efd9592288c1d68a549d273a4c4f54ef79806279455e8653157d3bd6778822d14461a6c5134ef3956e28741d68a4e9de327ac34d89e69ddb11bc009801f0032119c011841b0fc22d0435f4bfd8ce2323a378c41f08362ff434d8ab3143a11ac317908b0de12ff620f841b14462b1c235862f21162ff210bc0250026006401182170d36263a161c41f0585) (ReplayFast.packedGroup 6 0xfdc3e5878f100e0ee433c42b5839a060c237841d08361cfc3a1873922a20ad420681b107ee1a14458807309c60dfc2878edb08f63ef2287cc0712bd0dfe20d8fcf1f7210ec7e242b58e721d1c3a1873f0e3e1bfc2af8a6b14e2299412f8a1514de19145e08917122223bc6d041cd856a1d0c39c81cc856b060c161837b1c3a11bc20e841b0f8a0ad43e684e314be0dfc8a8825f1f723f3c1e2c4cd1fb90dfe0c182c3083e107415a907b145e0dec5358e1d0f8a1e9c53884c5017211bc236801f08ce0a043f586730fd2290c4eb8add17220bac764872d16f90ad6161837b1c3a1f1415a8e9f0c5e0dfc32e828086ff060c16187a714e21ddc1bd855f08de45440e68a6504be36dc334872913ae1e6449388a30bca09bc7be42b583060b0c539837b14d611bc2338a670d7e1aac6dc82b522a2097c7f242b594d61aac140867313ae18f47f18ed31fca17cc7a7826f1efd0a061bd81831c3a1f1420e84c5056a0a021bdca6b08de119c3ab875500d2299c53986ab1ac50a065378a6b0abe1ddc3d38a710e421e6449390a317ea275c31c82810ebe2f041b08a151762252a161c41b18350ad63a181831c3a0ad43d385711e1a1f145308eef0a1e352215aca6f083e1a6482e862f083a1d0c26280b9030629c4140885912f60b0c50a83b116310a0605c846d083e10745388805172241ec75a41cd8306106c0e68281130a095c6ad825e850307340c1841b0cfe1d5c60d825f94ca29ac34d8a710e7e1e9c70741cd830611bc8a8841d08363ee46db8fcf088629bc5328a6b0c8a3f841fb88b109c632047ee418388de107420d8d6706ea130472484c31e0e1c3435387390172060c0e68fb91b6e3f3c2218a7114de29945358a150c8a2c647f083b1075a0fdc4bd83c5148507361bf80b90e3e107c20e841b056a08ac2e6825f039a0cd41b582872222422c1bd425f845611bc353841d08360d1419f828104be444462c837b930a21041bd41cd86fe0a4c33f81cd07ed17361bf82b5045602e438f8013083a008c20d9175026e0dec37883c3042e0ec47d98db11f92110c50a41cd88de1a9c0e683c59a6a31620e6c37f083e107400c84670836203c403821120421f4404d809709c607340d4839d197e0dee1e28a70856b11bc353841f004a004c011841b052219fc12f828d06f60dac8ba82b5100d0dfe23786a7004a004c20d825308561a147a5837f1fc23bd45324183883a130439c846f1ace0dd43538f07004a004c00c841b030601ec129842b0d0a04dc7a58fcd1fc23bd45598a8b09fa29920c1c41d09821ce42378d6706ea1a9c78384c30026008c0399175030632c4407418386ea130c20e84c10e72004c011807322ea08442e6864b0cfe060c728464b898610742608013004601cc8ba873908de359c1ba86a71e0e19ac3e888070c963162734cac10d5a282a230c0770cfa118272dc7cd22220cf43e24df5883e10741f083db159641ec51d4c9d85ca281a5b6cb6d193a2af432489e49a532aec31a8ac2934f23644d34d239a46295a194c2eb0651348e3908a471736252268fca810ac22b32674ce71035a07fc0b04cdf8e422e6a668c459014924be49780e6997f0a3411586f0996320141f98c59841e004c1e68ed7046924561b58c5883e30d840f889149937107420d859709c50cae195811a991b30dc4bf4c7f8f9a430a61bc857127202fc4b74b35841e309a484c01300462cd44844c27879a06b2607cf0514f5301e4ad869b12ad2fde12e86c097772eec54189970ac62a925ddce5b193625fa4e4c46d0046056c2bc8a83132e290455289c7214e289a484c013004603b44e489088c970d041f8864a975f0cd48804ba388de35f45d0c6710d4d0376200846d00461054107820702b6062c78a8e6921e2037449c4b4f8ea611bc236801300460bec39d87c50f1e0edc44780e9041e2d3a5b6ce9113c52726009802313912d3e1b780130046337c076873b0706106206ec99b01ba265a59ac20f01d1261620f841b1892422c5dd41eb92ca26140f58938965f264c4bb896f074211aa283c41d083634dc5d18507154613bc09b8a9095db107c5d04aa780ee0a4a544c41f0ce217e21d5c99907550bf617e87851339298e20d8f2308b92936785864d0c6e2afa4b4c98f12d20b9c4b54985930a254c0f78a4a94070cf427549df8f4e1f1233dc67b193115d62958f3687ab15d41ea88d08af71cf420f857a9397106c22d845d00ee1a024cec7530e6a1f124ccc41f19a124d650989cf05ca27ba1d5c01307aa08d21d0c3ab12de0e8450843ab87560e7c4b9492f883601d4299845c920f309c55748f9a1e239a42c4899a91e311b423387cd0b31161e4ef89db0b0e267a473cac914b20bac4f548538be61bba3f6ca071406191c61b47c994b2284c1d889768f2f1d4c17d841f083a1cec38e8369002600644478e77235601ec83a86ef18211c8e4f489eb139e27644b4905b095f15a425746ed841e3c4a33cc807100a39bc328c3390705192e236841d08ce106c2e08cb08c5b0b9c17589f48bdb11bc20f846708362dcc86f86c31a4516e620f841d067a0d243d4457b8d4a17e22bbc37d0bd9135652b8a47129203dc1b090b117ed129648c80f7102a046a206c41f083618bc67484a51d9e32fc845864b13d10fb61008aa71d66272a100c201136e16144d942018b12))))) (q (q (q (ReplayFast.packedGroup 6 0x107420d84eb068a329a07ac05d039a0424236841f00260064011807b04be085c3b78bd318ce0a2c07a83d30bfe38743e2832b162e0e1c118880f100a318c1e6878b19290f4e084876f08ce0734236841d08360fdc33f835107a613ac37387d116ee0fc470e902a87a7004c011833d068216e478681dd22de1bcc4064351883a106c1598bf314061f1207ac10904be12e425e80f4842f10f423783510e7e1da43a187470972203c40286a71faa0fcc7f08f7b0db2316454f8ac90aca085a1a8c43d1aae1f141698d791fc10b4e237841f0f4a2d5c353425f8026006403d805d0212107c69f825f097a0b4c5ab832b839a042425e87c50976006420f876f19de247c2ff87a5101e0e0c19586ed082a2f1a195c0130046106448583cd01cd0c7623784670f961afc3308eec85a7119c02e8d3f039a042412f84bd0f8a12ec009801900f611bc20f841d00460ad43d48f0d162e3f1416986bf1dda1b0c3348cef123e203473f916f07de3162169c26902123f1c33582d30ede0fda169cfc31d9e1b245bd8182856b042423786a71f8a0acc3358ed303062abc28d8e8f07ee3f0a159c7cb21fa3bb212fc05d1a7e004c00c807b039a042423781dd04be38d411886a71b2108c60f686730461097e69f81dd03b219cc3a181ed101e0e0c48a41d99a7e077423786a703b23f120eec41d0e7e277c26341d98d323c9c75e8d3f083e3dcc07c8fbf1a0a12e45ea831d03b2203c405876f0a3619a43e58ce3030507661c18c5881f3157c0be8e73101e309c781405d8212171402e8b8b01eb1074263873f0e8611bc35388aa80bb04242e58e1d0b8a170428b81cd08de119c25e87c501ea3efc7e081dd0f961b0c07c81d900ba253c4b0858b03e624f202ecdad00ba276c4f6858b133e07ce04880a283b311bc23387cb1dda1afc33086ef1b1503e608485cb1c3a073425e87c50f963bb4317846f08ce1afc36186a90eee02e428b852d09da006402d9075123e11440f9866101f222fc12f81d910960f4c69a84e883bb04242e080f51f8202e428b852d09da0064159805b20ea19ac0ee8a91129e0c3c1b08765117a11420eec42309a62afc4ac830f03b90ace08482818b96029207ac1090b8a10fc07a8dbc83bb0d84858876481eb04242e58e1d039a12f43e280b90a2e14b4276841f083a0064233841b20ea03d4845866b19de247c33089230f961bbc12f81dd05a634d440387a90565097e00c802316aa04320ecc019021241d42e58e1d039a12f43e28777017217142e085170a5a13b420e895d12b6255c4b08e7d121e43ac3e383d907c20f9c7908b4909aa25140488baf071a076207cc0f301ee03e4828893c83e72a444a78a9506c21d94487891921d6205419587c681eb10f421f846f08ce060c0f98a91129e2a341b08765121e24648758815023603cc07a89b31cc21ddc72b89fb036a1ab454a8fe30f9e3c820f9c43d087e108c55f895906c212943b241cd88de119c20d87590eae34f4034837b1ac6350469286d30307380c547410988360a0409881091a7a350421d8d488263106c6738d3e8213097c20e82b5098a02e40e681830abe004c00c87c50eee1e9c08481f310b204c44c78ac9151e13fc03d89e7123a288c396835089ff2b2402d867300e62b1c66f895a83e7060c15a87c50f4e097c20e84c5039a11bc2368013003e00642338add0afa036c0ce807b0ce6203c1c18ed68263060c15a87c502121e9c3bb825f083a131405c81cd00b6157c20f801300462164098867300e6039c1b2824920f217f42ff839d078e18bc3308699100e1f2c3e78f2101e607cc3cf8927108a13a44ae8063129113a676d8edf023507ce0f98a588263097c42c8183056a1f1408487a70eee0a0420e84c50172073402d855f08de004c00c846700f604c448e81210c9613a41c187f1069609543f084ff159a289c54989eb061e1c9c27e8fbd1fa21b4c84d44ff9dba13fc33c89e913260d461a883b10ae119e61878bc11632243c1ce83b121d62dcc4b5888b133513fe20f841b144a273c2e6830f04fa405c17389ee89d3107c20e880720f60f5c27484ff177a289450c84fd1f3113a656688e7144e29642748a408c9711bc233841b10021fa4689865d0d7e173427f8a9315a2431456044ff8e5a13fa2e6c41b143e28648628a2889ff13fc2b883ad0f9115c63ce8adf17c513fe1a7835113a50a0612f841d056a13140e681830abe11b4009801914d60dec1408e1d0f8a23f43bb87a700f6275c538891d01b628542be897b0e5a20043f483b1148629cc1f08b7484bf0ad40c1846f0836454427f837b04be38743e28fb91f9e042452f84cd1fba16f447844ff856a07340c185cd0ae213fc21d8d3f1a821f140848a8f09ee133454f85bd1f8113fe0128013083a106c69e8d3b0f8a042454784ff12b601cc48e8253120e3d0a2b8c18308de45441bf841b0ae23ebc36c8f708ae3060c70e85cd08de45441bf841d056a13140e6846d00260064233870b087606c46a0891f0f8a1e9c2b88ed30f96248c3c786bf0fc20fd4334918d190917360c1846f22a20dfc7de85cd0bcb1b647ba45cd83060ad46a28d490f8a04240e687a708363ec47de843d0362006420e84c5123e15c40128013151e108c55e866900f6247412989071e8d042620e84670836138c88881090f9a3da22b8c46f08da) (q (ReplayFast.packedGroup 6 0x3e458b81091d8e3af436c8eac81f329ac097805d14ba11b453881cf01f2159c760412f94de18e462041098e021c1c20f841d0f621ea41d7812e81f3245c477805d14ba11b40e780f9073a0424097ca15018202fc4bd901312950426538871f14d611bc3a286a714ca1a6c2f48fe10456210c34240f980ba11b40e78a7112221c7c52e886d0ac215a4530897b0b962364538805d14ba15a44bd856114c2243c44d8a6f0e92285405f894b01461de453987f114860e5c1b889d68147404c61383c11486069451783db16c50176237810909da017453580a30e3e1cfc3b487430e8e12f45388a6f0d4e299450a83550ec21a6c322891712223b1c47788e30bd2178c18286f50f35028e02e81091c3a0734276841d0f8a028c2af84c7017203e429685170b8214bc5378a5f1296065409784791f8106561b0841f083a1dfc3f8907b14e2290c517872107b60e8c3b08905122225ec444857317c62852097c05d021203e4297894b0a5a29bc1b0851714be172c0e68a6b1c3a1f143bb84ed0026006453981710b1601ec4eb89af0612243c87581b503e627da07cc1cd00ba29ac0848e1d0f8a298407c8f0d0f0a29cc517812f032a3f042c2858907bd0656276858311e228fc28d851d126229bc4a590a3032904be02e81cd14d6042470e87c501f21e145178f0d14e62c5c53080a309da16a451f8931214604bc478851b0a3a29bc4a5819586c20c243b2863913ad04be7ee86d91ef103e602e8a61039a29ac0848e1d0f8a028c53882b30aca25ec07c812f0b6a16a47968fdf041e1b3c8a68fda825f04240e6805d1c3a1f1407c841d0146157c2638a6114e215944bd80e31f8216ac793820f0322066c521880b1cb221ac7cb40f991e21f3463d40a380ba073408484ed0e2a1ddc051852d0b9617142978a6f1e563efc4a580f914e21c84771891111c611ec3cc40f9883e10743fd87a9148623a47cd40a38e2a017453581cd0212028c7df80f5162e3f5c36c8f7681eb0acc7ec86d31eed028e02e8a61014629ac084841f083a106c25d87a714e20acc07a876f0a6a146c313894b14be23c4533875101ee03e453987eb20f6290c517835903ea0bdc1ed83a3081222a444a86110c1a3f8a07cc5850d563f7a07ac05d14e211b41c3810909da107c20e8a6f101e20141e4907b142a28bc1938b111785028e02e8a6b039a042420d8d3b0f8a028c7d985c50f4e3ebc15980f91f75028e20d8d8c80bb042420d805d1f5e028c2e284791f65028e20d805d0212028c7d7876f08de03d439f874309721a9c1fb8fb31f722fcc7da8f710b521b6454f40f58836017408480a31f5e1dbc69d81cd0f8a03d40978547032a1f344028b170f4e363a0cac41b1e4a11b420e80231dd613ac7da8335068216c44a989b7177206cc77c8161071a1062097c05d083603d47928d3b039a1f1408480a31f5e1dbc50d81d911e23eec7da85b1153e03e63698f7081eb0424051876f0836017469d81cd01ea084c09781dd101d03d620d805d1a7607343e2810908ce028c3b7846d083e1074011854701ea085c3d48f0d0f0a1e9c227880d1f661004107820702be167c77c8fb502ee23e207ac10901461dbc2a3841b00ba34ec0e680191ade319c14583d30656077411840a38836017469d81cd0212107c00980191f6e0c3c07a80a31f5e095c792808d02721ce403d8f710f8a422c36d82d3157a417431a8aae81eb106c02e8fb71a760734084841f00260064296852f081a095c03d874320ba0b4c3e240a3883601747db830f1a760734084801300323ebc12b808d0e72344c28d87c500f60b4c4788fb91f6a1b542d88a9e811b2b1c24a8aa280bb0734084846d083e1074011841b00ba14d42978a1b0146095c09c813300e638740ee880f100a1f0c07a870111e20acc3c584c7070e189c0ca8183011a05847e18f2f1d8a3f6c78084950b1d03d60e6810900ba14bc20d80a304ae04e470e813303ba14d4237841f0f8a34143a186a7081a3f847978ec501f23f52051c05d01ea387408485350d0a1d0c341852f0836286c0e6846d083e1f1447881d91c0a405c1a28333067e4524051813303ba0e1c1e68213034d065610982051a02069a051c2130836286c3e288f108da107c012841d0032119c011813f01b6028c04b8205032a39ac0af8b0120f6201207ac10900ba14bc29a81cd00e6097c07a8b17037306e440740f582120174297807304be106c50d8535039a107c1e180f5087e07c41fb81d90f8a341439f84bd1846203c6cb821301f236720ecc41f083a119c3e581d9056507c63a186610f8a060c18e8ed281eb042402e80730786097c20d8a1b039a03d43e281f1063a1984769818283e3119c084805d0a5e01cc12f81cd01ea1f1429a841f083a0fdc15a87cb03b3248c3d48b73101903d629785350e7e1d0c25e880f0426076202ec10908de106c02e80f504ae1dbc2a3825f06a21cfc3a187470972203c40286a707ee19fc3428c2307e618741c0902b051a03cc1158c5903e20f0e6db843f1f8907c628783c3159a2a9451381f1132d0d4602e80f504be042420d82570ede151c0e687c5042e2c5c3d38c231b16017407a81cd04be1f14084841b04ae1dbc2a382170f4e11e46114217839a097c3e281090836095c3b7880f100a0d443e683f71d12085c341425f8836378c69f421786d6) (ReplayFast.packedGroup 6 0x248a07cc80b013a0dbc3ba80c10426028c237846d02621d4c3e2878f01f20ee42f640f985f204ba07ac41b1f763f4421d8fc681830274777846701460b0c02e846f0026006420d807b1db219a45988fbd1f621afc1bf81830d963f4204ec05d01ea387406081010ed21f1404e87cf0706202a04ec09d083e106c02e80f508ce387406081010ed21f141598627014605c412b846f004a004c20e801901f204bc83d87cd054e063c2a0807b1dd619cc169809705921fb20c7c025003201cc0c740f9813a107c20d805d01ea387406081010ed21f1415986270ee6028c12b846d039e066c40581b501f22dca0dac46f08da1e3c009801900f624248bf80dd071610620cdc05d01ea387406081010ed21f1415987730836028c04e825708da073c20f8013083a006401187eb20f61f340da919d0a8201ec775917f02c23aa4147809905520c540d58243033627220dace1d00ba03d408087690f8a1f3420f841d20f61fac04e841b01820acc31380a304ae11b40e780130032008c1a2825d09d601ec83a8c2b027229e40b0819b111e03e66be85f901f1066e5de81a507ae2eec7cd41018836028c04e825700ba11b407a8e1d0182073c20f8025083a006429f8549101e20140d38b09020204f403987d50fa20c3c1a586271faa099c5dd83cd16e5027602e80f508ce3874060841d0032106c3b7853f0a92203c4028b0902020db410987d50b2e0d2c0cd81b5012e02720dac41f0836408412e86828337017405180f51c3a030423681cf0ede069c402841d083614fc58487cd0f8a1c7c3ea85490202203c3e8859700d618bc276841f00e637b40cd41a7811a2a8c68f8fbe8337119c00c809704260db423780250eba2444471841907720a9c16489f913fe27cc5058b1f13dd03d63ac8af28183028c02e841f083a106c58b87a901821f144ce87b10e7a14fc2a4840d1612040407a87d50fa238b40b882571f863f547f081390d963cbc2da8a9e81eb01742368467101a101c2cf836d17a1030620e841f0f522c5c23380a300ba11b400980190046106c38087850efe1e9c06080f50ede1dcc3fb82570bf23bb474f80f90a8201ec0b8812f04ba395c2cf8161051e13ac1a082e301320c7c0b581a9062a25fc61b81eb1d4904be61c812f140d05c620d8ed4825f30e451e8a0c81f3106c3b782570a5201cc5b68fc31f6e3f847f186cb030503d623380a300ba11bc2a4880d158e02345678b730d8628243578fc68183017420e841b0eb614fc2a4880d1612168c1b6821317a1028e02e841d08362974535837b01460304537812f0e4a03e45308d371c3a1f140b8853f01ea2c2463987850b0629cc4da8a2e82e3298452e846d02e103e602e8a5d018229bc3928a6b025e028c1bd846f083e1074233841b01f213cc6a28fb10eba1f14487891112361ddc87588e3212a066c53881a7145e41ec53981b513ee0eec7e891f51c8e0fac7428091135d069e538877708de11b41bc878f0fe21f2c5218fd106b60e8c17a8e948337028c1bd80f9018229bc02e8a5d09e635143e28a6b025e3f3420f841d162e1ea43c287a70ff63e645178a4315521df434240f980ba29740608a6f0e4a29ac09780a306f613b43ae8e1d121e1f14875877701f231cc3c28a73145e06d41f389f707761f1a07cca6b0b8a11bc53880f90d4e299434d890c81f329c40518a6b018204bc27685c50b96107c72880f90bfe08ac02e8a5d018229bc3928247049a275c50a835f072e12bc0928a4312f6042605c8c2681f3028c1bd8a6b1c3a1f143bb805d14ba03045378725025e13b43ae891111c642bc2e285c100261074011841b0d32214c3cc879b0ad20e744bd88d1017212c424c8a5f0a4613ac07683351571030600980190212030407a85cb0a7603e43398dde818329ac0848e1d0ede028c1bd8b1718e62bb45398eed1d3e299453380c10d563f8a07aca6101460dec5358e1d0f8a017452e846d14e2073c2b080f51f7d0426051837b00ba2974236810914c22e9470e87c502e305c43bf8a710af206562b08fc882e329845398eef14be23c42c28fca821329ac237846710021fa43fa8a4314e629c41f080f911fa275c175810914ce1afc355863d23ea24cc7698b1a8213197474f40f98fea29c43f48a730ef2200452183e114d611bc23386a714ca1a6c0608fe101f219a44eb82eb167627dc36186af1fc903e65398a6b08de119c53386bf0d563f92060ca6b0c5e0302051ca6b00ba297423787070e02028c3b38769133a1cdc53886a714ca065434d8ba51fc21fa4060c6311d3e299a051c05d14ba29bc05184ed09e5028e535812f14de1c7c051875d06aa03e450a87410e8a0652051ca6b025e29bc380871f06f6017452e8761121e244444d80f91f9a05c475f810914e206546e385f10bea28547e78f47018202fc182897b129621b4105855f0f26028a0caca7114d611bc3538a650d363f3a0b8ca6f0e3e1d8407c8a6b025e3f3448890af122e23bc1bd805d14ba004c20e8023083602e425886fb0932065452f8a7109c604dc18380ed14c21d142c981710d0903e648890af122e23bc535812f0e3e0dec02e8a5d0026008c07c80b909621bec24c8a5f032a29c41838a610a4603b43a28a650d36178a0cac12f0e3e1c1c20f841d0e7a2c5c3d48a650bce08ac15c40f994d61c1c1bd805d14ba))) (q (q (ReplayFast.packedGroup 6 0x295a046c5791ca101ae23684671dde166201fc03f007a3f0c032c6e918590176105857c807f00f461486e9198d00f6009841d0032119c20d805d014600f404684ed0b82172c2e28e1d01ea01ac03284cb0eb2148c2758eeb01e6040406b8917117602f404b8129007e04c46ce809d00f504c6051808d09da00f42e085cb0b8a03d4035806509960174291810101ae245c45d84671dd6006405e8097025204c423c8fd28263028c046803d0b82171407a806b00ca119c7758019017a025c276805d0a46040406b890f0e96107420d84eb01e604c46a58e87036e24f44d18f7706c20b0416288908263028c04684ed007a17042e585c501ea01ac03284cb00ba148c08080d7122e22ec2338eeb003202f404b8479025100fe20d8c1d087e3ed4792803f1d0104a67df8f271f82114401f8e82817b023401e85cb017a046e02d80a4817b017404684ed014603d4035803d00ca148c08080d7122e22ec05e845081af2e9c3b28361129902f602e80a3011a13b401e85cb1c3a03d403580650eb2148c20e841b0b8213ac07981010252027477585c50026008c05e895b129a24f43928ba7121e244487588e301ae25240f38939023603b4098846d15b6090c15182b08263008c0098472823724f40f38939035a2e4c0d240d78ff61fc45d7895f12c20e743bc83eb0f361b2c3e340bd80ba028c04684ed007a172c70e80f500d601943ac8523083a106c2e084eb01e60404094809d1dd617141b087651232205408d80b9017a26c40f281e912fe309c52240bd8172028c07a806b011a00f403285c11dd6171405e80bf01ae269c4b240d7807a02342e585c5083a106c2e080a301ea01ac03284eb02520404276805d1c3a1d6429180f3013a035c0f4897711b2284a06bc341184e242c4b7409d88363c94793809d087e29fc4ad8b5101ad04a601e808d014603d403580650a46172c00980191bbd040620e841b007a02342e080a301ea01ac03284eb1dd6148c3ac8e1d0b8a172c02e80130032270c6ef895d158e0d0404e81e503d2264c52b80f99212309a04ec46f083a3c9c7978f190db21b4c7988f33162e1a9c18e90c280d70c3c04e8ac680cb00f404685cb014a334c04680f500ba15140398d09026604f40328745049a0c8a032c41b083e01ac07a8cd3011a01742a280730d06408401e85cb01f2119c03240f981f20e7420d841f00d603d4669808d00ba15140398683204200f43f887e30eaa38742e083ff233a0a0c3ee87770202239c49a812913ce27a47698e9c825318b464e8a5481f3106c20f806b01ea334c046805d0a8a01cc34190211a1204cc02d803d0fe21f8c2e285cb09da34744688723030225a44cb8993131e37ac13e406b811a03d402e854501f201cc0358d33171a356a035c08d01ea01742a280f9026604f4039806b1c3a00f42e285cb0146107c0128013083a106c58b87a9161604a4206868504a63edc7628e9f1dda3e7c7a58183060a1732094cb0b0ff611b4011873d0af626643e0862f04560f540af816b165d03e607c808c80d7023403580f9850200f2035c0f5100e023402e85451c3a028c009801900e603e43178d330d0601ac30e8d35114d01ae03581099b263f1a035c0f5100e0234094806b007a17142e585ed073a04045c586d3158e288c5658ac90ef211ec74e4101811a00f42e28cd881f3106c74f8eed1dee05c47e18fb703061b4c7bd40f5811a387401e80a308de11b400980190046106c3a987690ede1dcc29d85210fd21fd43e282571d3e3bb43c7807b02e204bc12e8e5707ea41f2046c08d161d03063d38d94813b107c20d862f061e18ec32a8abf211627a2046c0a300ba107420d808d013a04dc0608a810a2a2532060c5090a16257204ec09d0a1213c4548409d950213f453a408d807a028c02e846f083620043f487f5011a02740608a83148a2a1453a83e10ef203d43348e9f0cba276431786a714f60bac7828fb90876107c20d8bad0dc2251c4fc40f5950a11bc233841b0d7e431453e40c189e22a4c23780f10362030432e86a715161a6c1bf40c1952a11bc23386bf151a1aac07a409d94fe13c4547408d807a1fd43f480a300ba11bc009841d0032119c20d8137058603c403d81b10cd219cc59886bf06fe3b4c287850b14fd00f6051805d013a030401e850702921f7c777403d8182119c04e80a3026211b46a48fbd162e0dfc01e899d0fbe1e9c77785991f923f2c2d485e5153d00f604e8fbd0182028c078841b007a017420e808d01f229fc54f8725174e243c48882e1215e04045479111026e3bbc64d80f312b61f941b08bb90ec5040624c8317095a26fc2da85631e5207fc4c740f9814602747de80c10262352458b85e506fd030604e80a301e20174236857901f2030440781a70a0e3ef47e48495177629dc1078725174e24448578101150e126408484b08203027402e80c10a0e3ef440280a301f2107420d84e30fa203d43698f748183027405180f103621d9c06040f1883603c2060c75300ba028c04e80f902620b0c2378013083a006420d87c501821f343e584e31da60dfc35388fd00f6304432e81010293052428184f714e9052654384f114ed040620d8fbd1f6212540a48a8681f311b42bc8a7f153e2b2428181948183119c051809d02621d4c3e2846f08da202c3c7836f0eea030407c80f505f2) (ReplayFast.packedGroup 6 0x36e1e38bc68157026c17d8603185a023c3db8b17066e356c5e686e90be60c7c340409b985a04b404d80db02021edc3518e1d162e02ac68a40db807a004c01185750a7203b2055c20f1e21026e616808f027e0404616808f025a00f4237841f0026008c353809b1aae356c06d807501da1d0c09b85fd01561f144078805055e3dec5a28f610f961f341078f9f1fc63f6c7978be11e022f2c72840db8836117c01e409b88de1a9c01e8013004617c40a9809b01da14e440783cd0ca2083204dc46f0d4e17c420e80db026e203c402809b041e0f343aa90c30ca20cbc20c4137826e00f204dc46f0d4e00f433a85f30be2107c012841d0836203c402820f079a2ebc83d87cd0136334415884e7054e13e40488fcb1e8e3dd46d7826f0b0d054e23786a7007a004c011841b08b201d4076885906ea203c0ce81a1175e139c27c8b0e829311f471b412d985a023c096813f8dd2334a096c12d027b36246f3412d985a023c0808beb007a11bc236841f083a04b43538131101e201410783cd184e1d541f9857908321d0c1978333098a1f1483d8cd1056602ac7bd8f611f3e3f8c16e82bf13e6282c1d389ee826300f409881378a562162098c211007a14e40988a27144a250c50b8edd119e143448890af11c604dc2af87990dee12b209bc1ad184e06941ce83c11426051c5c28a10826308440988a8115061c9c5e0891111c604dc0d68c27034a0e741e08a45028e2e1451841378abe1e8c3cc83ad0ef229143f88a84826300f429c846d083a106c39980bf12be25745e08911215e238c098855f23b215b43cc84e30dee2e7c2564131842200f429c81ad184e06941ce83c11292051c5c28944825b04041ea8101185a1edc3d787b508da107c20e8023035a06ac10781ff101a41ec0b0410197d6046408081c3011f023c350808f0c5e00f4601812980ee442208cc03d0026008c49780ee82032fac301846f083a334c08c8cf519ee3b1c58b86e90d4e17c475e81290202131a094ccf519ee2c5c236857f1b7504665f580f5038504060ee803d083e10745ea84c50e86272a07ac46f083a1ba407a80f901fa131c26291510f6a17140f640fd88de1cfc3a186a681f3215c64640f58dd2107407a87a50f6a1ebc263803d00ea14e420d8e1d08ba31cc3e28527101a0d2419b8261027d03d601e80750a721ba40dc40f3899a03c64ed82eb148d035e236857901f102f600982348147107439f89df0981027623d8f72811f180c01e8c49149a19ec319403f883e107483d83b7100d00f601e808f007e035c3ff87fd017900fe01e841f083602748358269007e18bc051408f807a107c20d809d20d609a401f862f011e028e3f380a2811f00f404e841b011e00fc21e8f711a7a18bc078841f20d609a470e86c708de11b423380d70fe61da43e2878f06f203cc37586c505760a8c1778bdb1eb903ce079803d01ae1fcc237846d1c3a106c047803f087a34f407887690f8a1e3c3ff862f04ae0274372817101ea0efc3cb40f588de00f4372841b1ee201cc20f906b04d200fc236801308ce008c07a8f4301fa3e5415683c1025a38cc7ae8e1f01ce061c81e40fd8c5e3bcc31a8ac1143e0eb467840f588363dc413f82af055633b47ca8f5d1de60afc31a8a0481e700f4337809c81af027401e8269007e18bc20f841b20d6028e3378ece813b023c01f862f007a004c00c841b0146035c12b80f1081a10f4223807b20ea04e42bd80f30d6e0272079c0d7007e03cc32b8643157d03ce4f4863f13c9027620d8f25007a00fc06b840d1ee23aec317846d083e372c41c86a90dca278482e81cf013a3eca06bc03f0c5e00f420d89d714de190c1af864d14ce29946e586b7107227dc53986a90dca0fa457689e114e228543bc91f512622ea485184ed1785028e01e87ff0fce1ff405180bd823203f2051c03d0ffa1f9c3f98753011e00fc3178e1d08de11b4009801908ce106c12b80f1087a01ec3b49075027214d473a87c5039e16643c78fb31f6a2eec1f681530349023e01f862f007a3874237846d0026006420d8d411ee602f404786b701461fcc3ff87fd0232095c078807b0ed241d429a87c5039e1e3c7df8bbb0782404a051c03f0c5e00f404786b71b9602f405186990dd61aa47b9841b1f5e11b420f80130032035c12b80f10882103403d907515da278482e81391d7a073c7938fbf013b05f404e89e9139e27b44f589cd17861de448790eb23f9027632b89931412309c04e40d7807e18bc01e808f0d6e372c05e80a30d323dcc4eb8a6f13ee19341728a6514862bb4401825a811f02f401f80d7011e299c4eb864114dd023e0518699083e00fc31780bd01ae307c82e85fb15da350470e846d0026006420d825701e201ec83a81cf027204f475e8fbf1e4e05f40b481a5202602840478b9281af02f401f862f007a028c7b9841b08da004c00c87f30ffe1f9c3fe811904ae03c403d8535039e11fa05ec03f0c5e00f405186990dd63dcc6a08e1d0d8e11bc236841f08ce106c134906b0cde3b3c3f987ff0fce1ff408c86c501e20aec3b482ef0f8a21fc3c7904d06f20a8c14d8f5e8147350420d8faf007e18bc01e8e1d083e070c37286a1162e3f1c313860914ce2aac5608257081a193c39487ff0fce1ff44f28a511a522a6c039895906b207d41cd839d075a1e5c50f409d85ca)) (q (ReplayFast.packedGroup 6 0x32e46ab807716d901c601f8753007a11947e68d4500ee2db439b87c4803300fc3a9803d083e004c00f80190046106c74f8b410c4e0cec3e587c50ed2116a01fc03d08de106c61680710176387401f8757015614e406d86a7100e2dbc32f8e550f96117c22d87c51b8e016c276852b0e3e3b0c57a80f101ea2574512888d150103d601f875708de30b405d80db0d4e01c4403841b007a2dbc3e58dc7015614e432f845b0a56117c02d8e551c3a1f1438f8ec315ea315c2768e7b0c561d8448d909501ea194c4e68e9305d103d648b8903121e03c43a8803f0eae11bc61680bb01b61a9c0388807083600f45b787cb1b8e02ac29c865f08b614ac22f805b1caa38743e2871f1d862bd462b85cb0fa21aa491082550d323f6c7db8d551e5e1b7c2698403112103c601e80ab017601c406d88071caa106c01f846f185a1a9c32f845b0a5638743ab8b6f0f961f1438f853908be016c6e38c5709da488412a862b13b62a44078811e81b700fc616841f08361b943748626815700fc05d8071185a203c40486e90d6d00fe05d8071185a00fc01e841b157e2b04528872106b602ac4078a9b1e121ba4276845f0ec2016c03a891912b220540fa9201023a26ec6068a8c815700fc55f807114a202ec5608721185a00f420d853912b202ac78486e90a56171428f845f14fa2a3402d84451736262c05c80bf11b2287a055c03f007a14e44ac8abf00e229441ad80bb15821c84616869908de1a9c74c88071caa2a3428087611222238c0558dc70eee1e2c758879a815700fc55f807114a20d6c05d8ac10e4200f429c8959100e395454685010ec22444857846f185a1a9c20d8a1f015612cc22d852b14f902ee61687b51c3a2c5c6a084791a9d01c6616807101761d5c06d40bb80e21f9401f8ac3185a1edc3fd80bb01b7387458b40bb88da119c3ac8e6d1e22354c103820080e330b401e846f00e21fbc35380db015602ec07a81291ded03d6038846f185a1fbc35380db01560fcc3f88755007a11b420f8013003e0064011841b0c4e2d043e5834506760ccc3e280fd0af203745dd81191d82062407c40bb80e211bc61687ef0d4e036c05583f30fe21d54236841f0836355c05d86270f961f1407e85791faa2eec06ec20f079a083406b40bb985a01c43f780db07e61fc401f841f083a2b0450f80bb073a0ec41d38b71131628e4107907b01fa035a05dc03f157e30b403887ef01b6287c5e0891111c622241aa8ac10e421fc454d846f0d4e02ac34c8b591f3e0c2c53e83cd017207b2055cc2d0d3200fc01e841f083a18bc2f8865f20f62afc5608a1f14721dec1d38e9c80e330b401e841b00e214e403a88050dd2117a038cc2d0d3211bc05580b900e218bc37486a7100a036c09880f480e330b420f841b00e2189c3728e9e80e301c401e841b08b613b405580b9185a1a6401f8abf15822b0c4ac8a1f0e421de477180bb1222262c471820f0f361e641ce855f035901c601e841b08b613b46168699007e107c1b180db0dca200c3138abf15822b0c4ac8a9b0e421de4771890f122243ac47180710f3626ec1ce83f1040e1062055cc2d007e107c20d80ab01b61b9437488030a26189c06e8abf1582256453e8a9b0e423b8c859830681b70d8c06d40ab985a00f42378013083a008c05580dd0dd21a9c40280fd0a5604dc70040dd985a00fc01e841f0836117c22d805b0a56146440286e50c4e2afc560895919be2a32055cc2d007e00f4237841f0026008c20d80ed01561a9c33d86e50dd2189c7628a4d13c902ae756803f007a037405584590cbe3afc55f89590a1a29f206ecc2d007e00f420d845f1b2e17cc33a865f1d5609bc4f240ab9d8a00f403b80ab10063a7c77b40ab985a00fc01e846d083620142bc86e501ba3b0475e8b6f1d4a16d454d409b81f22eec760408f854e0ada043c415101d018e077853301cd00fe616808f027e023c055809b08de107c20e86a70e8a04046e38777007e2f1c1b1880720f6021c5648a5514760e8c0314087807e470c043809b08de02ac353824d0202371c01f8bc706c6201c3e687cb083e1d1420e907b101e0c942368023025a08440a98bcb02c22c94048815f02cb3f642408e4082bf180c3568e6913e60e8c4fa41538156026c01f8bc706c6203c20f846f0d4e1d1420e880720f6021c0968211049a04046e387cd007a0c9405c836706620cd42fe8675011e076c01e80ab101e201c72a80a500b6054c0af8d2314b1057e055816b0746257c47381e91e3104b64bb89730746265a043c09b08de02ac353824d0202371c01f8bc706c6201c3e687cb083e1d1420e907b007a203c2d2836706620ccc19287770bfa19d4047843908da004c011841b02c6057c074852b1e0e11742af896300b6236c0b482e3010e32bc60980f38da6386201fc09b08de02ac353824d0202371c3bb803d0e8a107c2fe8675011e0bec236801300460e7401f83c7079e3bfc3c7880f1caa1f2c3e68539025a018c07980e902c903ce047812d007a026c236841b0a563c1c22e855f12c6016c05080871efe3eec7e880f31fbd018e0558beb158e2b240318a54810f02ac0b4809102a6021c0f38f190da63c9a0b5c0ab0c06290419489d082d31ab40558603139a39a419489f482a702ac30189c7135a0ca44cf412d81562fac4c9897700c6265a080c3371d32) (ReplayFast.packedGroup 6 0x1d4c00c803d0ce213b405e80f700261f143bb86670cee18bc0118a8f15262a1c5458a8d0b4e1a6c2e887990bc6228c493401389da0094009841b05f634ec62a8d511a42133404740f789da03c605e803f0ea623c470740bd807e1d4c20e841b09c6396c77740bb803213b444f803c804b00fc01e841b08c1007e011803f0ea600f423780250026106c33887670d4e094c3e288f1003e3d347a18f49099a01e65478a930d362a2a00fc03f0ea61d9c3e288f1002600f4338846f00461a9c276846d083a007c233808f00f213142608add0469023e50c8a8b045a276a03cc46f00461a9c20d80711dea0f147dc4071953213bc53d402389da00fc01e846f08ce1f7c3f987f500d63bbc01186670d7e01c419c833b1ac2354409783ed01220b8a038c03f007a13b43fa87df1dde1d4c20d80a31d1a3b62011c4ed007e1fd43ef8eef0e6a1d4c04687751db20cbc0514019807e01e400c87df0fee1fcc0558a5b14aa293c0608e9f1dda294435586311fc5006603c803f0ea600f423780190ce219dc3b787670cce1a9c6a28fcf0f8a02ec7e880f114aa20043f580db00d63bbc5658f351f95006603c803f007a11b40098023011a023c00c880106de1fac74f80710a6215e45a780ed166a026a038c03f0eea1c04038401980f2023c01e8a55017a11947e6801900ee328c52840bd80f22964047803f0ea600f4236841f083a106c29885370ed214942bc8a451496202c52384990ac241ec3a884ad1f6635346a58fd5145a23343e2877b10320acc303862714a1023e01f803d08da119c20d8e0d0ffe1f9c22d8a4b14b214c42928579148a3c7c2cc85611fa5023601f803d0a7a01d42324079811a0d341ab8359069e023c03c803f007a11bc338867d0cee1dbc35389e31de23f3a03cc03f007a01e449f89cf0a7a2bea03cc03f007a11bc233867b0cd201dc03c867319f2143c4ad86a70d823f847f286d11ef9023e01f803d0e6a03043ba853d127e0c7c4a1408d807e00f404687df0fe602ac0608e9f1dda023c6ab80f91ac1023e04680c1007e0bf43a9803d08de107c012841d162e1ea407e8525017a01dc67c808e817b00fc3ef846d0fea119c2cc87f31dda3a7c055841b16da35647db8d551fc23f8c7ed8f7b017a1b3407b40fd883a00fc3a9841f0f522c5c06080ab0e6a0bf4012801315f62c347cc825307560e82060c03f0ea61dbc6a28b17133a03047e740f996da04bc03b8cf8815700fc39a803d0d4a2a22046c03f0ea600f4237846d011a0bec39d87c5015619dc70687e715f61e3c298853d0a4a15e407e81c308da119c2cc846f05f600fc3a9873b0f8a1e3c1b4801300460efc447907901d20aac1c980f881fb00fc3f3846d007a3834233867715f614942cc853d0a620bec3a9873b0f8a0da400980230d320efc447907901d2075c1c8831503fe03e61f68b808157023417d803f0ea61cec3e2803d08de11b420d80ab0ce21dbc33386a71f62350c6a38fcf01763f4407880f91f961f34097878f05460efc15b40f9883a106c2c184e301ef0bec01f87530e761f143bb8abd1bea2a3c308860f09a2465a078c6cd1ee9036e54f8aa50d362a62055c2fb007e1d4c39d87c50eee100401e846d083e107420d8afb0a6214dc2928579101623c4159907b0c4e02743a880ab1f6e35547f18fd51fb6134426980db153628d4308860f0df9036e2d48fc2815700f401f85310a6e149404e8751083e106c313846d0af202ac7ec8fbb1abe3f7c26884d301b616a47e340db953628d430686070df902ae01e803f0a6214dc292809d0ea2107c20d862708da15e429e80ab0c1218143058d391f6a3ecc06d8a3512a629dc1ed80f718dd036e20d85a91f5d02ae2368579007e2b0455e8a9b14fa28e4364856107463f5c6be8f9a813b107c20d862708da15e45498a75150e2a342b08fb31faa18247ec408d81f202ac07c803f007a106c06d867b14c6116c02d8525013a02344ed40db81f2100401f803d01b619cc39b8a891afa03c429885370a7a03d206dc03d193211bc3538019007e00f406d8b6d151614947e640f9807e00f42378025002619c433e86770ede1a9c1298fcf1e8e241c77a89e305d63dd2055c03d0836424405540f5883e1074405907b0136008c00980ed08da15e467440ab899600fc01e80250026106c055867b08b614c404e866d04a6023456289ce813b00f401f8e0d14c601d420d845b0a62026c237846d0fce38743a987690f8a0f043c7409b8046004c076846d0af2026a046c03d007e106c22d853114c601d4706867b083e0094009808d0cda03d412986630c4e250437282e5013a070a07ac03d007e14c453180750cf60094009866d04a60d4c31b8ac1143e0eb4659408d807a00fc20d845b0a6211b404640ab8996100401f803d08de107c20e8019015635f43538673191e1cdc11580f10a6214dc29e880b20f603d407e82eb01f23dea07ec95b1446223453f40f9880218f41758ac1177a3d9a07ac93f176e273c18689d881e310047cc8f751d260bac77e40ab803200fc01e80ab0e022a240788fcd161a2db2078c019015602ec01e803f0e022a240098023083614c429e80ed06a6036c03b8db71b6a36e46d58d970a1e3c1430480bf143d036e012801304a62db47f08ef51e9502ee23784671cc102ae01f8753007a01c43b48a890f8a)))) (q (q (q (ReplayFast.packedGroup 6 0x3054461904d15ce38520c1ce371bc238fc0c18e3c83731a1c8a841b18dc61ed42e28c25036106de6d181b5937a47620d8cda321fa17ac4de87cb1a0a47620d3c7b50b8a060c3b786e9184a124440781a5100a0fcc6488130834b1ed46128da283372b9c43c8496832b10145f2418f8b6221320c4c54b091a03d20c3c7bb1241060e2dd87b50ada1ba43b78c25100a12d463f8da2830306bc57b403f806a00fa0bec43b182900fe0bd803e82e3003c8da416b891601a482980f482d31efc3534013802608f20b2c0131739057e00986968217004c085415780263a9a0a9c013085d05460099182827f004c6cf4137802637fa098c0131b9904be0098240825b004c12841298026459208fc0130ad5047600989a48233004c3c041018026477207ec013236103e6009904481ef004c49240f5802611da078c0132015009e009802681bb004c3438047091e3a9c16a8cdd02ae224c13186e50d81036e0228ad281af1164765409d80261b8c3438ea7013a11a438186170bb208a415840cd857a0302063c43b0b5a3a2c8b340c186fa06ec8bb8833109e413414f8150817b1a1c3728e5e817732ec1be8d8281571ba48a840a389461c62027c1d3009d02760098687091e01f459487aa81371e948a9408f857e09bc437408d8d7a39e203cc68d054d01c61e88bcc80d71d1c84b405d893e12848bd8cac80971d0c885403f860a2fe4119403d819a000406340259a5a1efc5f34023887e399a00fc44b0cb5006602582668027106c01e803f002619dc3f9845b0a6219b402e401380261c7c01f803d00321a64544806b003e008c0608e9f1dda00945578abb15561aac7f186d719250096035801f004603047768019002617746ab8fe3004a1b347bd401f80d6004c38f803d007e006434c8a8908de11b420e846700ba102c29883dd098a13040388ac9156e2b4400f85e10bba0da448e80e3172228dc287899710021afc5608ed114b209641f081ef04f101c6009871f007a00fc00c869915120174035875308de11b423387290e5a1e545578abb143a0bec1b487c5146e1e3c35f8aab077e1aac7d1406b80261c7c01e803f00321a64544846d083a1fac3f487df00ba1fe426284c11722007c394872d14390176009805d156e1cbc541405d80261cac03c401f80262adc3988a268033004c38f803f0ea600f400c801f00d61fac3f480710a6214f4292805d11e21f1417d8d5d174603d202ec03f00e201ac3f48019003e11bc7ee805d0d4d01c601f806b0fd21fac00c801f00261c7c3a9803d08de01c46a88fdd0f8a1a9c5d187cb0ce22cac7ce8fdf1fb63bf43688f7880e3004c38f80f080d7006400f80130e3e00fc3a9803d083a106c038806b1c3a116c3e286710dde3f3c7ee85bd09823f5c2548a8300f31ca453d406b80e2006400f80130e3e00fc01e846f101601ac1b78fdd17421dd2038c019003e004c38f803f007a11b423385310a6e14f42928579101616647e986511776083c06b401f807e1d4c01e846d08ce1f7c3fa801f0a4a16646a88b171fb9007e011803f0fea1f7c0358fca803300fc01e846f08ce007c00c87df14563bb200cc01f00261c7c01f8753007a11bc03886a71aba00643e28537056501c6009871f007e1d4c01e846f08ce106c3388b8f0fd21f2c02e8bd70f89007e01f8753007a11bc20d801f1fca358458b86a70ce2116c29b805c8033106c7dc8583002610742718fcf099a0064549405d807e02ac009871f007a2a243388d7d011a14c43b98bc700b9007e009871f007e1d4c01e841b1c3a1f1400f8025155e19c4544845b0f4a14c4564872b14fd0096009803f0ea600f4394872f159229fc29880a2803f004c38f803f0ea638743e28583007a106c00f802509da133422d8fb90ce21bba012c03d007e298c03a80130e3e11bc20d8079004a2e8c353867117fa116c12685310a6e017604d80f50ca20372012c03f1f9e3f143b78070803f00fc01e841b003e01e402e867108b614c429b802480f3387401f8753162e03047e280718d9e3f8202ec03f007a11bc3538fcf0a6214dc3b780258a4a027200fc013007e00f420e841b09da008c271845b152619c400cc7291515004e01f803d08de1074233841b003213b401180130ffa1fa422d86710cce1a9c35f80250b06138c00f8fb91fca13345478a8d0d562a5200fc0250836006400f84cd11c9009601f80130ffa11bc3f48467007a106c00c84ed08b6199c35f87670ce2200429c8023083a0094287805d1c4a13042de85c91fbe3f0479686cb14aa07bc4c7405d80ba006401f80130ffa00f420d84ed08b619c40118539004a143c27a8c0e804b00fc00987fd08de00f420d801909da116c01186710d4e009202ec03f00261ff4237803d08360064276845b004619c4353801f004b3f747e285bd1155007e01f80130ffa11bc3f48467007a106c00c84ed08b6199c35f876700461d4c236841d003e165427191111ed20cf41a287c50f1e33b40978164803f00fc01e841b003213b4009845b0ce21ff40118078802700642768025004600fc01e846f017619c433b87670d4e02f407b8013003e01747ee80790046036c276841d09f613bc287891d1e0a01c202ec46f007e00f405d86770032008c33886a708da106c04784cd1f72036c27d85a70b5e143c7d9805d1e49023e01f80bb0ece) (ReplayFast.packedGroup 6 0x209a011c47d0046021486b8040804711ec0c080bd0082008c71f8e411c76386436980f3020a38dc063817d0556001c4618e15209a4102082c0230be6073a079c0bd1c82010470c86d30b62008c0798e3d092e232447f8c4d0209060623d8dd50302370c2c180bd0abe01040f180231c7e39044e08e371c32085c21d86d3092e23244428c770381063e25f82cc8303370c6f08dd50b76152c03e8e3f091a061c73680f522e212d42b640bd9b8201040f180bd020f021405040bd817a01040f180a10046370c6f08e3d199e457205ec0231b86060402081e3017a041c71d8e191bee0aac70a818f03830abc714410780fe15440cb893b0162055c71781df020e004c0814181845a01046e1843d017a38ec6ea81570aa2379c0ee8df6817b078c2a581570141010670c847b1c7e060421d81c11b8601046d481f3017906066f08e371b52370c2e38ccf03820104011819b05560abc8ac8e151c52064c0c041c188f607020f2c07d026e38ea0e0cdc31c7e37840208dd502ae153c2a68023199e06e638c819b8dca06e207dc7b5187501066e08e411b52010407d8dc3004617cc6f08dd50556066c21d81cd1c6d066e0228e191c2a0b2436990491c8620d42d28601116a1f0c21384cb0b0a38ec556859d1c5207040c0c5771bed03ee02080fa820b0aac70a40fb9c7a386421e8ae91ba903ce21e8e3c808339046e184211b52066c020843f00b603ec0c0845d01e6157c2108e3b042e2ab409f8695020a38a472c8df70dd231b20c0c43f03ca03cc0c041e5918222cc09a8e3681f7370c0cd8de1004617cc0e6400f801e03ea0b4c68b02d1066e020819b19a5076e0ce89628337390401182ab1c2a10a470c4181892e16b471b404183de36a2011c47d1c2211ec23e8e3f0082016c011862f05220604139847d087a108422f81db1c310606011804110ee364a020c479008102f605e8e3a81b7123c17782bb0302407a020c47d1b0e30a423e819b03ca38e423e8023045a011423e8023018e081470c804104e2036a102c47d004638647318e4083cb079401186db170d07960cd8c29040a008c022847d087a386413880db041a36a40f280411c71083623e8e191c72008c13880db08fa0834020ce3b00823852106c02304e211f471b820d01b63852106c02308fa171c37287b5037200a41568c3b0afa176c7148de702c6064c0568df705422182102c023033611f421e8e4115d238620cdcc29033611f4011822d08fa008c21e820d1b5216dc24b88c1112e0684102868700fa38e408081571c76154461f8df6840b11f470c8023087a16dc24b88c3209a008c23e8e41040a2b9c10b41a188fa37520cdcc2908fa008c0cd81a1045b1b6c70c41a188fa008c21e820d1b52375470c82711c6e055c03e86871c7204042a88e3b1bee16c40ee84971bce232425d88850c4638a43df81a10b8a1602114c8111c29066e23e802303361b3c36d8e26833730a423e8023041a36a47208dd51c3218244c4819b042f38e470a813f1c75066e011827108fa10f42c185b1092e2324442862303b2066a106c47d01323752102c43d0b5a3a2c6bd4105955a064c08241d18976156c0e84201808e33720fac0a902de032a0d3c54f01e9054681c907c8083020409b4023970e11f4011403f8f4a201a011c151007e38446e18e411c7a1b4c0118e3708f638fc0d3804103df02646c34041887601040f780c70996265471d41a788761b4c2108dd5138a412c1638e43106e1694442860105e21f0c3da86e90802202a011ce4108f638fc0118d870132390466584211baa412c419904d15ce385404081a68047171c369826f0046208c442876f0f6a1ba48b4880e83df008c89d921082a311f471e81511b863754665806b1b81054623e8e3d08fa07bc0f3803f1c6e386423d8e3f03e638ec09b8aad02a202047148df70aee38520f9c43b116e37dc0f8c5510326258a0f7c47d03ce332c23d81b11c7d07b62e387bf033e456c35341eb810a027a0f4c687125101e610e807883cf11f46e141e5a30e16c471841059c9616fc0e09207020a0fe42ce40b5816a05820eec5b10f1a09ac24b41db8db61b9460241d78f6a30943de41d192aa0f2c78b8c8a836b17ec5f84183996a3fc2064c48b019105a62aa80f481af12340e840c98aaa1a4407a409d8006032201fcdc3007e11ec6f080a11c7a38fc035c48f0d0e1b8c0ab8069013a26f40b4403f88f638fc720803f1b52384470c82c720961b4c4198837209a2214573910f03b2385201fcdc31b5238440c1803f1c7e390470c843b0da63054465885f1182225c45988c9110a16dc71d819b099a30fc2128df70aa20ab47148195221e379c35881970b2243b201fcda91b86060c7088e3f1b8639046d48e190da600fc21f8e371c7a38ec6c385b101ae06d425d8de70b8a1dbc3da86e9101e0ab40358e29060a317a0dbc6e9036d074e60588830c45035e3698e1515ce0afc4c488710c0621f417782690dd2035a01fcdc31c3236a40e98e411c6e38f401f85b11c7500fe3698de1092e230c462883b10c6413440f8ae70046075c25d8de71c2a07342ed803f03b30ab471441d79b0e11643748c8283a738dc71e84a71b8606d66f08ccf036a073e6e18de10399066e3698e3b1c2a16c40cd41cd8b8a1ba40d241839c22060c6ea8e3f027e386421d8e410da6)) (q (ReplayFast.packedGroup 6 0x315412980210442039c61e918c80c7002c12980211a32018c0ee842b1f8501262438687003e00ec1128de1009205140f981fb029f04ac5cc80210166094c03b812b01d60134343901b037e053c35341bf868206fa0fdc331067e0a4c00582d9013d07ce3438487009204860a28331067e0d0400f8121009a0b64050416d8e7e1a9a0a2c3ff07f61b0a090c03b0526002c12980211a32039c03181450a3a406a024c049003e3784243868700d200ec0d98b9901d6005401080af0166094c62181dd03ca048410d84870322172c2b7816c8243121c0ee812083cb01a420b89a903c340ac5fb41219bc2121c3438069003e089404f8207041202448d9880f0e7e420a086cb6916ca2d745b38bdd16b5012600f8de1090e1a1c034803b009202940268c43020702bc45c812102060432024cde1090e1a1c034801f0076094c0108221007607940f0804883cb040c1a581e1987a029206ecd2701ba3932072c07f01c906ce65581b282b72bc40ad41dd9c8a2dec0b641cf92ce26320d9c057205906463e885c3101905b62328432829f1cfc5a34123829e048c3298cda82472ecc3248baa820300ec1de804986960a9445c8433021a0124091846481e709dc3d090a081b72ac4152901a80c7018c232408987f22d841ca406b934216a4619402980a631d470d401f803e3d1400f80891f5e007c71a802901b633ac04f861b090e01f4029806b109204dc1f240e595e245ea014c01f1c6a036c04f801f01e62e5477d8d3f1a8200a43df80db00fa055c09b854d020205b40b38ebd1e4e30ec23286930276415c7108319097e0392080c01f01e600a406d8dad1f86040441788690336176c69781dc805303cc24380db005202920bbc2bb228903ce5c5801f803e036c6cd401f8322079c6f080db03e611f40d980db03ce11f40bb80f31c7a0a442438e190db6007c3df86e5180a02942328cc3082a1fe200fce1903c22214464801f0b62073a0f0ce291c321b6c31181cf8052381a0d9c44b1c7905de0bb80db013d05de23e81e503cd052e26b84db037d036e10681fb03c2073c03e813702ee08146fd80db1df63f047b98f451f86059c0d9803304e2020c417882710d240dc0a58009224a066a106c0db1c6908160e780db01323c9a0fdc0db171507860f080db9afe11f40e7807d01b604dc6e140db832237ec71e8205039e07ec0c884791c7201f48bd8e3b0b6237dc2a78e19178a37ec6f080470db609c406d84550c42406c02b8d0509962f7c42a88e11bce22144a881330c460a3c1b280e51c51036e13886db1c7616c43438e37088e305446488c1110a225c37280da840b073c04c8e0683f7073c23e81771b8507be01b817c83db10140fd41e181123eba0e8c3330831073e05081b1090e073c0e880291c3a07b20e7c1b11bf601340e881e1039d07761568f5e839f06c40e781d1971611f46ea81b103ce37846fd81d103da11f40ee41ed833e121c2e384550c4210c43d641dd955a07720f0c7bf033e2ab45ca819b0dca172420a86f91016203c2fe8c110fa60e140f0821a83bb38dc71d8e111c7a38642d6844704e21b6c24b88c9110a26ac1568e1483a306c40f381cf890e00a6158802901ed06fe243843100ae1b942e589a901362b620b5c305030a05aa0d8c0891f5e06460448c5a826b064c09a41778aa2055a0b5cbb50195038601c812b1372064446a81bf01c104d62a891308203020c0198f4481bb05dc6fc40ad8f962012044c0231c6a05ac06e81f1039e0404056808881f305b40b98ea0815b008c15582af03d9022608080231d0605ac06e810101f2022405681f100463ef477d82051f8201140ee40ad804638746a080ad1d7a06743de40ad815a07c477d40ad95aa0d72044c10101ba073c0b5802303623a0c7e18089055a3d1401985c71f2e074475e8185010620bc4348135015906c60d8816a81f3040406e81cf02d6008c343848b155a03e408f81ed9f2e3a0c77d8f5f02e644e209ac5db0335040606e809902690376050813502d6037409681de81bb008c7938023084204d40b580dd03da04047de81ef040b11047e141ef82ae154401184cd0b5e466c77d41018d0e01f408080231f8107b670e806a81bb055c2a8868700fa040470e8f271e8a3f0477d806b0066059c0d9808306ba209c75e90372322029c06e41df82ae153c0cd86e50bde17dc59640dd9aee037209ac1cf014a008c6d681ed045612040ef80230d0e09bc0f78205052210842318fc304ae3ef478e89d51036040445981351f8108160f6822b0902077c70e81f380d6027a0f7c48103be06c407d81ee836338740d841ed804636b405281ed0902077c01186871f7a07cc7e18f1d103622cc09a8fc120e204020f9cf451a8238748ae809e83db12040ef802301f607b40f7c48103be008c7e18ebd1e3a2074414809f02ae15440b68aee83db1a1c3718e1d1e8a350475e81ed22ba3e5c1558e83030a44e47af416b8902077a064c0c902d5077e0118fbe83bb343c8ab41cf80463dca044c0231e8a3d7c019808883832d0c7af4181816602c42ae417d80fe02c4013408984e201148be82bd106620d443188b5237a02243238d7282cb1b044c382da829f2cf459c8645167d05060138105894602da06ec0dd056103ce6818140818f055c0b28552800300040a740bd833e104410d404199f6) (ReplayFast.packedGroup 6 0x89434386e51a2a1ebc3d287b3002600e4026809900d601dc6ed901b02962bc415588af01c501ae11284870d0e19641558af10e3a022405a4013835a084410786e51a2a07fc0d5801f044a1a1c04f82ab01c2343470e8ae2801f0364351800f01b2003400f8225090e1a1c3d787a5002600e4026828500ee09fc58588ad20360aac035818b1c46032405080d30fbe1fdc3fa86c321a6086a069c687090e1e9400f82ab0112013411586990d5203c40ba896d131a29a44bc8971126e2644423846b122e0e7c48189750dba1fec4c140c9850a121c034812d01c21c7426f902a80d7121c03f8ddb01d5004e06c8487001e003400f8225014a027c3098b2300a60aac475801300fa034c078401381d606f41808158801f0364351801f01b2003c32c80ed05560034243806b111e2c2c85683330662004c04c81911e2e0b6c10d87e32365004e00f800f009a036432c806b090e1a1c03487af044a1e9438e80a100fa1a1c00984a3028501ae00f800f0cb2121c343806901b21ebc11287a50e3a00e415580ed20d200340c5804d00f61154129801d0442050c064849f01ce1f7c3fb87f50eea1b0c19882db013202445c18b21052a01ac7e040ed8556089424380eb8d0e01a43d787a515e20224698400f813e029406c84870d0e003c3ef87f70d8602443fa821a801f121c343800d003e089403482ab01c223ac00780e78316048c669400f837a2efc0ac85590f060c0479c800e815f02bc1d28c4f07523172031c06308e9038e24383bd02c20fe404486c3071e0b6a070c487028a302206ec3f916c2418206cc6e523ad034e0828156817f02fc09240af97122dac1d38b5e80c72da45ad8b6707462d7202ac09f04063022010c1ff1c3a121c04f8053178a451435c82d11c3644f423240198eb22c72006c6e500190056529839f1441003600f8015090e1a1c00c804d028a0b644c3800d0076028409582110042038c121895100f62bec216874f161d008600a804d004201dc80d8055003e2dec00680d519a629a40784055802a013401080772036003434384870032051416c80a10422104c095801f067200ec0768055115e1f6c8fd4055809a406c00f8225029500860068015009a1a1c2438019028a0b6405082110662104c095801f130e00ec03d80ff146e305a00cc015009a007c00684870d0e01a401d822500320bec18d831101a6038c06c824305561a9c4a8807b11d62bec010809903fe01543128c211ca10156026848700d205942168150804300ec0d490ab014234ac688401980c6007c243868700d2005400c80990042132402a80af188639746cc40af80760aac129822105b607a2010c00d00320844107801f0076121c3438069002a026409582ab009a0894010827f050a01dc16d901b236602bc38d88af188629b426f80ce815f136c1a58de11ae2376c6e98b7b14d100860068019041e018c00f803b090e1a1c034801501320aac095804d18aa01ec129802104420b6c0b291b3085a05441bb87df0d4d018e0708019803e00ec1558015009a0034243868700d206a403f80b103de37641de80f3015e006201fc03f18c231c201fc03f075a0e9c634403f98a20e8c6294019835201fc6ec80b1009a121c3438069044a03f44a8887b0112006200ac4870d0e018c00a401982da344200ac01f007e0034243868700d2005418880d3054a007c04f807d0025005600f803f090e1a1c034803b014a06cc00a80dd06e6006407f40dd8d0e007c243803b007e003405280690366037407380d501d500561998221002a094a075c01f090e1a1c034809f041e01f40299145004e08dc029837705a244f4232815c81cf007c01d800d014a00fc243868700d206cc07680ff01661a1c243801506d6084440684870d0e01a400f8225019d00fe19d803e81c307fc00640dd801a07fc05240cf901e1f2c8a940af801a06a403f815522f500fe197829305fd00661b9800b03b90036243868700d2007c112800d05f60c6c00c8145181202bc05980cf0e3a1f6436183ef0142086c5a9803e815f007c00682fb090e1a1c03480af0032051418d822502b6090c4a88afb01c2079c06e40e182463942057c0190d0e121c031c1451812027a00cc01f001a0c4418d82fb090e1a1c034822500c6090c4a88019015e02cc1a5871d18f21f843eb88ae8033003417d801f0076121c34380690622018c121801902560a94155895101c2418404c81e315f60c6c07484c1168e127463c815122320b6c0e28207041245ec0ba8b0f01ce37f407585ad01bb03747cb40eb93fa29244ee8aa114662a7417383e311ad039e49b89910a02260200cc0a1003e003417d80630622121c343806901ce0084057834b05a2310c312801881cf01f400f800d06220bec243868700d20a940094063814a007c006831105f6027c024c4870d0e01a400f8049015e0d2c16886250d81012603e803b077a1684080401596460784149400d803e00ec1128049001a0ce400a814f001a1a1c2438120802b00ec243861300c5003600f84870d0e01a407380a502662c8c0f180491f2e00ec11286991c2e06cc6b2800d173203ac15580dd002a02cc0ee906103ca043439f81190e3904ce243868700d2007c01d8c5504a606cc64440e7807606fc13f82851ad2040c1a58e5d060204cc0734103809a00ec08141bf8076))) (q (q (ReplayFast.packedGroup 6 0x26455687b50b7e28042a58963033a3e5c03b8485023e002c75e8efb1ebe3714164803101432c4c4138e2a80ef3e5c77d8ebd0062002c7158827106201da04dc4e109ba186430f89a901361dc203bcfc700ee3eba043c55f003d00fe01f8e19010e00fc616800b0142378400f8ccf1c8238ec3de8163033a064c6f38df70152026444c8dd48143021c01f8c2d001633547278e5319ae007c3de8163033a064c6f48df9113a02646eb4087807e386401f8087185a002c0508e411c7638f404c8e37088e16b46ea865b058e230441891771bee07c400f40a19c6a00fe23e803e80af1b4c36d8fe2807f02646168f7300ae007c741803f1f820b1c2e487b51402309470e8efb0f7a058c47b40578016007c7e38e831f8217243da8a01184a334c05082ab1c3a3bec7af801d019a015a050c6d1058e3d1477d808d84e206ec0454087985a028470c81390b96002c04687b5010e03ec50080991c8238ec6f38dd5031a22746fb408d9b860232050cc2d08fa023671a8fc10b96007c3da80fb1402026475e8efb099e3a0a044c47d00d5021e2e58b05082a067c2a78d0b15c902060378df080ef3dcc8258e8280eb16bc605407385122be2037c80f07e62012035c0231c6501a6407808d1019018e0ca803111ea216a02ec5c90f72021a02bcb051f2d0156229812709b60b2a025c17102c101260e3901480430084573403f80163f1a010c8c70d69007e67581e71c690076238854f0a9a1c64353401b8b8a0692007c713001d00563ac804a801f1c24735400b801606c2006c47d01f1002e00f800b001a387437184870d0e186c4c38b3700d217cc86782250fc61f7c3f286bb019e0a1c5f784df0035003600586e30d0e2c5400f400b801a1ed470e800d003e002c0ef80a08017003c243800b009a006400f800d044a066c2fb90570027083c6f7400f801a1ed4007807d01420034372801f033609343438487003a2e54007808101ba17248e18a0f007e0054009805718f9004e04084931dcd003e243800b009a006400f800d0d0e050c2a7854d0371002e006800b20e204da005c0a50016004c19c834100421c140074021803e008402a4013801a007c02e800b06620ce41a08b950d0e008411285c700c61c143dd86a718762f3c05b801280173874006806b00162c8c024854d001f1394232813b013d002e035801f00ba00343438021090e01543dd86a708ca002c152800f013e3adc21a400b8e0a0cd418984e5001610ca02ac01f00aa0032035c00d0b8e017400f8b950d0e0084112848700c61eec25c86a718762f3c03582a5013e451400986b91c46006a035c76d06261d22031c01f00420156112805480bb003400f82250bee008470e805480430d0c0104055a0ae01260ab809e8043121c3438347178a01bc15582da803b0abc00f400d803e0abc006401384160082006c00d0d42012400f8013007200342fb84870d0e325c5b8801d06de1fac3ba86c308aa0b3c6ed805c803b007c0068055002601243438487192e2dc400e821900c6130c2fb909700d6062c107822b082e01cc13f8aa71c3a01744b6899112f225f449b87270a1202fa039c06300ea08fc35280ad00e501d626181cf132225f44c185051f9901ce243804d003200e46ed8027014645ea031c04d08aa152480d849b225d00760248055003e00340098baf003a0282024c0550026013400f8039001a17dc1128063111e0c841248d1d066a01ec22a84c3009206ac0c58073161e26444be850d126d01ce097810522f501ae01c85f7044a0122031c00d0d42015400f8013007200342fb822500c601240d5406380aa004c00f8039001a17dc11284870d0e0aac352804903160374031401d807217dc112823f0092007202ec487009a006401c807b203608ec0858c4280ab007c006824d001a1a8402a84870026013400c801f007200342fb82250d0e325c5b8806b041e0172035c0390206150c5cc89510602310a02ac055003e0934006405d809206a202ac055090e004c0268019003e00e400686870556091c11f86a50d4225440be80dd035208440be801f0bee202c40787cb0eea0cbc38c80b3004e11d47288a0f002a336402bc6db1b8901560068013090e013400c801f007217dc123823f12a2150c0958075014222b409d807d025a031c0a94049890e013400c807f1bb60392009c00d0d42004a00ec07d00a605040ab40138026121c3438069003e00342fb82251c3a03940d4820f0026007c112800d0bee121c34380691c3a03940d481ab0d4a093c11f809f042201f40298157018e009c0c087891015004e3438487003e089400685f700d2387407286a5049e08fc123809f00fa014c0ab80c7004e128c2ae87890026388c897901b08ca062c05285cb10162d2c2078fd31b663de413a82388027027c3438487001a055c00f823f00fa093c0298027094608942fb80691c3a0394063855d0f121f8407080a5049a091c02481b30306077420b8376801f015c06d400d801e003400f8225090e1a1c3728069002603643d787a52332015401c804d00e601d462a8253115a406c38e801d00b9015606c87a50f5e121c34386e500d2007c11280a5013e015470e8215040601f402990150e3a0b5c8e38c11101a050c35e849f086d004e5b88213125a0282007c00d001e06ac03f81ad042207fc10780d9003e) (ReplayFast.packedGroup 6 0x311c01281ef0162373c00f85511c5e01cc1138028804b009468d40b38166008a012cc2d003e039c2a88023052e00643da91d9004a244c2bc8afd2386026c2d28a9700c604f2073c023003e0064616856d01ce2a5c662816701e1039e0118019152e30b414b810901ce0312078c065207a0422062c2af238502160428cbc805b00b406240ed88e21a24345869d1a0d031608880c481d7061c8b8400f8e021c441c88eb90e02003a073cb8100522f84662408f80ca023c014400384ea039c0018df281cf0afc368827505de37cc44080071dd101e6176822f057601e2072c48301c7002c0e140e1832604d45008d6d23a5037666985df00c9036e5c084cd1b0101fe03f855101e903662a8807f01ee03d40c7802481a700cc04140cf89c623746ba40cd83ee0582042c085020d02ee1558028810b078c04280ba8193002c61640c782e60532060c5c90181003e38a800e818700c40b540c18dd2075a027c48d009d02fe1558244817741cc0118a97016b006402240b380322a5a056c2ad2385022e019808a81570fbc0e840a3889a327a04fc3450c52339204ec1130139005600a8dc4813700545e4408d802a394a044c0151c1101de00a8df880e700546a0406b802a37a2034c0151dc1019600a8f4480af00547094055802a3d4a022c0151b59010e242854b01e900be00a8fbe805300547af40239c6a005623e804308fa007c00a802f005201ac6148de11baa333c03e80231c6612240228b968053370c03b806500520054034802f185238ec70c86d3004638cc22b8489172e386c265860300aa385415f86b300ae23ec480803900e6237c443906317be02244898df680ab00bc6678c291bc21a3402a406580ee30a400a8069005e04fc70c8e150da60afc0118e3308ae386c30180570d66240444382af011100be23e802f0087026c614402f88fa079c0178e19008601a470380230da630a400a8e3d1c66132422a8e3b0276386c2d884cb09b6180c0468e15057e1acc02b88fb1202237c4438bdf011237dc3df855100c902362d880231c661224614808d01ee0ab470885511c5209c40e98df680d301ac6ea402f88fa00bc5c38077002a00643698e3d00d223244428089055e30a2046c2ab185102263698c291c520aac63b8e14805f2e1c03b801500321b4c6148e111c7a01a4138802f11923854442862303b101de00a80191c0d01ae00a8019020d00a60f185b7005101a64e0892b1c6d015e614800b1c2238544698e4080930c140fa404380320052017c271005d005623d8015011100be10f8df2802b00546cd40299f9616c47944015813e010c0148de11832002c6c9801500ae00bc0348049014901a62258cd280932e1c15f847d1c7a09d4625847d057e125c00f85a50f6a28041578df71c5233ec73240158016364c2f98057170e005401780a5001601a40248c6a80d301a4224814880d311f471b8e3b0b5a125c46488ff17f61ba43e184791c7202ac2e487b508e2004c40540498b96012202bc00b00d22e1a00acbc5014a005400f4043805230645c3800b1b2635fc369808f005f11f470a4029983207ac23e8dd500d6378405281e7055a122407b855100ee38ec5c38e3d04ea112c005805705560a4470887b50b9200bc23280291c6d00be71480530912333c61d8de7060a00bc17782bb202a45140e38043179d01ae0f5806a80ef028c00f406b9832079c0d0868d1bc22f14244805581ee26f4055404980aa0122034c6d31b2501960cc8dc880932f1430f86e90ede26a48a480690091005634a8015132900a62d68bfe802b152c246807d01ea1a240b4813f001632dc26e83fd22e245fc16e856d04ca1ce400a80290dd21a02022c4d702620732021c711225100860b780ba8033006470c8da70033026400c8065003e008400c85c9008a008c0358e331baa02b472086eb00860b1c15787b505be38547148a011bee03041be8e3b0a9612140e5906113e21a7c07a406b88fa011600f80190b92008471a8e83008a3f1c3758043058e0abc3da8f5f14023e5c77d8dc502e632ec5898875104e21440008e2a808b002c5f6404385561baa010c019008a01ac0468e11013233246668e1508421b1c0f18dd5057a02cc71e8dfb1c822b9c4c480212066411c114887310e209641f5804304d209b4432887d11220cb403b82f1114a23cc6f386151bca47c2059c21f1c6a09c423d8df30386026e0058e40811b026423e804500321b1c032808c80d701ac022809908fa3a0c0e08fae811b3a0c7e18f5f164e3d12022c099008901ae0358e34808b0064032804481170c140c280c2808b006400f809b008a022436386eb0b921ed40518a0108fa38446ea8e411bee38f471d82c70119011600f80191e8a026c7e38c2d0dd23a0c16386c71f8617243da8271140217540458efb008a2b540518fae815b002c614409b985e006203bc03702562be201fc031030a2baa00cc019170e01da00cc03f0b8601dc0568de10016026405f84c9090a006405a809b1c82015c6ea80b3058e38e4556854b0f6a047c71481cb1402385416f90611bee0df461a409b83ce01362a581da8033013424280190b86026a05fc077004638cc05ac47d00ed02ce2af84c31bce38dc25585b3194902b603b8c1908f601da04dc457172e026c45640779c6a2fb401f8077003d028e242811e80ef)) (q (ReplayFast.packedGroup 6 0xa44669806100160424332802280c306d40e1405f800e09ea004c0090109014e06b8084802f005c0424051827e0212027ce1b0109013609d8084804f009c094404b91da0212023c02701e9010e0238084807f071c042403d8126021201cc489010900d604a80848067014c042403180c23602016c0270fba1e1c0d3402780fa021200ac7170e061312003c085000e123400f8015004e047c15c4027802a001c15840158392007c00a8007033e1ee420a85cf155a2c1c0338a1b07ae328480a4007985a00540128027005a126c00f81c90b8632a40038e1d01d500b624d84c1009a41b2013c025002a009c0e485c3195203242468707185a00b400f8c87023e0cd41a0834518ca013a016cc2d0046061c6754027804a005426c801f004e00ec83688170e7e30b42a585c300fa010c009869f101d009e2e181c9091a005426c80c9003e3e0c3e6854b039640542708025093632a403e8ae1004e1c7425f8c2d023e2ab407082dd016e0ef2013cae1091a005426c801f0a96072c0e490150576138402980250b8632a404c807d0e06338483680d501a2155c90d8b072386011420b8023049600ac02040158392170c2cd801e802302ac6ee4009978a34f2003c07d031100160f180018046007c000804500563614003817915de20ac0888025094e20f4016803d0e9a331400480a7105a21744178813000a01942a880112386005414e80ef005100561bc80cc80230e240cc802922864722003c13d000e470c0028070800f346c6c2817f00020114015800500ca0094028882f105a221442e82450d3200dc013808b008200546754001819200140128d85006204f403280010906012a000c065017e470c0bf8d1b021200a400f84bb00222c3c78d88751026214442e882f000e020c0008cc48063361468d800500ca00e40648109004a129c0bc8031048a1a6401b82af2386101401f80830da220bc4158cd3102620f415585f3051200a47578299013a2c3a00ac085097624ec6798b0f035e440c5c0400580460014058822b1b0a00a468d8015027a008c0bc8032802b00a468d8005045600946c28023002a33140b3803381ca03c200ac0731c3a02144128b81090200bc5e584bb12760de458781af15ae16bc43a88df0906070c2c680d90912036a002c0051a3500461bc8bcb00290016002813d004a361400f91c3004605fc0198083105a21744139037105e2214202822b010a12ec25b84bf161e001c66280751702004401a81fd022e01142eb82bb221e010409f82011da6070a01ac54b010a12348e1802302fe16942cf87d101e2025c01440118046470c03a8b810a96021424680731c3a06bc063815f0051001e042893b19e606bc67e8b80800b470c6c284050456009425380731c3a021401a817b060a00140228047000e043c0898b0f0046020c417882b10d2228441e83b3018607d4065837904d209c466280a719a6116403d8011010e00bc2a884b509720584049809100fe33fc34780f10051001e8e1830502f600d401e883f105a020c0114005860a05ec01a826f0222001401e822f107e001c410805e800b04444338869107e208c6b580051d350096012802280e301945f5804b855e070a012c48301c600940844041873a00a466280150141009603880291a36120401782bf17d6070c0258d85004a011401585cf1d46470c0b18193010601046624071985a01e46628ceb009636140c98070811709bc155806480f3007c00581091a360094022808500f2334c33286d104ea36042448053055a012c6c28d1b004a01140158085238638ac417888500e205dc1774079809636140128045005601cc70e82ad238638ac415883d00e2067409e80a9055601940458115036e2c3a038c04b1d463612031c1730159012e0f180250149009e0e18037004e0bb201bc0e30212070c15f80ba804f101406240258192007c011803700e2058c68d80b301ce470c0138031010620bc4428405004a042466986d105e609c40744037848a01c40b18d1b0166039c8e18027004a021409f8037161e018c2d7827a806f0094155845900ca01c40b18d1b0166039c8e180270062020c416885d105e22844348885080a006405c81a30aa2009418283b30f6a0de466080790b4a09a40f681fd035e043c0254027803236140388027027a065c6624027810a011c03e80e7003201c40a381a3006e04748e18d1b080a03cc616802502c601cc0118b810556019401980d3105e209c4168869206e21748c8807515fe029c587810f004e06dc04d827119a503ce0128085027e30b2012c0250051039e01280e70045026e10e830304ed01c60118025005201c4077806480e301c407991c3027a0c1400f80f32386346c00c8d85080a01c404d813d0062020c41788a1076a1e44416885d0b0216940ca85c5161d03ce01280e7805202c6156824480e3009400c80b100e2029c6c28023005233140b380e7055201940698827206e46445c08c45003d039e0588cc5004a00a403880a701ce007a077c0bf0045039e01180e701d302fc03240e7810a00646c2802302ce08ac0698827206e46445c08097827e0ae2038c03701d2007c077810f1b9e0214023807d004e02c408e8c47004a00646c28073004600a466281d50446059c03280d3105a01c442e8dbf0b0207e404b40b1810a011c03e8037023a) (ReplayFast.packedGroup 5 0x10e00bc6168003000a171c000400580e6001c2a880230d3200cc0158005238600241558037008100260118033000e154400291c3001a2bbc415883d0056007c0128cc500ca129c0244005800a0abc68d800b0d8e04241568054800f000c0028e1d01da008c023803900161ba400e8cd28007000400286e9000e00cc011800b19a6000c02d8025003a01348a08015009d001600580050f7e0024000800700ba067c2e78b0500b217240608d130a9e202c01f87dc8013001420a8000800b0014004805f1b09002600485c91b0900263da8009001e000c00886710cce2c0c2988817002e374401940118006007c01280330ede205c587804d0061002666987b50006346c00591c30012023400c80890da2280403b80211c2a0aac5bc916d00ae09c41828be9008a02d2004c00b19a6160c3da801100263094036801b156a02043b485fd0ba60094004801d821200cc0258d808037002c15585ef0bee006c3898027007200a408480330076360200dc01d1a0d004e036801a8023002c3da801100261c042fb80811b4a1dac5ec40138016000c009802d1d2e0202016c7130a9e382a009cc250016000c407880b0eea0cbc198801d0fba345c2bc401180162dfc55a80810e6e1dd4198836f2295003e00785c90001003e3da880523a201bc001800b0022020401687150a9e214c01e80350afa004c158800f03450046001800b000e01445a6811b0022068c021805280b7016c232404580b60a42021c043008901560478032806f00dc68d400f8e12003a027c039013d00fe01f80bc801b000c006404b8cca346a01dc4291a3500ce05a8000803f000c09e4019800601aa00bc033007210da001c001185a000c70e8071003d000e001801e801300cc01c804f0a3210da001cd1b000a02cc0048003008a09d4669400980323602001c00309da0182001c04b0166028c2328cd3185a013c022803900320024005870f01b20294003819d002e00ec02b8069052201540018b3300c63cfa025c22b0166011414880670146119402680a5033a2ccc02580070046009466280df186217240b9921b2385019e02d80a30456016c03a846501ba019c0e140758456016c1488465180217ec033c0a50016001c00b40198002007c00c806180ce009200cc06100320114221842109da00ec003819d019e11740128c2d0b9212dc276819d0096258c3da82af0a9e470c1558399015e247403a851080bf001c02f8e3a80eb0bec0608afa80c3007c0308beb03863874038c19d0181019e25d8b0e80c3346c00c804500ca09bc210845f04ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30201 : (runProg 6 (evenMask 217) (s30201,get4 s30201 0) p30201).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h34 h38 h70 h72 h86 h88 h98 h104 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s30201 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 Z3309 128),Z7833,(R u1 Z5 1)⟩,⟨Z806,Z4398,Z806,Z806⟩,⟨Z1606,Z5376,Z1606,Z1606⟩,⟨(R Z2593 u98 98),(R Z6929 u70 70),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z3547,(R u101 (R u65 Z239 65) 101),(R u101 (R u65 Z239 65) 101)⟩,⟨Z1019,Z4612,Z1019,Z1019⟩,⟨(R u38 (R u37 Z1914 37) 38),Z5753,(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨Z2695,(R (R Z7128 u34 34) u98 98),Z2695,Z2695⟩⟩,⟨⟨(R u91 Z548 91),Z3825,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5014,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2233,Z6214,Z2233,Z2233⟩,⟨(R u121 Z2931 121),(R (R Z7358 u34 34) u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z686,Z4158,Z686,Z686⟩,⟨Z1469,Z5151,Z1469,Z1469⟩,⟨(R Z2381 u102 102),(R Z6715 u70 70),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u121 Z3136 121),(R Z7657 u88 88),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3355,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z859 65),Z4454,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1765,Z5404,Z1765,Z1765⟩,⟨Z2632,(R (R Z6976 u70 70) u88 88),Z2632,Z2632⟩⟩,⟨⟨(R (R (R u72 (R Z403 u70 70) 72) u88 88) u104 104),Z3603,(R (R (R u72 (R Z403 u70 70) 72) u88 88) u104 104),(R (R (R u72 (R Z403 u70 70) 72) u88 88) u104 104)⟩,⟨(R u86 Z1069 86),Z4662,(R u86 Z1069 86),(R u86 Z1069 86)⟩,⟨(R u121 Z2106 121),Z5789,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u86 Z2792 86),(R Z7180 u104 104),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨Z593,Z3873,Z593,Z593⟩,⟨Z1356,Z5065,Z1356,Z1356⟩,⟨Z2255,(R (R Z6362 u34 34) u98 98),Z2255,Z2255⟩,⟨(R u57 Z2947 57),Z7438,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z716,Z4198,Z716,Z716⟩,⟨Z1503,Z5174,Z1503,Z1503⟩,⟨Z2433,(R Z6798 u104 104),Z2433,Z2433⟩,⟨Z3183,(R (R Z7694 u34 34) u98 98),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3432,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z918,Z4508,Z918,Z918⟩,⟨Z1826,Z5544,Z1826,Z1826⟩,⟨Z2656,(R (R (R Z6999 u34 34) u70 70) u98 98),Z2656,Z2656⟩⟩,⟨⟨Z478,Z3689,Z478,Z478⟩,⟨Z1154,Z4704,Z1154,Z1154⟩,⟨(R Z2164 u98 98),(R Z6035 u70 70),(R Z2164 u98 98),(R Z2164 u98 98)⟩,⟨Z2855,(R (R Z7251 u34 34) u98 98),Z2855,Z2855⟩⟩,⟨⟨Z614,Z4068,Z614,Z614⟩,⟨(R u91 Z1388 91),Z5086,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2271,(R (R (R Z6540 u34 34) u98 98) u104 104),Z2271,Z2271⟩,⟨(R u121 Z2979 121),(R (R Z7512 u34 34) u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z754,Z4242,Z754,Z754⟩,⟨(R u86 Z1534 86),Z5203,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u128 Z2467 128),(R Z6856 u104 104),(R u128 Z2467 128),(R u128 Z2467 128)⟩,⟨Z3209,(R (R (R Z7743 u34 34) u98 98) u104 104),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3488,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u91 Z973 91),Z4564,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1868 u98 98),Z5636,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2677,(R Z7031 u70 70),Z2677,Z2677⟩⟩,⟨⟨Z501,Z3755,Z501,Z501⟩,⟨(R Z1198 u88 88),Z4949,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2214,(R Z6124 u88 88),Z2214,Z2214⟩,⟨(R Z2884 u64 64),(R Z7312 u104 104),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z670,Z4120,Z670,Z670⟩,⟨(R u27 Z1404 27),Z5120,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2341,(R (R Z6562 u34 34) u98 98),Z2341,Z2341⟩,⟨(R Z3075 u64 64),(R (R Z7593 u34 34) u98 98),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z776,Z4290,Z776,Z776⟩,⟨(R u27 Z1560 27),Z5339,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2559,(R Z6903 u70 70),Z2559,Z2559⟩,⟨(R u128 Z3292 128),(R (R Z7763 u34 34) u98 98),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u128 Z3313 128),Z7849,(R u1 Z15 1)⟩,⟨(R u72 Z812 72),Z4412,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R Z1629 u64 64),Z5380,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨Z2600,(R (R Z6938 u70 70) u104 104),Z2600,Z2600⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3564,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1031,Z4626,Z1031,Z1031⟩,⟨(R u101 Z1997 101),Z5762,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u101 Z2732 101),(R (R Z7133 u34 34) u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z557 91),Z3833,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1329,Z5021,Z1329,Z1329⟩,⟨Z2237,(R Z6248 u88 88),Z2237,Z2237⟩,⟨(R u121 Z2935 121),Z7367,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z690,Z4168,Z690,Z690⟩,⟨Z1481,Z5155,Z1481,Z1481⟩,⟨Z2392,(R Z6722 u70 70),Z2392,Z2392⟩,⟨(R u121 Z3143 121),(R (R Z7664 u88 88) u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨Z35,Z3373,Z35,Z35⟩,⟨(R u65 Z875 65),Z4468,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨(R (R Z1788 u33 33) u39 39),Z5410,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2642,(R (R (R Z6982 u34 34) u70 70) u98 98),Z2642,Z2642⟩⟩,⟨⟨(R u1 Z411 1),Z3616,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u86 Z1126 86),Z4674,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2129,Z5820,Z2129,Z2129⟩,⟨Z2806,Z7196,Z2806,Z2806⟩⟩,⟨⟨Z600,Z3879,Z600,Z600⟩,⟨(R u27 Z1371 27),Z5070,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2259,(R (R Z6464 u88 88) u104 104),Z2259,Z2259⟩,⟨(R u57 Z2951 57),(R (R Z7446 u34 34) u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z721 u70 70),Z4206,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1510,Z5179,Z1510,Z1510⟩,⟨Z2437,Z6836,Z2437,Z2437⟩,⟨(R u128 Z3188 128),Z7713,(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3437,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z924,Z4526,Z924,Z924⟩,⟨Z1836,Z5550,Z1836,Z1836⟩,⟨Z2660,(R Z7006 u70 70),Z2660,Z2660⟩⟩,⟨⟨Z483,Z3694,Z483,Z483⟩,⟨Z1164,Z4716,Z1164,Z1164⟩,⟨(R Z2169 u98 98),(R (R (R Z6061 u34 34) u70 70) u98 98),(R Z2169 u98 98),(R Z2169 u98 98)⟩,⟨Z2860,(R Z7266 u104 104),Z2860,Z2860⟩⟩,⟨⟨Z621,Z4080,Z621,Z621⟩,⟨(R u91 Z1392 91),Z5106,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2275,(R (R Z6544 u34 34) u98 98),Z2275,Z2275⟩,⟨Z2998,(R (R Z7526 u34 34) u98 98),Z2998,Z2998⟩⟩,⟨⟨Z759,Z4250,Z759,Z759⟩,⟨Z1538,Z5240,Z1538,Z1538⟩,⟨(R u128 Z2477 128),Z6874,(R u128 Z2477 128),(R u128 Z2477 128)⟩,⟨(R Z3234 u64 64),(R (R Z7748 u34 34) u98 98),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3495,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z989,Z4574,Z989,Z989⟩,⟨(R u101 Z1895 101),Z5656,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2682,(R Z7060 u104 104),Z2682,Z2682⟩⟩,⟨⟨Z507,Z3762,Z507,Z507⟩,⟨Z1210,Z4968,Z1210,Z1210⟩,⟨Z2221,Z6144,Z2221,Z2221⟩,⟨(R u128 Z2896 128),(R Z7337 u88 88),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨Z674,Z4128,Z674,Z674⟩,⟨(R u91 Z1424 91),Z5127,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2348,Z6576,Z2348,Z2348⟩,⟨(R u128 Z3090 128),(R Z7637 u88 88),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨Z783,Z4304,Z783,Z783⟩,⟨(R u27 Z1571 27),Z5348,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2567 u34 34),(R (R Z6909 u70 70) u104 104),(R Z2567 u34 34),(R Z2567 u34 34)⟩,⟨(R u128 Z3296 128),Z7784,(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3320,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u72 Z818 72),Z4424,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨Z1635,Z5387,Z1635,Z1635⟩,⟨Z2613,(R (R (R Z6949 u34 34) u70 70) u98 98),Z2613,Z2613⟩⟩,⟨⟨(R u72 Z334 72),Z3572,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R Z1038 u88 88),Z4640,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z2009 u104 104),Z5771,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u101 Z2740 101),(R Z7147 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z576,Z3859,Z576,Z576⟩,⟨Z1347,Z5033,Z1347,Z1347⟩,⟨Z2241,(R Z6264 u104 104),Z2241,Z2241⟩,⟨(R u121 Z2939 121),Z7378,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z698,Z4178,Z698,Z698⟩,⟨Z1493,Z5162,Z1493,Z1493⟩,⟨(R Z2407 u39 39),(R Z6727 u70 70),(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨Z3158,(R Z7682 u88 88),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3382,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z906 u22 22),Z4480,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1812,Z5510,Z1812,Z1812⟩,⟨Z2648,(R Z6989 u70 70),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z437 65),Z3620,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R u86 (R Z1142 u70 70) 86) u88 88),Z4682,(R (R u86 (R Z1142 u70 70) 86) u88 88),(R (R u86 (R Z1142 u70 70) 86) u88 88)⟩,⟨(R Z2141 u34 34),Z5858,(R Z2141 u34 34),(R Z2141 u34 34)⟩,⟨Z2824,(R Z7234 u88 88),Z2824,Z2824⟩⟩,⟨⟨Z605,Z3883,Z605,Z605⟩,⟨(R u91 Z1379 91),Z5077,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2263,(R (R Z6494 u34 34) u98 98),Z2263,Z2263⟩,⟨(R u57 Z2955 57),(R (R Z7450 u34 34) u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z725,Z4220,Z725,Z725⟩,⟨Z1519,Z5184,Z1519,Z1519⟩,⟨Z2444,(R (R Z6842 u34 34) u98 98),Z2444,Z2444⟩,⟨(R u128 Z3196 128),(R (R Z7734 u34 34) u98 98),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3446,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z929,Z4536,Z929,Z929⟩,⟨(R Z1844 u34 34),Z5591,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2664,(R (R Z7012 u70 70) u104 104),Z2664,Z2664⟩⟩,⟨⟨Z489,Z3713,Z489,Z489⟩,⟨Z1188,Z4732,Z1188,Z1188⟩,⟨Z2181,(R Z6066 u70 70),Z2181,Z2181⟩,⟨Z2866,Z7283,Z2866,Z2866⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z4094,(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨(R u27 Z1396 27),Z5110,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2311 101),(R (R Z6550 u34 34) u98 98),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7541 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z765,Z4268,Z765,Z765⟩,⟨(R u86 Z1544 86),Z5270,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u57 Z2490 57),(R (R Z6889 u70 70) u88 88),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u128 Z3245 128),(R (R Z7752 u34 34) u98 98),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨Z181,Z3519,Z181,Z181⟩,⟨Z1002,Z4584,Z1002,Z1002⟩,⟨(R u101 Z1901 101),Z5691,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2687,(R (R Z7097 u34 34) u98 98),Z2687,Z2687⟩⟩,⟨⟨Z511,Z3784,Z511,Z511⟩,⟨(R (R Z1225 u8 8) u22 22),Z4978,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨Z2225,Z6170,Z2225,Z2225⟩,⟨(R u57 Z2917 57),(R (R Z7343 u34 34) u98 98),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z678,Z4142,Z678,Z678⟩,⟨(R u91 Z1428 91),Z5132,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2367,(R Z6614 u104 104),Z2367,Z2367⟩,⟨(R u128 Z3096 128),(R (R (R Z7643 u34 34) u88 88) u98 98),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨Z790,Z4374,Z790,Z790⟩,⟨(R u91 Z1585 91),Z5360,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2578,(R Z6917 u70 70),Z2578,Z2578⟩,⟨(R u128 Z3300 128),(R Z7800 u104 104),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3341,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u72 Z823 72),Z4440,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R Z1653 u88 88),Z5398,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2623,(R (R (R (R Z6972 u34 34) u70 70) u88 88) u98 98),Z2623,Z2623⟩⟩,⟨⟨(R u72 Z384 72),Z3579,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R (R (R Z1065 u5 5) u22 22) u53 53),Z4652,(R (R (R Z1065 u5 5) u22 22) u53 53),(R (R (R Z1065 u5 5) u22 22) u53 53)⟩,⟨(R u57 Z2067 57),Z5778,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2753,Z7167,Z2753,Z2753⟩⟩,⟨⟨Z588,Z3863,Z588,Z588⟩,⟨Z1352,Z5059,Z1352,Z1352⟩,⟨Z2251,Z6278,Z2251,Z2251⟩,⟨(R u121 Z2943 121),(R (R (R Z7424 u34 34) u88 88) u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z707,Z4186,Z707,Z707⟩,⟨Z1498,Z5168,Z1498,Z1498⟩,⟨Z2429,Z6761,Z2429,Z2429⟩,⟨(R Z3179 u64 64),(R (R Z7690 u34 34) u98 98),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3390,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z911,Z4496,Z911,Z911⟩,⟨Z1818,Z5536,Z1818,Z1818⟩,⟨Z2652,(R (R (R Z6995 u34 34) u70 70) u98 98),Z2652,Z2652⟩⟩,⟨⟨Z459,Z3649,Z459,Z459⟩,⟨(R (R u86 (R Z1147 u70 70) 86) u88 88),Z4690,(R (R u86 (R Z1147 u70 70) 86) u88 88),(R (R u86 (R Z1147 u70 70) 86) u88 88)⟩,⟨Z2155,(R (R Z5990 u34 34) u98 98),Z2155,Z2155⟩,⟨Z2839,Z7244,Z2839,Z2839⟩⟩,⟨⟨Z609,Z4052,Z609,Z609⟩,⟨(R u91 Z1383 91),Z5082,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2267,(R (R Z6533 u34 34) u98 98),Z2267,Z2267⟩,⟨(R u121 Z2975 121),Z7474,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z737,Z4230,Z737,Z737⟩,⟨(R u86 Z1528 86),Z5190,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R Z2458 u64 64),(R (R Z6846 u34 34) u98 98),(R Z2458 u64 64),(R Z2458 u64 64)⟩,⟨(R u128 Z3200 128),(R (R Z7738 u34 34) u98 98),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨Z139,Z3469,Z139,Z139⟩,⟨(R u27 Z945 27),Z4548,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1864,Z5611,Z1864,Z1864⟩,⟨Z2668,(R Z7022 u70 70),Z2668,Z2668⟩⟩,⟨⟨Z497,Z3750,Z497,Z497⟩,⟨Z1194,Z4941,Z1194,Z1194⟩,⟨Z2201,(R Z6074 u70 70),Z2201,Z2201⟩,⟨Z2875,(R (R Z7297 u34 34) u98 98),Z2875,Z2875⟩⟩,⟨⟨Z665,Z4104,Z665,Z665⟩,⟨(R u27 Z1400 27),Z5114,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2320 101),(R (R Z6555 u34 34) u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7570 u88 88) u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z772,Z4280,Z772,Z772⟩,⟨Z1553,Z5308,Z1553,Z1553⟩,⟨Z2537,(R Z6897 u70 70),Z2537,Z2537⟩,⟨Z3252,(R (R Z7757 u34 34) u98 98),Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z187,Z3525,Z187,Z187⟩,⟨Z1011,Z4598,Z1011,Z1011⟩,⟨(R u38 (R u37 Z1907 37) 38),Z5713,(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨Z2691,(R Z7114 u88 88),Z2691,Z2691⟩⟩,⟨⟨(R u27 Z531 27),Z3818,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5005,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2229,Z6198,Z2229,Z2229⟩,⟨(R u57 Z2925 57),(R (R Z7353 u34 34) u98 98),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z682,Z4150,Z682,Z682⟩,⟨Z1447,Z5137,Z1447,Z1447⟩,⟨(R Z2376 u102 102),Z6642,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u57 Z3106 57),(R (R (R Z7647 u34 34) u88 88) u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z799 u8 8),Z4388,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1592 91),Z5372,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2588 u98 98),(R (R Z6924 u70 70) u104 104),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨(R u128 Z3305 128),(R Z7812 u104 104),(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u128 Z3310 128),Z7835,(R u1 Z6 1)⟩,⟨(R u72 Z808 72),Z4400,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1614,Z5377,Z1614,Z1614⟩,⟨Z2594,(R (R Z6934 u70 70) u88 88),Z2594,Z2594⟩⟩,⟨⟨(R (R (R Z268 u5 5) u8 8) u22 22),Z3548,(R (R (R Z268 u5 5) u8 8) u22 22),(R (R (R Z268 u5 5) u8 8) u22 22)⟩,⟨Z1025,Z4616,Z1025,Z1025⟩,⟨(R u38 (R u37 Z1915 37) 38),Z5757,(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨Z2698,(R (R (R Z7129 u34 34) u98 98) u104 104),Z2698,Z2698⟩⟩,⟨⟨(R u91 Z550 91),Z3829,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1307,Z5015,Z1307,Z1307⟩,⟨Z2234,Z6218,Z2234,Z2234⟩,⟨(R u121 Z2932 121),(R (R Z7359 u34 34) u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z687,Z4162,Z687,Z687⟩,⟨Z1470,Z5152,Z1470,Z1470⟩,⟨Z2382,(R Z6717 u70 70),Z2382,Z2382⟩,⟨(R u121 Z3137 121),(R (R Z7661 u88 88) u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3357,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z862 65),Z4456,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨Z1773,Z5405,Z1773,Z1773⟩,⟨Z2633,(R (R Z6977 u70 70) u88 88),Z2633,Z2633⟩⟩,⟨⟨(R (R (R u72 Z404 72) u88 88) u104 104),Z3613,(R (R (R u72 Z404 72) u88 88) u104 104),(R (R (R u72 Z404 72) u88 88) u104 104)⟩,⟨(R u86 Z1070 86),Z4664,(R u86 Z1070 86),(R u86 Z1070 86)⟩,⟨(R u121 Z2109 121),Z5793,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u86 Z2794 86),Z7182,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨Z595,Z3874,Z595,Z595⟩,⟨Z1357,Z5066,Z1357,Z1357⟩,⟨Z2256,(R Z6452 u88 88),Z2256,Z2256⟩,⟨(R u57 Z2948 57),Z7441,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z718 u70 70),Z4200,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1504,Z5175,Z1504,Z1504⟩,⟨Z2434,(R (R Z6821 u88 88) u104 104),Z2434,Z2434⟩,⟨(R Z3184 u64 64),(R (R Z7695 u34 34) u98 98),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3433,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u86 Z920 86),Z4516,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z1827,Z5545,Z1827,Z1827⟩,⟨Z2657,(R (R Z7001 u70 70) u104 104),Z2657,Z2657⟩⟩,⟨⟨Z480,Z3690,Z480,Z480⟩,⟨Z1155,Z4708,Z1155,Z1155⟩,⟨(R Z2165 u98 98),(R Z6038 u70 70),(R Z2165 u98 98),(R Z2165 u98 98)⟩,⟨Z2856,(R (R Z7252 u34 34) u98 98),Z2856,Z2856⟩⟩,⟨⟨Z615,Z4072,Z615,Z615⟩,⟨(R u91 Z1389 91),Z5087,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2272,(R (R Z6541 u34 34) u98 98),Z2272,Z2272⟩,⟨(R u121 Z2980 121),(R (R Z7522 u34 34) u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z755,Z4244,Z755,Z755⟩,⟨(R u86 Z1535 86),Z5204,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u128 Z2471 128),(R Z6858 u104 104),(R u128 Z2471 128),(R u128 Z2471 128)⟩,⟨Z3211,(R (R (R Z7744 u34 34) u98 98) u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3489,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u91 Z977 91),Z4566,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1869 u104 104),Z5639,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2678,(R (R Z7043 u34 34) u98 98),Z2678,Z2678⟩⟩,⟨⟨Z504,Z3756,Z504,Z504⟩,⟨(R Z1199 u88 88),Z4950,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2217,(R (R Z6130 u34 34) u98 98),Z2217,Z2217⟩,⟨Z2886,(R Z7332 u88 88),Z2886,Z2886⟩⟩,⟨⟨Z671,Z4122,Z671,Z671⟩,⟨(R u91 Z1421 91),Z5123,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2342,(R (R Z6564 u34 34) u98 98),Z2342,Z2342⟩,⟨Z3076,(R (R Z7595 u34 34) u98 98),Z3076,Z3076⟩⟩,⟨⟨Z777,Z4292,Z777,Z777⟩,⟨(R u27 Z1564 27),Z5341,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2562 u34 34),(R (R Z6905 u70 70) u88 88),(R Z2562 u34 34),(R Z2562 u34 34)⟩,⟨(R u128 Z3293 128),(R (R Z7764 u34 34) u98 98),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u128 Z3314 128),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u72 Z814 72),Z4416,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R Z1630 u64 64),Z5381,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2601,(R Z6940 u70 70),Z2601,Z2601⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3566,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1035,Z4628,Z1035,Z1035⟩,⟨(R u101 Z1998 101),Z5764,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u101 Z2734 101),(R (R Z7134 u34 34) u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u91 Z558 91),Z3835,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1330,Z5022,Z1330,Z1330⟩,⟨Z2238,Z6250,Z2238,Z2238⟩,⟨(R u121 Z2936 121),(R Z7371 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z691,Z4172,Z691,Z691⟩,⟨Z1482,Z5156,Z1482,Z1482⟩,⟨Z2401,(R (R Z6723 u70 70) u104 104),Z2401,Z2401⟩,⟨(R u121 Z3144 121),(R Z7673 u88 88),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3375,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z883,Z4470,Z883,Z883⟩,⟨(R (R Z1791 u33 33) u39 39),Z5412,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨Z2644,(R Z6985 u70 70),Z2644,Z2644⟩⟩,⟨⟨(R u1 Z417 1),Z3617,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u86 Z1128 86),Z4676,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2130,Z5853,Z2130,Z2130⟩,⟨Z2811,(R (R Z7205 u34 34) u98 98),Z2811,Z2811⟩⟩,⟨⟨Z602,Z3880,Z602,Z602⟩,⟨(R u27 Z1372 27),Z5071,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2260,(R Z6466 u88 88),Z2260,Z2260⟩,⟨(R u57 Z2952 57),(R (R Z7447 u34 34) u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z722 u70 70),Z4210,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1512,Z5180,Z1512,Z1512⟩,⟨Z2439,(R (R Z6839 u34 34) u98 98),Z2439,Z2439⟩,⟨Z3192,Z7714,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3439,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z926 86),Z4528,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1837,Z5573,Z1837,Z1837⟩,⟨Z2661,(R (R Z7009 u70 70) u104 104),Z2661,Z2661⟩⟩,⟨⟨Z484,Z3696,Z484,Z484⟩,⟨Z1170,Z4720,Z1170,Z1170⟩,⟨Z2170,(R (R (R Z6062 u34 34) u70 70) u98 98),Z2170,Z2170⟩,⟨Z2862,(R Z7268 u104 104),Z2862,Z2862⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z4084,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u91 Z1393 91),Z5107,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2304 101),(R (R Z6545 u34 34) u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7527 u34 34) u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z760,Z4252,Z760,Z760⟩,⟨Z1539,Z5243,Z1539,Z1539⟩,⟨(R u128 Z2480 128),Z6875,(R u128 Z2480 128),(R u128 Z2480 128)⟩,⟨(R u128 Z3239 128),(R (R Z7749 u34 34) u98 98),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨Z175,Z3510,Z175,Z175⟩,⟨Z990,Z4576,Z990,Z990⟩,⟨(R u101 Z1897 101),Z5665,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2683,Z7065,Z2683,Z2683⟩⟩,⟨⟨Z508,Z3763,Z508,Z508⟩,⟨Z1219,Z4971,Z1219,Z1219⟩,⟨Z2222,Z6154,Z2222,Z2222⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z7338 u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z675,Z4136,Z675,Z675⟩,⟨(R u91 Z1425 91),Z5128,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2361,Z6582,Z2361,Z2361⟩,⟨(R u128 Z3091 128),(R Z7638 u88 88),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨Z784,Z4308,Z784,Z784⟩,⟨(R u27 Z1572 27),Z5349,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2568,(R Z6911 u70 70),Z2568,Z2568⟩,⟨(R u128 Z3297 128),Z7787,(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3326,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u72 Z820 72),Z4428,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u128 Z1642 128),Z5388,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨Z2616,(R (R Z6951 u70 70) u104 104),Z2616,Z2616⟩⟩,⟨⟨(R u72 Z335 72),Z3574,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R Z1040 u88 88),Z4644,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u38 Z2025 38),Z5774,(R u38 Z2025 38),(R u38 Z2025 38)⟩,⟨(R u101 Z2742 101),(R Z7148 u104 104),(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨Z578,Z3860,Z578,Z578⟩,⟨Z1348,Z5039,Z1348,Z1348⟩,⟨Z2242,Z6266,Z2242,Z2242⟩,⟨(R u121 Z2940 121),Z7383,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z701,Z4180,Z701,Z701⟩,⟨Z1494,Z5163,Z1494,Z1494⟩,⟨Z2414,(R Z6728 u70 70),Z2414,Z2414⟩,⟨Z3166,(R Z7683 u88 88),Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3384,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z908 u22 22),Z4486,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1813,Z5520,Z1813,Z1813⟩,⟨Z2649,(R (R (R Z6992 u34 34) u70 70) u98 98),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z441 65),Z3642,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R u86 Z1143 86) u88 88),Z4684,(R (R u86 Z1143 86) u88 88),(R (R u86 Z1143 86) u88 88)⟩,⟨(R Z2143 u34 34),Z5863,(R Z2143 u34 34),(R Z2143 u34 34)⟩,⟨(R (R Z2829 u39 39) u53 53),(R Z7235 u88 88),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨Z606,Z3884,Z606,Z606⟩,⟨(R u91 Z1380 91),Z5078,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2264,Z6506,Z2264,Z2264⟩,⟨(R u57 Z2956 57),(R (R Z7451 u34 34) u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z728,Z4224,Z728,Z728⟩,⟨(R Z1521 u22 22),Z5187,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2446,(R (R Z6843 u34 34) u98 98),Z2446,Z2446⟩,⟨(R u128 Z3197 128),(R (R Z7735 u34 34) u98 98),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3447,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z933,Z4538,Z933,Z933⟩,⟨Z1852,Z5601,Z1852,Z1852⟩,⟨Z2665,(R (R Z7014 u70 70) u104 104),Z2665,Z2665⟩⟩,⟨⟨Z491,Z3716,Z491,Z491⟩,⟨Z1189,Z4904,Z1189,Z1189⟩,⟨Z2188,(R Z6068 u70 70),Z2188,Z2188⟩,⟨Z2869,Z7287,Z2869,Z2869⟩⟩,⟨⟨Z647,Z4096,Z647,Z647⟩,⟨(R u27 Z1397 27),Z5111,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2313 101),(R (R Z6552 u34 34) u98 98),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7544 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z768,Z4272,Z768,Z768⟩,⟨Z1545,Z5273,Z1545,Z1545⟩,⟨(R u121 Z2516 121),(R Z6890 u70 70),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u128 Z3246 128),(R (R Z7754 u34 34) u98 98),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3521,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1005,Z4588,Z1005,Z1005⟩,⟨(R u101 Z1902 101),Z5694,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2688,(R (R (R Z7108 u34 34) u88 88) u98 98),Z2688,Z2688⟩⟩,⟨⟨Z512,Z3789,Z512,Z512⟩,⟨(R (R Z1227 u8 8) u22 22),Z4980,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2226,Z6190,Z2226,Z2226⟩,⟨(R u57 Z2918 57),Z7346,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z679,Z4144,Z679,Z679⟩,⟨(R u91 Z1429 91),Z5134,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2368,Z6634,Z2368,Z2368⟩,⟨(R u128 Z3097 128),(R (R (R (R Z7644 u34 34) u88 88) u98 98) u104 104),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨Z793,Z4376,Z793,Z793⟩,⟨(R u91 Z1586 91),Z5363,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2580,(R (R Z6920 u70 70) u88 88),Z2580,Z2580⟩,⟨(R u128 Z3301 128),(R Z7804 u104 104),(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3351,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z826,Z4446,Z826,Z826⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5400,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2626,(R (R Z6973 u70 70) u88 88),Z2626,Z2626⟩⟩,⟨⟨(R (R u72 (R Z400 u70 70) 72) u88 88),Z3589,(R (R u72 (R Z400 u70 70) 72) u88 88),(R (R u72 (R Z400 u70 70) 72) u88 88)⟩,⟨(R (R (R Z1066 u5 5) u22 22) u53 53),Z4656,(R (R (R Z1066 u5 5) u22 22) u53 53),(R (R (R Z1066 u5 5) u22 22) u53 53)⟩,⟨(R u121 Z2093 121),Z5779,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2764,Z7173,Z2764,Z2764⟩⟩,⟨⟨Z589,Z3864,Z589,Z589⟩,⟨Z1353,Z5060,Z1353,Z1353⟩,⟨Z2252,Z6282,Z2252,Z2252⟩,⟨(R u121 Z2944 121),(R Z7427 u88 88),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z709,Z4188,Z709,Z709⟩,⟨Z1499,Z5171,Z1499,Z1499⟩,⟨Z2430,Z6776,Z2430,Z2430⟩,⟨(R Z3180 u64 64),(R (R Z7691 u34 34) u98 98),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3413,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z913,Z4500,Z913,Z913⟩,⟨Z1823,Z5540,Z1823,Z1823⟩,⟨Z2653,(R (R (R Z6996 u34 34) u70 70) u98 98),Z2653,Z2653⟩⟩,⟨⟨Z471,Z3656,Z471,Z471⟩,⟨Z1148,Z4692,Z1148,Z1148⟩,⟨Z2156,(R Z6030 u70 70),Z2156,Z2156⟩,⟨Z2841,(R (R Z7248 u34 34) u98 98),Z2841,Z2841⟩⟩,⟨⟨Z610,Z4054,Z610,Z610⟩,⟨(R u91 Z1384 91),Z5083,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2268,(R (R Z6534 u34 34) u98 98),Z2268,Z2268⟩,⟨(R u121 Z2976 121),Z7475,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z739,Z4236,Z739,Z739⟩,⟨Z1529,Z5191,Z1529,Z1529⟩,⟨Z2462,(R Z6848 u104 104),Z2462,Z2462⟩,⟨Z3201,(R (R Z7739 u34 34) u98 98),Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z141,Z3470,Z141,Z141⟩,⟨(R u27 Z954 27),Z4552,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1865 u98 98) u104 104),Z5613,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2672,(R Z7023 u70 70),Z2672,Z2672⟩⟩,⟨⟨Z498,Z3752,Z498,Z498⟩,⟨(R Z1195 u88 88),Z4942,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2205,(R Z6076 u70 70),Z2205,Z2205⟩,⟨Z2878,(R Z7299 u104 104),Z2878,Z2878⟩⟩,⟨⟨Z666,Z4108,Z666,Z666⟩,⟨(R u27 Z1401 27),Z5115,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2322 101),(R (R Z6556 u34 34) u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3052,(R Z7573 u88 88),Z3052,Z3052⟩⟩,⟨⟨Z773,Z4284,Z773,Z773⟩,⟨(R u27 Z1554 27),Z5329,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2541,(R Z6898 u70 70),Z2541,Z2541⟩,⟨Z3257,(R (R Z7759 u34 34) u98 98),Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z191,Z3540,Z191,Z191⟩,⟨Z1013,Z4600,Z1013,Z1013⟩,⟨(R u38 (R u37 Z1908 37) 38),Z5714,(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨Z2692,(R Z7115 u88 88),Z2692,Z2692⟩⟩,⟨⟨(R u91 Z541 91),Z3822,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5006,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2230,(R Z6202 u104 104),Z2230,Z2230⟩,⟨(R u57 Z2926 57),(R (R (R Z7354 u34 34) u98 98) u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z683,Z4152,Z683,Z683⟩,⟨Z1450,Z5141,Z1450,Z1450⟩,⟨(R Z2377 u102 102),Z6674,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u57 Z3112 57),(R (R (R Z7648 u34 34) u88 88) u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z801 u8 8),Z4392,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1596 91),Z5373,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2590 u98 98),(R Z6926 u70 70),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨(R u128 Z3306 128),(R Z7813 u104 104),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u128 Z3311 128),Z7838,(R u1 Z9 1)⟩,⟨Z809,Z4404,Z809,Z809⟩,⟨Z1620,Z5378,Z1620,Z1620⟩,⟨Z2595,(R Z6935 u70 70),Z2595,Z2595⟩⟩,⟨⟨Z300,Z3550,Z300,Z300⟩,⟨Z1029,Z4620,Z1029,Z1029⟩,⟨(R u101 Z1995 101),Z5758,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2699,(R (R Z7130 u34 34) u98 98),Z2699,Z2699⟩⟩,⟨⟨(R u91 Z554 91),Z3830,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1324,Z5017,Z1324,Z1324⟩,⟨Z2235,Z6222,Z2235,Z2235⟩,⟨(R u121 Z2933 121),(R (R Z7360 u34 34) u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z688,Z4164,Z688,Z688⟩,⟨Z1472,Z5153,Z1472,Z1472⟩,⟨Z2388,(R (R Z6719 u70 70) u88 88),Z2388,Z2388⟩,⟨(R u121 Z3138 121),(R (R Z7662 u88 88) u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3359,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z866 65),Z4460,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R Z1786 u33 33) u39 39),Z5408,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2639,(R (R Z6978 u70 70) u88 88),Z2639,Z2639⟩⟩,⟨⟨(R (R (R u72 (R Z405 u70 70) 72) u88 88) u104 104),Z3614,(R (R (R u72 (R Z405 u70 70) 72) u88 88) u104 104),(R (R (R u72 (R Z405 u70 70) 72) u88 88) u104 104)⟩,⟨(R u86 Z1073 86),Z4668,(R u86 Z1073 86),(R u86 Z1073 86)⟩,⟨Z2112,Z5798,Z2112,Z2112⟩,⟨(R u86 Z2797 86),(R (R Z7192 u34 34) u98 98),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z596,Z3875,Z596,Z596⟩,⟨Z1358,Z5067,Z1358,Z1358⟩,⟨Z2257,(R (R (R Z6456 u34 34) u88 88) u98 98),Z2257,Z2257⟩,⟨(R u57 Z2949 57),(R (R Z7444 u34 34) u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z719 u70 70),Z4202,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1506,Z5176,Z1506,Z1506⟩,⟨Z2435,(R Z6822 u88 88),Z2435,Z2435⟩,⟨(R u128 Z3186 128),Z7701,(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3434,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u86 Z921 86),Z4520,(R u86 Z921 86),(R u86 Z921 86)⟩,⟨Z1828,Z5547,Z1828,Z1828⟩,⟨Z2658,(R Z7004 u70 70),Z2658,Z2658⟩⟩,⟨⟨Z481,Z3691,Z481,Z481⟩,⟨Z1156,Z4710,Z1156,Z1156⟩,⟨(R Z2167 u98 98),(R (R Z6056 u70 70) u88 88),(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨Z2858,(R (R Z7253 u34 34) u98 98),Z2858,Z2858⟩⟩,⟨⟨Z616,Z4076,Z616,Z616⟩,⟨(R u91 Z1390 91),Z5103,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2273,(R (R Z6542 u34 34) u98 98),Z2273,Z2273⟩,⟨(R u121 Z2981 121),(R (R (R Z7523 u34 34) u98 98) u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z757,Z4246,Z757,Z757⟩,⟨Z1536,Z5205,Z1536,Z1536⟩,⟨(R u128 Z2473 128),(R Z6859 u104 104),(R u128 Z2473 128),(R u128 Z2473 128)⟩,⟨(R Z3232 u64 64),(R (R (R Z7745 u34 34) u98 98) u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3491,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u91 Z980 91),Z4568,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1870 u98 98) u104 104),Z5644,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2680,(R Z7045 u104 104),Z2680,Z2680⟩⟩,⟨⟨Z505,Z3757,Z505,Z505⟩,⟨Z1206,Z4951,Z1206,Z1206⟩,⟨Z2219,(R Z6138 u104 104),Z2219,Z2219⟩,⟨(R u128 Z2887 128),(R (R (R Z7333 u34 34) u88 88) u98 98),(R u128 Z2887 128),(R u128 Z2887 128)⟩⟩,⟨⟨Z672,Z4124,Z672,Z672⟩,⟨(R u91 Z1422 91),Z5124,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2345,(R Z6570 u104 104),Z2345,Z2345⟩,⟨(R Z3077 u64 64),Z7618,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z778,Z4296,Z778,Z778⟩,⟨(R u27 Z1565 27),Z5342,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2564 u34 34),(R Z6906 u70 70),(R Z2564 u34 34),(R Z2564 u34 34)⟩,⟨(R u128 Z3294 128),(R (R Z7766 u34 34) u98 98),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 Z3315 128),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z815,Z4420,Z815,Z815⟩,⟨(R Z1631 u64 64),Z5382,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨Z2604,(R Z6943 u70 70),Z2604,Z2604⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3569,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R Z1036 u88 88),Z4632,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1999 101),Z5765,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u101 Z2736 101),(R (R Z7135 u34 34) u98 98),(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨Z560,Z3854,Z560,Z560⟩,⟨Z1331,Z5026,Z1331,Z1331⟩,⟨Z2239,Z6258,Z2239,Z2239⟩,⟨(R u121 Z2937 121),(R Z7373 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z694,Z4174,Z694,Z694⟩,⟨Z1483,Z5158,Z1483,Z1483⟩,⟨(R (R Z2404 u39 39) u45 45),(R Z6724 u70 70),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨(R u121 Z3150 121),(R Z7678 u88 88),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3376,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z898,Z4472,Z898,Z898⟩,⟨Z1799,Z5413,Z1799,Z1799⟩,⟨Z2646,(R Z6986 u70 70),Z2646,Z2646⟩⟩,⟨⟨(R u1 Z424 1),Z3618,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u86 Z1130 86),Z4678,(R u86 Z1130 86),(R u86 Z1130 86)⟩,⟨(R Z2138 u34 34),Z5854,(R Z2138 u34 34),(R Z2138 u34 34)⟩,⟨Z2813,(R (R (R Z7228 u34 34) u88 88) u98 98),Z2813,Z2813⟩⟩,⟨⟨Z603,Z3881,Z603,Z603⟩,⟨(R u27 Z1377 27),Z5072,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2261,(R Z6474 u88 88),Z2261,Z2261⟩,⟨(R u57 Z2953 57),(R (R Z7448 u34 34) u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z723 u70 70),Z4212,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1513,Z5181,Z1513,Z1513⟩,⟨Z2440,(R (R (R Z6840 u34 34) u98 98) u104 104),Z2440,Z2440⟩,⟨Z3194,Z7727,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3441,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 Z927 86),Z4530,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1838,Z5576,Z1838,Z1838⟩,⟨Z2662,(R (R Z7010 u70 70) u104 104),Z2662,Z2662⟩⟩,⟨⟨Z485,Z3707,Z485,Z485⟩,⟨Z1186,Z4724,Z1186,Z1186⟩,⟨Z2175,(R (R (R Z6063 u34 34) u70 70) u98 98),Z2175,Z2175⟩,⟨Z2863,(R Z7269 u104 104),Z2863,Z2863⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z4088,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨Z1394,Z5108,Z1394,Z1394⟩,⟨(R u101 Z2307 101),(R (R Z6546 u34 34) u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7528 u34 34) u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z761,Z4260,Z761,Z761⟩,⟨(R u86 Z1540 86),Z5254,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R Z2483 u104 104),(R Z6885 u70 70),(R Z2483 u104 104),(R Z2483 u104 104)⟩,⟨(R u128 Z3240 128),(R (R Z7750 u34 34) u98 98),(R u128 Z3240 128),(R u128 Z3240 128)⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3512,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1000,Z4578,Z1000,Z1000⟩,⟨(R u101 Z1898 101),Z5668,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2684,(R Z7070 u88 88),Z2684,Z2684⟩⟩,⟨⟨Z509,Z3778,Z509,Z509⟩,⟨(R (R Z1222 u8 8) u22 22),Z4972,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z2223,Z6158,Z2223,Z2223⟩,⟨(R u57 Z2915 57),(R Z7339 u88 88),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z676,Z4138,Z676,Z676⟩,⟨(R u91 Z1426 91),Z5129,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2362,Z6592,Z2362,Z2362⟩,⟨Z3094,(R Z7639 u88 88),Z3094,Z3094⟩⟩,⟨⟨Z787,Z4312,Z787,Z787⟩,⟨(R u91 Z1580 91),Z5358,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2571,(R Z6913 u70 70),Z2571,Z2571⟩,⟨(R u128 Z3298 128),Z7788,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3337,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u72 Z821 72),Z4432,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u128 Z1648 128),Z5390,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨Z2618,(R (R (R Z6961 u34 34) u70 70) u98 98),Z2618,Z2618⟩⟩,⟨⟨(R u72 Z336 72),Z3575,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R Z1041 u88 88),Z4648,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2028,Z5775,Z2028,Z2028⟩,⟨(R u101 Z2745 101),(R Z7149 u104 104),(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨Z580,Z3861,Z580,Z580⟩,⟨Z1350,Z5048,Z1350,Z1350⟩,⟨Z2243,Z6268,Z2243,Z2243⟩,⟨(R u121 Z2941 121),Z7392,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z703,Z4182,Z703,Z703⟩,⟨Z1495,Z5164,Z1495,Z1495⟩,⟨Z2415,Z6745,Z2415,Z2415⟩,⟨Z3176,(R (R Z7688 u34 34) u98 98),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3385,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z909 u22 22),Z4488,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1814,Z5528,Z1814,Z1814⟩,⟨Z2650,(R (R (R (R Z6993 u34 34) u70 70) u98 98) u104 104),Z2650,Z2650⟩⟩,⟨⟨(R u65 Z450 65),Z3645,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R u86 (R Z1144 u70 70) 86) u88 88),Z4686,(R (R u86 (R Z1144 u70 70) 86) u88 88),(R (R u86 (R Z1144 u70 70) 86) u88 88)⟩,⟨Z2144,Z5866,Z2144,Z2144⟩,⟨(R (R Z2830 u39 39) u53 53),(R (R Z7238 u34 34) u98 98),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨Z607,Z3886,Z607,Z607⟩,⟨(R u91 Z1381 91),Z5079,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2265,Z6514,Z2265,Z2265⟩,⟨(R u121 Z2973 121),Z7468,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z731,Z4226,Z731,Z731⟩,⟨(R Z1526 u22 22),Z5188,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2450,(R (R Z6844 u34 34) u98 98),Z2450,Z2450⟩,⟨(R u128 Z3198 128),(R (R Z7736 u34 34) u98 98),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3449,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z936,Z4540,Z936,Z936⟩,⟨Z1853,Z5607,Z1853,Z1853⟩,⟨Z2666,(R Z7018 u70 70),Z2666,Z2666⟩⟩,⟨⟨Z492,Z3718,Z492,Z492⟩,⟨Z1190,Z4930,Z1190,Z1190⟩,⟨Z2193,(R (R Z6070 u70 70) u104 104),Z2193,Z2193⟩,⟨Z2871,(R Z7295 u88 88),Z2871,Z2871⟩⟩,⟨⟨Z648,Z4098,Z648,Z648⟩,⟨(R u27 Z1398 27),Z5112,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2316 101),(R (R Z6553 u34 34) u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7557,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z770,Z4274,Z770,Z770⟩,⟨(R u86 Z1546 86),Z5274,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u121 Z2525 121),(R (R (R Z6891 u34 34) u70 70) u98 98),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u128 Z3247 128),(R (R Z7755 u34 34) u98 98),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3522,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1008,Z4592,Z1008,Z1008⟩,⟨(R u101 Z1903 101),Z5710,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2689,(R (R Z7110 u88 88) u104 104),Z2689,Z2689⟩⟩,⟨⟨(R u27 Z518 27),Z3794,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4988,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2227,(R (R Z6194 u34 34) u98 98),Z2227,Z2227⟩,⟨(R u57 Z2923 57),Z7347,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z680,Z4146,Z680,Z680⟩,⟨(R u91 Z1430 91),Z5135,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2371,Z6636,Z2371,Z2371⟩,⟨Z3102,(R (R (R Z7645 u34 34) u88 88) u98 98),Z3102,Z3102⟩⟩,⟨⟨Z796,Z4380,Z796,Z796⟩,⟨(R u91 Z1590 91),Z5365,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2582,(R Z6921 u70 70),Z2582,Z2582⟩,⟨(R u128 Z3302 128),(R Z7808 u104 104),(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3352,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z830,Z4448,Z830,Z830⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5401,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2627,(R (R (R Z6974 u70 70) u88 88) u104 104),Z2627,Z2627⟩⟩,⟨⟨(R (R u72 (R Z401 u70 70) 72) u104 104),Z3591,(R (R u72 (R Z401 u70 70) 72) u104 104),(R (R u72 (R Z401 u70 70) 72) u104 104)⟩,⟨(R (R (R Z1067 u5 5) u22 22) u53 53),Z4658,(R (R (R Z1067 u5 5) u22 22) u53 53),(R (R (R Z1067 u5 5) u22 22) u53 53)⟩,⟨(R u121 Z2096 121),Z5780,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2781,Z7177,Z2781,Z2781⟩⟩,⟨⟨Z590,Z3866,Z590,Z590⟩,⟨Z1354,Z5061,Z1354,Z1354⟩,⟨Z2253,Z6284,Z2253,Z2253⟩,⟨(R u121 Z2945 121),(R Z7428 u88 88),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z710,Z4190,Z710,Z710⟩,⟨Z1500,Z5172,Z1500,Z1500⟩,⟨Z2431,(R (R Z6783 u34 34) u98 98),Z2431,Z2431⟩,⟨(R Z3181 u64 64),(R (R Z7692 u34 34) u98 98),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z3415,(R (R Z87 u70 70) u98 98),(R (R Z87 u70 70) u98 98)⟩,⟨(R u86 Z914 86),Z4504,(R u86 Z914 86),(R u86 Z914 86)⟩,⟨Z1824,Z5542,Z1824,Z1824⟩,⟨Z2654,(R (R (R Z6997 u34 34) u70 70) u98 98),Z2654,Z2654⟩⟩,⟨⟨Z472,Z3658,Z472,Z472⟩,⟨Z1151,Z4696,Z1151,Z1151⟩,⟨Z2159,(R Z6032 u70 70),Z2159,Z2159⟩,⟨Z2850,(R (R (R Z7249 u34 34) u98 98) u104 104),Z2850,Z2850⟩⟩,⟨⟨Z611,Z4056,Z611,Z611⟩,⟨(R u91 Z1385 91),Z5084,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2269,(R (R Z6536 u34 34) u98 98),Z2269,Z2269⟩,⟨(R u121 Z2977 121),Z7480,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z752,Z4238,Z752,Z752⟩,⟨Z1530,Z5192,Z1530,Z1530⟩,⟨(R u128 Z2464 128),Z6849,(R u128 Z2464 128),(R u128 Z2464 128)⟩,⟨Z3203,(R (R (R Z7741 u34 34) u98 98) u104 104),Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z161,Z3472,Z161,Z161⟩,⟨(R u91 Z967 91),Z4556,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1866 u98 98) u104 104),Z5615,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2675,(R Z7027 u70 70),Z2675,Z2675⟩⟩,⟨⟨Z499,Z3753,Z499,Z499⟩,⟨(R Z1196 u88 88),Z4946,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2207,(R Z6082 u70 70),Z2207,Z2207⟩,⟨(R Z2880 u64 64),Z7301,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z668,Z4112,Z668,Z668⟩,⟨(R u27 Z1402 27),Z5116,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2325,(R (R Z6558 u34 34) u98 98),Z2325,Z2325⟩,⟨(R Z3073 u64 64),(R (R Z7588 u34 34) u98 98),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z774,Z4286,Z774,Z774⟩,⟨(R u27 Z1558 27),Z5330,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2552,(R Z6901 u70 70),Z2552,Z2552⟩,⟨Z3263,(R (R Z7760 u34 34) u98 98),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3545,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1014,Z4604,Z1014,Z1014⟩,⟨(R u38 (R u37 Z1909 37) 38),Z5736,(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩,⟨Z2693,(R (R Z7118 u34 34) u98 98),Z2693,Z2693⟩⟩,⟨⟨(R u91 Z544 91),Z3823,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5011,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2231,Z6206,Z2231,Z2231⟩,⟨(R u57 Z2929 57),(R (R Z7356 u34 34) u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z684,Z4154,Z684,Z684⟩,⟨Z1455,Z5146,Z1455,Z1455⟩,⟨(R Z2379 u102 102),Z6678,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u57 Z3118 57),(R (R (R Z7649 u34 34) u88 88) u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z803 u8 8),Z4394,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1597 91),Z5374,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2591 u98 98),(R Z6927 u70 70),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨(R u128 Z3307 128),Z7818,(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u128 Z3312 128),Z7843,(R u1 Z10 1)⟩,⟨(R u72 Z811 72),Z4408,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R Z1628 u64 64),Z5379,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2597,(R (R (R Z6936 u34 34) u70 70) u98 98),Z2597,Z2597⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3551,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1030,Z4624,Z1030,Z1030⟩,⟨(R u101 Z1996 101),Z5761,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u101 Z2729 101),(R (R Z7131 u34 34) u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z555 91),Z3832,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1325,Z5018,Z1325,Z1325⟩,⟨Z2236,(R Z6246 u88 88),Z2236,Z2236⟩,⟨(R u121 Z2934 121),Z7366,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z689,Z4166,Z689,Z689⟩,⟨Z1473,Z5154,Z1473,Z1473⟩,⟨Z2389,(R (R (R Z6721 u34 34) u70 70) u98 98),Z2389,Z2389⟩,⟨(R u121 Z3142 121),(R (R Z7663 u88 88) u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3372,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z868 65),Z4464,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨(R (R Z1787 u33 33) u39 39),Z5409,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2641,(R (R Z6980 u70 70) u88 88),Z2641,Z2641⟩⟩,⟨⟨Z406,Z3615,Z406,Z406⟩,⟨Z1094,Z4672,Z1094,Z1094⟩,⟨Z2117,Z5799,Z2117,Z2117⟩,⟨(R Z2800 u102 102),(R Z7194 u104 104),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z598,Z3876,Z598,Z598⟩,⟨(R u27 Z1365 27),Z5069,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2258,(R (R Z6462 u88 88) u104 104),Z2258,Z2258⟩,⟨(R u57 Z2950 57),(R (R (R Z7445 u34 34) u98 98) u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z720,Z4204,Z720,Z720⟩,⟨Z1507,Z5177,Z1507,Z1507⟩,⟨Z2436,(R (R Z6829 u34 34) u98 98),Z2436,Z2436⟩,⟨(R u128 Z3187 128),Z7712,(R u128 Z3187 128),(R u128 Z3187 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3436,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z922 86),Z4524,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1835,Z5548,Z1835,Z1835⟩,⟨Z2659,(R Z7005 u70 70),Z2659,Z2659⟩⟩,⟨⟨Z482,Z3692,Z482,Z482⟩,⟨Z1158,Z4712,Z1158,Z1158⟩,⟨(R Z2168 u98 98),(R Z6058 u70 70),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2859,(R (R Z7254 u34 34) u98 98),Z2859,Z2859⟩⟩,⟨⟨Z618,Z4078,Z618,Z618⟩,⟨(R u91 Z1391 91),Z5104,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2274,(R (R Z6543 u34 34) u98 98),Z2274,Z2274⟩,⟨(R u121 Z2982 121),(R (R Z7524 u34 34) u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z758,Z4248,Z758,Z758⟩,⟨(R u86 Z1537 86),Z5225,(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨Z2474,Z6865,Z2474,Z2474⟩,⟨(R Z3233 u64 64),(R (R (R Z7746 u34 34) u98 98) u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3493,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z985,Z4572,Z985,Z985⟩,⟨(R u101 Z1894 101),Z5648,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2681,Z7049,Z2681,Z2681⟩⟩,⟨⟨Z506,Z3758,Z506,Z506⟩,⟨Z1208,Z4966,Z1208,Z1208⟩,⟨Z2220,Z6142,Z2220,Z2220⟩,⟨(R u128 Z2890 128),(R (R Z7335 u88 88) u104 104),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨Z673,Z4126,Z673,Z673⟩,⟨(R u91 Z1423 91),Z5125,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u38 Z2346 38),(R Z6572 u104 104),(R u38 Z2346 38),(R u38 Z2346 38)⟩,⟨(R u128 Z3089 128),(R (R (R Z7633 u34 34) u88 88) u98 98),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z780,Z4300,Z780,Z780⟩,⟨(R u27 Z1566 27),Z5347,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2565 u34 34),(R (R (R Z6907 u34 34) u70 70) u98 98),(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨(R u128 Z3295 128),(R Z7769 u104 104),(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3316 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u72 Z817 72),Z4422,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R Z1632 u64 64),Z5383,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨Z2606,(R (R Z6947 u70 70) u88 88),Z2606,Z2606⟩⟩,⟨⟨(R u72 Z331 72),Z3570,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1037 u88 88),Z4636,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u101 Z2000 101),Z5768,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u101 Z2738 101),Z7142,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z565,Z3858,Z565,Z565⟩,⟨Z1332,Z5029,Z1332,Z1332⟩,⟨Z2240,(R Z6262 u104 104),Z2240,Z2240⟩,⟨(R u121 Z2938 121),(R Z7374 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z695,Z4176,Z695,Z695⟩,⟨Z1489,Z5159,Z1489,Z1489⟩,⟨(R (R Z2406 u39 39) u45 45),(R Z6726 u70 70),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3155,(R Z7679 u88 88),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3378,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z904 u22 22),Z4476,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1811,Z5415,Z1811,Z1811⟩,⟨Z2647,(R Z6988 u70 70),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z434 65),Z3619,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u86 Z1139 86),Z4680,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z2140,Z5857,Z2140,Z2140⟩,⟨Z2815,(R (R Z7230 u88 88) u104 104),Z2815,Z2815⟩⟩,⟨⟨Z604,Z3882,Z604,Z604⟩,⟨(R u91 Z1378 91),Z5074,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2262,(R Z6476 u88 88),Z2262,Z2262⟩,⟨(R u57 Z2954 57),(R (R Z7449 u34 34) u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z724,Z4216,Z724,Z724⟩,⟨Z1516,Z5182,Z1516,Z1516⟩,⟨Z2442,(R (R Z6841 u34 34) u98 98),Z2442,Z2442⟩,⟨(R u128 Z3195 128),(R (R (R Z7733 u34 34) u98 98) u104 104),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3443,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u86 Z928 86),Z4532,(R u86 Z928 86),(R u86 Z928 86)⟩,⟨(R Z1842 u34 34),Z5588,(R Z1842 u34 34),(R Z1842 u34 34)⟩,⟨Z2663,(R (R Z7011 u70 70) u104 104),Z2663,Z2663⟩⟩,⟨⟨Z488,Z3708,Z488,Z488⟩,⟨Z1187,Z4728,Z1187,Z1187⟩,⟨Z2177,(R (R (R Z6064 u34 34) u70 70) u98 98),Z2177,Z2177⟩,⟨Z2865,Z7280,Z2865,Z2865⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z4092,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R u27 Z1395 27),Z5109,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2310 101),(R (R Z6548 u34 34) u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7529 u34 34) u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z764,Z4264,Z764,Z764⟩,⟨(R u86 Z1543 86),Z5269,(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨Z2488,(R Z6887 u70 70),Z2488,Z2488⟩,⟨(R u128 Z3241 128),(R (R Z7751 u34 34) u98 98),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3517,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1001,Z4580,Z1001,Z1001⟩,⟨(R u101 Z1899 101),Z5670,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2686,(R Z7087 u104 104),Z2686,Z2686⟩⟩,⟨⟨Z510,Z3780,Z510,Z510⟩,⟨(R (R Z1224 u8 8) u22 22),Z4973,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨Z2224,Z6160,Z2224,Z2224⟩,⟨(R u57 Z2916 57),(R Z7340 u88 88),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z677,Z4140,Z677,Z677⟩,⟨(R u91 Z1427 91),Z5131,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2365,(R Z6610 u104 104),Z2365,Z2365⟩,⟨(R u128 Z3095 128),(R Z7640 u88 88),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨Z789,Z4372,Z789,Z789⟩,⟨(R u91 Z1584 91),Z5359,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2574,(R Z6914 u70 70),Z2574,Z2574⟩,⟨(R u128 Z3299 128),(R Z7799 u104 104),(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3339,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z822,Z4436,Z822,Z822⟩,⟨(R u128 Z1651 128),Z5394,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨Z2621,(R (R Z6971 u70 70) u88 88),Z2621,Z2621⟩⟩,⟨⟨Z352,Z3577,Z352,Z352⟩,⟨Z1042,Z4650,Z1042,Z1042⟩,⟨(R (R Z2036 u8 8) u39 39),Z5776,(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,⟨(R u101 Z2746 101),Z7154,(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨Z583,Z3862,Z583,Z583⟩,⟨Z1351,Z5057,Z1351,Z1351⟩,⟨Z2250,Z6274,Z2250,Z2250⟩,⟨(R u121 Z2942 121),(R Z7423 u88 88),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z704,Z4184,Z704,Z704⟩,⟨Z1496,Z5165,Z1496,Z1496⟩,⟨Z2427,(R (R Z6754 u34 34) u98 98),Z2427,Z2427⟩,⟨Z3178,(R (R (R Z7689 u34 34) u98 98) u104 104),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3388,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u86 Z910 86),Z4490,(R u86 Z910 86),(R u86 Z910 86)⟩,⟨Z1817,Z5532,Z1817,Z1817⟩,⟨Z2651,(R (R (R Z6994 u34 34) u70 70) u98 98),Z2651,Z2651⟩⟩,⟨⟨Z455,Z3647,Z455,Z455⟩,⟨(R (R u86 (R Z1145 u70 70) 86) u88 88),Z4688,(R (R u86 (R Z1145 u70 70) 86) u88 88),(R (R u86 (R Z1145 u70 70) 86) u88 88)⟩,⟨Z2150,(R Z5981 u88 88),Z2150,Z2150⟩,⟨Z2837,Z7242,Z2837,Z2837⟩⟩,⟨⟨Z608,Z4050,Z608,Z608⟩,⟨(R u91 Z1382 91),Z5081,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2266,Z6522,Z2266,Z2266⟩,⟨(R u121 Z2974 121),Z7469,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z733,Z4228,Z733,Z733⟩,⟨Z1527,Z5189,Z1527,Z1527⟩,⟨Z2453,(R (R Z6845 u34 34) u98 98),Z2453,Z2453⟩,⟨(R u128 Z3199 128),(R (R Z7737 u34 34) u98 98),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3456,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z941 27),Z4544,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1854,Z5610,Z1854,Z1854⟩,⟨Z2667,(R Z7019 u70 70),Z2667,Z2667⟩⟩,⟨⟨Z495,Z3719,Z495,Z495⟩,⟨Z1193,Z4938,Z1193,Z1193⟩,⟨Z2198,(R (R Z6072 u70 70) u104 104),Z2198,Z2198⟩,⟨Z2872,Z7296,Z2872,Z2872⟩⟩,⟨⟨Z660,Z4100,Z660,Z660⟩,⟨(R u27 Z1399 27),Z5113,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2317 101),(R (R Z6554 u34 34) u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7568 u34 34) u88 88) u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z771,Z4276,Z771,Z771⟩,⟨Z1549,Z5299,Z1549,Z1549⟩,⟨(R u121 Z2529 121),(R (R Z6893 u70 70) u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3251,(R (R Z7756 u34 34) u98 98),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3524,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1009,Z4596,Z1009,Z1009⟩,⟨(R (R u101 Z1904 101) u102 102),Z5711,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2690,(R Z7112 u88 88),Z2690,Z2690⟩⟩,⟨⟨(R u27 Z522 27),Z3800,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5004,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2228,(R (R Z6196 u34 34) u98 98),Z2228,Z2228⟩,⟨(R u57 Z2924 57),Z7350,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z681,Z4148,Z681,Z681⟩,⟨Z1446,Z5136,Z1446,Z1446⟩,⟨Z2374,Z6638,Z2374,Z2374⟩,⟨Z3105,(R (R (R Z7646 u34 34) u88 88) u98 98),Z3105,Z3105⟩⟩,⟨⟨(R Z798 u8 8),Z4384,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1591 91),Z5366,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2585,(R (R (R Z6922 u34 34) u70 70) u98 98),Z2585,Z2585⟩,⟨(R u128 Z3303 128),(R Z7809 u104 104),(R u128 Z3303 128),(R u128 Z3303 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3353,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z836 1),Z4452,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5403,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2630,(R (R Z6975 u70 70) u88 88),Z2630,Z2630⟩⟩,⟨⟨(R (R (R u72 (R Z402 u70 70) 72) u88 88) u104 104),Z3595,(R (R (R u72 (R Z402 u70 70) 72) u88 88) u104 104),(R (R (R u72 (R Z402 u70 70) 72) u88 88) u104 104)⟩,⟨(R (R Z1068 u5 5) u53 53),Z4660,(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨(R u121 Z2102 121),Z5783,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u86 Z2783 86),(R (R Z7178 u34 34) u98 98),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨Z592,Z3868,Z592,Z592⟩,⟨Z1355,Z5064,Z1355,Z1355⟩,⟨Z2254,Z6332,Z2254,Z2254⟩,⟨Z2946,(R Z7429 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z713,Z4192,Z713,Z713⟩,⟨Z1501,Z5173,Z1501,Z1501⟩,⟨Z2432,(R (R Z6796 u34 34) u98 98),Z2432,Z2432⟩,⟨(R Z3182 u64 64),(R (R Z7693 u34 34) u98 98),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3417,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u86 Z916 86),Z4506,(R u86 Z916 86),(R u86 Z916 86)⟩,⟨Z1825,Z5543,Z1825,Z1825⟩,⟨Z2655,(R (R (R Z6998 u34 34) u70 70) u98 98),Z2655,Z2655⟩⟩,⟨⟨Z475,Z3660,Z475,Z475⟩,⟨Z1152,Z4700,Z1152,Z1152⟩,⟨Z2162,(R Z6034 u70 70),Z2162,Z2162⟩,⟨Z2853,(R (R Z7250 u34 34) u98 98),Z2853,Z2853⟩⟩,⟨⟨Z612,Z4060,Z612,Z612⟩,⟨(R u91 Z1387 91),Z5085,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2270,(R (R (R Z6538 u34 34) u98 98) u104 104),Z2270,Z2270⟩,⟨(R u121 Z2978 121),(R (R Z7491 u34 34) u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z753,Z4240,Z753,Z753⟩,⟨(R u86 Z1531 86),Z5198,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2465,Z6852,Z2465,Z2465⟩,⟨Z3204,(R (R (R Z7742 u34 34) u98 98) u104 104),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3475,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z971 91),Z4560,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1867 u98 98) u104 104),Z5634,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2676,(R Z7028 u70 70),Z2676,Z2676⟩⟩,⟨⟨Z500,Z3754,Z500,Z500⟩,⟨(R Z1197 u88 88),Z4947,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2211,(R Z6084 u70 70),Z2211,Z2211⟩,⟨(R Z2881 u64 64),Z7304,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z669,Z4116,Z669,Z669⟩,⟨(R u27 Z1403 27),Z5117,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2329,(R (R Z6561 u34 34) u98 98),Z2329,Z2329⟩,⟨(R Z3074 u64 64),(R (R (R Z7589 u34 34) u98 98) u104 104),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z775,Z4288,Z775,Z775⟩,⟨(R u27 Z1559 27),Z5334,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2554,(R Z6902 u70 70),Z2554,Z2554⟩,⟨(R u128 Z3291 128),(R (R Z7761 u34 34) u98 98),(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3546,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1018,Z4608,Z1018,Z1018⟩,⟨(R u38 (R u37 Z1913 37) 38),Z5742,(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨Z2694,Z7124,Z2694,Z2694⟩⟩,⟨⟨(R u91 Z546 91),Z3824,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5013,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2232,Z6208,Z2232,Z2232⟩,⟨(R u121 Z2930 121),(R (R Z7357 u34 34) u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z685,Z4156,Z685,Z685⟩,⟨Z1457,Z5150,Z1457,Z1457⟩,⟨(R Z2380 u102 102),(R Z6714 u70 70),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 Z3132 121),(R (R (R Z7650 u34 34) u88 88) u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u72 Z805 72),Z4396,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R u91 Z1598 91),Z5375,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2592 u98 98),(R Z6928 u70 70),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨(R u128 Z3308 128),Z7824,(R u128 Z3308 128),(R u128 Z3308 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30201 ok30201)
