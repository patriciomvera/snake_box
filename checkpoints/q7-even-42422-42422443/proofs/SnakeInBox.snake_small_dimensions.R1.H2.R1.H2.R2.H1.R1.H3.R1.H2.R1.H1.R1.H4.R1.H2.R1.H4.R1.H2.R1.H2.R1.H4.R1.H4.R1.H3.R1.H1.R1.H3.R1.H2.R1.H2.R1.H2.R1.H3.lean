import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s37215 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023841377) (lf 8117306059743079727116) (lf 57349)) (node (lf 125906229436579) (lf 963864887586111532) (lf 8191345250811324891172) (lf 125906229436579)) (node (lf 12953575611) (lf 9297942731852075089960) (lf 12953575611) (lf 12953575611)) (node (lf 15772475619) (lf 1112510063635562508) (lf 15772475619) (lf 15772475619))) (node (node (lf 900812294652502150) (lf 3326223) (lf 96760244731918) (lf 900812294652502150)) (node (lf 26941055082509) (lf 5829873772398985314328) (lf 1071986461069115480) (lf 26941055082509)) (node (lf 13490512009) (lf 8265096202707324796972) (lf 13490512009) (lf 13490512009)) (node (lf 16846282987) (lf 135805524607008) (lf 16846282987) (lf 16846282987))) (node (node (lf 1677910035) (lf 3260747) (lf 1071938082556870676) (lf 1677910035)) (node (lf 8855301943827497320616) (lf 9298239960631389061144) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16443416725) (lf 9298167921729048674362) (lf 16443416725) (lf 16443416725)) (node (lf 17248952557) (lf 792708304429236232) (lf 17248952557) (lf 17248952557))) (node (node (lf 51131384569869) (lf 702645114081869848) (lf 9445795899922336022554) (lf 51131384569869)) (node (lf 16711622809) (lf 9297915704756752678942) (lf 16711622809) (lf 16711622809)) (node (lf 105181121517887267174711324) (lf 9150621006130030886998) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 16980599003) (lf 891787498916200456) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1204359) (lf 141304359002361) (lf 8707709956493916209164) (lf 1204359)) (node (lf 11342766243) (lf 837768491234181172) (lf 8781541988576371720240) (lf 11342766243)) (node (lf 96716463925156082222497824) (lf 9150449844055423057960) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 6913024071) (lf 135801497583630) (lf 6913024071) (lf 6913024071))) (node (node (lf 2214715405) (lf 3244315) (lf 1071946878649925646) (lf 2214715405)) (node (lf 130303739076749) (lf 9150296712871999160344) (lf 130303739076749) (lf 130303739076749)) (node (lf 1925339) (lf 9297969756748374245422) (lf 1925339) (lf 1925339)) (node (lf 139104396091621) (lf 98418102566960) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 48929945329673) (lf 3211615) (lf 9445624759837960749076) (lf 48929945329673)) (node (lf 93091568025198314593337364) (lf 7822176177757792567324) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106603593) (lf 9371846814931498893376) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056403) (lf 8117233999950018412552) (lf 2056403) (lf 2056403))) (node (node (lf 1302559) (lf 1134990677303123992) (lf 1071953475719790624) (lf 1302559)) (node (lf 68723839311931) (lf 7084387480700872769566) (lf 68723839311931) (lf 68723839311931)) (node (lf 1826911) (lf 9298276031209849946212) (lf 1826911) (lf 1826911)) (node (lf 68726792364093) (lf 666609712007069708) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 10000375941) (lf 141303956250849) (lf 8781641047976964751372) (lf 10000375941)) (node (lf 89462576903014139050622984) (lf 1135012668542779456) (lf 8117459208518689669180) (lf 89462576903014139050622984)) (node (lf 1153027620096901296) (lf 8855446054063609479208) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7584145481) (lf 130849266098190) (lf 7584145481) (lf 7584145481))) (node (node (lf 1812127763) (lf 3260715) (lf 1153024867290284046) (lf 1812127763)) (node (lf 61027123585039) (lf 8265006119719660945432) (lf 61027123585039) (lf 61027123585039)) (node (lf 1958095) (lf 8486529190285791756334) (lf 1958095) (lf 1958095)) (node (lf 110621361578709332567638062) (lf 1153030368271532102) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 32437673631771) (lf 3211631) (lf 8191093043734633545754) (lf 32437673631771)) (node (lf 1515699) (lf 8486340029205837201436) (lf 1515699) (lf 1515699)) (node (lf 53332287234073) (lf 9298239982621621616704) (lf 53332287234073) (lf 53332287234073)) (node (lf 16712114389) (lf 846751500763136008) (lf 16712114389) (lf 16712114389))) (node (node (lf 53328528793625) (lf 1134992877333479452) (lf 122052099637280) (lf 53328528793625)) (node (lf 106115557187757) (lf 8265105202209998159902) (lf 106115557187757) (lf 106115557187757)) (node (lf 140202833862871) (lf 98415417753608) (lf 140202833862871) (lf 140202833862871)) (node (lf 139104664527069) (lf 6936642381429482881036) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 999880487445102606) (lf 13356032135)) (node (lf 1342104577880981538) (lf 1144031962425442390) (lf 9445732868219250393148) (lf 1342104577880981538)) (node (lf 98531217785703672605851654) (lf 8486285994806401679404) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282160192310947151912) (lf 999897533902471194) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 83418980840616371454885892) (lf 3350935) (lf 1062971565098647566) (lf 83418980840616371454885892)) (node (lf 4362477613) (lf 9150539907251877609496) (lf 4362477613) (lf 4362477613)) (node (lf 14698586323) (lf 9150548929844295155764) (lf 14698586323) (lf 14698586323)) (node (lf 7584211053) (lf 5682227753418909384712) (lf 7584211053) (lf 7584211053))) (node (node (lf 51129505521691) (lf 3219847) (lf 9445579727140221845530) (lf 51129505521691)) (node (lf 3825639465) (lf 9150593952646429409308) (lf 3825639465) (lf 3825639465)) (node (lf 14832853147) (lf 9150620998433449492552) (lf 14832853147) (lf 14832853147)) (node (lf 2039929) (lf 9445471630853560107016) (lf 2039929) (lf 2039929))) (node (node (lf 15235063971) (lf 1134993976845107230) (lf 792723700276658212) (lf 15235063971)) (node (lf 139100905971885) (lf 9298239963929923944478) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332690018337) (lf 76973800013836) (lf 53332690018337) (lf 53332690018337)) (node (lf 141304358985967) (lf 8707556834106585333772) (lf 141304358985967) (lf 141304358985967))))) (node (node (node (node (lf 155655) (lf 70927023808577) (lf 6936768482219049484300) (lf 155655)) (node (lf 125905424130181) (lf 1080958477897957420) (lf 8781713118765142343716) (lf 125905424130181)) (node (lf 12819325103) (lf 9150395800859894513704) (lf 12819325103) (lf 12819325103)) (node (lf 1876069) (lf 1071933684510515212) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 3391763) (lf 120952453333006) (lf 1155085)) (node (lf 33538124849165) (lf 8264843990133075312664) (lf 8781650099156684619868) (lf 33538124849165)) (node (lf 630851) (lf 9371909854331165917228) (lf 630851) (lf 630851)) (node (lf 68726792478821) (lf 140749501890592) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 10671562903) (lf 3211609) (lf 8707601874500905631764) (lf 10671562903)) (node (lf 1080969475564863656) (lf 6198817663272125448220) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 52232775721031) (lf 8855473085556978401338) (lf 52232775721031) (lf 52232775721031)) (node (lf 1153054011731837104) (lf 990866690986328072) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 103914386186381) (lf 783709907374686232) (lf 90165859352608) (lf 103914386186381)) (node (lf 105016045559963) (lf 6862972508620426952734) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709890977949) (lf 8855464099248444571744) (lf 123709890977949) (lf 123709890977949)) (node (lf 17114816699) (lf 999873890375893000) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1335443) (lf 141304358969585) (lf 8117459182130410602508) (lf 1335443)) (node (lf 11745419427) (lf 1026922978950807610) (lf 1062946276331159600) (lf 11745419427)) (node (lf 96718788228421268019740704) (lf 8265042157312772997160) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 131407143526599) (lf 108863664209934) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 3288604687) (lf 3178789) (lf 96762929217550) (lf 3288604687)) (node (lf 1062946280693858444) (lf 7895963151853741735960) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7315628109) (lf 9297996778346138517550) (lf 7315628109) (lf 7315628109)) (node (lf 1135039063399416036) (lf 1071955129416925232) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 84628054144109948558278664) (lf 3342687) (lf 738675003700281370) (lf 84628054144109948558278664)) (node (lf 103916265447573) (lf 8855193845887406506012) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526963769431) (lf 8412724209487914467392) (lf 66526963769431) (lf 66526963769431)) (node (lf 1728691) (lf 9445399573259522048008) (lf 1728691) (lf 1728691))) (node (node (lf 52231030448159) (lf 774704907143184412) (lf 990895278289027104) (lf 52231030448159)) (node (lf 68723570860077) (lf 9150422816960100646942) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690001951) (lf 9372081023002843512934) (lf 53332690001951) (lf 53332690001951)) (node (lf 114852675792886373586534460) (lf 792710503452491788) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1220741) (lf 9482770506747171700960) (lf 9445732841830971326476) (lf 1220741)) (node (lf 101716705222821) (lf 1035937874786959432) (lf 9445624781828193304636) (lf 101716705222821)) (node (lf 14295834757) (lf 8855464068462118993960) (lf 14295834757) (lf 14295834757)) (node (lf 6912811049) (lf 140754065293326) (lf 6912811049) (lf 6912811049))) (node (node (lf 14161191059) (lf 3375413) (lf 1062958370958917646) (lf 14161191059)) (node (lf 1071961176731410598) (lf 7896107267041817853976) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 15101190345) (lf 9298194936729743179822) (lf 15101190345) (lf 15101190345)) (node (lf 140203907735787) (lf 999920075568562268) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10404369013426501156891) (lf 3342703) (lf 7305703371390492999706) (lf 10404369013426501156891)) (node (lf 2023609) (lf 7896107269240841109532) (lf 2023609) (lf 2023609)) (node (lf 103971162662587912732344344) (lf 9372081002112122585152) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16980549813) (lf 999873890375434248) (lf 16980549813) (lf 16980549813))) (node (node (lf 2214830105) (lf 783713205909569566) (lf 999920069864292384) (lf 2214830105)) (node (lf 103916399665309) (lf 9150548917749667250206) (lf 103916399665309) (lf 103916399665309)) (node (lf 140202699579551) (lf 792708304630841352) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445872513900345131228) (lf 8191020978444014092300) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2751668233) (lf 3227913) (lf 84664543035406) (lf 2751668233)) (node (lf 1417261) (lf 1144037459983581280) (lf 990900775847395398) (lf 1417261)) (node (lf 127007083520135) (lf 9371729710346070769708) (lf 127007083520135) (lf 127007083520135)) (node (lf 1925227) (lf 103366105989152) (lf 1925227) (lf 1925227))) (node (node (lf 117108525670547) (lf 3473729) (lf 1153051255569743886) (lf 117108525670547)) (node (lf 91882494649641645491191848) (lf 9150548914451132366872) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 981902380739747986) (lf 9371954894725486215220) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 7584210993) (lf 6936606350433440595976) (lf 7584210993) (lf 7584210993))) (node (node (lf 33537051025421) (lf 3539325) (lf 8707755000186771390490) (lf 33537051025421)) (node (lf 8120705081) (lf 9298185919634883772444) (lf 8120705081) (lf 8120705081)) (node (lf 14698569883) (lf 9298276015816687157320) (lf 14698569883) (lf 14698569883)) (node (lf 113643749955258445950812216) (lf 8117360100739585015816) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 55528357437477) (lf 837761898996252712) (lf 846766895805202468) (lf 55528357437477)) (node (lf 9298023808194401697964) (lf 8412490009113151242280) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 70925010313249) (lf 98415686189068) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304358887615) (lf 846753699786391564) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 548883) (lf 70926889590881) (lf 8191147079233580695564) (lf 548883)) (node (lf 8412526040113757855906) (lf 837765197531136046) (lf 8117414165925346115632) (lf 8412526040113757855906)) (node (lf 17114325167) (lf 8855274917277769089064) (lf 17114325167) (lf 17114325167)) (node (lf 15369789605) (lf 98416625664014) (lf 15369789605) (lf 15369789605))) (node (node (lf 85771370446980) (lf 3277077) (lf 140746078552078) (lf 85771370446980)) (node (lf 103915728511141) (lf 6420178589958019465240) (lf 9445804943405474496604) (lf 103915728511141)) (node (lf 876623) (lf 9150611975841031946284) (lf 876623) (lf 876623)) (node (lf 110016824881924623630630956) (lf 999897534573559844) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10671546503) (lf 3342681) (lf 8191147083631627206676) (lf 10671546503)) (node (lf 417811) (lf 8264852999531353325596) (lf 417811) (lf 417811)) (node (lf 122609976631495) (lf 9298239979323086733370) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007267) (lf 1152996279987585032) (lf 2007267) (lf 2007267))) (node (node (lf 121506572181645) (lf 900803497686532120) (lf 1071946878649925664) (lf 121506572181645)) (node (lf 855787295844221082) (lf 7822230222052832739358) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123709890928797) (lf 9150666047623862812768) (lf 123709890928797) (lf 123709890928797)) (node (lf 2072701) (lf 8191345235418162102280) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2483101701) (lf 141304358904001) (lf 9445624755439914237964) (lf 2483101701)) (node (lf 15503515783) (lf 1144016569262653498) (lf 8707854091473201627184) (lf 15503515783)) (node (lf 106115557171377) (lf 9150485872852442087464) (lf 106115557171377) (lf 106115557171377)) (node (lf 1108012517094375590) (lf 120958292295694) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 3288604681) (lf 3309861) (lf 1071953475719790606) (lf 3288604681)) (node (lf 3288719375) (lf 8264916047727113371672) (lf 3288719375) (lf 3288719375)) (node (lf 6375989319) (lf 8486367060699206123566) (lf 6375989319) (lf 6375989319)) (node (lf 1135039063399366828) (lf 1112510066856788028) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 101715094446217) (lf 3309929) (lf 84668301180954) (lf 101715094446217)) (node (lf 134702322458773) (lf 9150359765465805717532) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526426882073) (lf 8855464081656258527296) (lf 66526426882073) (lf 66526426882073)) (node (lf 8121131093) (lf 6936669400828223897608) (lf 8121131093) (lf 8121131093))) (node (node (lf 104464276209814) (lf 900805696709787676) (lf 1153024867290284064) (lf 104464276209814)) (node (lf 68723839311901) (lf 8486367051903113101342) (lf 68723839311901) (lf 68723839311901)) (node (lf 69825364353055) (lf 9372081032898448162936) (lf 69825364353055) (lf 69825364353055)) (node (lf 139105067180253) (lf 990868890009583628) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 4764803079) (lf 9482770504547611443392) (lf 693635708220506126) (lf 4764803079)) (node (lf 6789194545579406164104) (lf 1026937272601968724) (lf 1071960072789884988) (lf 6789194545579406164104)) (node (lf 14228717700) (lf 9150620980841263448104) (lf 14228717700) (lf 14228717700)) (node (lf 8121000009) (lf 1071938082557026324) (lf 8121000009) (lf 8121000009))) (node (node (lf 1220629) (lf 3359031) (lf 122052099637262) (lf 1220629)) (node (lf 130854635823270) (lf 8855337958876459368472) (lf 130854635823270) (lf 130854635823270)) (node (lf 131956429406408) (lf 8264979113515059462196) (lf 131956429406408) (lf 131956429406408)) (node (lf 140203907735759) (lf 1071978769118249054) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 8043492070650799079562) (lf 3391859) (lf 8781442897289941483546) (lf 8043492070650799079562)) (node (lf 1564839) (lf 8412670146501176623132) (lf 1564839) (lf 1564839)) (node (lf 1794139) (lf 9150548940839411433544) (lf 1794139) (lf 1794139)) (node (lf 991351) (lf 6493992579054663139336) (lf 991351) (lf 991351))) (node (node (lf 53330676293661) (lf 900806796221415454) (lf 1062971565098647584) (lf 53330676293661)) (node (lf 139100906021021) (lf 9150593953745941037086) (lf 139100906021021) (lf 139100906021021)) (node (lf 9371954918371161129118) (lf 846775145363636232) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9335178535360133824700) (lf 693631310576697356) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 92919001325703) (lf 3195149) (lf 891797393312530446) (lf 92919001325703)) (node (lf 7315267629) (lf 1144039659006836836) (lf 8707863110767084290118) (lf 7315267629)) (node (lf 1035945575462789254) (lf 9297969755648862617644) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 893035) (lf 16576610336) (lf 893035) (lf 893035))) (node (node (lf 99516071190661) (lf 3211591) (lf 738671705165398036) (lf 99516071190661)) (node (lf 106114751783081) (lf 9150593950447406153752) (lf 106114751783081) (lf 106114751783081)) (node (lf 64327672078421) (lf 9372026952319524274228) (lf 64327672078421) (lf 64327672078421)) (node (lf 8657969201) (lf 8190984947447971807240) (lf 8657969201) (lf 8657969201))) (node (node (lf 33537319477269) (lf 3441023) (lf 1071941381092212762) (lf 33537319477269)) (node (lf 12416622761) (lf 9150666010240467468316) (lf 12416622761) (lf 12416622761)) (node (lf 68725987057749) (lf 9150548947436481200212) (lf 68725987057749) (lf 68725987057749)) (node (lf 136905708437688) (lf 9445525674049088651272) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 88255274378863047984037892) (lf 1080956278874701864) (lf 8781496945983028166692) (lf 88255274378863047984037892)) (node (lf 9298023808193998979228) (lf 9371720700947792756776) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 141302345490653) (lf 1112485874379390988) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445881521099734106334) (lf 999876089398689804) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1138821) (lf 70926621089857) (lf 7305757406889440149516) (lf 1138821)) (node (lf 8412526040113757855876) (lf 1026916381881040942) (lf 9445579739234849751088) (lf 8412526040113757855876)) (node (lf 35738221944865) (lf 8265006128515753967656) (lf 35738221944865) (lf 35738221944865)) (node (lf 16443547813) (lf 98417296834574) (lf 16443547813) (lf 16443547813))) (node (node (lf 3154239495) (lf 3424537) (lf 90165859352590) (lf 3154239495)) (node (lf 130304812916909) (lf 7822131139562495524888) (lf 130304812916909) (lf 130304812916909)) (node (lf 12175328519692063703106) (lf 9150666019036560490540) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 110016824881924623227781164) (lf 1153019921904435236) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1253401) (lf 3277149) (lf 8191201126827155750932) (lf 1253401)) (node (lf 1466515) (lf 6346436651858344083484) (lf 1466515) (lf 1466515)) (node (lf 1108003719927611542) (lf 7896107289032050409536) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023651) (lf 6493920521460625080328) (lf 2023651) (lf 2023651))) (node (node (lf 990878240020267148) (lf 1035911486507892760) (lf 96762929217568) (lf 990878240020267148)) (node (lf 1548349) (lf 8855247890182446678046) (lf 1548349) (lf 1548349)) (node (lf 1008927827197329564) (lf 9150621013826612281444) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 70926889492573) (lf 8707863076682223829000) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 9463472261) (lf 141304224751809) (lf 1071933684510818316) (lf 9463472261)) (node (lf 3288670245) (lf 1008911878976176192) (lf 9445732861622180626480) (lf 3288670245)) (node (lf 9445602264933595545776) (lf 8265096200508301541416) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8121016421) (lf 129749620252686) (lf 8121016421) (lf 8121016421))) (node (node (lf 1225005489071423496) (lf 3424553) (lf 990895278289027086) (lf 1225005489071423496)) (node (lf 7449468967) (lf 8855247886883911794712) (lf 7449468967) (lf 7449468967)) (node (lf 6375989263) (lf 8412616113201252728878) (lf 6375989263) (lf 6375989263)) (node (lf 69826572574767) (lf 990900781685899334) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 828746454143238280) (lf 3260781) (lf 1071941381091754010) (lf 828746454143238280)) (node (lf 9002839869819446395028) (lf 9150368772665060474908) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426865737) (lf 8855473088855513284672) (lf 66526426865737) (lf 66526426865737)) (node (lf 7852564533) (lf 8707556831907562078216) (lf 7852564533) (lf 7852564533))) (node (node (lf 999903581552459926) (lf 1026906486276390940) (lf 1062958370958917664) (lf 999903581552459926)) (node (lf 95509714830349899919622172) (lf 8265042151815214858270) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 105785658228184424395685918) (lf 98415417606152) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304224719037) (lf 1152998479010840588) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 10134560903) (lf 3227907) (lf 846758097832804366) (lf 10134560903)) (node (lf 828759099802173576) (lf 1008923973604081750) (lf 8781641074365243818044) (lf 828759099802173576)) (node (lf 1630279) (lf 9298275998224501112872) (lf 1630279) (lf 1630279)) (node (lf 8121098281) (lf 84670381555738) (lf 8121098281) (lf 8121098281))) (node (node (lf 46732801187861) (lf 3178813) (lf 999920069864292366) (lf 46732801187861)) (node (lf 62125695688745) (lf 7896161310237346398232) (lf 62125695688745) (lf 62125695688745)) (node (lf 16107962568) (lf 8486367063997741006900) (lf 16107962568) (lf 16107962568)) (node (lf 8855513644349823500462) (lf 1153051258992459884) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1286173) (lf 3408249) (lf 8117414153830718210074) (lf 1286173)) (node (lf 2023591) (lf 9150548916650155622428) (lf 2023591) (lf 2023591)) (node (lf 6376087579) (lf 8486529204579442917448) (lf 6376087579) (lf 6376087579)) (node (lf 2040055) (lf 8117306057544056471560) (lf 2040055) (lf 2040055))) (node (node (lf 6510092321) (lf 1026907585788018718) (lf 1153051255569743904) (lf 6510092321)) (node (lf 106115557073053) (lf 9371972897029367824414) (lf 106115557073053) (lf 106115557073053)) (node (lf 53332690051161) (lf 1071955126732570632) (lf 53332690051161) (lf 53332690051161)) (node (lf 115457138711704186634747966) (lf 7305604284502109274124) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 756688309476966532) (lf 3326221) (lf 1062934181702746126) (lf 756688309476966532)) (node (lf 4094009357) (lf 1135039056821846128) (lf 1062970465587003480) (lf 4094009357)) (node (lf 48933166964745) (lf 8412616112101741101100) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040960235) (lf 122057803939872) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822122132367603810436) (lf 3342663) (lf 81369766297620) (lf 7822122132367603810436)) (node (lf 132503030833321) (lf 9298185917435860516888) (lf 132503030833321) (lf 132503030833321)) (node (lf 14295916693) (lf 9150485882748046737466) (lf 14295916693) (lf 14295916693)) (node (lf 132507192107185) (lf 666607512983814152) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 51131384602653) (lf 3309953) (lf 8781641055673546145818) (lf 51131384602653)) (node (lf 12953526425) (lf 9372062967922403770396) (lf 12953526425) (lf 12953526425)) (node (lf 105181121531399715726983244) (lf 8855446079352376918102) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 8389615675) (lf 8191201120230085984264) (lf 8389615675) (lf 8389615675))) (node (node (lf 99517145063587) (lf 837764098019508268) (lf 8707755005684329529380) (lf 99517145063587)) (node (lf 8523358271) (lf 8264925063722461151272) (lf 8523358271) (lf 8523358271)) (node (lf 106993846205060452603936802) (lf 1112497969007476748) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 9408965512754617893054) (lf 6493992581253686394892) (lf 9408965512754617893054) (lf 9408965512754617893054)))))) (node (node (node (node (node (lf 155653) (lf 70927023841345) (lf 8191093036038052151308) (lf 155653)) (node (lf 99517413531813) (lf 1008900883859898412) (lf 8707854084876131860516) (lf 99517413531813)) (node (lf 12953575599) (lf 9371729708147047514152) (lf 12953575599) (lf 12953575599)) (node (lf 15504007331) (lf 999897532962947084) (lf 15504007331) (lf 15504007331))) (node (node (lf 900812294652502148) (lf 3440913) (lf 103358119804942) (lf 900812294652502148)) (node (lf 59926672416805) (lf 6641530511643681980440) (lf 1153051255569743960) (lf 59926672416805)) (node (lf 13490512009) (lf 8486457131592242069548) (lf 13490512009) (lf 13490512009)) (node (lf 1126030764565946594) (lf 130849266098208) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 2080579607) (lf 3293515) (lf 1153002877057499156) (lf 2080579607)) (node (lf 1080961229026328744) (lf 9372026936926361485336) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1098999269653364884) (lf 9150611983537613340730) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141303419347121) (lf 846751500762988552) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 86322065875085) (lf 711652313336627224) (lf 792723697592205344) (lf 86322065875085)) (node (lf 1531963) (lf 7895981169550786134046) (lf 1531963) (lf 1531963)) (node (lf 105181121531399715324264476) (lf 9298194958719975735382) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 16980598971) (lf 8117459179931387346952) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1335431) (lf 141304359002353) (lf 8781496932788888633356) (lf 1335431)) (node (lf 11745435815) (lf 1026919680415924276) (lf 9445624775231123537968) (lf 11745435815)) (node (lf 96718788228421268288241712) (lf 9298023796645367906344) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7449927751) (lf 103366105989134) (lf 7449927751) (lf 7449927751))) (node (node (lf 3288457229) (lf 3277083) (lf 1153011673150554126) (lf 3288457229)) (node (lf 130304812884109) (lf 9297870665461944008728) (lf 130304812884109) (lf 130304812884109)) (node (lf 1794187) (lf 7084387489496965791790) (lf 1794187) (lf 1794187)) (node (lf 132507057823917) (lf 999897535378866224) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 48930482233353) (lf 3244383) (lf 1062930883168370708) (lf 48930482233353)) (node (lf 93091568007182266614972436) (lf 8264898035527627112476) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 66526426882133) (lf 8265105220901695832128) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056371) (lf 8191020976244990836744) (lf 2056371) (lf 2056371))) (node (node (lf 18144022454287) (lf 1143997877564981272) (lf 1153018270220419104) (lf 18144022454287)) (node (lf 33539064504349) (lf 8264979101420431556638) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332690034775) (lf 9150666050922397696102) (lf 53332690034775) (lf 53332690034775)) (node (lf 114852675792889672658419772) (lf 693631310173945868) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 11074117765) (lf 141303956250817) (lf 9445723834631716569100) (lf 11074117765)) (node (lf 97318121824421) (lf 1144019867797536832) (lf 8191246184813662093372) (lf 97318121824421)) (node (lf 581699) (lf 9150593959243499175976) (lf 581699) (lf 581699)) (node (lf 7584145449) (lf 130853897093134) (lf 7584145449) (lf 7584145449))) (node (node (lf 82814444134824463330082835) (lf 3309867) (lf 108857557303310) (lf 82814444134824463330082835)) (node (lf 131403519221927) (lf 8855301930079440338968) (lf 131403519221927) (lf 131403519221927)) (node (lf 14966972615) (lf 9150611976940543574062) (lf 14966972615) (lf 14966972615)) (node (lf 110621361578709332299202606) (lf 120958292295768) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 50031738740763) (lf 3244399) (lf 8707601877799440515098) (lf 50031738740763)) (node (lf 1564857) (lf 8855274910680699322396) (lf 1564857) (lf 1564857)) (node (lf 66526963769369) (lf 9372026958916594040896) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712114357) (lf 891787497707929608) (lf 16712114357) (lf 16712114357))) (node (node (lf 4362346527) (lf 1144000076588236828) (lf 129749620555808) (lf 4362346527)) (node (lf 106115557187741) (lf 8412679154799943008286) (lf 106115557187741) (lf 106115557187741)) (node (lf 123710025162911) (lf 74774776905736) (lf 123710025162911) (lf 123710025162911)) (node (lf 139104664527037) (lf 7305577262904345001996) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 891803995751907463) (lf 3383707) (lf 1062930883167813646) (lf 891803995751907463)) (node (lf 1342130966160048162) (lf 1026943869671735392) (lf 8781713131959281877052) (lf 1342130966160048162)) (node (lf 98531217821735768159698950) (lf 8855220876281263800364) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282196221107966115880) (lf 98417296834592) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 83418980840616371656237060) (lf 3375425) (lf 1071978764487606286) (lf 83418980840616371656237060)) (node (lf 4362477609) (lf 9298113859841822457880) (lf 4362477609) (lf 4362477609)) (node (lf 14295916691) (lf 9371909858729212428340) (lf 14295916691) (lf 14295916691)) (node (lf 70926084202605) (lf 630578716770140168) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 15944730714125) (lf 3391869) (lf 891797394520850458) (lf 15944730714125)) (node (lf 8120639541) (lf 9371954881531346681884) (lf 8120639541) (lf 8120639541)) (node (lf 14967070931) (lf 9298194951023394340936) (lf 14967070931) (lf 14967070931)) (node (lf 8121131097) (lf 6936768480020026228744) (lf 8121131097) (lf 8121131097))) (node (node (lf 1017911383462019235) (lf 1144001176099864606) (lf 8191147092427720228900) (lf 1017911383462019235)) (node (lf 139100905971869) (lf 9298275992726942973982) (lf 139100905971869) (lf 139100905971869)) (node (lf 70925010329633) (lf 135799081385996) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304358985951) (lf 8781343810401557757964) (lf 141304358985951) (lf 141304358985951))))) (node (node (node (node (lf 286727) (lf 70927023743041) (lf 7305703363693911605260) (lf 286727)) (node (lf 125906229502117) (lf 1116987274916986924) (lf 9445795905419894161444) (lf 125906229502117)) (node (lf 12819325087) (lf 9297969753449839362088) (lf 12819325087) (lf 12819325087)) (node (lf 7315693605) (lf 1071955127001006092) (lf 7315693605) (lf 7315693605))) (node (node (lf 3020136461) (lf 3178773) (lf 122052099178510) (lf 3020136461)) (node (lf 59927477723173) (lf 8855139800492854706200) (lf 9445732885811436437596) (lf 59927477723173)) (node (lf 745549) (lf 9150593961442522431532) (lf 745549) (lf 745549)) (node (lf 68727060930605) (lf 806241101328810020) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10268893319) (lf 3227993) (lf 6936768486617095995412) (lf 10268893319)) (node (lf 434227) (lf 6641539521041959993372) (lf 434227) (lf 434227)) (node (lf 52232775720983) (lf 9150620990736868098106) (lf 52232775720983) (lf 52232775720983)) (node (lf 111830139851395718072385586) (lf 999873890375286792) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 121506572230797) (lf 837753102903230488) (lf 990882084149297184) (lf 121506572230797)) (node (lf 138001528627387) (lf 7379481342685233922078) (lf 138001528627387) (lf 138001528627387)) (node (lf 139103053766869) (lf 8855473106447699329120) (lf 139103053766869) (lf 139103053766869)) (node (lf 16846250171) (lf 1062924286098604040) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 729663413244969092) (lf 141304358969569) (lf 8191246158425383026700) (lf 729663413244969092)) (node (lf 15503515811) (lf 1080966174479351866) (lf 1071953475720118320) (lf 15503515811)) (node (lf 96718788228420168508112928) (lf 8412616109902717845544) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 131407143297191) (lf 135802974158862) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 2214699017) (lf 3195173) (lf 990888681219162126) (lf 2214699017)) (node (lf 1062952877965025420) (lf 8264898033328603856920) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6241755149) (lf 9371783754641110941742) (lf 6241755149) (lf 6241755149)) (node (lf 1080994218402152620) (lf 1153019922709741616) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 84628054252200188107210772) (lf 3539297) (lf 792718200034033690) (lf 84628054252200188107210772)) (node (lf 103915996881045) (lf 9150341751067296202780) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287348761) (lf 9150593972437638709312) (lf 53332287348761) (lf 53332287348761)) (node (lf 9224480056518695862450) (lf 693629111553441800) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 17044242358287) (lf 783712106397941788) (lf 999902477677985824) (lf 17044242358287)) (node (lf 68723570860061) (lf 9297996769550045495326) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825498701855) (lf 9298276037806919712880) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224768237) (lf 846753699786244108) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 1351813) (lf 9482770506747171700928) (lf 8781713105571002810380) (lf 1351813)) (node (lf 97318121808009) (lf 1080973871060746312) (lf 990895278289256508) (lf 97318121808009)) (node (lf 15369576581) (lf 9150611973642008690728) (lf 15369576581) (lf 15369576581)) (node (lf 8121098341) (lf 806229005626982420) (lf 8121098341) (lf 8121098341))) (node (node (lf 10403111059) (lf 3391797) (lf 1071965570347876366) (lf 10403111059)) (node (lf 130853696299174) (lf 8265042148516679974936) (lf 130853696299174) (lf 130853696299174)) (node (lf 16174932169) (lf 9371981913024715604014) (lf 16174932169) (lf 16174932169)) (node (lf 132507192090799) (lf 1071977664975962163) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10404369013426366930962) (lf 3408241) (lf 792718202718519322) (lf 10404369013426366930962)) (node (lf 1564851) (lf 8265042150715703230492) (lf 1564851) (lf 1564851)) (node (lf 103972048106303450790821912) (lf 8265105225299742343240) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16443547861) (lf 1062924286098145288) (lf 16443547861) (lf 16443547861))) (node (node (lf 35736342732825) (lf 810734803673841694) (lf 1062970465587003424) (lf 35736342732825)) (node (lf 139100906021045) (lf 9371909846634584522782) (lf 139100906021045) (lf 139100906021045)) (node (lf 9371954918371161194702) (lf 806241099449761800) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9445872513900345131196) (lf 8707529812508821061644) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4899151881) (lf 3293449) (lf 738675003700232206) (lf 4899151881)) (node (lf 3288703013) (lf 1080989264223535204) (lf 8191345269503022563398) (lf 3288703013)) (node (lf 1035945575865450695) (lf 6862999537914772619308) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 7449976939) (lf 135802302988320) (lf 7449976939) (lf 7449976939))) (node (node (lf 86321931657349) (lf 3522881) (lf 1153052355081388046) (lf 86321931657349)) (node (lf 97318524526761) (lf 8412724187497681911832) (lf 97318524526761) (lf 97318524526761)) (node (lf 1744981) (lf 9298194940028278063156) (lf 1744981) (lf 1744981)) (node (lf 8657969261) (lf 7305541231908302716936) (lf 8657969261) (lf 8657969261))) (node (node (lf 51129237069837) (lf 3359103) (lf 990876586591584282) (lf 51129237069837)) (node (lf 3825541145) (lf 8855473069064303984668) (lf 3825541145) (lf 3825541145)) (node (lf 16846119067) (lf 8265105231896812109908) (lf 16846119067) (lf 16846119067)) (node (lf 140754200477940) (lf 8191147077034557440008) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 55528894308389) (lf 900812289283219496) (lf 8117414159328276348964) (lf 55528894308389)) (node (lf 9298023808194401697948) (lf 8486276985408123666472) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 70925010280481) (lf 135799081533452) (lf 70925010280481) (lf 70925010280481)) (node (lf 141304358756543) (lf 891789696731185164) (lf 141304358756543) (lf 141304358756543))))) (node (node (node (node (lf 548899) (lf 70926889590849) (lf 8707655913298387664908) (lf 548899)) (node (lf 8412490009117514285188) (lf 864786795295408174) (lf 8191201142220318539824) (lf 8412490009117514285188)) (node (lf 17114325151) (lf 9150422822457658785832) (lf 17114325151) (lf 17114325151)) (node (lf 16443613413) (lf 135800021008398) (lf 16443613413) (lf 16443613413))) (node (node (lf 94567463469188) (lf 3293461) (lf 792723697592205326) (lf 94567463469188)) (node (lf 97318390243469) (lf 6641539518842936737816) (lf 8781713150650979549278) (lf 97318390243469)) (node (lf 745539) (lf 8855473077860397006892) (lf 745539) (lf 745539)) (node (lf 110016382146554406048989228) (lf 1062947929356861476) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14429708439) (lf 3178845) (lf 9445525680646158417940) (lf 14429708439)) (node (lf 1482931) (lf 8412426952121298173980) (lf 1482931) (lf 1482931)) (node (lf 122609976533143) (lf 9372026955618059157562) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007251) (lf 5682263782215928414216) (lf 2007251) (lf 2007251))) (node (node (lf 121508719730837) (lf 963853892469833752) (lf 1153011673150554144) (lf 121508719730837)) (node (lf 1126004373065261234) (lf 7896017198347805163550) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 139103322218653) (lf 9298276029010826690656) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889607261) (lf 8707854069482969071624) (lf 70926889607261) (lf 70926889607261)))) (node (node (node (lf 1409392645) (lf 141304358772929) (lf 990868890010189836) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 900825487919087680) (lf 8781641067768174051376) (lf 8486285992611741450374)) (node (lf 141300197728433) (lf 9298059825442386935848) (lf 141300197728433) (lf 141300197728433)) (node (lf 1108016365720617126) (lf 135804450734094) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1225005487863463944) (lf 3326245) (lf 1153018270220419086) (lf 1225005487863463944)) (node (lf 7449485359) (lf 8855211858086892765208) (lf 7449485359) (lf 7449485359)) (node (lf 7449731143) (lf 9150449847353957941294) (lf 7449731143) (lf 7449731143)) (node (lf 1957999) (lf 1071960072789655603) (lf 1957999) (lf 1957999))) (node (node (lf 828746454143238280) (lf 3178861) (lf 990876586591125530) (lf 828746454143238280)) (node (lf 6936804533563976614036) (lf 9297933718055750565916) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287332425) (lf 9150611986836148224064) (lf 53332287332425) (lf 53332287332425)) (node (lf 8121131061) (lf 693629115311538184) (lf 8121131061) (lf 8121131061))) (node (node (lf 122056462254230) (lf 954848892238331932) (lf 108857557303328) (lf 122056462254230)) (node (lf 68723570810909) (lf 9150449838557864919070) (lf 68723570810909) (lf 68723570810909)) (node (lf 105785658228184424664186958) (lf 806221308240166920) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 139105067180221) (lf 999876089398542348) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1543626759) (lf 9482761497348356702400) (lf 81366008102926) (lf 1543626759)) (node (lf 828759099802173604) (lf 1035944471856726100) (lf 1153024867290513468) (lf 828759099802173604)) (node (lf 15302459524) (lf 9150666016837537234984) (lf 15302459524) (lf 15302459524)) (node (lf 8120999977) (lf 1153019920830693396) (lf 8120999977) (lf 8120999977))) (node (node (lf 29138736029715) (lf 3408183) (lf 129749620555790) (lf 29138736029715)) (node (lf 1450033) (lf 9150485864056349065240) (lf 1450033) (lf 1450033)) (node (lf 15034073288) (lf 8855274923874838855732) (lf 15034073288) (lf 15034073288)) (node (lf 140203907735727) (lf 1071986461069115443) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 8043618172539944263818) (lf 3424627) (lf 9445525683944693301274) (lf 8043618172539944263818)) (node (lf 1564823) (lf 8486457122796149047324) (lf 1564823) (lf 1564823)) (node (lf 6376104027) (lf 8486511190180933402696) (lf 6376104027) (lf 6376104027)) (node (lf 1040503) (lf 6936714436824497684488) (lf 1040503) (lf 1040503))) (node (node (lf 4362346521) (lf 954849991749959710) (lf 1071978764487606304) (lf 4362346521)) (node (lf 106115557138605) (lf 9298167906335885885470) (lf 106115557138605) (lf 106115557138605)) (node (lf 9371954918370892693662) (lf 98415418212360) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9445872510601273245884) (lf 6051225687487578062860) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 110511187370119) (lf 3244301) (lf 84668301131790) (lf 110511187370119)) (node (lf 4094009381) (lf 1080990363735162982) (lf 8781713137456840015942) (lf 4094009381)) (node (lf 1035945575865442438) (lf 7084387488397454164012) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 909419) (lf 120952453488672) (lf 909419) (lf 909419))) (node (node (lf 117110136316053) (lf 3227975) (lf 792714901499150356) (lf 117110136316053)) (node (lf 132503030849705) (lf 9298167903037351002136) (lf 132503030849705) (lf 132503030849705)) (node (lf 51133264076821) (lf 9372062981116543303732) (lf 51133264076821) (lf 51133264076821)) (node (lf 13577380161132323242032) (lf 8707493781512778776584) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 51129505521685) (lf 3539327) (lf 1153006175592841242) (lf 51129505521685)) (node (lf 12416622745) (lf 9298239962830412316700) (lf 12416622745) (lf 12416622745)) (node (lf 53332555767837) (lf 9150593983432754987092) (lf 53332555767837) (lf 53332555767837)) (node (lf 140754200477880) (lf 7305757404690416893960) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 88255274414891845003001860) (lf 1116985075893731368) (lf 9445579732637779984420) (lf 88255274414891845003001860)) (node (lf 4362592315) (lf 6641611585233067819048) (lf 4362592315) (lf 4362592315)) (node (lf 17248821471) (lf 846775145632071692) (lf 17248821471) (lf 17248821471)) (node (lf 9445881521099734106302) (lf 1062926485121400844) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 1204357) (lf 70926620958785) (lf 846753701665669132) (lf 1204357)) (node (lf 3154452519) (lf 1116988374428614702) (lf 891809489148756016) (lf 3154452519)) (node (lf 70922862567473) (lf 8412580081105698816040) (lf 70922862567473) (lf 70922862567473)) (node (lf 1099008066820260004) (lf 96760446189582) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 3154370575) (lf 3473689) (lf 990882084149297166) (lf 3154370575)) (node (lf 130304007577741) (lf 7895918115857467949080) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794255) (lf 9298276000423524368428) (lf 1794255) (lf 1794255)) (node (lf 132507057873125) (lf 846775148047990832) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 48929945346057) (lf 3293533) (lf 9445579723841686962196) (lf 48929945346057)) (node (lf 1482805) (lf 6420223628153316507676) (lf 1482805) (lf 1482805)) (node (lf 1108007568553853078) (lf 8265042170506912530496) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023635) (lf 6936642379230459625480) (lf 2023635) (lf 2023635))) (node (node (lf 990895282651873428) (lf 1080947482781679640) (lf 990888681219162144) (lf 990895282651873428)) (node (lf 35738222026805) (lf 9150395795362336374814) (lf 35738222026805) (lf 35738222026805)) (node (lf 1135030266232520860) (lf 9150666049822886068324) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 70926889492541) (lf 8781650052977196253192) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 10000343173) (lf 141304224686305) (lf 1152998479011446796) (lf 10000343173)) (node (lf 3825541157) (lf 1026926277485690944) (lf 8781713125362212110384) (lf 3825541157)) (node (lf 1153027620231151800) (lf 9150539916047970631720) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6913040457) (lf 129754385448974) (lf 6913040457) (lf 6913040457))) (node (node (lf 1204243) (lf 3162411) (lf 999902477677985806) (lf 1204243)) (node (lf 7449600047) (lf 7084387477402337886232) (lf 7449600047) (lf 7449600047)) (node (lf 7449731087) (lf 8486403089496225153070) (lf 7449731087) (lf 7449731087)) (node (lf 69826438324327) (lf 1062958370958917683) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 101165338640520) (lf 3309933) (lf 1153006175592382490) (lf 101165338640520)) (node (lf 9002857884217955877012) (lf 7379508363183486566428) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48933972287513) (lf 9150620994035402981440) (lf 48933972287513) (lf 48933972287513)) (node (lf 7852433461) (lf 9445426594857286320136) (lf 7852433461) (lf 7852433461))) (node (node (lf 2214846493) (lf 1035913685531148316) (lf 1071965570347876384) (lf 2214846493)) (node (lf 95509714816837451367415836) (lf 8486403080700132130846) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 123710025195735) (lf 74774776758280) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304224653533) (lf 5682263784414951669772) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 11208302727) (lf 3293443) (lf 891794094777597966) (lf 11208302727)) (node (lf 828759099802157192) (lf 1026938372113596502) (lf 9445723861019995635772) (lf 828759099802157192)) (node (lf 56630687899719) (lf 9372080988917983051816) (lf 56630687899719) (lf 56630687899719)) (node (lf 7583899689) (lf 135800021057562) (lf 7583899689) (lf 7583899689))) (node (node (lf 83417800140907063963435012) (lf 3244349) (lf 1062970465587003406) (lf 83417800140907063963435012)) (node (lf 4362477615) (lf 8265096191712208519192) (lf 4362477615) (lf 4362477615)) (node (lf 1728595) (lf 8855301945472603127860) (lf 1728595) (lf 1728595)) (node (lf 9372026984762365821102) (lf 1153052358504087662) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 18143888236565) (lf 3424633) (lf 8191201130125690634266) (lf 18143888236565)) (node (lf 2023575) (lf 9371909845535072895004) (lf 2023575) (lf 2023575)) (node (lf 14967087323) (lf 8855464086054305038408) (lf 14967087323) (lf 14967087323)) (node (lf 2089207) (lf 8191093033839028895752) (lf 2089207) (lf 2089207))) (node (node (lf 1335331) (lf 1035914785042776094) (lf 1153052355081388064) (lf 1335331)) (node (lf 139101174472877) (lf 8855473070163815612446) (lf 139101174472877) (lf 139101174472877)) (node (lf 70925010329693) (lf 1153019920025387016) (lf 70925010329693) (lf 70925010329693)) (node (lf 115457138711704186634616894) (lf 693631314334793740) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 900803497552822404) (lf 3162383) (lf 1071941381091704846) (lf 900803497552822404)) (node (lf 7315365933) (lf 1135043454868357240) (lf 1071977664975962200) (lf 7315365933)) (node (lf 4899528713) (lf 8486403088396713525292) (lf 4899528713) (lf 4899528713)) (node (lf 15906726115) (lf 135804584968224) (lf 15906726115) (lf 15906726115))) (node (node (lf 7822230218758660702340) (lf 3162443) (lf 990873288056242196) (lf 7822230218758660702340)) (node (lf 132504104607917) (lf 9371972893730832941080) (lf 132504104607917) (lf 132504104607917)) (node (lf 16443482325) (lf 9150548933142830039098) (lf 16443482325) (lf 16443482325)) (node (lf 17248952559) (lf 693629111150690312) (lf 17248952559) (lf 17248952559))) (node (node (lf 33537050976269) (lf 85771235647516) (lf 9445723842328297963546) (lf 33537050976269)) (node (lf 16711688377) (lf 9372080982320913285148) (lf 16711688377) (lf 16711688377)) (node (lf 105180088500219139439820828) (lf 9150593984532266614870) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 8523833403) (lf 8707709954294892953608) (lf 8523833403) (lf 8523833403))) (node (node (lf 125905424130211) (lf 864785695783780396) (lf 990882084149723172) (lf 125905424130211)) (node (lf 4228341807) (lf 8412499016312405999656) (lf 4228341807) (lf 4228341807)) (node (lf 15504023779) (lf 76971719942156) (lf 15504023779) (lf 15504023779)) (node (lf 2105473) (lf 6936714439023520940044) (lf 2105473) (lf 2105473)))))) (node (node (node (node (node (lf 286725) (lf 70927023808625) (lf 8707601870102859120652) (lf 286725)) (node (lf 125905692598437) (lf 1026915282369413164) (lf 9445723847825856102436) (lf 125905692598437)) (node (lf 12953575583) (lf 6862999535715749363752) (lf 12953575583) (lf 12953575583)) (node (lf 15772442787) (lf 1112511163147206668) (lf 15772442787) (lf 15772442787))) (node (node (lf 1155211) (lf 3457297) (lf 108856349032462) (lf 1155211)) (node (lf 59927477755949) (lf 7379400274593406222360) (lf 1153052355081388120) (lf 59927477755949)) (node (lf 1646729) (lf 9150539918246993887276) (lf 1646729) (lf 1646729)) (node (lf 1941613) (lf 130853897093152) (lf 1941613) (lf 1941613))) (node (node (lf 5838675991) (lf 3342667) (lf 6936714443421567451156) (lf 5838675991)) (node (lf 1080969475564880044) (lf 9298275989428408090648) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1761367) (lf 9298185936127558189114) (lf 1761367) (lf 1761367)) (node (lf 16175177905) (lf 891787497707782152) (lf 16175177905) (lf 16175177905))) (node (node (lf 103914386186389) (lf 756688309610414104) (lf 846766893925957664) (lf 103914386186389)) (node (lf 4094124059) (lf 8264916051025648255006) (lf 4094124059) (lf 4094124059)) (node (lf 123709890978005) (lf 9150666042126304673878) (lf 123709890978005) (lf 123709890978005)) (node (lf 17114816747) (lf 8707754990291166740488) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1204363) (lf 141304359002337) (lf 9445579719443640451084) (lf 1204363)) (node (lf 11342766215) (lf 864793392365174842) (lf 990888681219489840) (lf 11342766215)) (node (lf 96718788228421268288241696) (lf 9371810772940340330536) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449927719) (lf 135802302988302) (lf 7449927719) (lf 7449927719))) (node (node (lf 2214715401) (lf 3293467) (lf 846773490995822606) (lf 2214715401)) (node (lf 846773498580074636) (lf 6641584554839210524696) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1925259) (lf 8264979110216524578862) (lf 1925259) (lf 1925259)) (node (lf 139104396091565) (lf 1062947930162167856) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 48932092846089) (lf 3277151) (lf 1071938082557329428) (lf 48932092846089)) (node (lf 93091568025196665124454420) (lf 8412471988117571960860) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48934106603545) (lf 9150548936441364922432) (lf 48934106603545) (lf 48934106603545)) (node (lf 1859795) (lf 8707529810309797806088) (lf 1859795) (lf 1859795))) (node (node (lf 52229017165851) (lf 711654512359882780) (lf 891816085010481184) (lf 52229017165851)) (node (lf 68723570860085) (lf 8412553054010376405022) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701915) (lf 9372026979807314968678) (lf 69825498701915) (lf 69825498701915)) (node (lf 114852675792889672658288700) (lf 76967961542668) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1155205) (lf 141303956119745) (lf 8707863078881247084556) (lf 1155205)) (node (lf 92919941079177) (lf 963880280748900424) (lf 8707755018878469062716) (lf 92919941079177)) (node (lf 811075) (lf 9298167911833444024360) (lf 811075) (lf 811075)) (node (lf 8121016393) (lf 135805658841102) (lf 8121016393) (lf 8121016393))) (node (node (lf 10134659219) (lf 3326251) (lf 990900775847247886) (lf 10134659219)) (node (lf 131404458762415) (lf 9150449835259330035736) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040714439) (lf 8855473078959908634670) (lf 16040714439) (lf 16040714439)) (node (lf 110621361574202983892762670) (lf 129754385449048) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10404224882845128286226) (lf 3285391) (lf 9445471640749164757018) (lf 10404224882845128286226)) (node (lf 1515687) (lf 9150422815860589019164) (lf 1515687) (lf 1515687)) (node (lf 66526426767385) (lf 9298276011418640646208) (lf 66526426767385) (lf 66526426767385)) (node (lf 16980549861) (lf 74772696530952) (lf 16980549861) (lf 16980549861))) (node (node (lf 6509830175) (lf 756691608145297438) (lf 130849266401312) (lf 6509830175)) (node (lf 139101174472891) (lf 8486466131094915432478) (lf 139101174472891) (lf 139101174472891)) (node (lf 140202833862863) (lf 135798813097992) (lf 140202833862863) (lf 140202833862863)) (node (lf 139104664395965) (lf 666609716570521612) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1122313) (lf 3178761) (lf 1071938082556772366) (lf 1122313)) (node (lf 1342130966965370924) (lf 1117015862219309152) (lf 9445795918614033694780) (lf 1342130966965370924)) (node (lf 127008023060679) (lf 9150368781461153497132) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282196226605658472488) (lf 98418102239264) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 86321931657363) (lf 3408193) (lf 1153043558988234766) (lf 86321931657363)) (node (lf 7583703081) (lf 8265105198911463276568) (lf 7583703081) (lf 7583703081)) (node (lf 14698602707) (lf 8855446060660679245876) (lf 14698602707) (lf 14698602707)) (node (lf 62129856946225) (lf 6051162634893771505672) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 33537051025429) (lf 3416479) (lf 8117459189826991996954) (lf 33537051025429)) (node (lf 4362543145) (lf 8855464061865049227292) (lf 4362543145) (lf 4362543145)) (node (lf 16846151899) (lf 9150666034429723279432) (lf 16846151899) (lf 16846151899)) (node (lf 8658034777) (lf 7305703361494888349704) (lf 8658034777) (lf 8658034777))) (node (node (lf 1351717) (lf 774711504212951080) (lf 8707655926492527198244) (lf 1351717)) (node (lf 139100905906333) (lf 6420241649148895789096) (lf 139100905906333) (lf 139100905906333)) (node (lf 70925010313305) (lf 806225706555179020) (lf 70925010313305) (lf 70925010313305)) (node (lf 141304358985919) (lf 738667307118886924) (lf 141304358985919) (lf 141304358985919))))) (node (node (node (node (lf 548871) (lf 70927023611969) (lf 792710506137124876) (lf 548871)) (node (lf 125906229436549) (lf 1135001673426501676) (lf 7305757426680649449520) (lf 125906229436549)) (node (lf 17114325179) (lf 7379535391378320605224) (lf 17114325179) (lf 17114325179)) (node (lf 15906676963) (lf 1153019920293822476) (lf 15906676963) (lf 15906676963))) (node (node (lf 9887797121271134789636) (lf 3195157) (lf 129749620097038) (lf 9887797121271134789636)) (node (lf 59926403915789) (lf 9150287705672744402968) (lf 8781713149551467921500) (lf 59926403915789)) (node (lf 876621) (lf 9371954890327439704108) (lf 876621) (lf 876621)) (node (lf 68726792429645) (lf 891811143516471332) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 14429659287) (lf 3277145) (lf 7305703368091958116372) (lf 14429659287)) (node (lf 483379) (lf 6862900449926877265948) (lf 483379) (lf 483379)) (node (lf 48934106488855) (lf 9298194943326812946490) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023669) (lf 1062924286097997832) (lf 2023669) (lf 2023669))) (node (node (lf 121508719730843) (lf 837753098071392280) (lf 999889283538255904) (lf 121508719730843)) (node (lf 138001394393243) (lf 8486285987109820284958) (lf 138001394393243) (lf 138001394393243)) (node (lf 121510733455517) (lf 9150621011627589025888) (lf 121510733455517) (lf 121510733455517)) (node (lf 16846119099) (lf 1071931485487562760) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 872488965) (lf 141304358969537) (lf 8707754992490189996044) (lf 872488965)) (node (lf 11745419399) (lf 1116994971498381370) (lf 1153018270220746800) (lf 11745419399)) (node (lf 106115691421873) (lf 8486403086197690269736) (lf 106115691421873) (lf 106115691421873)) (node (lf 1108016365720846534) (lf 12013207566) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 3288440841) (lf 3227941) (lf 999895880608120846) (lf 3288440841)) (node (lf 1062952877763625100) (lf 8855193843688383250456) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7315496973) (lf 7379562416274619760686) (lf 7315496973) (lf 7315496973)) (node (lf 1135039063399415980) (lf 1153057306105086000) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 84628054252200188107194376) (lf 3162467) (lf 846761396367786010) (lf 84628054252200188107194376)) (node (lf 134702859460773) (lf 9297915703657241051164) (lf 134702859460773) (lf 134702859460773)) (node (lf 66526426882121) (lf 9298167925027583557696) (lf 66526426882121) (lf 66526426882121)) (node (lf 2007157) (lf 6051225685288554807304) (lf 2007157) (lf 2007157))) (node (node (lf 52228882915343) (lf 837755301926486044) (lf 1062952873400696864) (lf 52228882915343)) (node (lf 68723839311925) (lf 9371783745845017919518) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825364451359) (lf 9372063014101892137072) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304224768221) (lf 891789696731037708) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 1105927) (lf 9482770506747171569856) (lf 9445795892225754628108) (lf 1105927)) (node (lf 101716168319113) (lf 1080973869248479299) (lf 999902477678215228) (lf 101716168319113)) (node (lf 15369674885) (lf 9298185926231953539112) (lf 15369674885) (lf 15369674885)) (node (lf 7584129097) (lf 98416223059988) (lf 7584129097) (lf 7584129097))) (node (node (lf 14161240211) (lf 3424565) (lf 1153030364848504846) (lf 14161240211)) (node (lf 130854635831471) (lf 8412616101106624823320) (lf 130854635831471) (lf 130854635831471)) (node (lf 16175079631) (lf 9150666020136072118318) (lf 16175079631) (lf 16175079631)) (node (lf 140203907735783) (lf 1071977669606621276) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10404369013426501148690) (lf 3482023) (lf 8117360110635189665818) (lf 10404369013426501148690)) (node (lf 1466535) (lf 8486403079600620503068) (lf 1466535) (lf 1466535)) (node (lf 103972048137830297584074776) (lf 8486466154184659615816) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16443547829) (lf 1071931485487104008) (lf 16443547829) (lf 16443547829))) (node (node (lf 4362346525) (lf 837756401438113822) (lf 1071977664975962144) (lf 4362346525)) (node (lf 103916399599773) (lf 8412724190796216795166) (lf 103916399599773) (lf 103916399599773)) (node (lf 8265145767599913156766) (lf 792708309194244104) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9445872513900345000124) (lf 8781316788803793485836) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4899282953) (lf 3326217) (lf 792718200033984526) (lf 4899282953)) (node (lf 4094042157) (lf 1117018061242564708) (lf 8707854103567829532742) (lf 4094042157)) (node (lf 963883583378350214) (lf 7084360466799689891884) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 7315742819) (lf 108863664209952) (lf 7315742819) (lf 7315742819))) (node (node (lf 99516339658901) (lf 3547567) (lf 693635708623208468) (lf 99516339658901)) (node (lf 106114751783085) (lf 8486511163792654336024) (lf 106114751783085) (lf 106114751783085)) (node (lf 51133264076883) (lf 9150666023434607001652) (lf 51133264076883) (lf 51133264076883)) (node (lf 7584194609) (lf 630578720528236552) (lf 7584194609) (lf 7584194609))) (node (node (lf 51131384569883) (lf 3383707) (lf 999883785980543002) (lf 51131384569883)) (node (lf 8120639513) (lf 9150620974244193681436) (lf 8120639513) (lf 8120639513)) (node (lf 9224371956933029675162) (lf 8486466160781729382484) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315284664) (lf 8707655911099364409352) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 55528894341157) (lf 1026913083346157608) (lf 8191201135623248773156) (lf 55528894341157)) (node (lf 9298023808194401632412) (lf 8855211866882985787432) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 12987084341976450695200) (lf 806234502648332300) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 140204578824415) (lf 76971719786508) (lf 140204578824415) (lf 140204578824415))))) (node (node (node (node (lf 9518817198302440767492) (lf 70926889525313) (lf 8781442889593360089100) (lf 9518817198302440767492)) (node (lf 8412526037914533249156) (lf 963865987097739310) (lf 8707709976285125509168) (lf 8412526037914533249156)) (node (lf 1581121) (lf 9297996775047603634216) (lf 1581121) (lf 1581121)) (node (lf 134706081079461) (lf 12012748814) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 94568470126730) (lf 3326229) (lf 846766893925957646) (lf 94568470126730)) (node (lf 130304007577765) (lf 7084261376612771282968) (lf 9445804952201567518828) (lf 130304007577765)) (node (lf 876611) (lf 9150620983040286703660) (lf 876611) (lf 876611)) (node (lf 110016824881924623630434348) (lf 1071946878650048548) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 14429642887) (lf 3195229) (lf 846758099712180244) (lf 14429642887)) (node (lf 1532083) (lf 9150296715071022415900) (lf 1532083) (lf 1532083)) (node (lf 1108007568553951430) (lf 9298276008120105762874) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007219) (lf 666607513789169672) (lf 2007219) (lf 2007219))) (node (node (lf 121508719730829) (lf 1008889888743620632) (lf 846773490995822624) (lf 121508719730829)) (node (lf 1126003273486450842) (lf 8264952079822667284510) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 139103053717661) (lf 9372063005305799114848) (lf 139103053717661) (lf 139103053717661)) (node (lf 68727731888189) (lf 8781641045777941495816) (lf 68727731888189) (lf 68727731888189)))) (node (node (node (lf 2483134469) (lf 141304224751857) (lf 999876089399148556) (lf 2483134469)) (node (lf 1384489) (lf 954868683447631936) (lf 9445723854422925869104) (lf 1384489)) (node (lf 141300197695665) (lf 9371846801737359360040) (lf 141300197695665) (lf 141300197695665)) (node (lf 9076870067985174806694) (lf 122057803939854) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1225005489071439884) (lf 3326247) (lf 891816085010481166) (lf 1225005489071439884)) (node (lf 61026184060943) (lf 9150359763266782461976) (lf 61026184060943) (lf 61026184060943)) (node (lf 5302181903) (lf 9298023799943902789678) (lf 5302181903) (lf 5302181903)) (node (lf 69826572574827) (lf 1071960077420576828) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 84122707067016) (lf 3195245) (lf 999883785980084250) (lf 84122707067016)) (node (lf 9002857885867424759972) (lf 7084333436405832597532) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526963769429) (lf 9298185939426093072448) (lf 66526963769429) (lf 66526963769429)) (node (lf 8389566549) (lf 8117261021547782684680) (lf 8389566549) (lf 8389566549))) (node (node (lf 122058542669978) (lf 963856091493089308) (lf 990900775847247904) (lf 122058542669978)) (node (lf 68723570745373) (lf 9298023791147809767454) (lf 68723570745373) (lf 68723570745373)) (node (lf 105784551419033653416149022) (lf 1112466082901360648) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 139105067049149) (lf 1062926485121253388) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 2617368583) (lf 3162371) (lf 738671705165299726) (lf 2617368583)) (node (lf 792726454291169416) (lf 1135023663659057236) (lf 8191345264005464424508) (lf 792726454291169416)) (node (lf 125358554284164) (lf 9298239969427482083368) (lf 125358554284164) (lf 125358554284164)) (node (lf 6778593321) (lf 84665818152986) (lf 6778593321) (lf 6778593321))) (node (node (lf 29139004497941) (lf 3424567) (lf 130849266401294) (lf 29139004497941)) (node (lf 3288719405) (lf 9298059816646293913624) (lf 3288719405) (lf 3288719405)) (node (lf 16107815112) (lf 9150422829054728552500) (lf 16107815112) (lf 16107815112)) (node (lf 9372026984762366017742) (lf 1071986465699643500) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 8043618171440365453450) (lf 3473779) (lf 7305757414586021543962) (lf 8043618171440365453450)) (node (lf 2023615) (lf 9150539909450900865052) (lf 2023615) (lf 2023615)) (node (lf 8255152219) (lf 8855446071655795523656) (lf 8255152219) (lf 8255152219)) (node (lf 974951) (lf 7305649318299359805448) (lf 974951) (lf 974951))) (node (node (lf 6509830169) (lf 963857191004717086) (lf 1153043558988234784) (lf 6509830169)) (node (lf 106115557138589) (lf 8855464062964560855070) (lf 106115557138589) (lf 106115557138589)) (node (lf 9371950412022486253726) (lf 1062947927477813256) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 2089087) (lf 6493947545257412608012) (lf 2089087) (lf 2089087)))) (node (node (node (lf 92919001325701) (lf 3260685) (lf 990876586591076366) (lf 92919001325701)) (node (lf 3020201997) (lf 1117019160754192486) (lf 9445795924111591833670) (lf 3020201997)) (node (lf 1646665) (lf 9297996777246626889772) (lf 1646665) (lf 1646665)) (node (lf 876643) (lf 120958292295712) (lf 876643) (lf 876643))) (node (node (lf 117110136348821) (lf 3260743) (lf 846758097832902676) (lf 117110136348821)) (node (lf 132504104607919) (lf 9371954879332323426328) (lf 132504104607919) (lf 132504104607919)) (node (lf 14832804051) (lf 8265006138411358617658) (lf 14832804051) (lf 14832804051)) (node (lf 141303419363565) (lf 8781280757807751200776) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 33537319477261) (lf 3211649) (lf 8191345245313766752282) (lf 33537319477261)) (node (lf 16711622837) (lf 9372026939125384740892) (lf 16711622837) (lf 16711622837)) (node (lf 68725987057693) (lf 9298194957620464107604) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056315) (lf 846751502642413576) (lf 2056315) (lf 2056315))) (node (node (lf 88255274414894044026257412) (lf 783720902490964012) (lf 891802892078989348) (lf 88255274414894044026257412)) (node (lf 4362592303) (lf 6862972514117985091624) (lf 4362592303) (lf 4362592303)) (node (lf 17248821469) (lf 1112492471449255948) (lf 17248821469) (lf 17248821469)) (node (lf 9445881521099733975230) (lf 1071933684510359564) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1335429) (lf 116061638510494949099438144) (lf 8117414146134136815628) (lf 1335429)) (node (lf 6912548903) (lf 1135002772938129454) (lf 8117459201921619902512) (lf 6912548903)) (node (lf 70922862567457) (lf 8486367057400671240232) (lf 70922862567457) (lf 70922862567457)) (node (lf 1892455) (lf 98418102239246) (lf 1892455) (lf 1892455))) (node (node (lf 9961593105864873598982) (lf 3162395) (lf 999889283538255886) (lf 9961593105864873598982)) (node (lf 103915460010125) (lf 8264852997332330070040) (lf 103915460010125) (lf 103915460010125)) (node (lf 1925327) (lf 7084360467899201519662) (lf 1925327) (lf 1925327)) (node (lf 139104127639781) (lf 1112492473865175088) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 18143619751945) (lf 3342685) (lf 891794095985967124) (lf 18143619751945)) (node (lf 33538661720085) (lf 6862945485923151052828) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798001593970114710) (lf 9150485886046581620800) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023603) (lf 7305577260705321746440) (lf 2023603) (lf 2023603))) (node (node (lf 990895282651873420) (lf 1116976279800709144) (lf 999895880608120864) (lf 990895282651873420)) (node (lf 35738222026797) (lf 9297969747952281223198) (lf 35738222026797) (lf 35738222026797)) (node (lf 1135028616763703452) (lf 9298240002412830916708) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 70926889361469) (lf 8781713103371979554824) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 11074084997) (lf 141304224686273) (lf 8191345237617185357836) (lf 11074084997)) (node (lf 2751766537) (lf 1080969473014235200) (lf 9445795912016963928112) (lf 2751766537)) (node (lf 1153027620231151792) (lf 8265105207707556298792) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6913040425) (lf 129750358917134) (lf 6913040425) (lf 6913040425))) (node (node (lf 1812111379) (lf 3195179) (lf 1062952873400696846) (lf 1812111379)) (node (lf 7449468943) (lf 9297996766251510611992) (lf 7449468943) (lf 7449468943)) (node (lf 1695943) (lf 9150485876150976970798) (lf 1695943) (lf 1695943)) (node (lf 110621361578709332567834702) (lf 1062958375723958342) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 101165338624136) (lf 3342701) (lf 6936714446720102334490) (lf 101165338624136)) (node (lf 466967) (lf 7896017197248293535772) (lf 466967) (lf 466967)) (node (lf 66526426865689) (lf 9298194946625347829824) (lf 66526426865689) (lf 66526426865689)) (node (lf 16980582645) (lf 738665108095631368) (lf 16980582645) (lf 16980582645))) (node (node (lf 2214846489) (lf 1080949681804935196) (lf 1153030364848504864) (lf 2214846489)) (node (lf 95509714830349899516968988) (lf 9150485867354883948574) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 140202833862875) (lf 135798812950536) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304224653501) (lf 666609712812425228) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 13355786375) (lf 3318163) (lf 81369766199310) (lf 13355786375)) (node (lf 3959808045) (lf 1035945571368353878) (lf 8707863105269526151228) (lf 3959808045)) (node (lf 98531217821735768226848834) (lf 7084333445201925619756) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8120770601) (lf 806241100657721370) (lf 8120770601) (lf 8120770601))) (node (node (lf 83418980732527781374738436) (lf 3277117) (lf 1071977664975962126) (lf 83418980732527781374738436)) (node (lf 7583703087) (lf 8486457120597125791768) (lf 7583703087) (lf 7583703087)) (node (lf 102157552558725185994768402) (lf 8486403092794760036404) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9372026984762097385646) (lf 630578715562180616) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 18143888236557) (lf 3449251) (lf 8707709964190497603610) (lf 18143888236557)) (node (lf 9076653869361316282518) (lf 8412724189696705167388) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14832853203) (lf 9150611991234194735176) (lf 14832853203) (lf 14832853203)) (node (lf 2023655) (lf 8707601867903835865096) (lf 2023655) (lf 2023655))) (node (node (lf 303139) (lf 1080950781316562974) (lf 6936768495413189017636) (lf 303139)) (node (lf 139101174472861) (lf 9371981904228622581790) (lf 139101174472861) (lf 139101174472861)) (node (lf 53332690051105) (lf 76969236611084) (lf 53332690051105) (lf 53332690051105)) (node (lf 115457138711701987074490430) (lf 8117261023746805940236) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 900812293645844612) (lf 3211535) (lf 1153006175592333326) (lf 900812293645844612)) (node (lf 7315234829) (lf 1144050654123114616) (lf 1153042459476590680) (lf 7315234829)) (node (lf 5973286921) (lf 8855337969871575646252) (lf 5973286921) (lf 5973286921)) (node (lf 16846266603) (lf 129754385448992) (lf 16846266603) (lf 16846266603))) (node (node (lf 7822230220957683957892) (lf 3195211) (lf 999880487445200916) (lf 7822230220957683957892)) (node (lf 132504104607913) (lf 8855473066865280729112) (lf 132504104607913) (lf 132504104607913)) (node (lf 14832803989) (lf 8486511182484352008250) (lf 14832803989) (lf 14832803989)) (node (lf 141303419363505) (lf 74768938287112) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 51129237020685) (lf 109960491499587) (lf 8707863086577828479002) (lf 51129237020685)) (node (lf 12416524441) (lf 6641584558137745408030) (lf 12416524441) (lf 12416524441)) (node (lf 105181121531399715726983196) (lf 9150611998930776129622) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 17114833147) (lf 8781496930589865377800) (lf 17114833147) (lf 17114833147))) (node (node (lf 99517413499043) (lf 900814492802809900) (lf 1062939679261392932) (lf 99517413499043)) (node (lf 8523341871) (lf 8486285992607378423848) (lf 8523341871) (lf 8523341871)) (node (lf 15772459235) (lf 98415686647820) (lf 15772459235) (lf 15772459235)) (node (lf 70927023841401) (lf 7305649320498383061004) (lf 70927023841401) (lf 70927023841401)))))) (node (node (node (node (node (lf 548869) (lf 70927023808609) (lf 9445471633052583362572) (lf 548869)) (node (lf 125906229469349) (lf 1035922481624170540) (lf 8707863092075386617892) (lf 125906229469349)) (node (lf 17114341567) (lf 7379508369780556333096) (lf 17114341567) (lf 17114341567)) (node (lf 1053968771944571042) (lf 1062947927746248716) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 1269899) (lf 3522833) (lf 5905842190) (lf 1269899)) (node (lf 59926672416781) (lf 7895909108658213191704) (lf 8707863122861712195676) (lf 59926672416781)) (node (lf 647245) (lf 8265105209906579554348) (lf 647245) (lf 647245)) (node (lf 68727060930667) (lf 135805658841120) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10268893331) (lf 3342675) (lf 8117306064141126238228) (lf 10268893331)) (node (lf 1080969475564880040) (lf 9372062965723380514840) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 52232775721043) (lf 9371972912422530613306) (lf 52232775721043) (lf 52232775721043)) (node (lf 17248952497) (lf 74772696383496) (lf 17248952497) (lf 17248952497))) (node (node (lf 121506572230805) (lf 774702708119928856) (lf 891802890870751264) (lf 121506572230805)) (node (lf 94905178124558541550665754) (lf 9371720695450234617886) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218715) (lf 9372081014206750490710) (lf 139103322218715) (lf 139103322218715)) (node (lf 17114816731) (lf 990866690986934280) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1335435) (lf 141304359002305) (lf 891789697939456012) (lf 1335435)) (node (lf 15503532199) (lf 1008908580441292858) (lf 999895880608448560) (lf 15503532199)) (node (lf 96718788228421268288176160) (lf 7896107275837910876200) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 6912794663) (lf 108856349188110) (lf 6912794663) (lf 6912794663))) (node (node (lf 3288457225) (lf 3326235) (lf 891809487940616206) (lf 3288457225)) (node (lf 1062952877965025444) (lf 7379454317788934766616) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 128657491869834) (lf 8486340039101441851438) (lf 128657491869834) (lf 128657491869834)) (node (lf 139104127590573) (lf 1071953475719815216) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 84626873552489231146975240) (lf 3318163) (lf 1153002877057957908) (lf 84626873552489231146975240)) (node (lf 103916265447589) (lf 8486258964412544385052) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287348809) (lf 9371909865326282195008) (lf 53332287348809) (lf 53332287348809)) (node (lf 1859763) (lf 8781316786604770230280) (lf 1859763) (lf 1859763))) (node (node (lf 52229017165839) (lf 756690508633669660) (lf 103359999082528) (lf 52229017165839)) (node (lf 33539064438813) (lf 8855274911780210950174) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825498701911) (lf 9298276032309361573990) (lf 69825498701911) (lf 69825498701911)) (node (lf 114852675792889672121417788) (lf 738667307118739468) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11074183301) (lf 141303419248833) (lf 8781650055176219508748) (lf 11074183301)) (node (lf 97318121824393) (lf 1026930675532202056) (lf 8781541995173441486908) (lf 97318121824393)) (node (lf 15369674953) (lf 8486529186987256873000) (lf 15369674953) (lf 15369674953)) (node (lf 8121016361) (lf 140749501890574) (lf 8121016361) (lf 8121016361))) (node (node (lf 10403094675) (lf 3178801) (lf 999907975236206606) (lf 10403094675)) (node (lf 104465417232550) (lf 9298023787849274884120) (lf 104465417232550) (lf 104465417232550)) (node (lf 16040845519) (lf 9150620984139798331438) (lf 16040845519) (lf 16040845519)) (node (lf 132507192090855) (lf 130853897093208) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10404368998033204142098) (lf 3309935) (lf 6936768489915630878746) (lf 10404368998033204142098)) (node (lf 1515671) (lf 9371810766343270563868) (lf 1515671) (lf 1515671)) (node (lf 103972048137830297584173128) (lf 9372062987713613070400) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 16980549845) (lf 990866690986475528) (lf 16980549845) (lf 16980549845))) (node (node (lf 53330676293663) (lf 774706006654812190) (lf 140746079010848) (lf 53330676293663)) (node (lf 103916399665325) (lf 8855401012569777553438) (lf 103916399665325) (lf 103916399665325)) (node (lf 140202833862815) (lf 806234502379896840) (lf 140202833862815) (lf 140202833862815)) (node (lf 139104127525053) (lf 8117234002149041668108) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 22541666164743) (lf 3211529) (lf 1153002877057400846) (lf 22541666164743)) (node (lf 1342130966965354530) (lf 1135030260728823904) (lf 9445804925813288452156) (lf 1342130966965354530)) (node (lf 118210990497927) (lf 9297942734051098345516) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282196226605524254760) (lf 135801497583648) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 99516071190675) (lf 3440961) (lf 1071986461069115406) (lf 99516071190675)) (node (lf 7583834161) (lf 8855401009271242670104) (lf 7583834161) (lf 7583834161)) (node (lf 14430134419) (lf 9298167918430513791028) (lf 14430134419) (lf 14430134419)) (node (lf 8657969263) (lf 6493884492663606050824) (lf 8657969263) (lf 8657969263))) (node (node (lf 51129237069845) (lf 3441021) (lf 8191246166121964421146) (lf 51129237069845)) (node (lf 4362543129) (lf 9150611967044938924060) (lf 4362543129) (lf 4362543129)) (node (lf 14967070875) (lf 9372026963314640552008) (lf 14967070875) (lf 14967070875)) (node (lf 8120901689) (lf 792708307113869320) (lf 8120901689) (lf 8120901689))) (node (node (lf 29140078370853) (lf 783718703467708456) (lf 7305757420083579682852) (lf 29140078370853)) (node (lf 7084401006900703232156) (lf 8264916056523206393896) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 53332555800609) (lf 806229005090111500) (lf 53332555800609) (lf 53332555800609)) (node (lf 141304358887647) (lf 792710503452639244) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 286739) (lf 70926889590897) (lf 8117360102938608271372) (lf 286739)) (node (lf 6641602578041397330052) (lf 1144008872681259052) (lf 846773492874969136) (lf 6641602578041397330052)) (node (lf 12819226783) (lf 8486340035802906968104) (lf 12819226783) (lf 12819226783)) (node (lf 130307497681061) (lf 135799618306062) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 774704907278172292) (lf 3227925) (lf 130849265942542) (lf 774704907278172292)) (node (lf 59927477723149) (lf 9371648634557661675544) (lf 9445795936206219739228) (lf 59927477723149)) (node (lf 745551) (lf 8486529189186280128556) (lf 745551) (lf 745551)) (node (lf 110016824881924623630630988) (lf 98417297260580) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 14429642899) (lf 3293529) (lf 792714904183635988) (lf 14429642899)) (node (lf 417827) (lf 7895918118056491204636) (lf 417827) (lf 417827)) (node (lf 52232641470535) (lf 9150666026733141884986) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056437) (lf 1071931485486956552) (lf 2056437) (lf 2056437))) (node (node (lf 103914386137229) (lf 864774700667502616) (lf 1062939679260966944) (lf 103914386137229)) (node (lf 138001528610971) (lf 7084360459103108497438) (lf 138001528610971) (lf 138001528610971)) (node (lf 139103322218709) (lf 9298194964217533874272) (lf 139103322218709) (lf 139103322218709)) (node (lf 9372081034554964132026) (lf 1152996279988191240) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1409359877) (lf 141304358904033) (lf 8781541968785162420236) (lf 1409359877)) (node (lf 15503581351) (lf 1135009370007896122) (lf 8191345257408394657840) (lf 15503581351)) (node (lf 141300197744817) (lf 8855337967672552390696) (lf 141300197744817) (lf 141300197744817)) (node (lf 1108016365720846502) (lf 16576610318) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 3288604685) (lf 3260709) (lf 1062946276330831886) (lf 3288604685)) (node (lf 1433647) (lf 7822194189957278826520) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 8412580084404233699374) (lf 1695823) (lf 1695823)) (node (lf 1135037413930598572) (lf 891816092325429308) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 84122774184073) (lf 3211625) (lf 891797393312579610) (lf 84122774184073)) (node (lf 134702859460757) (lf 8486276978811053899804) (lf 134702859460757) (lf 134702859460757)) (node (lf 48934106505241) (lf 8486529200181396406336) (lf 48934106505241) (lf 48934106505241)) (node (lf 8389599349) (lf 6493947543058389352456) (lf 8389599349) (lf 8389599349))) (node (node (lf 122608365592731) (lf 864776899690758172) (lf 1071960072789655584) (lf 122608365592731)) (node (lf 68723839311917) (lf 8412580075608140677150) (lf 68723839311917) (lf 68723839311917)) (node (lf 69825364418591) (lf 9372081028500401651824) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224768189) (lf 76971719639052) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 1006706695) (lf 9482770506746634698944) (lf 9445804899425009385484) (lf 1006706695)) (node (lf 101716705222793) (lf 1117002668079775816) (lf 1062952873400926268) (lf 101716705222793)) (node (lf 15302557896) (lf 8855473075661373751336) (lf 15302557896) (lf 15302557896)) (node (lf 7584129065) (lf 98416223518740) (lf 7584129065) (lf 7584129065))) (node (node (lf 7748434236364146507923) (lf 3522869) (lf 120952453791758) (lf 7748434236364146507923)) (node (lf 1071961176731410598) (lf 8486403077401597247512) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16175079625) (lf 9298276001523035996206) (lf 16175079625) (lf 16175079625)) (node (lf 132507192058031) (lf 1062971569863491678) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 6862900449933387776138) (lf 3359091) (lf 8191147086930162090010) (lf 6862900449933387776138)) (node (lf 1466519) (lf 9150485866255372320796) (lf 1466519) (lf 1466519)) (node (lf 103972048137830297449857048) (lf 8855401035659521736776) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16443416757) (lf 1152996279987732488) (lf 16443416757) (lf 16443416757))) (node (node (lf 6509830173) (lf 864777999202385950) (lf 1153042459476590624) (lf 6509830173)) (node (lf 139100906021037) (lf 8855446048566051340318) (lf 139100906021037) (lf 139100906021037)) (node (lf 9371954918371161194654) (lf 1112485874110955528) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9445872513899808129212) (lf 9445399575458545303564) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 79791760605869319544422404) (lf 3178765) (lf 846761396367736846) (lf 79791760605869319544422404)) (node (lf 3288702989) (lf 1135032459752079460) (lf 9445723866517553774662) (lf 3288702989)) (node (lf 1035941177416278150) (lf 8486313016404165951532) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 8255283307) (lf 12013207584) (lf 8255283307) (lf 8255283307))) (node (node (lf 117108525703317) (lf 3162439) (lf 8117261028144852451348) (lf 117108525703317)) (node (lf 132503030849709) (lf 8855446045267516456984) (lf 132503030849709) (lf 132503030849709)) (node (lf 51132995624981) (lf 9298239976024551850036) (lf 51132995624981) (lf 51132995624981)) (node (lf 70926084186161) (lf 8117197971152999383048) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 18143888187405) (lf 3408255) (lf 1062934181703254042) (lf 18143888187405)) (node (lf 12953526453) (lf 9298194926834138529820) (lf 12953526453) (lf 12953526453)) (node (lf 1810525) (lf 8855401042256591503444) (lf 1810525) (lf 1810525)) (node (lf 1153058410315284664) (lf 8781442887394336833544) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 88253503491431971867082756) (lf 1035920282600914984) (lf 8707709969688055742500) (lf 88253503491431971867082756)) (node (lf 9298010295745849426076) (lf 9150359772062875484200) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15101321437) (lf 806241099718197260) (lf 15101321437) (lf 15101321437)) (node (lf 140203773386943) (lf 990868890009731084) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 1106053) (lf 70926889394241) (lf 9445525676248111906828) (lf 1106053)) (node (lf 8412526040113556504708) (lf 1008901983371526190) (lf 8781496952580097933360) (lf 8412526040113556504708)) (node (lf 70922862567481) (lf 9371783751342576058408) (lf 70922862567481) (lf 70922862567481)) (node (lf 15906676901) (lf 16576151566) (lf 15906676901) (lf 15906676901))) (node (node (lf 2080497671) (lf 3375385) (lf 891802890870751246) (lf 2080497671)) (node (lf 103915728511117) (lf 7379409281792660979736) (lf 103915728511117) (lf 103915728511117)) (node (lf 876635) (lf 9298194935630231552044) (lf 876635) (lf 876635)) (node (lf 110016824868412175078228012) (lf 1071955128611618852) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 7895918115861830975622) (lf 3244381) (lf 8117414150532183326740) (lf 7895918115861830975622)) (node (lf 1466531) (lf 9371657643955939688476) (lf 1466531) (lf 1466531)) (node (lf 1108007568553951382) (lf 9372062984415078187066) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056439) (lf 6051198663690790535176) (lf 2056439) (lf 2056439))) (node (node (lf 846763051944411276) (lf 1026904287253135384) (lf 891809487940616224) (lf 846763051944411276)) (node (lf 1126004372998078618) (lf 8412526032412612132894) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1135030266232520916) (lf 8855473108646722584676) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 70926889558109) (lf 9445723832432693313544) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 2483200005) (lf 141304224751841) (lf 1062926485121859596) (lf 2483200005)) (node (lf 26940786647049) (lf 963875882702389312) (lf 8781650074967428808752) (lf 26940786647049)) (node (lf 869299194305118384) (lf 7896161319033439420456) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7584145509) (lf 135804584968206) (lf 7584145509) (lf 7584145509))) (node (node (lf 1225005489071439880) (lf 3375401) (lf 103359999082510) (lf 1225005489071439880)) (node (lf 3154436111) (lf 7084360455804573614104) (lf 3154436111) (lf 3154436111)) (node (lf 7449862223) (lf 7896107279136445759534) (lf 7449862223) (lf 7449862223)) (node (lf 69826572574823) (lf 108863664357446) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 101165338640532) (lf 3244397) (lf 1062934181702795290) (lf 101165338640532)) (node (lf 9002857885867424759956) (lf 8412499009715336232988) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287332377) (lf 9371972915721065496640) (lf 53332287332377) (lf 53332287332377)) (node (lf 8389566517) (lf 8191047997842755108872) (lf 8389566517) (lf 8389566517))) (node (node (lf 122058542669974) (lf 1008892087766876188) (lf 999907975236206624) (lf 122058542669974)) (node (lf 95507501207548606221221916) (lf 7896107270340352737310) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 105785658228184424664121374) (lf 74770213355528) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224719085) (lf 1071933684510212108) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4764852231) (lf 3195139) (lf 792714901499052046) (lf 4764852231)) (node (lf 828755251310133384) (lf 1144030862913814612) (lf 8707854098070271393852) (lf 828755251310133384)) (node (lf 15302557828) (lf 9372026945722454507560) (lf 15302557828) (lf 15302557828)) (node (lf 8121098313) (lf 98416625713178) (lf 8121098313) (lf 8121098313))) (node (node (lf 46731190542357) (lf 3359035) (lf 140746079010830) (lf 46731190542357)) (node (lf 3288719401) (lf 9371846792941266337816) (lf 3288719401) (lf 3288719401)) (node (lf 16107962574) (lf 8265006135112823734324) (lf 16107962574) (lf 16107962574)) (node (lf 9372026984762366017710) (lf 1112519965682810988) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 8043618172539877081226) (lf 3252619) (lf 846761398247063578) (lf 8043618172539877081226)) (node (lf 1368215) (lf 8265105201110486532124) (lf 1368215) (lf 1368215)) (node (lf 6241869851) (lf 9150593976835685220424) (lf 6241869851) (lf 6241869851)) (node (lf 974935) (lf 738665111585325064) (lf 974935) (lf 974935))) (node (node (lf 53330676293657) (lf 1008893187278503966) (lf 1071986461069115424) (lf 53330676293657)) (node (lf 139101174472885) (lf 9298185920734395400222) (lf 139101174472885) (lf 139101174472885)) (node (lf 1843297) (lf 1071931485487259656) (lf 1843297) (lf 1843297)) (node (lf 70927023726687) (lf 6936669403027247153164) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 110512261243017) (lf 3293453) (lf 999883785980035086) (lf 110512261243017)) (node (lf 7315234853) (lf 1117024658312331376) (lf 999920069864292440) (lf 7315234853)) (node (lf 5973286983) (lf 9298023798844391161900) (lf 5973286983) (lf 5973286983)) (node (lf 1007723) (lf 135804450734112) (lf 1007723) (lf 1007723))) (node (node (lf 6641530511650192507012) (lf 3293511) (lf 891794094777696276) (lf 6641530511650192507012)) (node (lf 106114751766697) (lf 8855464059666025971736) (lf 106114751766697) (lf 106114751766697)) (node (lf 121510330785941) (lf 9298023806540972556346) (lf 121510330785941) (lf 121510330785941)) (node (lf 16175194349) (lf 9445363544462503018504) (lf 16175194349) (lf 16175194349))) (node (node (lf 51129505521677) (lf 3277185) (lf 8707854079378573721626) (lf 51129505521677)) (node (lf 12953526441) (lf 9298275991627431346204) (lf 12953526441) (lf 12953526441)) (node (lf 68725718556701) (lf 8486511197877514797142) (lf 68725718556701) (lf 68725718556701)) (node (lf 8523849851) (lf 8117414143935113560072) (lf 8523849851) (lf 8523849851))) (node (node (lf 88255274414894044227608580) (lf 810742500255236140) (lf 8117459195324550135844) (lf 88255274414894044227608580)) (node (lf 4362592287) (lf 7379481348182792060968) (lf 4362592287) (lf 4362592287)) (node (lf 140752589668572) (lf 891811141905858572) (lf 140752589668572) (lf 140752589668572)) (node (lf 9445881518900173848766) (lf 1152998479010988044) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 1138823) (lf 116061638501487749844697152) (lf 8191201122429109239820) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 1144009972192886830) (lf 8707755012281399296048) (lf 88859811084653856798556166)) (node (lf 70922862469153) (lf 8855301938875533361192) (lf 70922862469153) (lf 70922862469153)) (node (lf 7449927779) (lf 96765009592334) (lf 7449927779) (lf 7449927779))) (node (node (lf 1006739465) (lf 3195163) (lf 1062939679260966926) (lf 1006739465)) (node (lf 130304812884133) (lf 8855148807692109463576) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695883) (lf 8486313017503677579310) (lf 1695883) (lf 1695883)) (node (lf 130307900350637) (lf 891811144321777712) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 48930482233365) (lf 3162463) (lf 8191246162823429537812) (lf 48930482233365)) (node (lf 93091568025198314593337380) (lf 7379454319987958022172) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287348821) (lf 9298059838636526469184) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056419) (lf 666607517547266056) (lf 2056419) (lf 2056419))) (node (node (lf 990895282651824268) (lf 1134990678310223896) (lf 1062946276330831904) (lf 990895282651824268)) (node (lf 35738222026781) (lf 9371756724247253647390) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135030266232471708) (lf 9372026978707803340900) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 68727329235005) (lf 9445804897225986129928) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1122437) (lf 141304224555201) (lf 8707854071681992327180) (lf 1122437)) (node (lf 3288670217) (lf 1116998270033264704) (lf 891816086218522684) (lf 3288670217)) (node (lf 1153027620231119024) (lf 9150548923247225389096) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8121098343) (lf 135805524606990) (lf 8121098343) (lf 8121098343))) (node (node (lf 5570207763) (lf 3244331) (lf 1071960072789655566) (lf 5570207763)) (node (lf 61026049777679) (lf 7379562404179991855128) (lf 61026049777679) (lf 61026049777679)) (node (lf 1827023) (lf 8486511175887282241582) (lf 1827023) (lf 1827023)) (node (lf 110620845065368920025317422) (lf 1071965574978715718) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1269787) (lf 3162479) (lf 8117306067439661121562) (lf 1269787)) (node (lf 93696104730989123072213014) (lf 8486313007608072929308) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 66526963769417) (lf 9150666030031676768320) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712114405) (lf 792708304429383688) (lf 16712114405) (lf 16712114405))) (node (node (lf 35736342749209) (lf 1116978478823964700) (lf 120952453791776) (lf 35736342749209)) (node (lf 106115557187765) (lf 9150539910550412492830) (lf 106115557187765) (lf 106115557187765)) (node (lf 123710025195679) (lf 74770213502984) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304224522429) (lf 6493920523659648335884) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 13355901063) (lf 3326211) (lf 990873288056143886) (lf 13355901063)) (node (lf 3959791651) (lf 1117010364661170262) (lf 8781650081564498575420) (lf 3959791651)) (node (lf 98530627489893313900199942) (lf 7379481350381815316524) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282196226605658701896) (lf 990890334647713818) (lf 13282196226605658701896) (lf 13282196226605658701896))) (node (node (lf 83418980840616371656237074) (lf 3326269) (lf 1153042459476590606) (lf 83418980840616371656237074)) (node (lf 3288703017) (lf 8855392002071987912728) (lf 3288703017) (lf 3288703017)) (node (lf 14430150867) (lf 8265105214304626065460) (lf 14430150867) (lf 14430150867)) (node (lf 1974385) (lf 5460866824533992112136) (lf 1974385) (lf 1974385))) (node (node (lf 33537319477275) (lf 3187075) (lf 8781496940485470027802) (lf 33537319477275)) (node (lf 4362543157) (lf 8486511165991677591580) (lf 4362543157) (lf 4362543157)) (node (lf 16846135515) (lf 8855473093253559795784) (lf 16846135515) (lf 16846135515)) (node (lf 2023639) (lf 8781388844198808289288) (lf 2023639) (lf 2023639))) (node (node (lf 11208532131) (lf 1116979578335592478) (lf 7305703376888051138596) (lf 11208532131)) (node (lf 103915996946589) (lf 9150666011339979096094) (lf 103915996946589) (lf 103915996946589)) (node (lf 70925010329689) (lf 98415686041612) (lf 70925010329689) (lf 70925010329689)) (node (lf 115457101795695841518534718) (lf 8191048000041778364428) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 7379454317793297612932) (lf 3293455) (lf 90162369658894) (lf 7379454317793297612932)) (node (lf 33538393350181) (lf 1144052853146370172) (lf 1071978764487606360) (lf 33538393350181)) (node (lf 1646791) (lf 9150485875051465343020) (lf 1646791) (lf 1646791)) (node (lf 16040943843) (lf 129750358917152) (lf 16040943843) (lf 16040943843))) (node (node (lf 1237015) (lf 3244363) (lf 1062930883167911956) (lf 1237015)) (node (lf 864788446912544936) (lf 9150666008041444212760) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 134705007206549) (lf 8855446063959214129210) (lf 134705007206549) (lf 134705007206549)) (node (lf 16175194289) (lf 738665108095483912) (lf 16175194289) (lf 16175194289))) (node (node (lf 51131384569877) (lf 125353654517827) (lf 8781713113267584204826) (lf 51131384569877)) (node (lf 16711622825) (lf 6862945487022662680606) (lf 16711622825) (lf 16711622825)) (node (lf 105181121531399715726917660) (lf 8855473100950141190230) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 16980599019) (lf 9445579717244617195528) (lf 16980599019) (lf 16980599019))) (node (node (lf 125905692565667) (lf 954857688331354156) (lf 1071946878650351652) (lf 125905692565667)) (node (lf 8523341855) (lf 9150368779262130241576) (lf 8523341855) (lf 8523341855)) (node (lf 15369789603) (lf 76973800620044) (lf 15369789603) (lf 15369789603)) (node (lf 70927023841393) (lf 738667310608580620) (lf 70927023841393) (lf 70927023841393)))))))
set_option maxRecDepth 524288 in
private def p37215 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x277c3bc83a106d21cbc21188eb11da25a43d186590c961a1434589c513b2271c10282a8a78f0fcc1fc89cd119e278a9e2c15d02c2403a9e0c8e3277f25b44b553bda77a070c9e053bda77a453c2fa93bea29f021c9e2914f034642b29e2c087034a069c83653c393c6277c3ad92eb27394f069de85f1277f4ec49ce88031026278c4ef875b25d54ef60439369036617c49d88803102629f43ac89a383a64bac4d15353a6a628fa3b6c75906fe1db29ddc7410ed54ee62ac81ad028d4ede1a9843ea76b285c12e8a02a76702f40a353b1a166021480b80a123454ebe4778932a75b089c9a089d8a757101421f834703614ea60a392b110dd4e9e24284d2a74b137c28c53a3881e0b1c1ab81b0a743028485945c9810e009c00c801f093e4e7c0d985c9082606c457081d303b226529cfc1c303b2275a9cec1c303a6260a9cdc95d1199235e4b688d6a733071c4c15397837e075c4eb539594ce075c4cf539384460b1c1a18252a723267440489a2a71b4e344d781c313494e3e04380851fe23f440d68fa4a71b06ec0e689cea717021c1e59324a71305ac7955387844e18c2178c40305e14e161f2819c85e3088c17882c6a7071d643b653818eb24b329bfc7450d421f229b1c22305a14d7e20886d8a6af1d149ab5359810a4d6297cc377080e0bf421c52bfa6be4be245bc33f257e22da9afd35f26c54d9e4098a1c919f10349b3486190c2233a190c30b06414df63ad877d0fe1295e52b880914694dee4d7881913794de604381b30212171c0d889c3080a20244d75373813e41a29a2c0d1010e02149a28087010a4dca9bbc59103314dd6043808507aa065a9b6c1bb26d94cee2c9933aa6e705bc0ad81731fb94dc618983d706de1d2419b533b810e021499d536f939e20644ee536d810e414c87e81ad21d929e653c8813101e28f253cca79103229029b5c43f068a0b1a9b4c0870b8e06ca9b3c087062a1e241cb53658d4a1f3a9b1ca43103629a29b0c8e712ba256a0e0c1c1139d0cee189833aa6bf201c4048a38a6bb1b4c1655343810e0c549a1535b8efa1f2a9acc6a505554d561cf9354a6af1a843e55355828244b29a9d35314ce204c51c53539022206c52053518212104c0d841b5821210140d841b383660d4c0da5345a68a05f49a7c1671fa14d3637f84d693ef104c4fb534ba3564d261c29134a68f21844755345810e02147f790fb02c644ca44cc95d11314d0e200839093ef021c08989f6929f1d643a183750ed9218e431894f0e154d062fd8630a67f2394465c9651195234643188d1067d22e64ae88b8a67b05dc876533b87ba067299cc74d06714cde3be87c905321f3299ad335102a1ffc52153359482202c53f533382d6057487d49f78b9206e20f3c9f703d2079c51149f7940a07ac4fb433586260cd219cc31306714cc604280270032085410983e1055526160358984a65f3c0415e8f6e9ff302147fc827504ee404a8f2ca7b14fa200c51f4ff9810a479413e8ff8a65b12b413e86710d294cae3be87f2956b0b3455a82771de52ad613a82cd810a3b9413e8f5c85970b2c1a882cc955f2ad429a8aaea653077c1194891928a2242993c56102a11f4e18a83930e2e0d72199c31306651f3e3e9870f0f9d4c9618a878307294c8e3af810d09be145a990c7590e7e4bb298fc7450fa24c7638f861aa6370c541c853158eb24c5298cc7470fa14c5e1fa8c3b88520cfc95f88e2984b1d6461d44418eba08ac301862e827b1c3c3908502826b04f41a38134887b11041a1843c9833309460c880718414ae600680010aa612ac0c08499011a4ae447d531586fe1d043b8531386fa04ec1ab8256a6230d0c1a88256a61f34fc6d588031b594c3641984070fe94c2e1be8258a613010c972530781de4c160428041012124c61bc813a90bb21744984093810a0a840218092a60701040c88090a6030dec3b952ff808a114a97dc75925f54bf6042804501254bee1bf8772a5f329f4532880d147d4bbe97783530fed4bde333893512c224ba97ad2f5015a02c47d252f59f5202ac84052f38526024a978c37d021a04ea977c75b0a2e1c843f8425b844e18ca12ac255068a096a976c37f0ee12b8608481070b9a128c0154adb95b62b84574851f15e14bae1c0877298770e043b84c39986e30fc621851f187530de61b8c3d0a4630e261bc5290a6a30da56dcad915ca148c56d4ad98a5214d456c52e9845e17ec31752e78e7e1daa972c085012522ee4af88baa5c7027c7c752e190ea24664a289189187217446152df804e130433c84a6a5bb1c1426b48b1924e22c296dc5630e554b6626082d0a5af1bdc33c86aa917b258445e52ada55a22f296ac61b0dee18ba969c567094d4b4625f85f6a59f19cc1598262a59b1cf43b752cb86fa094a964c96512a123be4af88eea58f22ac4b08866a58b008c00e807ca5871b9434952c18ce21a4a95fc96d11a14af6125807ca57722ec95cc95f10dd4ade37b92b58982135243dc95f10f54ace30b86aaa563257c44e52af913e4ab64b0887ca55724ec4938876a55321cc456c95711594a9e24e84d281d70394075802aa54b131c36e47dd8d72202c3ee420983f6082401552a386f204da950c3f7038e10a294fd29d1b46193c628529d8c6e18f4629529b844e18ba94cc10d0a2d36063aa87571b014a5e1af839b0845) (ReplayFast.packedGroup 6 0x263c4d79399026e14d49e7480d8b9214e49d583d110024ec424f883509ad20063fd9381257d0f461e881d7100220340e9899e901b20041e88539010e06cc9d585c9101a17cc9d8480d8ff64e040e99390900314e4043810903620d541e881b30b92075c2f993b1100229fc40492eb14f520060438539036617bc8a685f3276204240d8840b06aa0f4439885c9010a1fac400880926f2287c518819d04ba0f945074801810e021450d8a2d137e09740ce83e514150f4629c8731010e06cc0eb80851482284c1e8898f021206c42058a250bde09748a689fb270a26ba1e8c5390e62284c0eb8a41010e06cc04281c90bde26bc0ce83e507a227ec12e8a248e63021c9d145398b92075c2518087010a127c39893b1101a208c52089cf1486453c9e685d50bde1d7c8a689af033206f44c787eb01de28fc52b88050a72200451e4823a762075c0e189e313c220244ef87590fd64e72406c73127621724251849f0ba2453c4eb89cf101a278a398c5c90946127c39885d1229e4e7c4e747318e62273c2f9914e8e634e743fd81d7010e02142f985f5229e45349e489e1278e269441b8199033a277c06880ef01da0e644e989cb08461cc4408d33f064117262e4881126d24f62408c8110b93208c9b481d70b9220942f9895ba29e27822e4c95b10464da40eb85c9038627822e4d3b110464da42e4875b0fd6264c9b789de9327070c4adc82326d21d6c0eb8087010a29044e78825229e17043f593cd146e17bc51f8523229a28d44d780ef0331208e9e285c983ae021c2e48823105e290453381c7272a4d444f045c98b924f649b48811a73a263c0de89ce8b934ec49ae88cf0b924da4408841d271a075c0e189e11392273412e8593138e0f949e548118b924da43ad81d71482273c3f5914f279a28fc2e08a370a5a20062678a328b934ec43ea88010bd6172440893529003172451c47eb87024b320ebc95b0fd6200451c85c90fd6256c4008a3903ae4f143c884a3010e007c24f8a6927aa200c0d993ab021206c49d885cb06aa0d4437d8993109920064ad81d7278a021c4008831036a4f563f5895b0946127c4eb85d1229d20069ea81d68fd7075c3f5880127ab0de421f840727a920060eb87eb2762205c40088110bd64d4e9e689ce9023021c08489a30362104c52147eb83ae256c3c884a3010e007c24f881103664eac08481b106aa0d443f584050b96213442786fb132704ec3b887130e221464317882d890611ba408c95b093e128c40885d1038a135c37d82cb13924e642f09237057a42b2408c1c512b6127c26b85c91062273a0ebc95b093e075c41689f70382204441884d69023264c0eb895b105a27dc0e08407276210fc40885eb06f64f344ef499383ae256c41689f7132a06f44eb482d83ae256c3c8808727ae104c0d88357058e264c4ca8a59142e4f6c51c9353134620b49cc853114c94f6e4ad85c903ad264e0eb93d712b61e440ea89930b92104c04381b106ae0b1c4c4898f26a6268c41693990a5226729a9d3ab010e06cc3ad87e72762268c3b99352a7af256c251849f0b9a4f5a0ebc95b0946021c24f81d70b9606cc8a789d513ae260c4f1852b0b4e489a0ebc1d712b6128c24f93970ba24f5a9ccd0a9057a48aa9cbc087080a044c0d841d792b61e442518087010a006424f8025038206cc9d585cb0ebe075c42687710e821d0c2cb80fb229a06644db81d9135d075e3af93b10ee64afa0e0c1c114724e5c4ca41c183824e644c741c183ae07029ecc5c9147207544c753d7810e06cc8a789d703aa260a9eac95b0946127c9d889a30ba2453c4eb880113c54f4e2038831087d4f1624f84d6a78703bc09b52f58b364532570c0270032007c24f810d15c1256e97a93c3229e4f149d8895b0f22021c04285ef229a26bc0cc93cd037a263c0778a3527aa28cc2678a7927a54f5629c93d3947e4f461c093bca79f03bc51a53cd810e42a40d1914aa5eb4f1497a843f0802101c1aa835326d610f49e1914f010e02140dd81bd0bde4f3409b93cf034602847ea53cfa7621e448558799215e4f3c4e187fd260226fa9e7c4a500320f6407786ad099e11429e6c9811312262c1ec825d130d4bd69e2936b2786021400c801f06f20ddc0de80791312026c97a8f00a7874f0c9e2895b139e4dac4e4843d27621e4425193cd087e0d4c1aa84070802278c4e687fd04ba277c4e383d9134a07248a689830b3a1dbc27f8136a79b021400c801f06f20ddc4c189c500f201a477380a11e014dae201936aa78b4f0c4ad8791094a021c04285f30bea453c8a689cf134a211c0ce83d913ba271c356868b20260284857514d810e02149e28fd502ee45329e5c087010a0674804914702ba26921c3c30d070d4f0e04381b30be64eac9b4895b2762268c52187fd147e4ef63ac8772a757021c53ec347068606c24d1c0872755256e4ad93b11006204c9de936914fa1d649b489a2a77b256c9d888131006070c9e1495b83864ef404380850ff617cc0d993c71056278c4ad93c908460e641d8819d13494f2604385f303660d7c1b483671396277c4c187431849256e3bb8753010e17cc0d993c70ff6105404288e711c625744b6895b12d61f6435982cb13921ae44ee8841099e277c9ce938d13a20da43978769033214e407789d290574f1c3fd8085119e20bc41589cd13ba)) (q (ReplayFast.packedGroup 6 0x142424c845f11fa258447853fd893616624a3c927128d4fee338827d12754fe63eb86c0a7ef011c10953f580b2016c1ae53f38c46197a436c8e110d9020e3b28d568103020400b8082a7e31d143e553ef8bea135a964c7a10afd086619f870b2592234a108c219003a08429f6c55d0e554fae4e58696a7d3230c452514f909e453c428489f92c2227a7ebd3e71fd23f5c0b0901ca7cf4f9c0ae817722b14f9e8d4816b22594f96279924c90e3258443853e3840a09529f0c04b08a54f7e9ef816d02fe41429efd05f02ca41d29eec55b0b314f6e9ed903d02da3f7a9edc169030245d29ecc7870fe9316e3d08694988b3164622880718b54f5e7c8812324ed4f5624284d8a79f4f3c0ba815f02f23f729e7d3cf030205b47e853cf9fde05a489953cd8bd215fa9e5c79b0f42437a1c9c31507254f262428450a76b1e6c3d091cea75b0c6c07d489d913a03744af888a8a331d7c28c53a589be1caa4a8c9510e154e8e084840f03614e7e0118212a73b2ed40de8ac6a60702149815399a56223629cac6090d254e4692184b921694e16084896aa6f317cc1f6536f90ce22364b0888ca6d7219c037535b86a610da99dd33b0b2d4d4e27d84f525d524c60848930a6a3012422b533b89f64cbe27a9300a62f172c3af81130a31223e4ab888ea6034bac25352f58ebe4e92975c6810cfe1caa966c0bd01b529062ad8a4126b617428f2c7110e3e1f428a7c73d0fa1453605880a91e091e0e3c183929817028c7f54a7f982a0e6c6054a7b8bb615fa53cc4fd01f1299e45d893294af12144b64a438be6135a46ec94511b921e64708878922b258448a4a418ab61f9c2f885d0947f1d1c3e54a3d82f215fa51cc087018e4c9a51bc75f0eb617524f0c75f0eb6172a4eec34d0e4e18ba451c94511451ee601f807e8f5f1ebc3dc872a905b017441649d38d2a272e475891a938b0c6418b802a93274aac34a498f847e30ba4b6c04909fa11424b5c07d00f60df409b495b807e114a49dc4ad00660234955869291d7249c49d45d386fa04ea2e7c5d30936173a368c49d09421732364c6d10d92129a466c10f0a2d1fd63ad87f49057031c015476f8eee1d4c3ff86b90fb114e618980ed06e60cda215c08707230c541c843ed8df6135a194c1cf010a0064012815912b6264c1f6832901ee04c47f383d121010fb64ad839903ae073c4e2876f0ff60fb446689cf13c24f1c4ef842711c625b44b5842b108220ac4ee89e30ea61ddc3ec86b30d7214e2215c1cf131e05642518085085523363b7898f02b2073c2518085146e10ae2cd89d287db1dbc4e2898f03ae1d8446683ed139e050451b842b144923363b789c5131e075c4f08141146e28bc215c8cf10990fb63b787fb12b60e640e78369085623ac476896911ce25744668761138a264c068898f03ae1cbc19083ed119e213451b89cb13c60cac1e38777138e1e8c3428ff8946f073c042908113a606b42f8919c87db1dbc3fd8993131e256c1cc815903ae073c04283ed07d60cac15486850f5215bc4e9476f938a263c0eb93b10ede267c0a08a33119e289451aca2f102628b2519d1e5146629043fe8a428edf264c4ad8159003200943ac876f065e1d0407e49c5931e073c04289c513a528ce404881314fd287e53c8a3f14f6205453b4a1d89f21caa4edc2b7262d1dc63ac877093a73f9c0b5919a938b0564251859b0bde268e04381b29327073c04289931fcd267e4e789e11026277a4c9c98f039e058c879498f839e021c8954905920a12624adc1cf010e44ac0e780851fce05a48ca439188160e42434c95710d124d6034932e901b1d649804539859627221e2c3c5135a0ea44d443c587560ed44fc41d783ae0f1442388450a711dce163822f0da914e60e78e672102021c89580851fce127c04f8f3f0be613540d9919d090606b44ee89df0cb218fc32589c5275a276a1e2c1d70a72073c73393b113464dac1e2877313c2278c3fe930113bd1dce0e790812762399c04d8a1f143a1ff43b98a1a878b073c8408085078a3f9a29cc1cf210202147f38407106610fc1e2c3c507a3027c79f41d7839e4204043912b010a3f9c24f81d7035a4674400809f1e7e135c1e293d283af073c7339081010a3f9c251849f013e3cfc26b84d3090646648cb81d713ae0f149e98801233a1764284919b13aa165c26f8514878b006400f837906ee01e20ebc08703664eac9e98800839f127c0eb83d1101a0f140e7853913c220049d593d309ad073e0e783d107ba256c21e41cf878a20341e8893512b6268c4eb81cf1349256e1e283d1093e20f426b4935878a075c25192f513810f1640683d103ae0f1429c89e10be6268a1e2c80d07a220fc4d1843d26d60f6c1e288239392271c12e89cc901b208c0dd880c9047453c1e881d7126a208c2f9936a926b200449a83dd104e10f249ac1c514cd208e1e881d7267628742f9843d07b20f0c506825d145d20361e881d7138207144db883f087a4dac1ed83c5135626a412e89ac9003128c24f85d1272e172a29cc1d7010e06cc4ad43d183ae0f4429c8a4103b2299a2e4c961126914e62e4853927560f4440093b1101a214404384a30366127c2e581130362102c39886fb104628e451381cd276a26dc1f29358904714e425180870366172424f83d10b96044c39893ab03b207540e78a13147e) (q (ReplayFast.packedGroup 6 0x234aa8ec5ff0bf600ac238846f09862332a8dc5f10b3554662619322aa2f130c23755158ace06daa89c6790db554063a69500a5e74bcc45a551187261e2c253550fa8ee16d2a86c60925fd51e62599478aa1715942b194e2aa1319c413895078d26541647588b4aa07159425348d591e62352a80c20b066953fe33888d2a9fb060ca0954fb898a4c02a7cc67104c553de01c94f583160242a79c7990bd2160aa78c59b0b321d1c3bf872aa9df02f4a5e54ed88160552a75c29b25c953a63708692a9cf0af495654e58ad615a4a71c60d0c261caaa70c9190931537e4a3887ea8cf227ca335385a70a01eaa6ec5330a3e117aa6dc18b2825536647988a0925b011449654d7890225b2a6ac1130a354b0e33592c2a83b155ca5e85dd25625072a69c7450c35534625b8888a99f05742ac81a50b6a2484491889f11e6051c004845ea99b0dcc19b4895912a247227bc4f72925532e2738518a89b1774a2654c9830e531e0638154a98b129c0aa878b0725530e2ad8596a983032428884e8a97f0804015486390c60d84464831ea97b06942ac8146a97719cc1314a4189662902a5cc295042152dea4984a6881b10343c4c789072504c609893f4a96b008c10a54b3a5d650c2a56c4f3295952c6030835ca95f02f406e54ad823e03723e0c7c109fe1672a55c6792863021ca1854538c2e514aa54c61712bd529e2ed8578a94b00e404854a39186216aa50c2a10086023aa4fc6792809527614d809492a306b44a8549b8a121172a4cc6231a99525e1bb8252a92b1424a19948508bb12cc311845ca92719f4a48c67b0e55500e3b29402a91f03dc07c874f066952363a6833aa91702f40b193b8a913083c1098615066d521e38187bb0d5952164798916a907142422f548191e222f4a3fc275281719cc0ee940aa8fb21e4482547ba7da1cac33e84a6a8f319cc469547791a62482a3ac375270551ce30b93e0a7ef4fdc19b54718c1a184c22393ed0b3a1a74253546f8ad21caaa36c1632765514e33c829528a551ae1a88252a8d3230c4495467924216d2a00c03f280151960058460a8c71edc39554618f761aa2a2fc29b25f95176025861708ad516e20687890ff151662fd862ea8af1274355545589be145aa29c6f90d5551464518498a89f155c0a5544d8aa615eaa19c5532865512e2da9449924a23d2a23c7470f9951164778864a887010407e544180860a4c047543f8fce172aa1ec7910d2d4ab604e92ad04c550ee020808ea87312a43cc86ef0d3150de010807aa86b077413154338bb215eaa18c4c725a550be3048452a85b1144a15c74b0c3550a601b81f701c2509e30484eb08ad509602e802aa84712a43cc86ef0d29508633881dd10be2412a0fc901122d5056a0a8262a83b244c2bd541ba7ea01e2a0cc8951279505e0ac9412a82b23144825413808a0242a08c26925f9503e25086d4a8170af4131540180ba50029ddc55702914ea637e8306a70f244c9bcc6711111143e0be8033011913be24b857e89bb184430c872a817f13bc28780bf09b94cce9a38426a5e7251c35f52ef807e4b5602e940aa52f4ac42ab9297028d4a76958855702964a5e008888895b302f40a54a418c4611824bcc46112ef1afc4b2c94711ed258e01e824b00f12586063815092bf012427e845692bb13142364957848e093c1ae4955898e29023acc7592775254e2fd92d492a300cc9d447dd87f21f724a6c4c726f125160b19332927f1d6c977492d810a4bca493c54315b11da63a887688fb71d4c3ed47df8ea61f7a3ecc7530fb1118e221846288bb110c22e446188861182476c63925390c961858324863f0c2c18f432386160c8a22fc44308bd23861f992968f070c543c1488791da221a385c95d0e150cfe4ae833e843f238410f485f91c2217a46fc8e111bd231647088c49167238445948a791c2229a44ac8e111292206470888091a72584469401592c20052455c961115522164a68884923f25944a840c392ca030a486c96512c5242e4938978920f25144bb4903928a243242cc95710b124064ab890a91e7255c47945f992be17e2444c95f111121564af885491ff257c49f48fd92be247a385c9530e1523ee4aa870a8bf324b42fc44dd920e137224cc9010931235647f849891a723f424c48b592061262444c8fb09310cfe46a833e90af234c19f421f916a087a061c8890185005642b801490bf217c00a485b90b6005242cc8590029215642a80148fd71d643f5476f87fa1dba9a0c75d270d233627388cca6571d6c99553278eba4d0297cc83125f14c363ad930ca5db021c99352e78eb24b9a974c75925d94a6e3ae92e884b71d7412d4153810e054a0a7c087029d0556043815482af021c0ab47f18eb61fc21cbc315072d0e5618a83948ff31d6c3fc47f38eb61fca0a8c08702a102560428094811f0214047476b8eb21daa3fbc75b0fed033e18c80ce866f0c4c19b46318eba18c231ac75d0c6918b63ae862ca5331d7494d462f8eba18ba319c75d0c65078e18b81e28123021404849dd8ebe4a6228ac75f0a2914763af851c8a2f1d7c28b451b8ebe146a38ec71d13b94f1e1fb93c69b031d446c04925928a24929d4c163017a4ea4046540d80ba00f4125940b890201f2a04c04b09f6501e30c8456a80b131425354038fae36b29f6c55f27d95006240807aa7ff) (ReplayFast.packedGroup 6 0x21c839808512f758247ed4823935a26ac12fc4092635025e411960106e6046418d84a3093e04dc08681092c162b84b0790f9006602f40b180db12f6269444588912c0e025c43a85d52c0a215446791bf135a12ac12f850e95c30c6c08c960110460dcc09b835306ae0424b05960d094a41748438033017a058c9c680db134a4dc4448960710ea2b84afe85f321a610ec38282990d595836163960d210e02bc854560dac1e43e48cc81632c19583e0ae81a31349582e043960aac1b0ac44d54823ac02021cb0188232c1741ccb04c0a12261580e0438085032d208e1b99603104604dc1a98357058e1bfc168482387be0f241b98087010a04dc0cc81092c0a581c41156058bde2b82b01c3df07920f541f18373010e021409b81992c060424b025607ac0e421c0d290d0ac0f06b40d191c0ac0b127c9f7894f143e471c86b81a31045580e09b813506a60d5c163960305a158061b98087010a3f147d78fdb2c0204dc09a8fed06a60d5c084815b034626941ea83c907be208c16382d10dfe580e95a80770611580604280871fb63f141b9833720361c3c1c28165072a065c4d655ff8f8e1ab2afec27d2bf712b40464a55abf615cc2ba8a54abf726cc2b889c0abf3169c2d589d4abef3e1c819809f219d57d64109380abe71d0461255f186a6145aaf7d3d125f60202957c1ad27724abc43055ed87b210f2af5c03d064e093410755e9832a5772af3c18b011d57960ee92ce8f8b1f1439555e38ab612fc2f785d0abbb010caee55e1a5d6550aaefc043053a4b92aeec29d011d555e339955686670dcc19955db8ce6077413a86bf1292098aaecc05714814a761c286732539575e0a281bf076d57562798548aba70a24046539f802e4e7aae8c023088211baad5c4b32b5525de25989772b55573e35f8949918a2522ae6c4bd1059572e02e846eab9317ec316536f80de4dbc06d5445a88a01baae3c55703460522ae2c03925c9124e2498011092a57041c288a52b87230c13355c1870a05b40a555bf86e20ccaadec32b041d56ee12281df041d56e63d0866b132556de1b58069048156d61b980f3027122d633c954327b2129a24cc67104f60e1424c88b51146230c0a5800f2ac556ce1518094ab6311e402885092896117aad7c55702c2051a964c1790bba154c25492c8ab5b11fc22755ab80a21182ad4c5ef09a5569e23f8450ab4b120c03d846d2b4704344b555a1819a13a2acfc5f30e021342abfd57f01190cf63a38502825b16ec2694129825a0cf409454b180be52c228ec4bd097e1472acec04508ad566e2039596ab330474541c31d1505565e1bc843aab2b043428c559386a60d0c09d5587897e134aa5ad4b500f1560e01f8456aae312d4ab855178b1e1d1c3e44c778b8e104c3fb482f8b8220bc37f893e98eb06540474c738a32545c28b4c7189ba31b60258456985b561c618863f185931aeac1900a985730ac63b8c71073631d2615cc2b18e60e946364c2b87420eb4635469981e630aa083c10b020e00aa348c691091a1a62a21c3130632510a0fbc239063a07daac8c6f52a8d563e45888770119563602780571dd55616087802a98571d3c19c4ae995d230acac28acb0a522b4aac2c5310a56355a615cae91a962b242a18d5095d330acac28ae50a7e2ba2ac2c5450a8235ea615c5270a5a14bc578496986821dc2430c057096a02723d4d58518550ece39b83b306421ea44308968ab171cdc3d155898c8e2daaac3c6590c863582320c6410cae196c6284d738eba1d6c36a4d7180be11ba6b5cea108ee3a7a56dc4a3069e249e03189c48a4b2b6c4938d6b0a5614946b94d6b9ae214dc6bd49278a7a249c2988d6aab0b5614ac3865b0c9a312aac3d58518a619546cd55858cae19743288c48985730acac28d5b0ca63592ac2c64f0cb23572615cc2f1862192c6155583a0221424806558189821bec268557fa5c215eaabec05708c10446088810900f555ee11192caaaf300e4a755577832a0a5c04a5575890a13524c9c4ad13260232ab9c5092ae3015c22f556f8a1212aca1985d90aa6244c47788fd1112118c35d85b2aadb121495b556b89e650caab4c48309a5559e437808ca99f12c428494ceaacb121403d55638ce2099aab0c7f70fe20d0c3879382aabf1b3caaec22f0c5d556e3bf8781094d0ff61fe87d8aab3005c0118216aaaf0acc1325555a6424c5422a484f90a2213caa9c73d25d11cd63bd83868aef1cd42bb87a4aaa30f5421d554f8eee1f62aa6c06903a63d02aa5c7490a7135666ac8c31185a18e46154d59aa96194c3238d58aa97358431e8d5caa930fdc9b0c81306d21da49b08424aa8f19e435655458efa1fd253dc55314f5550e2ad9541898e129a0f9c44303e554fe3118660a54b1f9c95246618cc2217447b553d8f22165a368c49d0da2172c20987f2a9db53b44b0478388161e0aa9dc7e710a154e625086aaaa6f12842cc55358be250faa99c0410322023aa98c501143954be0c18960a87f131ca1f552d893254ae48c8578a9231ac4355877f292154a613a81dd011a216443954e1a866154ca7055278cfa19ec27d84f50e55549609080dca84302f42ab9420a75b22cc49e41f3948219ac46a40c38186215a00ac8ab002a07cc05d93aca973185ca5c552390ee21bc45888ef08c2190c31b81f0aa4307740f8551f8aae)))) (q (q (ReplayFast.packedGroup 6 0x72e04295651f5e0abc15e93a9207106ae4b99347085104ae043898713f20d9c98d842b0812271c4fa81a30356276a082c05502b2071cab2808520360f7cb0683d52c0a28344fd83f3020a4d843a18a0a820b025c0e38055010a559480d83df130e0f540e989fa80ab071c04280872aca3f6c7d78dfb1bfe025c02a89a9130204144e0812b20360f4c4d781d300aa071c4d480852aca37fc6fd8faf010e3f6c04b8981020a2704095901b07a626bc1e389ad07e64d843a189be8257021c1cc83852c0226b44d388cf077e4c6c215836b138626bc20489a5100626ac0d181ab2a91041602a81c7010a021cab28fdb271658344d683852035015604280872aca3f6c04b8019004a0db402a83d726e2406c07c816d09fa40ca02ac1cb06da021404395651fb6284c9c581c7010a021cab28fdb012e406c1f08987140627ec4fc836703a201540a083f3207610944e387bf11ce238c8198899277e059c2b9812b13fe03fc0828a0113ee137c50785170b4258720e5c36d038e559404b80850ed2208c80d83e11fda261c0e589fa90470db404280872aca3f6c04b8019004a05940b68fc52c1e40ca3b4c36d010a021cab28fdb012e006401283d726e2406c07c816d0b1e40ca1b6c085010e55947ed809706da05940b68fc514f240ca1b6c36d0ff6253c41181c7010a021cab28fdb1f5e025c80d8fed03461da45199369133d1da61e981c9130d0db64118085010e55947ed903b1426406c1b68085010e55947ed8faf012e3fb40b081a32066546c4d189cf0396260a1b6c0852aca021c7ed903b1426406c0e38097077e21141e98a0d130e282c4fc8fed06da1cbc3bc81610ed21e9448689589427057c7f64823810a021cab28fdb0946166c81981611fd9183e1968eec838f025cab28085038e40dc13b8fff003e09c48068963010a3bb47d7832d814a3fb2193c0691dd9071e4118269094a071c35687bd1455071e4119565010a2954806826b1ffe0c9c1968771010a55947d78a55201a0ac441194751f8a021c7ed81c726e20f8c3de87c7207640cc0b389af137e26ac404935d1385071eab2808514aa40341358fff1f5e0ac4411947504d2129435796190c1e4decaaf83d51426071c81d555f937e26ac4d3955f1377191c4dd537b810a5594a3a8fc5010e3f6c0ad8fec94ab208c1348a550e0a28ae4a79565010a40ec41194751f8a09a40438fdb094a1ab49b883e30f8e4dec0b39032904751d41348085010e55947ed84a5203609b413d8385201a40dc41186ad0d561d249c5961906ea58a45154823810a55940438fdb20360e147e281651f5e1be481c82bd2c06208aa3ac0852aca589c8069625206e1c1404295652c4a40dcb13900d2c4609a425286ad2c56406c52a83e307ae51d481d562b894a09a404295652c4a40dc356938b0e921aac0438fdb04e60e147ff8a2b040e0dd4b14c9e90cb228b2b12c27b04ee5892b13c26b04da58967ff832b2035588e04295651fda09a404280872aca3f6c252816102be40cc80d832b1ffe09dc1359037201a1f1c38286aca5534aa40fa536784ea09f48fe53618e5e4d82509ca1f14664d7450993671435546e25187bf2a3529e600c802514f158861ab82d0ac3f128c0438085032e067407a8596ac3b1dec3ed516d834e45b2b0dc593033958661b8874d040e0ce2b0bc26f04f2483aa3ac9af137a20644a789be8e871d0c1ba40558ff6205c40d8a0d14161d24a3a405380a6015419f5615880a10ea0e0c9a303810dd61ba8770ac2706642b787a4ac230dd43a18334ac1f163c07c560d87c60f844d4560587be0f244fc41c7894a1c040e35565aaca5812b05c1dd03dd5816b059604a6f74dec4df560b813e02847a295658032025c00f9564ac0b3c1c0559086ac031294042837104060a94156833505f21d343a486a8aa930ac44ed43bf877e4d0a52ac4a512f71c0c0e3c7bd0d59025e0438085012e25ec8394097810a29547f6960114aa071c04b80ed01e605ac04381b32a9246fab00ca55038e042404b80ed01e6021c4d981b303625814aa48413080a27048df89c3135e15c440189b70be6471a52ac1c70212025c07680f3010e06cc0d8840f08265524b0580a1219e071c04381090362101404b80ed081e104c07981b32a92582c0ae89af13860284b0089c114aa200c4db85f321ad582e2528085093e3ebc819816113560ac415e900d2072582637f86daaa93128c570c5ef0b31071e04b80ed01e6128c0428ae12a92071c7d781a3134a057c0b0901b20660cac2ce8fff0f8e0f8481b8277138d071eaa48ae1038e025c076837302ba583c4d296070bde17cc86790d72c0227043ce90b7065e0cac9c19099137e09d44099608ac03025c076938b135a0e1485b832b07c2580484c554995c2071c04b80ed01e6128c0428fed2a9205a40b591a7237e0cac2f7859d2312581c1f08275138d55260428fed15c2071c04b80ed06e62694b0385ef0be646fc8e3960513821e743cb91a7065e0cac9c19189137e09d4aa4960993520f4c4d75605810a3fb404b80ed2c09071e04b80ed01e6128c0428599038e3fb48df816b136e2954b02d38b135a0e148d3832b07c24624b00c2751351071e2518599010a071c7d79033034605844d241c78946166424f815d2c1e26dc4d290cf038e17a452a9607135e435c41385d095c3) (ReplayFast.packedGroup 6 0x4d0c514810105ee0aaa069c0d314760bc41df8a19145206d4b008100836b0efc51482f114320f4c080c25d1409034e1b88055010a034c1cc8101036a26e40e48a0504060f841e382a914de28a416982eb05f20fcc3bc8a1914d6205421388e311ca235c9df890d070e1dbc2bb814114e229444ec89f70d324da452d89970a56298a0e4c1b513720dc408080d300aa021416a808b1fce270c7f2824b065604d47718fbd0242265a0dac3710202034c1cc805507be0f241f18a05145229bc16a81b5065e03b407a899714a214f41ba8a6c836b1de41f98159010e02140cc856f036a265c1b3842111ca243412e8a19039229ac1798fe7233e4fec87941c98d1620543d341b5810a021c0cc837100aa04d409b8077021a291c52d85270a42298c2c88a508203070c0e981cd13b2265c4dc810901b303b409b40d3810e0214b008a0501b2034c0e981cd132e26e407fc0ed032d03661d7839d14de4e2c51440d3810a3fa413e91ac80a7021c04289ed036a03fc51d82e306ca034c4ec93c70386014c06c8a6f03920404068819713720ec47f48163225907261cc83c707be108451489b911c61de40a088d7070d04060da80ff1476036453781c306da040451488cf04be29c450c83071006026c38390908203070c04381c9074244b487a814101da26e206cc1c3010e04141f08a290392552c9aa89b880a706d407f8a3b01a627640e193c713da0d941718085004e0064511821500a60ab41cc842111ce238c472939b11ae2434080836114e2036419087330e6e29b453783812be903665118a3b03860dac3fd80d914de204c9e88a6c81b31fec1f287eb137229b406c9345103629442c78a6286d70344514808706d60f944dc8141268a1efc89d436b94520e645118087010a29bc1f587370ef2584a1b0c10114520e6404380850ef61cd40a089b907ca29bc39b880306421e94068856f033104061cc88cf079e0f345388a6f13721cdc3bb880306421e942b7934481a706d407f8a3b010e0d840698a29119e102c53881b107f2042402940d3810a06d4013801901fe28ec1b08215055a0e6451189a30b424eac4f6836505c6021c1f98053021206c409b841301a229c406988e10ff620244018a6d0fd629ba069c8e711c64e6c9df83212c3a1ccc3fd93bd14d9014e04281b5004e006410a82ad0732288c18589ed01fe28ec1b282e312fe007c012899700f2074c0348ee308423cf46e18f4b1dfa12b401a88e700a6226406981271e2a040407b81592a51034e01a80d501a654a21b0c9a30b4227b41b282e3010e01541b0839907c20f1c1ef8a6f145226e41f981cd0842238c9df882314e24da44fb841314c6296c0d8852b0212265a1b0d3ab1346128c0438085085628a40e48109026e03b407989b9039a0e7c7f48ae127cd07264f680870032007c4cb807903a601a4aa681bb870a3caa07fc9ed010e021401380190392079410a83d3077e0aac51482d305da0c3450c821b07f606ec4ec9397080a06c452d80ff02121d5c4cb836b116e56da0ddc3bf1452026c16681bd0376271c4cb42cd810e079e841838520d10726043808505520ab417683d3078210b41ec8a19144628a44dc821b07f607244ec809b0376050483441c986c20c2c04393970362296c07f81090eae23444cb889700d2072406a8126836b27b404380270032084c39682cd03ce06d44ec41e7940a021c04281e7134a3f947d381a31fa5079e50281e704ea270c0dd89c7937203b49ba42cd940a0b5400c802704263fe43968a3b05fe0b344d589d9038609d44e1c085135b09dc7f949ab810e4e8a166ca0505aa006401382131ff20c2451d8085003e26947f28fa703b2029453182cd099e01f24d2c99f014209f484f499f84fa463a299c533148e01dc4cb85430a6e267a299c53f0a66267e536931514a1262e39e876a92e7021c042907d1f72058c833436d93da0b8c1b64833873228ec46783cf10664cd4999897292b31ae4405877b07f920ce46783cf14e21dbc537425f810e097a208c4110fed208e40187698eee1f6a396ca05132e02140138019003e27b4109807900d22ad205bc2bd016d15ce21281e5010a009c00c8a2306be0f5c10b82ab0732108499f831e884b02147fc82a914090f5e39687330eda29b2193c2d305b60b2c50c42e585ba0b9c172832687ab102436d436d810a0aa415580270032085499883df065226e216fc0270032253c97d821485ab0b5417082df064f286451d82f113d9074604293b10eca40320e3d0d5010a40e4095c0a12389041604383cf2649025e01b942080ab55940428097020a071c18d805502b2021c7ed83851f5e0ac40e588d9076e10647f64097810a55940438fdb020a0e1402a81c7201a04ac81d894f012e0744467938b146507464fc8a25145a28d4404881b0e9228c45138593266d025e0429565010e3f6c08283850732071c04b8019003e0efc4fc898b2c0227a403c832682570214ab2900d010e3f6c0828385073201540ac81c71f5e0c6c252849f02560edc46c81cb055e0af481c86fd0db6233c51288271066587a0e5c8bb256209941308497001e052a095c7fb010a559480680871fb604141c28399038e3ebc6fd8dff012e10540958fed020a0e64b0080852aca021c7ed838500aa3ebc24f81a3033a072c0e882ef27dd0746508842b1391)) (q (ReplayFast.packedGroup 6 0x56921e7d0c123620dd47bf957905990f3626184a6879322b445f43c781ce00aa1e0c587094d0efe2a9857e8767056ca7743b185421aba1d7c15b295d0e7e25e847f09a90e7625489150b9215ec24b8692870f13d42c2930087031bfc95a437f8886154c258888886eb430405291b086db11ec0f9436b8c12113a1b4c70509a90d8e01f848108a10d8625f84d6865f015c23b81f28653142423b8d4d064f137c28a43258aa65342190c47b14810c7e33594e885e31bfc172c48525690b860ee94e685ab0be4166c0a924310ade05e92ae84bf1b7424e86d68407031c0a741d78962520a0e8c10d026d073689681ad2355072639c8320838f021c04281b5a79e3f5a0d5c087010a4dda0a1c74f01e653320a0c42901ab4f043ed40d3894a127c3b982ca813322c442d405380a6034c53680990e0212943548837278902660698a6d01aa026402984a5010a009c00c894f02861aa43559381054a0dfc10a40d381aa026402984a501a61aa453786af028206ac51481b514761bdc38082cb14320b5c4f692f906ee5804538843914461ff420283a513b2026c86041b58dee0c9a0d5d34304be28ec16d8a18828329bc25286a903ae28ec40981aa81a7035404c805302821a9450282d501a628ec41e93b103a21d94b0b40d38d4a281416a80d303571c049d84141810e4c945148a6b05ca073c0a093b1278a20fc4128a3b14e20da41f9877b0852238c9df89590fb2286435982ca82831fec40c843d1475035604c8053094a050406a8a6d035606d453586a905ca0f6c9d88819147506d60d5829f0d4a29bc0da8a3b10264ec416d82e314324e4c4f641b58d4a29bc0d583990d0a075c1e083d907a628a44dc8a230dee0d8c39782cb14320b5c4f68377036a1ff49e98a70836b1de43d1896727360c8406882b112e506ae34284a509461fec3de86a914de1bd40d58a3b07b2211c1e989b90b36298c51193450aea0d8c1d941ab85962864537872f07320da419383f508460ca447289b9121a0f343d18779145103560a083990132014c34284a501aa1fec3de86a914de210c42086f5105228ec5318a71064e07641fc87770652109c4dc88e507be2434ac58a2281ab014c25280d50d52050e97d8019003e27b40a193d100f1050e04c80530dee20349e882cb1476265c50c82e3126903564a78a23028202640298019003e009435283e507b64e043f58a6b137203dc51d837f132e01e417380d513da01a478c414180a6129435787bd0f8605043b58a6c8283281416a809900a6129435787bd27621aac0698a3b07ba26e404581d081a7202453888cf26ba28a412e8a188133014c252809900a6129406987050d5104163a4833481a7014c3528a6b01a627b4082865914d9041639e80530d4a127c26b88370ed5034e02984a50132034c02984a5010e127c17b82eb05f20a6451d8a190d5258049928a2314520e6c166809b057a27648d782030db5034e02984a5010e021406982f705f20a6451d86a903b20734531961b137104069d5814081a7014c25280998e0a1aaa029c08500a6040451d80990286034c0e181d303b207344ec899714c626e44d193ab021226ac09b85c30ba603bc52d824b00ee29440e38a4705f2148450293671ffd034e0a182d30132014c0698a23020228ec1af81b505d60be40828a1914d627641fa89a3040616845388753101606ac3ee41b5810a009c00c8217036a3f92082c2eb1432026c83f829121060b341d68a29020a29ba0dac0270032281410b899e8287014c0808a3b12fe021c0e482e505b60c9c5358a190da6088c39882c714e2276420481c3145206d49c780a3211a41a484584ad028616c4a8441b580a6040451d81c905b628641728a6b064e1b4c5388223058e1024514877b0e624f1c359808501a606d415583990132288c1af85a10fbe25bc4a688cb07ae0c7a0e4c08501a6040451d8087039e46647f3912b2102027c79f853314c607244ec93c7035a15cc2f9919c8393073c4d187310be628641fa8572836b009c00c8a05042e0b547fc409980a6040451d808503ca0264154842505c228120a0c1090275026616981e500a6034c511810114760d7c1858235010e02140da8a05055a0bac17c8399143229ac1fa8099038e20cc2108a2911c64efc0e48959095a00d4538820313b2026c83495210282563a101c49f26d2135a0e4c0851f4a026c15e86eb13b23fd47fb894d1345071e5358a19094a127c0e181d303b207344ec899714c626e44d193ab02124c4c9b485c3026e01dc53886db14b603bc52386b9038e14845284099810a127c04c8fb51fe602940e98ef30392265a04cc3f5010a079450282ad073208d44bf8087006a080c73f908d226e1084a9081dd01320adc47388a9067e030442a4203893e074c05580a1132e3c340e4c07709a906d613a80530406040451d80191386074c4cb807708a504060698027003204040da8a05042e0b547fc82fd086629ac0e4880d14da09dc0428275206e1d94826420384ea09dc04289c31de602947da41c9810a269480286eb200d06d6069810107320bc450c83771446021417b83db07820f641548a6f03ae28a44dc81e50ef20b941fd8a6b27a629c40da88c911ae4efc1c382b302821f7c4ec85a1134506d653787371372128c18f832506c64d1453693150b3904061788a19010a) (q (ReplayFast.packedGroup 6 0x3c13347c385321ac43e19490a78305dc0c09082934b06044d293b38f3a29ea9d5c5ef0b614ea67148e2b0e554e8e250859ca72f02848e1538b88020c1a9c4c5ef27b94e1625a84b924854e0613a9094a6f7027c79e43cb879603f29bbc275231d4dd604f8f4aa6d34e247a34131807601f40988080a6c3101c36d440b82aa054420581b6a68b0b0c9a25025863240929afc16f01194d760c28960a6ab0d6c1a48136a68f0c4c18b820ea68b0b141ae533d82ee05bc790533789821b6a99ac23d2a411e0e2bb89c70f0627e21b7c31306dd4cce477886ea6630e14ab1800f02890ef63cd841d07794c062ca87d094db1c3438b875b14d94be62b684a6a5e724d40c0956694f312e444440238f3229e200ec023003a01ea966c55928a2522a238c05d08e14b0633586e30d1d4af633586e10d1d00a6014801d01f94a7624d84d4a4cf1b8c33592658f3605ec4c94a798dc629e2930c4650a4914ce2848532a4b7233c0ab4829830220a23f4c2c50fd2097a929c38502d2072cab352498bea560290cc799279947ce2b0818d0b3527e60c389f8a36317bca614f7f9efe145a8b0c5e1022d0efe2ee83bea23705a40ae91aca1df05f4860c79913252546258895083c307840155025862603ea5b2c65316c9401e11786329ff315840ab46b58d6a16ca1b7c36f06b93f6ea2281d682cf04840b380dc9faf0e14aab4fd38cd64bca7e2c9cb0d213dfe26f80f89d97487431192329d671d7c3ad85ce9d4f0acc33981dd28293a563d0816d0afd3a0e0af811d063a4b3273fc05103ad394633583249c83227ca5e4e098cd612cc44448d38cd612cc4694dff908e10f26fdc4070fed2b6e37785e915b5375e3c5839491cb057c1c288e4985b46fc3d091a695c306442cc4adb883e1e6440f460783c2181a55ac67104e21a5253cc66b0d2929c63f6878e94df060ca634a6d8fa2212a535c55928ee27b22f8c7e70be22142065c0cb0055298e18983170429296e1a3825294ab065415349d98c462762528c18f011d291e44f95ae848b0934122835c947706140aa41178a1227b2062c12f018a045a51cd5c91abd28d60c98598946319c413b94348933155c0b6849893b319cc4ec4a2b850a316a514c2712581289e0ad93b2941f155c5074a258ce25484511d3ad0d2d286648d88eb2871237e46f893c94270cac1f44a11801e0382507c1610af528161bf89132591280e18d80e293ff032c0ab49f98ac2167244ec11d0766056c05e889c93ef09b40af83852aae4fa447249ed834a15642da49e98ab251441d949d3a5921e844e949db8aa61774a8749d985661afa4e7c405086d27260c18202938f1584a644945928a271c0b7817d2265271e4a2933d21dd270e10694be93730c4c18b8216935702249e793e6934b4b84046499f8aae05ac2bf499789421ab24bfc97f030205f487a497fa35205ec87d497385321f1c35844738eba11ca4b3c2992bfd25660ee94ba92a705dca2649518ab2222249ac5530ce65342472c559034a05221f7c313062a0fba46bc319062a0552468c0c7030a011c19580fc919f15aca3748cd8eca153a465c5190ba923263a68334916f1ef4aa24897896e4fe242ac6230dce1f5c6d24841821204da197c4b3065d20ce0b6929c90530a3cadc41f7806e07da411c7192a391fae25895b08fbf15644a847dd82c2507205fc443017d1efe3ae89528f4f155cae047a582c2571a16fd2e705bd124e00984928f1312d4ab946418c8230b23bdc34d15b51dde38393ee8bf30dbcaa84445888a17e23b9c4052b2d1dbe01e95ba8ea712d4abe4735897a55a2399c4bf2b3d143e255850e8e5f0114228469986e61a62396c10d25e91b763af88cc86170c2c72046d7893a1ab2369c67304cd1abe9fb82108ba712f41b445b1897e4b722c3c4bd0aeb120c26a45738dca1afa299c5530b69108e25e848306d110869af86d486170c2c29943118bf64a62187c0472b790c3638086ac86174bf42118dd708423a9c1888ecb0ae609a4186830f06160a5c14d8eb31da61e84338826711822374a0b83ba86230c447288575260638222bbc18714710c462118dd7005e1084753826906220c34187830b0aea382414b8eb305363a0c7698171023a558ca3480da8aeb108c04f8dd68ae7027c704442388423a9c21185339c12028474145218902256a215c609084f12144ad442384d20c34187830b2af20a5c1498ed31d663a54ab1860b117e230445688dd03ea00dc728930328263b2c0ac8422884b17d426844238f420eea210c0a91d050fee376869287e715840c6859c87c70a8c97243e18a1211dc5db42cd859a40948d880a121810f7e2f08509096216d21ebc5ef09ad0dd601e92bc859b0dd47bf8485059a45841ba8f7f007246c486081a301524864ae29579125a0e04134926523e6499c33881dd0c1612ec15e940b255a22fc0268001115a0f3e03e823503e10b5625e846c859b0dd47bf848506ea3dfca09818307a649240c5925b079e4994254911b02b2494c2798477059a130425f9267292a4982166c3751efe46c4ae290c109aa0b3416a8080859b504c0c583751efe134c2fb84d503060f4c924925308ee57148d883d700b6492486082cd07020bbc93386330c460af465d42cd859a43021ebc56700724e144b58353019604340ab87890ba90f4e01c805d097a) (ReplayFast.packedGroup 6 0xd0c163401b803650da690cd210ffe35046a3852d1a4d34863ff8d411a4159b62988ad0acd70604a874965abb22594b34c6e10c4619ac25986beaccf1bac40f54958aae17640d6944a9b6311dca4a4daf8a52354a010c01b004201f26a0c819261e205640c88148fff1ffc98788191a811ffe402880b0ffe351240ac8151b61206640c88091b5d350640287fd1a8136be4098dae991f0d3c394851698f3323c63c8645192159962b081870b310e362b5838cacc71484240805d104658f2a24c1d728920f7a1e5c3cb07e55986ace80950d4e1672b2fc28f02f624eab2ec6292855596e01f895b08a21d2cb2cc5fd0c3558be33e849d00ba0d8cb1784df08d90f362b380870799595e1518c74acab130cb29c05d08de0c4403e4a358bde28d2b28c72b09f213a2b27c01700c25164229564d890a56a2b25c18f2609592633584a90dca28aaad4c4bf2b51591e37f839eac8b4c7c98c8456ac8702143979353a6a6550ab20c2a32b231ef4ac8563f80720f8aac0c5f32b0158f6290942b06c558ee37b84d6933f12ac4cf563983125772b1bc385039623641db46038456180c31844ef89de1a5a1e5c193018e0f2c4e34ea784d63a9aa25c4b90a12512cab847418e82137c281563586f61cfc4229382ac67185c213563182d205ec8284217808e0cac10b562fa9c61482b16c765203517162e285bd094d51d63dd959089cf139c08780cea78b1d049c148c584ae51d41ae48a7914e23149e2562b847a08e46e55629862e0c4c02182a1041d589e33c9542ac4b0d341a095cf2c4a0a5412c42ff85a20bfab12c3170626185c10a40678016019ab11c26f04ea3a2a6f3cddf0346379ab0fc26f1c0d585e1599616ac3b1fe4424561b80ea01c4015561984723a32b0bc2b11c850a7e025829f2b9d393618a943d030205a47268e75138e395ab09c0572559583e1d683a119a5583602282a12b9d510e27e9442ac0b125c2c05603915a07baa8ac0852a295806042804513893fe618a83191ff157d614994aeabaf07749e9c03727a5574e14b819aaa2b00e4a1243ef83260fba6f3c1a1062a0c646ef8de7034e055c2b38e0291af0d2c1a783150632053ca8a88d6ab9f0c5c1898617042d571e0d68e56a95f092ca57543d82b205f40b18e75287a395a1f7c7c707dd53fea7f88f0a84b0c5c18c9424ab830c5c18c803b2849510e0c894428e771cec1af839b1023204447055bd831a50f2addc341069e04eaa1ec56111ad4bce18a831325e650f4680839b19cd50f618a831307420eb466852f3862a0c4c66b8cf5074a34b207cc0f906e603f2535c27925e5291e304943d0b2d1156254893312261a4c2bd860909d61152247d2b1095209ec2478832947717740d28a6b13da00445238920871b031c1c68a3aab734b243d0828b27d555260bc954894270a4450952c18f224b02109c25b2b92110410955b784e650d2a0ed41d11ed56c624d859c94a30104528558b83ba562aa5cc8ef1115280ea2e8a03297156ae3eb8ad6940713ac50154f9918653e2381c7032b5554f6a04804b08ae1824308868f27da54f2ad7c06903dd56ae3dd86b08643014419048df82e20c74145879b11bd56961c18156ab3f12cc2848e7f0fae563e47a89250b65562e05e838510b222fca5d556984e655a2a5fc31d017a0e14a5d88bf1182223c45188dd2bae52faabec0c7147555ce0fa83a5297555a61c294ba86db0144259836caacf110c2a988d51cfd008e2548022aacb1e6496046618c461b8423d823d0c161984ad5555f852e55460c48094aa9b11ec028823d288a290246fc3bd11be1a429d7ca41275e1a4a04bc4a9012d552e0bf95498f42160aa32c7490675250e33584b30d7e25044a188bd11e65194a7c535f80664d7aa94c85d0cc9514623b9450a99b4eb4349546da99a0ecaa33c55928ce51b2a8ec17d0a1e4b84ab545b989661f5c2ef85090b71546ea09803b00f603bc397550f806a574aa77c5e10a1235daa74c5a70d7953462fe86830e1e186aa67c7651ac153364f688a71251532694b8912a98f1b9c35f549b88ee526a4acc6732b9e2562a43c64f03dd117628483df2892117232dc49d290d1936326865b2a4151be305946ea9871c843e547c58c161f12a5fc03702e20c7406d54bd821a146aa5dc1dd0da54f4e18e81f4a55305ec18e92a90119294614b8a50924709dca9041478a1206944f6855902be2484491889f11e64f4c0a3533184f64cc2a57c03d268d523e1399018a90714244ed4891912222baa3bc333010151d62028306a8df323c5f48647192151462f094ce9daf0424a474ed59daa3b5c1ae4e8184ea3a4a73ece7d1d020d72a10c16f02ee05d488b541d928e1af29fcc5c30a2d1f16146866b0dc224ea3dac7b50f894fde13e93f68b6317cc2d853c1a78242240ba90b8a6d34da40bb815d1e69494e3208d651abe191c617515d811a494c1c2887710de026c46192b1028b05140a4800f092e099a88dd11b22ba05d489b4155aa2a05529fbc27904ea47ba9f3c5e511992d4e5908b530c8e2d52121c24904860d7292bd25702ea06048e55257a35a05dc92b42d580ba120c16a53dd86ae0d1409b53d38012075a9c0c2792701019e0f7800900ce036a180c301278f0d149e353cf84f2493a247c385091d4f3629e853719154f1e1a182d0891f123c24893c58296))))) (q (q (q (ReplayFast.packedGroup 6 0x4a439d875519aa345c67d835f0b5e05023aac39b269233cc2d78ce08e7707348414129820a1d541a2834325b20c1a035d30314a20104a7587cf082a1c1c3be88510be653f40d9808529fa29440209325260653ac3e784150e0e1df442885f311c22e6439087fb05a60344044955b097a132428a8bbd17921cec550806b0a5e04a405c888511351cee020809101a21cea5ccd30314a20104a7587cf082a1c1c3be88510be61feca7e932501220b4c06881c303a623840d98aa10e774c1c0768bbf0e762e6a470c1b3175120463a287472b391d2625e84a683930d7c40840d58f9e1c1c3fd932505a603543a2873d0e92366c687922d19d903563e78707264a02143e887210efa03542f988371a1e36b4aad84bd036614545ef8d85038616bc9a540d58fa21df43ba84150f9e1c1c992892d06c2214498f9611036603546698cf119ca2e640ec85ab2695035638387fb05a60d7c0e48ba71a2633fc1fb92a10b5603520e4c35f0e0e1fec16988e10736239c34a939b039236246cf85ab17a948b61af88e107364cfc0e451a392322302204d31b08124e2a8a9c5bf094d444e2f98360970f063c5c34f71a6360e4c063856b249d2e761cd8b9c9d5b592c1534d438ce6350a755c8a71279350e374925c991b248c9d68a28970b542ca5b439d9a86323491c839d22263aac9d88ead097e468c8a99235245a179c5c28f71261e109c24295c5247a182439784d52c9609a425484eb0dbe0b34aa487a11f895216453891c94df159ca978a6f035e58e4a88547189f21404a485467aa1654e2a1dc5c90d214fdea85869f094d4e8633c9540a61f012425f8485084e11443a5950b09f252da911c6db0daa08bc3185153873a444c646923927621a762ad895f09fa12fc51a91b1094e1d14aad869d0f9532362d091530bee323491184bd08fe134a968c04929c6114a8a9cc8d24460e74b3b9112a167126ca384c8d873a444c6469017234642cc49084b1260653f491a91530bba045c91650b3991a405c8d1839d2226227ca09818f03060b3447291529b5306b4a334d83a90a55aa1cec39d1a87405c646d3a123450e761ce8f71170b2e148d1439da34648b408f941302b24bf413480d1090a109c1e9872f0c121d2c859922309d6323436f86a3247a350c26084d308ee175c2c89235027a140c1ce87c90e4a23c4484861b0ea6153caef82050c8e0b343d08c329a874bf421386a30e11323626c84d50b224b42644c62315f9321e13b940a987717bc25f84d0812f015c04b4b87854650ea5c2c0a5216529a6104956e8eab0dc40824365870a44ea10ec75506ca087461d4a6194c23dec3cc924a94c31e6c3ce927894b3360c6d485a71b1d278e24d849d0f1d275e4f18a6914b216bc4eb49e3abf229842d489e297072e0c6438b850b5e32325c1cc891706169c5c34c898b5216ac64448198ffe4c3c40c8d429ff73dec9fb82771ff558ee1a283570275589602e8481007e500403e9323062211c2a3dc60d28f5579601f9662ab9f1c045215529aa5223daab7c03f0902017403f511782ee05bc88b51ab84f246aa92fc03f24bd1ffe3ea87feaacb012cb12554d898258eaa8ec4a92ac953c6255951c92a3110c4a8489d805e22724a9c4ab12a551e62219478817f154c05f54ed84d65792a65c0c729d950f60b7943ca98b012cae74e4d82ea3932a60c56329814dbe25f83d6818b016406245c38226170a087c10f2995498e25b956ea49f021ca625215805e4dba0f9c4b303e547be25094f0a35b19cc46a8320a17b1e14253502190ba21aa73fc4791cfd3dee7bd9215217a02a48d64f7ba49e5a2c8d6902123de3dea922c0312a9947be05290bca04346b41789263217a491431184770ea623c405088bd20424bf44968269281647bab45d1ad097a11fcb2390bd014a3dec01f9653084d5a26284949988ee5262957c2bd255d5a1e042803f0526598ab42c74b0a0550fe30e85050fce50fc263940eabab1764aea56838be6407aab3c4792acd38262218e08ad031d945984e25a12a389471184dca35709f41379214a1770a9c97e501fa03e42ec05491aaaa0b19aca8292c2aceb1c9430d53e585421aaa92fc485084e12f41cf86fb2ca5497631182b312ed0fb626083eca49b136435192fea4871b5421093d8a427107c16651ed893a1aa280fd2130d2b46ac34a925d28be407a34ad1ab0d2a47b4496901ea2b712f423f839f09a63de638385f68d2b1a5438391ab04ee0e7c921915b24be12147bc924d047a182c9c2c03100a2048c963c06f258e4cd292fc6950e0e0e7c8ad92430702497c85d9255857a25928add24308ee493288cc4c109ad1a5685d82770ce24e1492a82cd0f3246ac2f484a92d02456cb3a93e529fa44640b98583123623ac3758694a7cb4e1492a94fd27ca4462b40d255059a1e648d585e90d0a1f3c09f81a3036617dc5e9567f8e4a1c44281567da5ce1d649a8567789fa59ce02495a6a70b46ac9c29303203d4e169c2901facee407a9c2d3851ef2029485d5385a1760f4c92195c504d200e4b39915b034602a49c28057242624b4a7591ed24ba077433892ad057a0bc492f567b8b221cbab39d0bb2ce646aab3cc5f509b159de05090baace759ccb3ac0a1203d59ce8d5818b294a02947bc56718d42534ab37c11302ad50de2358d7128a9170e2e194549a4f) (ReplayFast.packedGroup 6 0x48c11e803100a200549b5410b81ca0104a7580c100d64b94a7e892d010a121c528804129fa4b94134809102b20304a758f7b095224b4ad3845108ea12141af855708c2246c475810a88c312a41df857f2432407c2eb82cd0e0e0d821afcf3122ae0d7c89e410b808253ac5288f7b25ca09a423040e5808202444968085260e0394ace95a708a21214085414b870a052a085d63b03c600ac085806283c717fc0f144ef99ce0e6c69641c98e4a1c7c2b6414b82960304035804125ca53f4a75892d010a072498384878a02121c223861b0bfa17ec27782fb01aa06cc25f915309a513be26a84d9097e06cc06a82c305ee58d4320448795f2074c69a82fb05ee367462686591b420dec3b841c981220564972826929d65674ad3845108ea12140e443b9922a172427741c9925a02140e48f2d014a41aa0e4c3b922de3ccc254823d03910ee62f3835f1e7212a433895b90d2e3cdc49c84bf1232241c2bf8551094e17f430d870f0d06253479d841d0eca599a1afc23d0062048c99a88b110d601bc028835f22d1052e060804125ca09a4a7e9303125a0e148b5913f0296569c228916508ea121479a8365847a4e120a5c06b0182052c49694fd260644fc02094eb22ee4b941348447070245e43708691126622eca059074829753f4981916b084e567479a930702462be2060d4fd2606010452880c1029644cc1c291a882970104a758a5129fa4c0c06085f900d602440ac92e504d212a4243814b0aa6155c896913107720d942c187fb0eca1bac275967d08a236ac2678d92890f12a448d88eb08c319c434b414ba9d617e4254809102b24b94134892d0b0215fc2758451090a052c30283b98bca17641b2414ba30a19c434b8937115a052a1b2c365043a4d220a5c3f71e810306048815925ca09a4a75892d0182463c89b91c32396155c0a588a912260ee42be84eb08a212147a583f780624cd21dcc5e50bb247648e8821d8e0e444a0a5d2b103964eec04d908c818302440ac92e504d224b416980c1029619c434b8933256222ec133800f03ba513c894414ba31619c40ee869714ce099a060c487091612342548e73231644cc8d481dd114e099c49e88f9117e230434888ad1146237436f86eb0292052c1dc839f0006002406083f7236a1934491821d08c118161c291308bf33dec1c291368a3f0d840d944298bf203ea20acd3503862f5a1fcc1ad226644dc795912f226212a43389566877712c4ab3435f89522892175cbe3037a2c12161cbe1037a2c0206ac0d52739097e0f187250e3e181497c40d58386074c551406b808253f4972930314a253ac49687cf0e0e444c03580d504be06cc8f287cf0e0e4c7c161835f05d6135c26084bd0c5a0eec17b8839253e36621ddcbb1013632c2175c83f106e0baa1afc61d0f9e479498f82c30e0e0eec17b883911da0d7a1ddc1b30f9e1c1c183955305d732cc04d8bb285871c1c17682eb07760b0c1fc8d310c7a307a1ddc4c109ae20dc69f8c210c9e34ca161d55d085234e212fc04129d6294498191e501aa01ac3e7870725ca24b412f82ed05d64c7c1dd841505865574214cc1d0c9e34ba161c70709820b0c26b839f0c6220dc69d44158f9e1c1c98f83bb07f3190c31b8c1a877747943e78d3f1a62307c41b84d70982557431e8d3884bf0354035804129d6294498191e50f9e1c1c12f839f0776446431643bb8e0e20fc41283072682096c300933684bf0104a75930314a21f3c38383bb0982097c41284d6877724b4981804129d6294498f87cf0e0e444c97294fd010a06cc1dd964525fe556c3be84c907f20bdc41c929e87f3213c18343bb86be208441c88371a6e32bc5d78d311a521ae40e2908e86bf366c6998d9905ee05063218c4a81ab4c0c528804129d624b4b2280d5125a4c0c02094eb14a24c7c3e7870725ca1c7c0a0883f05ee135c25e862d03d50c8e15e961283d707ac1918c490c72313a191c6530c8e365a0a0c77d125a4c0c02094eb14a24c7c3b087cf0e0e050206ac7612606294402094eb0f9e1c1c49680850982135c41f882514da03543e887210e461c7c3c0877f29f6488a0f5c6590c7e192c62341c980622892094d3070e5d01ae0358761082a4c0c528804129d61f3c383892d263e04a43e8877d0283214404292ff0992556a094c041125a2944a75930301ab1c3cb22406ba606294402094eb0f9e1c1c3fd94fd264a02440ac92e504d224b4068808901aa20443e887210e3e1dd43be806b106e58441b084d7098212f498f81290282070c39d81c903d633a42d7851519bd07ae2d585a90a2a338a0e4d08b226a4d2404d81cb11b20eea0a0c08901a2294402092e529fa4c9498194eb0f9e1fec3e887210e3e1dd43be88370e0e0d8426b84c1097a24b498f8129036658445ca8b9f172e07640a08b910a2a2e4c28f85a72381050698a864f16f904a60d982d3025205041cd81c90d2a1ce45e68bd90b4e14545e1414186be0b4c5d28ba3175a1ce40ec83f90852239c471939b277e0c8c3ec81eb0d722dfc1758b8882530d7c16983f703861cec214839b11ce238c474939b277e221405a809b0252341c655873905d60c8c0f58c1682531f643ed86b70b563294aae8cfc80d71df43ba8721082a4c0c528804129d61f3c38387fb29fa4c9449682d3010a21442f98b9900d60fdcaad84bd0a2a)) (q (ReplayFast.packedGroup 6 0x68c25a805706be0c8c946435f8ce6539a191c0a505e23e4a133c1dd070a09a43ce855706be052445288a1118623cca5d826104ce0c8c157866909aa11d41b287530c3a1b6494a911325250d7e0d1836485d709a4042835f05d6068c86d879d06cb438410e90e886bf0e142a8855724da1d246eb839f0e0e1bfc17782fb251e4a3420e90db057a328a175c2c303ba0e140428149114a230ca5d826104ce0abc33482eb24da4a1c94687490dfe1b6c2de84d685d71e7419182eb2526591c93843238e0e1bfc94a42eba2260e7c93a42c3925a480c903879d043a482a0dec0c1008253ac98194fd012205640358a5125ca09a40a5892d022e0e142d081a511ca1564452889f1186248416181bd05d6456c8fc42eb8bc2239444f8921114a230c2ac81a5070a0774a5d826104ce0abc24886690cea19dc4f685b70eae141c3ea82eb2c124a32175c79d0f3e0ff44b7891f1da6591c75d41bd91ca227c49088a5118615640d28385125a29848fe9279250607742ee81bd04ce1f5424885b685870f7c93c83df09621e742ee85b70faa4a0c0dec70723fa0774a5d826104ce4a0415786690db5051e2588146822f09a425e84bf0982045c00781dd2286482484f91f9255e481a08bc4bf037a097c08b81a321c1097e8be81a720f106f625e84c1095e06f48b4917f20f207563398322837b12fc2608385022e4a1c903929321c24eec9f4940a822f0e1425e84c1095e2394452889f11862484369928d24e6177408b9280829724b40a5918f226e17e48e581dd0f3a4764383911323a206f425784c1097a475c84691b90ce6015c15e81ad255906f6383855703ba135c2eb91c3037a4eec452889f11862484a5d826723ae1244b2385b50a1246e20dec1ad2119052e49687a1276a462c8998707222619c40ee83852392099c2ac88c1114605240d69088818301ac02094fd26062944a758f7b018246a489684a90aae1e64166870722261a5439d814b095e130425e91af21064694a3c8057057a21f404e414b89aa135c2eb8c2d073e12148d287eb1e81030602094eb14a23dec03594fd260603048ac84a90f3219c4166870722261a541cf915722aa110c258850913b6069c83740e5814a3dda060c0e5008253ac5288f7b00d64b9498180c1073e5a1c38382cd0f323ddc05290b8818353ac7bd80c125ca09a40a5924b247e29842548671059a1c1c889869512a224cc454869307ee1b847ba82f124a1052ea758f7b25ca09a40a5924108ee06ec7bb82f12172495492c41bb88ee0d92085c5590215052ea758f7b0122056497282690952155c3cc85e7059a1c1c8898695034a042c338814b27224a5a0a5c671126622a434986e1248e0bc41fb8f728217069423b84b1022e512449080091c81030649691eb23d212a43cc8671059a1c1c889839f0d2a03048f340e5808253ac5288f7b00d602440ac94fd260624b430486890d1a182c8f5913d25fe109cace847f0aae1e648f484eb06be479c16685e70dfe444c2bd869512a2244a060c4b10a1228ea035c92d14a20304035804129d63dec07286090c16109c7a980f5814a4252072c60b230901ae08580e5018253f40208a5129d624b403585f90c160e14894406b81ea0e44060860929fa2944496808525fe109cace80d5099213e403581b30be616fc2538a7d02960d4c1aa834b06a2103c462414b94fa06c41a7835706b64bac168814a80d7030430492ff08fe021402080912b3a03a498194fd00d60e44496842701aa4c1c0ea802b058613240de825f0be659f40dd41bd837a0b0a0eac2c303aa018c0dec345037907561618347037b1dc40ddc64b05d5052eb0a8257060d03d61c894fd0a3e0304304806b01ea052c983959c8297052c0e281bd15e5052e5e981d5154503d602092e501ea0bdc1c884d7097a12bca7e851f06c2042c07280c10c1201ac9818a5129d6079c9a484272b3a0fe40dd9307154601a45c040f58722135c25e84af29fa147c1b0810b01ca0304304806b008202449818a5129d6052c0f39349084e56741fc80f5173a2ed21c8c10b01ca0304304806b00820244a7e92e526062944a75892d0e0e1bfc17d82f925fe109cace847f099e4c1c07a835f09de0e440dd81d903aa2b1a1c8c385072244fc89485e922890e46305823d226e460420e8c2286bf3dec30591eb227a47c47a991e70952155c1b641d3976a026c65a414b829634b40e18bd2829707640e28bb48217030430494fd14a20e543c6931b1bae24b404292ff084e129c98884cb08110396060860900d6010497280e5084e567406a9307157a042c97f8d11099e1c1c17c8d012cfa305468a80690a863d12085c64b0c9e34549748c1481cb0304304806b00824b94ace9307157a074c67b82fb05ee34443278c1481ab1404ace40c180d60104a7e92e514a253ac49680c101ca042c084839501aa0bec17b8d11182a052c30d873f0cb234520a5c5fb0c86343206ad4fd0082294449694eb00d60304072810b02120e5406a8cf682131c3c98e40d580822944a7e806b018203940e181d301aa0e4455e9307021211442429593036103560208a5129fa01ac06080e51756035498d93072792564a085cd0526360e44200841481cb030403594fd00824b949818a5129d624b4042814b01ca042c92591eb03ba121cad38451248211d424284431eee) (q (ReplayFast.packedGroup 6 0x1f4c12ec25d08a120de274878f0e551f4e1b986550276133c1ba475b82861d5c39cc0f108ad0cc63ad840706dd07f639c87db0caa0bd4181820b06e605040fe80530f521f4c1188225066e195419887568fa70dcc41b8225026d0bd604587db0caa077c1b982ed08060bd442881410e9a0cdc29c80e7288220e4116836f10fa19643238d0919261f4c5b5487d90fa18fc5938beb0fa6303a43ecb2918221f4c5f64839907221f431f89f1138521f64f783c6907319643238a73078d022e3ed808b05ea214441c814090a3100c3ae822f06dd20e632a808b05ea1f6c1b983130e9a0cdc073883910220974428887d0c8627cc4e1487d94ee270a428ca75138520e63ae93452535204692986411b461924629408b8fb61ce432a81df06e603b4a20883910221d3419b80e7011628b45a28c131386097467c864910a2342a12ec0730275022e1b981df0caa1ce441c88110e9a0cdc07387db0116282c5f789c304ba04ea435c405040606d219ac5fb066a11a431848518eba0cd41b78405040625b40da425d80b601cc02e8c7f264e192464a408b86e6077c32a873901da20e4408874d066e039ca20825d14362ce44e183a7011604ec039805d203632f423b9018909f2d3c595864916d91dfe2cf93fd107a4d5c35087cf0abe1dfc25348398fb61ce432a81fd04160bec02987a902821d5c19a8225106f01cc23480629023340c661825d19211f6e32a824b0fb30dcc09d47d381160e9c6fa4761890204ea3abc373026d03b607692a28eab3f840af8ff28e7b1cf458e8b2d07522c6239ec5cf27b62e0c1da83a7182916ae2d58d58819f0cdc38980ce8e731824344c655028631b232ac14306660dcc46493508b5716ac31d86550ca231422d5c5ab0c8a192462545ab988e19746cc415582aa053a19ac22b0b55077e1b9840103be1a2419a414183d64a7c6cd81411b3116ae118822483bf10041b983130e7216ac1c987170e7a4d0c1b9840107261c3c19b81df04491abe17d86fd2b921aba345c68b1ef51cf69fa89308e731a2429c46d3851e1e84599468d8b4e1a3235cc6b91bd638040bc8df48d731ae475881751ced1ae60bb81811cd51a3673d8e05014238da2d5c68d080216ac4b0931a8b57126c7b845a78b4e16ac5ab85af16c516ae2d585a916b5169e5888b0f0b4e2c5a34ac09f216d1a361b98401066e1a2638783928cef119428c41df83be1f4a1e3c9c31191089607883c6844308941104167805e13cc0b343238646465233ac7651861121e021809088c311dc3b28d6888131164311850908ee18cca5e8d4c8133077404c95208767148403e84df08da11c4262831086470c8c9074365acaa5892191c32306ca4022191c32324224c0ca0980452216062c8a38409203e06942ac83b3113e24841ef920d097a105623f95a707fb16442694323864612141fe4391895253ca191d0a508c20e4480f84bf0646483402e846d2b9a073c20a84d309aa17cc2dd84a70d8e1c2220ac4bf214a3a7474d84d3082a3d8c02e846d0b7658bc2534323a14a121c19184151ec5121e85284611ef60e4480f84bf09a617cc166879909aa1b7c2eb90a512b600fc304845109d6121c31bc4a9294a57140ac82691f8a160a1c8c3911ec616842b78637241a12f4269925f0bed18de90790a50923069c2ee855308ee512a191c3230921181625087210f0a232a2fcc681094d16de2f987088b6b17943cc899e8a8f1e6453d451f88d611b42fd82310e5651642b586812809124695b9216890f02848044461814a3d8a20ac0a523290b8633982e08647116420a8323201110560509194864758cc8ee8485084e1accae282690d461354a0584bf117e407c4798322881317bc25f93a707fb0e447b143f989fa2b821c8c0a521490d9605090a4821717840854323a41e4834a4d921685d71dac973873d0d510886110802a858707741c29637076e0b5cb0188da83ab1e143f841bd8a12177c2a3414b8dee134208bc47f1f010306b03913122da41ca035c04129d6294498192e529fa0244134815900d603040a581170f361e840de81d505864b94134892d070a0774ab188bf115a0bac191870705f249bc96a860b07ee3e5a191c4bf2226135423f926e85d7097c935826705d50b0e496920523ee099e383839e83ab06f4060806b022e1e843cd804129d6294498194fd25ca09a40488159029624b40ea8267222619c41c282c3240206942ac88a712520f7c8fd42c384be077486c81a3096a015c1af9289014a0e042428f9084cf0bac25f84d5090a099a0eac7070dfe437c902929103ba068c25a81d484cf135426b84750bae0b0c1339201028e47ea133c38508ea097c0ee8f9127ae558c018805104cd0bae945825f24090b0e23a91131f2e481493e838503ba00c402881232ac6099e45f8869047a01ba12fc38511ca07749f49562837b030403581170f421e6c02094eb14a24c0ca7e92e504d202440ac814b125a45ec89f8707222645d483a81dd0972069c0de84c1097a45e40ea9164837b135405284851e69045e02094eb14a24c0ca7e92e504d202440ac806b0182052c4968117037a45dc3ce91810e0e135426b911308ea175c8be916f0aa641e412f80a528963ce42419168837b0104a75930329fa02440ac806b018229449728269029624b408b81bd05860774175826721b6) (ReplayFast.packedGroup 6 0xb1c39383410d1618c434480710102081421f82ab862a0c4c1f48c2b1be6028c7114071807a0d2c1a08317069e0c5418983190e5a01c4346961b041e0aac9e183ea8d1b00f400f807d040a28044fe845b140d1a2e213803d06960d0496a9425040a01c44fa82db13f51a266fb80a31c5119566f68e1901463a2a302c7150dee119439381e50b4f186c213459f8dee119426085352b8a1c9c38a8729084e121430d82050e5e020498385028a6b52949d384852cf5025e22184b5012d119637d84650a6a16662cc8db3014636e22ccc0a7015a377a29ac4650a6a16640588341069a0d2c1a786f71cf9166637b8dd48a6b11941a0834d05a6096429a84670ae21c549c1859f1bb6371c30585991895167e05380b106821c549c18e8908ce167c62587651c59167e3058e628ae308fc11c8dc68a6b0d04169871527061c9c391834b0a6a186caef87cb087215c46ea8dd11bb61e6c20d8d450b331d946e94571816208fc169834106960d3412c85350e2a1c9c30d95df08721c8c3e5834f1cfa3a24734879b0836308a29ac6a325f9119623286ff1c3a11a60528e6488cf010c53144658dfe372a202ce191c6257a471140f18c262e1202ac0550fb10366055809f20fd01de02d807c80ab0dcc02a80d900ee0dcc99c869901e24f221e3c69b2cb10f1699382f4876b0bf4a35843e8753159cabe4337a74657fa19ac04b08a10cc61da813684bb156c2534225a0fe0af48c8420d880e1fd20efc94503be3f747e3815b1fdd080680b8799202507e638d850283bf077c9a78fbc83bf05cc0b08fba838b08841294105838a04148cd41c5814202bc855408b8496022a0a1c1431e8e027c8444143814202ac78441058146422207fc4a5005503b64d68fe481cf128c2ce40d9865604da067c4b92599022e01e939f00f901de1b9842700ee1ce409c4077884e56d203ac0af01523ec2038c847087d01561b9808b00aa0d4421b40558e86036407680ff019e1814045805506e6094c985807500e201dc10381f900e6039c32889bf0055039e029802a80e726c4015405580aa036407680ff0c0a14d420280e70116050c0828dff0b3e01cc32a820103be2c6c5968b09164215c404d81c52111077e3298b69166e2c4c5a885710136077a100cb5516ee2ce41018b2b0ae2077e16b90aa80e7036407680ff00aa050c04581051bfe167c06786050a6a10141aa833103be0dcca80820d04ba0cd4100807300c6119c2d3868b0e7a191c5a08b6f07522cba100c3730e9a0cdc464820104490cd64df89bb134d09763a68313264e17eca2c846908ca1b1c1e384a3106d08361b988511191041602a80d901da03fc30281df02860dcc344874d11920804a80820d066e0f1412e822480ab050c30280d901da03fc1b9810526e2022c346859926a203c4100820703fa0154112833508a11666045868d26e2036407680ff028620f434a93570d421e042cc87ce8d2b050c9a8468d907e10f2345cb4516ee0ea459840ed81da1a2a199c839109d080e58a809b1671053e7bd826d202503661b980d90a6a10141aa81df02860c4c101814f02a60ccc066856b18e119565b08b5d0ca62c8a302c535080a077c1b981590c0a080c09b460586e6050c045833101ce195421e8847107e18140ac868b8a6a5294ac9460582b206d49d195b10db61814a3095010d5919560ac8535080a039c198808b03be050c21e8757040619540da859f2a6e4ff43dd883d0db6181615586050d1a09ec34a86af0d163f540ba912a8d5f3f8c0ba91388d2b09ec0af81691fce1a2c7fa468d864609c4345915f235e0574811468b8dca0acc63146058c0a3dea32ac159260a1d5a29ac373011610da073c08b08060b1a067c37301ce033a02ac9bf0a6a01521b7c36f101e1ff45ba4535936614d44db4605a2361d521e2c9bd135212941e286ad0d1627021dac13b0757255c09843a788e211b4262844086df2dcc5bb880516f5022e3a1808a85eb204492986410c8a197462741fd83fa0bd4593863f16510bd632c958883fb2cac5b8864316d9022e32a814328ba050c0fe875b0e9a14e43e9887d0d1a181404586af0ee61954a208373066e077c17a82fb0fb60c4c1da83310f9e0e9c3b28761059a21ac1d5836f0c8e1d7c61b46058b3e4d5c2af8598874f080c3e783a7059a4a0c93e903b22e605b436943a7840618145308c450c8e2dbc64b83a71a19169e2e785a7203d18167bd8a612c5a455c925827d02d62cca1dac773040611d4a2082fb06b20d44994801f27ea52c43bf87cf0dfe132c30883b50eca298441886050d2a3dd2418cfaf207240dc92a90268c0b181414793ce8c0b2ccc0c095f6876b1f3c16683b521ae4b8c81d43b58c0a129c3b083ab0c8e30dc272851887570eac29a8c83076a35d21d5cd8f075633f23b0cb530a6a2d7c3238b228c0b1a0c39087850c0a565439e86470ec22d4c29a8b5e8ec34f6c5c183b514b11abe1b986ae878b0f145068a2f074e2702357c5fb2b2e0d443b086308d1b21f432a875b04021d340fe87db06e61a343b086ae8d1b1d6c3a685390fa6050c0fe883d0b3e20c4217887d0caa51041b9833701ce0bd43ed81df027601cc0aa9329036a06c41b7875f1d661a3241cc8390c8a1974593487d8caa1d6c428c20d0286114241ccb1f0c8e2d323e9c6550eb60dcc10681fd0286)))) (q (q (ReplayFast.packedGroup 6 0x119c22884ad0d2624cc45d88ff2cd23b04757879b04ca06e4369446586821c549c18bfb1986191c6604257857a188c4ac41b987363282029c59f066a0aac03887230e2a0d2c1a0831506261c1438387f32706014c02581b908ca182423382571b72376c23482ef05f60a446e887cb0f360af465a8ca1073632a2234c33508d20aaa233c3410e2a4e0c1a5872300e21fcc38e83350556377c706846708d34d1c17982fd057a3174634880918c9119e19a84bb1c1a0d2c39180710fe60aac36f871505de0be414887cb1be60af43cd8467199e191c6004257813e02ac70a41b985561c142cf84691c76027c7034053869a0aac1a082570e0a1c54393861b0e0e4e0c1a5872300e21fcc38e833500a616ac02483410e520d3c267847f0892146409c85251d8a3a3c6e986611d6d014e38a87270c360d341a5834f08a6115c26784cb08fe4bd4031877b0b96271404380530372275c767860b1d21167e15587270e2a0d341a7960100c624b423f92ff0e0a186a234c7051ba91196025846505f226e219ac2ab00e21b7c3918715069a0d2c1a0834f0e0a1c1c38e8ed50fe64e0c76d84692b9a3afc7218443096a167c31d865505f61c6cafa86950522382c3048eb50f9619c42568485066a1e6c979869309a602043968933097e222476885a30b4a361a32ac34b069e0d341a08ed50e3a1c9c38a94af0c3651bc74b463b855611a438287270e2a092c2d3459f88d20aac1a087150e0e4e0c1a5834f069a01c43828ed50e3a1c9c267859f05f2092c30d8e970c1631e22cfc07105561c1438384cf08d2390c1a0871527061c7439385ab0c3657d4705859981423a12234c07105561c1c76d83410e2a4e0c1a587230fe60d3c1a687051daa1c7436f8727062e0c4c6ec8469099e13342cc85ab0c3624b40258e0b041e1144016829105f6545c75a86830ce228cc3cd84a7132616140c08ecc8b3301c415587050e0e11a42678723069a0d0418a831305fa0be412b83352a2e0fa46158eb488d301c46ec82ab06820d342348257125a382c04f8e4288d301c415587071db60d2c1a7834d06821c1476a86df062e0c4c234823d1d2e24b4705802d0096083c1488eb50ce21e6c726899288d301c415587071db60d0438a938306961c8c3f9870508d20bec5f38bf1100e2fba234cedb06961c8c3f9834f069a0d0476a8715183211a43c887cb0f9255dc70584ad005a16641488e970c1628922cccbe710362fba234cc19188a200c40988171b2910e649988ff2cd110163058c8c8557101470e82ab08d2372a155c0710ca201c420282ab08723872233c66b0d7e332c66389410ffa50ea21ccea91d4a1c74ae68e9f1ad62592155c4051c3a01c475484bb05560d341a582cf0dbe1c541a087010e3a4e0c328863b08723a2c0498def013e372c01e86950d464d1a21ccea912b211fc357440585560d341a58071059e1c541a0834f2c2e16642028ed50e024e0c76d8ec70d4a1d94b148bff04723a5a202c59900e20aac3aa84672b9a1014b0b834d06960b3c21c86890e2a0d043118bfd18c21cf438086a3270633043298cc68873166403882ab0eaa119cb0b834d06960b3c1a0831506265294ae2859f0c462ff46538c9f05c632c41ec84390e0220f47bd83a51991167e2cc875508ce5734155834b00e21c8c75e87012c521fcc7608e8d2c3219522ccc07105561d5423395cd080a585c1a6834b059e1a1438485990b3e02a4736459f8c4625945fe865d05c6331c4218cb08b331a141a6834b059e1664352834b068200e4ae2829d1d6a121422884371d0a106436945998d0a1c9c38a861b1d2e08e43058bfa880b1d5423395cd05560d341a58071059e38a4b0b80711c86188c36f831506262ff46538c9f18c208e470c86950c121a8c71d9669128217249618691095a12a41d284051bbd119e3aa82ab069a0d2c03882cf0e461c541a084670b3238ec6dc8701047e1fcc9c18e470ca2300c31d8bff099e201c5fc4599814e119c155834b00e21c8c6ec8dd50e021fcc6ed85992c5215c432a8dc688cf16643aa80710d0a1c24155834d06960b3c3918729069e0c54189859f03ca119c0218651268e580414e806308fe1ce46dc8e25047e2ff45fb8bf317ea19141d2839b0d1a2ffa39cc0a7015237022cfc0710eae1ce4053859e8e7301c43ab86850e2a1c9c30d85710e722fea3abc6850e2a1c9c30d8e431b72386433086051c511d56038871c8e7b028c7034739856a029c6ec471b8e4e1c542d346d38e461c5418a8313193a328c1d283a3196a4c0459a46af9d52188c74f4651ac2e3aa415e8e1c85570d041a6825904a658cc155463b8ca218ec62f8cbd0d4618e465c463b8c76191463286a31985194665d8c61198e1a8c3288cc085570d041a68259090a01c4384871d06820d3412c95cd04a60d2c16786af040a57141558ea91c3a3a7c31182bd18c10aae10280710e3a585c62f8c610c8a3194421883505551abe1a0834d084e0962352ce0b0146390a34ac03d14c51a36421883518451a2e18a831314fe0c5418983a1075a301232ac0710dbe0d341a582b329da0b245f28c0311761a944638c0110060ba2302c47f25fd167e304860b1b8e11960258a6280e31bec37f84c10dee167c23286050caa121426980711bde38740508e6480e31c8c01e848508a2545c213834d0696) (q (ReplayFast.packedGroup 6 0x175c2cf91390e0a396c72b839f0c2e517489786b10d5613ac3a383210f22163ca4988f1226613e448a84ab128a160a2cfc59905e23caa2ccd45f26e63f422bac765141515c60248457298203c228ec23d231d11a613e937688770dec42293c482a710ecb0a840102a5088601f82210f71119e01d807a88cb0454ac2441789be31ca1f4c65b0eed0ec60ea937d0d590dbea50861728ba549c2ca83b0866b029c7a24319a5fa2954a094317832a56ca18ac47509a90c4e35987fb0dce1f5c9be8d671b4a19143248dad0eda315a179c4bd09061342155c5df0669094633984b312090906038805303d20aac178839f04a209042cc8e4284a338a40508e6c84830bc41018053073e12144b684d5097e07a401f845109d6127c4e2804d0482094418a831305e6110c05092631c590c5673785091cf1094618c831500a6121494e84d5097e0d3c1a582f1073e06dc0ab87230ff21ca428c834d0e4e18d412883171c2a571c73c4317869e1ca4029839f040614641a6872705e218d42428319062a4a7426a84bf069607a44b6803f08a213ac24f89c5009a06dc0ab87230ff20944060844304820c4c93182f3814238d2120c34f069606dc39187f90e5214641a687270c6a014c73a8ecd1d7209041798250840700fc0f480530e520d3c1788427090a1354228849d0a3a12fc391834b0ff2014c26c87270e2a0d341a08729069e1dc428185f50b22163c0db81370102092c30d896705a210ec18b82031c5a3484723431780a60c5c7274203a87a014c101836f01423a221f3c5f309a10cd623c959e862f3484729431382b205dca1e815d11ae397c4b68e4a85e70bcc0d381a51c623fe470842f39c6a3b240d18ff91cc10b263f3914e855701c40f4829f853e028404f8dc0853f38540558db884833b0c2848ec883d307a46ef8241090a36cc0528de884a32f1c5e586b7178909060f4805309aa12fc701834f0e5214741cf834d0e4e0e0431a8e0b1bee5a246fe41e98e2a1ca4022960103d2517c035892d0122090412885910a050946029834d069e1364242806284831c9c38a861b08ad07a6029839e816f0d2c163407180e23a2c02987270e460d341a7804b016e372cab282410e3a1a0c0f48def010a580403184bd08fe569c235874909a216eca2a4241898201c474580b7069a012c029834b058e0e7c0298727069a0c5c1a783190c62018c07f86d884370e7c3bd41e9813e387205bc0711d1658cc752848500a64ad41a6834b058e014c754871d0ca21b84ae686af198901c60f480b700e21c74ae6407183d23aa474f84b3016e01c41348053062a0c6470e8057090a135494e84bf1d4607741af81a1035a055c72e41e9816e014c17241b98ffe35046a440b7869a07941a0825100e2014c39387150e520d3cb1580b70c361a9c34f81b908fe4c9c2238ea10ee2146474f8c39099207a41ce876513e6314461f86af0a121b542e28ea283d33a846e58341069e17cc732813b1d46048c2848aa883731c54393861b0d0a0d341a082511b96014c18a831302660bd438e86b31d4211f46038c0d185e30cc61887370ef20e9440786f30f4624344a541338e2a25a205bc34d03ca0d0412880530e2a02dc3b887a8816f014c3938715069a0d0423f87710c620502038c34103ca0d341298071016e014c38a8341090a1dc417a40b780a61c9c1a6871d0c6213042ba407183ca4bf46f7962306820d3412980530e4e58ac0388beb073e18c2038c05317da1c541a0863f0ee22fba029c13300e202dc0298269298a588a099c0b700e2014c099827d1d4904ce05b808900a60a1cb0f40b7816e04cc0f4807100a609a41a6834104e237bc0dc8e8a83d301c40298269069a0d047498e0703730aacae28258826702dc02981e904da06e40998df283d301c46f780931d1506e605b8133053e37b2099c3410e2a1c049c1834b0dee01c40298269069a0b24ae2825901263a5c74c857105662ffc3b28e8e816f02dc038805304d609cc74d40b7868202dc380834b0dee01c40298269069a0b2438e81e504a60c54189843f07d21a84328831308ca07a40f68bf2816f01c402980b704d63a9205bc27700a501c60298705037201c405b82771c0d02de029870500e207941468e8080e306e41a0834b0e0a014c134834d069e01c47498e07295e37540558e7c80e31c1c38287230e2a02dc3e480b70372014c134821b295e0aac17982fd00e256f40298269062a0c4c1f38193069e0d0409981b906961bfc029827d1c1636cc6f48de5023a377c0d88de7057a2a4205bc1b900a609a418a831304820aac17e83e904fa02da155c3170626012c10742418372014c10dc27d1bd906e6a088052816f09ec6f940718e461c5438287070f95014e15587270e2a014c3828071295e169a038c05300e20aac38e95cd06821c54383938306961c8c3f98705066a0bbc17d80b71c763b6475e8623057a32c46658809198d02de15580530e2a1c1439385a703720cd415582f905f6014c038871d06821c5438393830e0a0194169872303ca0a4434a87cb090a119c10d879b016e347c6a286451a79086e3918729057a389205bc68b082e086c05b82411172220a233c2bd1c8d02de20e80b683730cd433582ab05f20bec177805300e21c74ae687230e0e1c1436f871506261c6cafa803d05221a543e58609090a) (ReplayFast.packedGroup 6 0xb6c0f781cb115121ae056839c90bf023497085808bf3522ca6c8788837f15942fc412784ee2892081c103037e049a428c05d00b21462427c347276d158e01f856312b65a14228484782f6543a09cc34f068204e2422c71329851a5633c84c10d29051e2f08146902f210c31645438a86205c0ba817902e23f1a421c4c1107308bc99386d48fdf1c8c22946338d3e596a300c6310c6618043f784c70db520de3a1931501f5208e1f28822906b12a439792ff09d618247e28580906312cc4bc48238b2a511a40dc0ef2545150e4bf88171f7a05fc7f74537955e14dc2a18c8486e73efc0b9900e849b093401e8081258a0dcc1074817902e445c3fc901c902f25fc7f440cb810e0164065481382264fe2408d67f285520262ca931885af0b5c191443786ee0bdc21b48078ab6166a22dcb3f08b62cf2402ca7d139d08be36a822f0db5200e6aa8c290c86354a3fcc17302f23f023edc2972b891f66028812100dd1f4e37b861a8f8300fc22847b98936134a3d1d55b0f91030e3e380c2866f02ec0508efa818757fc06183368f031d940de80d70ead1dfe1b184f509f6148402e8481007e126c251855f0eb65094411872a8ef34b9c3ac84568ee757246a6476d8eca06f23b0c7d7096e1d76311941d06411d6e3af875d08d5058e0b7816301751d5e3b285df0a991d5637c95468c0f18a4303473da7da4cba39cc347068606da39bc4cd094d0f2e02484fd07951c8ea8593a08e3b063caee471b88b2188cae48da28de712f424196528da719c413b86928d6f154c3cc94a68d1709ac34546b1aab628fa175c6790dee0baa357c55314f10f7e08f854e81eb196c1ef8f5301ea46121efc3df23d6517c7bd84a925fa09a403583d3084e0bc484a91e70c1247c4352c0570b4514e610e82cc82cf02f40b343dfa30a4254a6d913d034601ac88280f51ea655e41e98f7b23ce19c425a865b088614e42458a27113e593449083df203d14e64f4964d203d022e125808b258a0204107874d0a71196e85b86a51ef6517c32d901a8d4b1a947ba90b7090a109c178803f08a20d9491f92510d5e406c49692e523d209a415e940b117a2504b3446af8cb642da352d0b7014a469a350c4bf07cd0dae275836a8d23061c2b08577299606da32dc0a1234d0d9601f836488d30a0c19140ed88d203b2328c26f28223fca0fac4bf0ac6129a061c4a10f8213da05dc0c3017644ac137827104d63f440fa91368c9b11fca3946378df64fba315c7651ac9030e061864c859f13d4a3d40c3817644ac06184850ca23caa111cdab2ab6545a061d0690cb6088c36f872f09d64bfc3048691225e571483486a3226e030c89482cf2272130437d8535274e44ec89985d70f3218da167c4b501761a3489540c3a5fe088cae286a3226e41a4a52872f0d2244bc05d912b2bbe081404093070562066c29a80c30982259489c4223a5fe1a4489780bb2256088c11f8f2b05ca41a489c95c905961ba431182b51989088e97f8691225e02ec895862b2b8a0b9483491392b921ba431182b5189e3314102822304a60d0c167462ba5fe1a4489780bb22563cac23d862b0dda1ba489b92b722711a4605d912b20d21a440538f2a8c5731f49f18c2e80c30184315846e8d2b1bdc36d469188fe0174a8d83d28d1b188c345c2b312b11a2631182b3128519363268fd08cbb2524967465b9e5602ec053912a8bb7154c25494390f32176c32ad52b1271194605390688c9b02ec89580a320d118ee08381368b5719c413d8c5a895f10cc42542b98b2216342ca933a83eb024c89440f78cf21be44b340bb81763f440fa8485057102ee257912f0c7602ec47885ab226102ee07b9129017644dc30581f511564bf4242826907ee3caa31dc05720d116ae03581f508ea12bc8978a4103ae44e489a86ff06c217bc2cfd2fd2ba6504a0fac4af225e03dc89480bb226e167c795906900ae07d47e884ad051a0bc421391390c1244c42d1c66b0dc211dc9d741f58b3e3cac83480f7225201ac1c095c5007243b489c8269052e00dc0ee940b225a22fc18e88ad285e07d21c3c4fb070d167e257912f01ee44a405d91370cc20e0489c44af897a12bc7e8806b08fe134c39792fd28260a5c2c8819a895f12bc7958483095e3cac05d80f7097a572c2ccc4270bf658f2257c0bb226e12b41cf86ff227219ac07b91290c161b7c146831b8d260aee49b88ad07ed03de07b9139125a3f4417882b881ef24b47e880f7225e503415cd3731e5503de83480f708b202ec89b86b3125a3f44025821304fa24b47e880f70186188c63d84850b5503de31184b3017644dc370866b125a3f44256826920d20af435f8965128211d42e4939527c1030e23b91308177166479580bb2c6644a205dc5991e5655e47e880bb20d212f489784bf095e167c89c8705006a188c2428427007e136430995c908a2030c134947f057a22fcaed88ad11e61934aec40c39fa244d436b83130b1e44ec3de912d036a06741448b2e817702eca2f8fd08177168c89481dd04ea167c89c86730112169c79580310e0a396c72a8e591cae0e7c8979131047a110c0288321248a23c447c8119024a048408d88ab117a43b4024943507ee07bc42f82bb0572182418d80bb0186257c07b84db0f8606722d5c09f1e55169e24283688b47168cb198f2a8b4724b47e8829525ba))) (q (ReplayFast.packedGroup 6 0x21c537435f89760d7a12fc27704bd1c46388871f0f991b6e45c86da96cb19e43d9838b103108464a792fb04212c9625c8da894e32ac49e68c80881b26fc4d9853d13010916262805d08e600f403f895d03f6119412243d5881a0f5498d48198aca29c2239c75f08e513be58c946310950eb61d684ef1a010eb640c83ad074a33d240cccd10742335a407cc5918260e9460446db845e0b1c36d439bac1e33bc1cd8d10901726044df85311369103e209840f0db51ffe59287ff0cb22d923ffcb710c9e2d9a0dcc7ff03722064405880f1a8d0dc6a21837096c71e341c94b5f873a1d949124b5d881a0f541c940679162223c0334b5b86460c7482b408f8082060c047414d829a002404e4b37923a21e459b4b5991fa14142d94b57806a13cc4234a5b80c2296a5aac03b1055152608f854882232d547fe827923cd031601d811101892d5613a948e94b74c8c28b8a5b2add2d4e240940125de01849654b5180ae069ca2449698bce25a259fc169167d2d0647c888101392cfe13c915c967b0604a8792e1286528ce3b28ad28e1706040b5906e89e30774139831d006e28ca276c4f109da1c2a4fac76516b1248e19d874f0c26560a423c31d108e248c4fa88729673058cb18905883ef00dc18e81f71122038259bc27501192cd602283e2966712ac2ab816b2afd125e01b81dd070a09cc42c80bd092d23160d388c485bf0b7c5274b3188ca146a535c1bf14d50f166c1878884a7094c1e24b2f8fda1f842fb4b2d8192031c2b6482b810e20aa412c8252a89108631883b48587223445582c2876b1b6421082c686570a84195437786ee0ed2595c08729ca129a594c50918792c965948b250c962caa593c351264e1082195c61725ad078604380c705a60904025829106560e340f086112ab12af60b58336805313f401448d1845618d2014c291005113fe61283c4871b0e34a9888d089ef13fc27b4029861e064c19580288deb1bd455e4b238f3a3dea590c5571d292c7e27a945c963b19f4a8148db82c2155c46d491f89e213b448f476389ca14521efc4f307bd08663b3876304312c6e3b28664847708ec3b386668af324542bc4b198f56212a58bc5c9122a1e8446c817f2c092c560c093b2962759b46b24b118aae20d251fc55b098e27849a941458342051242dc623147d0b260df82c8892f216c24b95c2858700dc0bf827f063a0b0c13f831d28511e9e3a6959c85b3077401b80bd070a1e9c18e88a51162230c0f782d904c12c3e1f1819a90b3059405e81dd070a21644508ad8940f131c50341bf898e06fa579c6fd254928de832818320f50d6e1ad8355036228da570c11d20b90dc60428370828b227c45e8144957b19e4a304aaf94da0e7420e8322955322340014931806e24c2551c949112d2a46338827b14ff1e84022872f08a613ac30493eb11c529e60c49412947b1e8451e4a75826a047c5454a1d818e532c92740d5ab3a035450e4a73863a13cc08f800294db10649094a6b898e35cc96d84a694c705e40b08f308df31be45314a6790e257f251fc057147d28e651c895a94c70a643d9954682af0e240ab4a61840e03ea52cc16b017529561c18385138e02ea51fc2bd0ce620c202ac055283528ee139940a946b56fca3b4a33a90e575a511c60b0ce209cc51144958c16168a0f8c37f1265004e0098495299a07c224cc78d0729124e24984989447288caeb4a2f922e28b644780029457024c8c14a27851a0a2c7f44a25831202ea508c29718e9283613995d6940f1f9c41c4a018aba13d4ad049f98ab654d24abd3e912ad0dc64b684fd0322257c8599660825f53f405d4055825e015219cc74f06e20ce2113c227264d27d64478a1093e350b44ad467b8cf6129a4f7c0870ad653ea293c74b27490fc616a95cd084e1f0418893232add0ee625483b881c7038c1f88d2b0a4e34921f8c53f0a5a348a071cd1d1a3614a468c40df8b22163c1f8400381c6000c06f49ed8e723b5c0db42318f061f1c4fc422b845608c401549e9a7b242f43fa43c5878a1ea24edc4430aa64ffa2b1c55b0ac5275e21c89ce93a7109c40887c08467016c11949cf895a0c7a4e2c4bd08fe11b4b27846a938750ac2294469851611a24e0c34726b526ee8e1811d224510de1bb8437040a51aa4dcca7d1081229e1f293648ca30a143284827904e566a41ec83d114d26de056809f215126b60509014934f0d1c1ab82589327146408985d092f7029c7a6497981463b8a4b7cfef0f423fa24b4c553034e512a491c0371245123e0b6848e8da31284368490d851e24324abc26d1fad1ade25486b68ff305dc3fc45ab895216aa4a8c29912f50946221825086df58341b743a780ba0e9a40ac47b1a85151e2548546822f121408b480b901620524a5c4b122c125162ad8a3491c300cc470414b8982052a4a1c65b241d1f0624287c080c3131403040678002019a498c2732b1524a60ad94be88bb11dc22e492385124aa2247c8bb091d24360199264920f12ac5354905806643ba476c4a913a5205636f881491d3493497e48e782e652b2471c4a92a912386147926691b712a490c48d9895228aa46bc0311d05234e22188d283ef09fc0fb48cb814a3fca462c1ad017522e62019360914f0bec21e489b88264caa43ec89f117a4cc2171c74f06750b0e00781ee83970e140ee82c305c6) (q (ReplayFast.packedGroup 6 0xe4042824d011602049628a510c751806279954a858b0b1430086fc97033ec48209255205110c680c81711f8501e6125803d00f204dc17fc29104960d141a1843105fd25c61a9962092bb0a2c7fd44ed89da25c2122c4c5105a18a402e848112ba00fc04292ff0e5e0d9c5c081bf264657c4122454989e6152260fc90b103d2246278889114e528be279831d023e28ba369d3ad0da53076a6b83630a4255bc308810c8c7b523419d84fb2b05105e16683c91f9d0e9e7bd83c91f9504460888ffd1f8640647d681d1006e0c7415e83c903ba256445f863d2c05074660f8fac821b120401f83a7183a074408683450c5e105a60ec05d08e211b4a2c849f183930860ca9412874f5744a8c83a6879328ec1e48a0c983f406451d8ffc923f41cc3b2907c90af247c42b476992e21da210bc21706220c3a60ec3450c75306e24092ff06ca1cba60cc2bd1f45115645d8454982f01240778450982b0b4c12a898e982704f4281868309c2129a0fbc0bd03ed139e273812302424402273d125023a471219bd5332bce139a0aec15d066d1ad647e86b494c722ec60946b58aa61ad4192416d93b23d2479b81a31e15057e0b68f771e8e057c79a416d82da298c7a04c1392661b4a033d18f1ef643fc03391d0892719c4249492992523cba608c31d1549303e21e8aaf1585303618e91109813077413b940b006e528a603c4f52a793016799825f1f112f7e79289291e71228677c89291df514ee13b827b01e905961c38c6c81c319cc5ef40db817a00dc18e81652772228444780e10a76036a601d09f014a463a5facbf501752ffe0df8bcd0c0d2ff646b94692ad11e9e19d84fb0f4d2fee18e81dd017a0e14ab188bf111e22b4ad780da97f350640014ae182462b825fbc031005e44225f2c23d17c92fd67bd90ff137614745f2918e97e700c4017910697e3058c9fd4ad9870a2b625f7c3430ee12fb6338868e97d704849224be78dba59bc28b454b8c12194c63684eb0a952f9605e8165063a48525f1c4fd2cc9124e0b0855704f6124a5f0cead25f9181e63884dd0a02181ca984b9d8e8a4d420b6c17902da02ea5cbcb9d172e04848794bdf857a225a5ecc27529e12f5e2b7933d02fa3c525e4c4370175288e3d08a22972b16ac7794b899476407a4ecc8c51729003633582bd04ee0774a0a800d2559232648d88eb0b5503f63ad878a81f301249a880f9119203f24ddc9bb02462e223c5c613179119ee1c9878b13b115c658e85710cf654c25eac4f90a2d2f4e09e8682979b13e4a604bcba6224d8a5e4d49316552efe3b28ff6945b28b445f4809aab6202498f959c89272efc2494bc7a8ba185ca3843af941e22541d74a2f82e628bc4714bc58bae29fa5e1c91302e655aa5dfc385290910de13d843684d712cc135441789020174238841706c52ef63c494d92771211e0198846835b1e6c3ce9230829b15640d6814c91b3137c2cb46558f42195446c4b75a79642e20a7c2712356053a3d9c7b30d59253e9e8894f25f64b9ca5a46998eca182c6cd440584721012297c6990a5e2dd25dac753287e55c25d9d2551f512ec63748a4788ee216a444ca4708ad149e3d084430aae547c44488f11226149a5d7c2b5175b11dc4b243b3807e12041b1852100ba184c1d9850297575724316967f08ad2ea601a828101192e9e28483271a9d101e203961c974b23e45cfc88110c1192e32583de973b048c5cb4b9b84fa53c25ccc4b100ae19c44ed4b97a3323d9c08e910e90531b844144b959dfa069477d49278962235473f4853869e0d34493484988d635c436e8f7e880f214c2038848972719c4a964b919e4a3e2c08f8f4a9713048487f41f98e1a07e25c2c60b1dfd2e0e305831e9703017427184df074e00aa5bfc35307252df601f872f2cfe27c25bdc50915ce361429e8d6e96ef1c4cb3a4b5386c6148497e92ef16a60d925bac52d15fd2d4e1028b5296e754fca4d4b6fa64e089c03b4b6d8b22504a541c1711505003e00780dc90831ce4420484782f6211a34ccd4f15ce15146c243398d320ce403f4607a5d6181a5b5c5fb285529a602e932309ce29a25b4c03f00ba1204a0094d72b4625725b3c13d06cd149e29394dd0b011d0e44a8580842b1d0c98a821496c70c7c49988bb29d91f463e89319280d2c7e1698241052a502458f49a58956269258fc617163e5242590c52106ca0d8a58ac6130d51232630b88c8954700c40334a7191ca4fa4ab448a583aa1fc43c384a681870a6406146c185661b0242cd399076d019e18e82730ab221641c2816515b2229403388a08d8319cc36094ec929319cc15e8aa314751b064a486c0934b00d414489a48a6f14dc5384a3d8c4633124eccb632636021c25343d59bae0f523aec49b24850f7e2f383de8d1b1ba44ec4493895228f221bc4a909250fbe259875c85ef0bdc21b40c387de030a344c2710d1109ae135868c94df12cc5374211a5ce08424bfc4ab1629149e2548b2086cf1d7c293410386ce040a3ecc4790fb12066a10897e8fd31a0440c46fd8dfa1fa241ec3db1079147e043851e88131acc20441cb84da072a38dc6b30e350c4e2d08312902f17ec40b40c38326030a344c6e50d11022e01e808a8d1b1ba43464a6f888646b2494c273125118061a886008fb300bc3ec422180b608821b2c44706c916662cc95cc9173) (ReplayFast.packedGroup 6 0x12ec03383a711321c142c381d102223ff47e19019117e22b427843a791360e9c3828485084e136430485f5082e1164359862308ee1b9c51c43a7855a1164242803f084e2dbc30483a712ba242e311847718f5226e22c8485007e1f04213964d16de0c9c3d648998d6604348168ffd1f864064370860b11be1214818884d8e0e59e240ec4850f82163c26c480f975a41123d6d68920051dce0b886fd863a28b451d46c3a5ea199608995e28bfb2db4397449780ae110c05e8bbd092e407a2f6c269281516e60538fe68207040c2e645218a1232da075c07b2ba203aa238d19908fa3cfa233c47b08ee3d121e3cf4308fa46ca19bd19908ee465a12ec4bd010a181402289c508fe569c3a5875f2ba213d423285170bde097461d869b078e17f402987092bd213748f787e30f5a062caf18a7d100a1dc4426410dab9a295c1b18521062217ec086956e8173017401c80850a42120460e8611040a082494c833708e1019e3598067017216e48448fef010a01ac020919b0122029c7a3805d2b9a120c22080eb08cd16e60339677017116a610884c38dce500a12ec4c304b902e603386b3017216a42dc839f00a610522dcc06701723fbc2d4c1490d6611fcad48fa507e208ce0538ee28173019c359824101721054119430586122f2c1824577807257142c382f925a9105630289c5008a569c18bd67f16cd08ce0338fef017302e40a4c4bd008a1054a0940b99fce12f43bb8ff71fda3ef4359839f138a11fc38295a901723fc449f8ee3026a1f5c23e812115ad02e6a06859880cf019c05c8149211246d45d891be82934c0c7d28feb1fda12ec15a80570dd2188c23b8a4111ee23e44a388810d8621843ea81a10aee578c4628ff08207226c2e540b980ce02e47f7806b233502e603380d1260608cc7d28feb1fce3fb402b8623275611dc5208ff111e223dc47a8509113e21744858903124a052418b85d70bea3fdc3b286e70fae1d5c2dc8665103a01a405c88831132040a18bd3ab1fe211dc96e849b27fa166c27587bb0ee505260ac8193030e3fa405d88c50ab229540a4423380ce4c0c2d441cb8eca17b2033c0670466072c18b91b501260b4c259918b0dd2188c37e431780ce08cc7f781cb901e0c5c0498949210a43dc8c391a5014e00dc18e8f43294a53dc0ac81cb017525260498949014e421c8298beb20fd221e44394a492931ba404992fd282609a461988878f8212142c888e8901f3fac35988871f5e3e8423b86231262203c76e49319f5e11dcb26873b0a123eca443c6b3014e3fb477186232c9a11dc7f884098a121cea119c067046646d484491bf175e472a15bc4770d1108ce03382331fd6421487b80452826029ca7a8159032a3d0c05d91a52c9a02f48db8957277108ce033888705a61acc02292fd282653d40ac8195017624c416582331292205477e42338d661f0424284272c9a0c9cae4820503fe0adc0408233210e102484549319262252477e908d0cc241fa4a4c0a7056a3d2c5d68f4492631acc3e08485084e593427583270c12572415b905320fe07dc84142b7856a24ac87c82b7238124aea4c8bad0a124742443c0671fe63e945d78fec901f0c84028802f024208fca2247738eda3fda033c0670ee63fbca2f919a8ee7019c3b98feb28be465a3b9c0670ee6024c18b844328be0c8c87990812306011402b94f5126202ea3b9cfe70ee611dc7f6477380ce1c149d586230d6637ac7f68fbd1fe22c7c2848fe50e762fac771473b8f82121421383270ee5197e19088f1117a28ea033c65f00ce3fbc5d9880f0e764872407c0390d661cec194cecb244a48bc3e0848517560ca239dc92d011712145be40678cbe022c2d480671e8646e487b9197008a4bf4a09892d005e55dca7a826902b2461c8d28bfb0175019e03391991e7e11f46154067925a55dc221804525fa53d413480bb044a3d2c5fb8066844b19ac370822508f630ca2d4c5a91fd517b611e860b00de408433345a99fe63e945aa8fec8117197c03280b9110e24ac40794a5032a53dc35987c1090a109c19385910b2a1364ae486df0b5242148d29197236e022c3839187129246f22d4c0bb0bda188c23b85a88bdb110c8e1919921f2421c04580bd00ae30248c445a98366358c6a68d53177616a439d91d10f3617b2407cfeb0d66109cae487c1064e12147f696891fe1197e32f880f17022ece8da92fd04d2472c8cd8f4708f61b84335892d04492e0640786b31dde40fc814847b1701203e3598fef010a12fc3e084272cfe1d2c609465fac9a56a423a936f0dbe12fc2ad86b317661fec384865f010a011497e9413125a55dc25394f50ef209a417c87a70cd2375ca6884570b2a2fd48d98f43234a461c3b2823d101d2fd61128f4b00a22fd24bbc02f17f508963598623186619841128976986712cc79e82571df9197e9b795a908ea3fac36f855b0bde12fc7f98fed0a9719ac31187651866495476e8fa106420fbc09088f711ea1f5442e89030b96197c33285050a9530ce92a8edd0cc23e9a5d9d5a908ea4dbc25f8bb3186646f43839196986730ac496877723263d3c33091d89857467c92a908097674dbc5d990310e0e402a5d9d5a908ea2ecc82692551f712ecead4847526de1c1c5d9901296ab0af45d64a51aba22d5237ec68b233506b619181ad0739022e14994410496)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x109c1f88b6f064e5a2481443b18e0a161c2d8902920861b9c1bdc76502010c3625f85a7042107560148fb103aa019a180c4bd08de50dc00b95a683ab07541088599207a40cc359902905fb11dc311840883ab0754108c0a51ddd0756800903f206608440ea84bf0c161b840808765208612141f34211a00240fc30586e120661c1c8218765020207562cc9028820311dc1e783e88053019c0ea82fd04223b742188029052a1c141088faf0d6604047d983011f720ec42d4421185fa28e4080802905fa1acc1808b6d052a1c14052821086030a5438285f50f761c0c18686150cfa101c990877106f60c02108cef10d660ec410884c31ded04069d5802985fa00a476e8101086302c47d44101805204047d98fb505fa1acc21882491f5910c63708edd1f5e11f42f0866b0246014452083ef11ea1f5c4928fb912961c1c2fa8fa315de2f8c09a410180520bf476e8faf02462e04080413b8bd62332080cfb50dc217bc25f855b0cd63b743598fad0c460fbc3ea95e30b96044c28c87210e4a1a0c31684a702022662014c6b3005204ec124c4bd08fe4f8402589c52b4e184426f81d78a2e0d5c3178d7082772e04014410f8976075c778402981520bf45b6810300520bf4ac68b672b52092417e8b672b52563435993e1009625b422882bd2b9204d4193810f02762ba438385e12642200a209c0a51dd504ee407902a80530bf40148103814a3b9a014c2fd16da0bf423a8029020604ea124c5f5021d04eeac68777021f043c37386e12099043e42d843082070bf4025849f0996132415e810f0ef204ec12481028277132c23a86b30276401c208871a8277132c23a86b3060e2a7c6fd895f2b921c6a087c2fd0992132c24f9409021e09249748103953e012c27e895f03f6040a087c2fd0992132c24f94090d66043c9e389710ee2146c09d852509fa2a7a087c04b28120c0c18384350ee22a7c27e895f03fe040e0818b310a49040e083813a80530bf402584750d66156c25f85ef057a00a45168103021e4bc420984fd14c2257a014c2fd08ea17bc15e84bf0ab61acc5168103082613f44af8029236221149f8877d0cca1462209c0a51de63bac4a4854b1ded040e2f784bf0ab6172c2e68103082646c43f984fd0f0a04d4253852b010e25c40d8452b942a285c295898885fb0bf43f196330d66255c7d68fa91f6a0adc7d747e385fa1f8c4ac47f7834e204a3f1d63305fa1acc4ab82fd113624c2361c5f5097e156c4f0848527c21f0427a84dd0fc61b0c2e5471b82821c6c81584c320611c6e25d80572bb223e4440809d034e412437387650e350bf6359940d11320bf4a0690270d66188c125803d090a50249f08a572c9a0dd404092c5184a572481a801f05ea069c31d870706861ce481d87f70fae2f7217ed64d05f910c625d902d205640c433582bd034e225ca6f809c83af069c0eb82bd16810bf6a06824b007a1acc242940927c2295c3e0837501024b1461295c9064e007c31d82ff06f21ce49e382fd154e164423b843106652a9e07181d903862f442968bc085fb0af465681c31715075603381d505fa28e47d480b11db928e6052842581523b9a17ec42505fa3ebc7d38edd13363eb409187051dba3ebc23e84bd08fe59dc26881350bea2b443738fb89337048c922442596da0294212481383463f7a212c2fd084a4eac25e870510261ddc77886b31dee1b9c3b287d71336564c9e887f71b59204e08f96771dbd10960528eeb2b1a2d9c52088f911024eac77881a7057a218217ec4251f4e3ed47d78edd024628e47d985e1159a1acc11e847d0c161b8423f9677138a04d44098ad1154e070c17e8abe959b3b743308fac94733b743308b811f59266e4cd88a5160510965b68a3915ae02947798ee50c1612f4359847f2cee271409a8edf023e2b343838424959b3bc43598ef7127e1d943eb8b0725ce2bea409ca97159a2b2c5bb881294732b5c51c4a9f814a04d47798eeb1de23b7c28481a70bc2047c54f86e31dee17d454e94d515c92a7e57394d5153d295656494d5152d28e65b68a39014a2d9cac68eeb12923bc42848a55034e17845d7c7070bea2f3ca6a8d7895af2b5c5c0c47f2b512b5e56b8b6d814a3bb256bca2d14722d9c56b80a512912d9e23b847d1dd52b5eac68ad71dd640b48188123039700c40e54ad7814a29567798ef71482182c3b283ce947302947724a2d897e1dda4a4c6e11de5075603381d5129125766a784cd1a95252635989491f523e9c086826b1f5925264a48959815240324abc4bd0b0e120c26985f50e11252644d86b3021a24c6054900a9137116435984850f82109cb2683272b921164a4c80a918d507560ea86b3021a22667d686231261075652b81d4900f17bc403441787d20af40d38ba4879f23dc42e93f283ab019c0ea83ce87d311dcaec43cf89763ffc15e83cf204e57342c3861d0dbe1c144ac8277206d0f3e0ee82bd0ce612ec02b8623074e40dc9d59035034e0d7c430826910fe0fa44a394c720750e9e25d86e104ee095a0eac0670d660e9c20b83cf0e0a4eac14c858712e6259c81583e920624b9c0ea84c2879f1acc242803f1642109cb268ffd1f8640b4304902b006e077413b8c87034e22fc1af88ad009a0f3a20bc41709e31c1414c87c70dae169a20bc4770c461164359964d0e76142492a9044874f) (ReplayFast.packedGroup 6 0x8f43508ff30e0a16c47fb86e70eca1a947f5847f185e4bec6b246a587d2188ca9446a1847a11f4330860b09e23fac7fb847f0e0e1a8234cc4bf0d661214590842709a613547f586090be61b7c5df81008ccb11945ea463d8092152a317d1e32d12477a30ac6e9047212ec25482830c165414009c007002515f63b2857d05ea55ec66645fd9ffa1accae487ac8bf34ccc26145cd8f321a64305898b1b3916a64e5951c8b07184c28093508afb1d94373852f1ac915de3118477293235842988ace8a9712f423f95a708a62daca1b452b89760fa4284958e89e31b843b292f72a39132e1f484c98a1223d448195d4898712acb35449f8976110c46a83e8892b4b84245c583091615f2205c8931186321a03dc40b00f510c604f8168881715bc033809f0ade019c52b967708163cf206cc5df164901ee2b78067013e15bc033807b01b205a60518f3e81b305a403d856f00ce027c38280d90ade019ca3f88bf11e60fa41cf8f4288173d0c1d8d48107d105a603d80d90ade019c04f81691e95038649988bb28fd03662b7806701b23cf203dc56f00ce01ec070856f00ce1acc08680a3066e465ca4095d8849f028c123d1972d1246720bdc32307924432070c0a3230501ee1d8807b09e215bc03385990d66121421387c12c9a1824ae4832701b60a340704169851a182c070c9cf126622eca05407b80f60ec42b7806701c21acc00dc03f0ac2021c24284270f820434b2687052b9213642fa87590b220bd4127824703c6032c31d801b081503862cc80e121ea43fc87b8289086103862cc803f0d66121421387c12c9a27c430495c9064e17fc065896b009a036c51387c5095a05ec2d191a481b746e4b4491d080f70ec42b7806700f613c42cc80db21ee43fc02b84ad051a125206dc0bb02c61f148dc964d08ee17e48e84099895a273c2d18933223e448447f80e080f70ec42b78067032e1acc01f8485084e1f04086863d2c9a572419380db0b4e1c1424e849f103a136435685f50eb209a430480bb006a05a417a80bd046a093c12381e30c7601ec02683c9234a110c04c40db817605a40b187c501b63dea0b4d0f72d1243f206dc1690f8a0c748e880db167510d645e940a886312b430586a487631acc01f8485084e1f04086964d16de461c8c6836f864e5a220fbc06700fa00a20a2c4650a2d038e091811f1e2d02e608f8a8280fb051449680b900fa42a421a95e9216e53dcb26907313ee434203ec09300fa038c359892d017209740588f05056e3c32071c6b3125a02e412e95e900863884853832326063c041b7832120ae42bc47881710cd61b8444f83ef29ea1f54836887d11ca0684af190ac80fb1acc49680b904ba57a402194a52b8a593424287c1084e58cc2fe8327040a01f404080592be6206c07186b30862106485a82b71ef502e605480b90d6624b412e83b103ab24b405280931eca2d547b640b981521acc05c892d0086075490d94f72c9a1214213862316de06cc06082cb057a2e320ead5e9125a0c8c98186b30172010c04294a52b8a53dcb2684850f82109c10583270bfa165410281ff00fa020402c863b2be6206c1a180e3263607641d64145828a07540fb44078246047c77c41f783ee101c854843581623c1a203c6b303ee097412a8407086a08e4058930328263be409a8195023e3c0c3d38c10886b3c044cd90a6880f07dc77f80b1212507de3598407086a42a4a5294f714ae1f042138159032a41cc82e84eb0c1207dc85b44358d66101c02284310dd208e4a5294f7021a295cb2684850f82109c0ac81950f4e13ac3048b6f098611dc21a44c3a0b642d40fb9070886b188c5b98cdd203e0c748304431a94a53dc086964d02b241b4853810b2159101e84c94a529ee0434b26815920d6425c085909c879f02a41d8c0a51ecd07560a2804503aa0c641d880a92cae0c8c052930329ea24a478c43b1814a02a47a841d5910e0c620a2d45f0289070e08f831d152505160e1814503aa0ec478390d30292198486143b1808a28440a281d500d60524a7a83b10246491485a905b17fa41c21d8c8a11e0505160ea9099213e3bfc370866b00d64154abb80f502e201140a492fd29ea425c134906b07de0c8408583850faa23c484e81452bc507560ea803929ea2844b26814121a642dc868825f20e507560a090988387070c0ea4395814a3e2a0ead57700d601140a494f503aa196c1778395224645bc5fe8f8a872b0e54330911d17fa458a1cac3a71f010bbe0528f5683ab07541778f7b014a2f7a177c0a505de2d547b942ef8c160e9c1e48f1c83ab07546018f5c83ab02940e9cb551ea9070e0a080391422196c98192e529ea5294b2684850f82109c31e80c1036617f42ca810909b20e5417d82ef075a07640e98ba1074a2e3a0a0c57700724b94a7a964d090a1f0421381b30bfa0c9c26c870705f64b9c07181d903862a9c5dc402980523ec40ea82bd2066019c3598141207a069c186824920510c365d283e8828300a47d881d5079e019c1868211052a1c1481986b3007a092ca0683b10b62084c304894f02810f3e0148067061a00a481f8fb100ce0f3c01486e103aa3ec48198067042212fca068485084e134c81486090be604043b2904283ab00a403381d5061b01d480741d583aa00a47d88067061a0f3e108903d20661acc242803f0f82)) (q (ReplayFast.packedGroup 6 0x2eb477595a709d6061477081e11dd20894218402185f207a44968029008e092ca0684270f821214b19837516de020401092c50c22016407780f3041e0a4406e813106aa1c5c1c98154826304c446794ca83a73fcc5aa8fea8223110c0d394828197043c088806b01963b9420b8ef3129212a430581d283a312fc0fa80f0830b05840d194c9141d032e0f4804900d601ec2b786b3084e1f042428b2109f20c3406585a70e0a12fc26c8615064e17dc2fe80c5030a37e4a7183ab0f561f941c789e2830b0fa423b88f112d222f45c440cb80d6012418687c109d612143598b21084e2dbc0f4807b0bce15bca1587190bfe032c1d58185086a0744816832f203106160c2838929960ea43dc8f79253910d61568b55200a3dec139890a865f468c471430d890a1acc590842716de01ec2b7830d0b4e12fc30a819d036a0e9c0e88fd9203240ac46088a311c90c3603d85e7061a3ff48168fd90dc219cc643827702c2155c22a430d80f60cbc7f082bd03460c32197c4a9065e2eb42ab8c1881bb15bc25d819d036a03741d3c62308ee2d32112c9cb11c5074e5318c868223043c0358028821f1acc08881d30ade24b411281351dc63b7c2f3804b023e08cc1d3810f129108ce1198248874f1acc7758b671756188c57e8acf099e2bb2112c6b30ade5034125803d125a109c242861916de0dd404092c5184a007c31d82ff033e150c19941ed919218020e9c92d005104463b9811103d207b4a2f92fd04d20a5c2b786b3082a08940e984351e4a0e9c78e44358bce10d447883e91f0a28bc7b941d383a63d72112cf4b044a3d0a0f6c1ed082f1c141cf810f9dc63bacac68b67148e043c37385b11ded07b67718edf023e13cc77281350ade3bcc25481ed1dee1c1c7798ee512922b7c305967f28562bda088c2d3048215bc359803f084e1f04242880916421d2cb3f813d00f62eac30d83670b4e12fc30a85fd291a04447e184171f9104462b7819f00f61fe425d880f0222224480c480f88b60c7480f845d834e154c22e445b88b62cea0f6c1730cd61b8c3cc83911236245c475888f00461a3c0f680028ee7019c01481f710123c847ac804525fa047c14b8f770792509c3b94809aaf2022a401c05b05a11f161258295007a1f14a4447e38916245c48093e68fa313cc0b3889509151f1611482d08f5b182c018823d024d15ce33585728a4f12a42934785810a202232ac4a90ca9003625d800c8ebb012c3e847518886249a39ec02f2a4915262f385488e3705fc53946018952180238ac4a92a951c4e4dd8b908e1b00f44a7457180ca2e5a0a6c4b9029914be23a852e8a6712c4299448982fa15c2009c489002514ae390852a8e07130445a430188fe0c02122d5150489053e169814e8d4b12843ae468d89661a3217cc71505f11a8626095128d334db40438163271e02140ad8fdf034e3e8a28fc75b0a3d08663a882188c8313ec39e463d8962276a2b8c4ab16ad0b662548b1684db09b416c452b8e2e27ba12bc4bb04ad13c62548a04886325245ca8ee881bb037481643d1a93204043118dae85f31c34389870f0a0231c2083c75925ce31b2031c10700c5093ea2b92dc8133190404c4233809611fc4e295a727c2144430c850281c311e492a40dda03210dc7ec4011aad6244c48b8935111e004406e407b846601ec21880e109e2093c17c80a307a21c141cf85710d4217642a984ab07d2027c24f852b11e219a43eb88711e9e130c4a88f408ae3027c7a442f981c213c417c824f8d6612141f884270f825724193824f0ae1185624287050b4e136424e89510bed17b62558b3c849f12ac35983f10f820c9c2758485049e1c142d384d9093a17dc4a885ed236e2cf48d245ed87d25264478850910e2130c80f4571a3925a248da44f1a6f60dbe8c686b3090a0fc421387c106de461a070c4f10ae2038434c86a1013e3d2c7a4828d29e218f478a40e18b32121421387c1007e2dbc30483270956036c335828d0dc2038434945718d66472c33584ad051a1b843058693028624cc59088ef07d246d2278c6b32316463c8c684ab0cd6154c24f918707e24dea218c23300523f9421885711fce029c2788ee28ae31c147f884f11dc615c41cf8fea8ae31c142ec85531bd237ac73f92450fd623c40d088c5117a15c4a7285ed2a7115c60908fbd26ba28ec7f444f19fe21acc24283f1084e1f047f5836fab920dba218cff10aa63f947f984a90c2a0cbc7f38feb1fca3fcc30586e10d66166423f8ee3047a11f42788ff70e0e356c617831106010ec67a380a723350be604f8f46846708cc03d82f90ae2050c1d884308b6f16dc26943b18d4a1c141d8839f0d411a969ba84ab051a182c070831e8d43027c7a1469987d223c42e4809f1e960a3430589ce8ae34dec17cc2f9014615c43598b210762465a17cc571084e182424284bf0d66169c59084d309aa274c08495c90be61b7c9bf967d06f61a648dc91bd051a1d943cc8d691b4e326c32482f918b11a661f4810111e21d942e491d9051a273a1bdd1b506f6473a2b8c4270c12121425f86b31642134c26a91870be61b7c0808765232508ce03d80291fca1a647f382b504721ba41198de91bd612fc3598485084e182435087330c1a542c7fb876502023fac1d995cd0ae2557418889e68d433fcc2cc8bad1fd51a6634c8ee308fa) (q (ReplayFast.packedGroup 6 0x1f04213874b057e0c5e394850282230754054811085831c9ca154111820200443598071022201f415fc7c1084e1d2c24294a52b8a0114042808b2cfe07e409e8503053a07fc10284e31826066c04084bf0c760d0c39c839324b504460088071020205fc25d86b31eda37246e68f190cd61b8412e8f6508ee0fa43118bad11e223dc47a82bf058224544a38903060e25a435e854907be179c0b984f302210c1e03e8f6884bb097420a41118a1a1d943b3848b067e1da2080c0a9014200a42b781010022044425f817f0d6601c40e78df11dce2c7421387c1090a58cc1d994e30c2657240e8873309be1dac34d839d057a1b9c2be411182fe004435980a1022202a4014801120163efc808811f08ee132a088c3f108490406054817f00221acc03880a100523b9c809856f084e1f0401f8485164219ac25486e12cfe04f45d5860920160444080836708ee1d941e885f30739075605481d485a3012425e847f2b4e27141cf95d10eb6114c27c846500a603c4a2a41d585a2075418342e194760e1446088a30f490756020801109761acc0ea95c5294a109c3e084852c6609a40c18b530d46572427c930701d2546c26a8081106e013442884bf0c5e15dc8a481a305c107560088b87064601c40bf86b31b9e090c7b283e911e222f451d81d51ea10c1e1688307002205fc1868f6906130c24ae2430d811207da183c2d100224bf41838309884e1f042429307010208145f043078022592c19194fd0bce05fc7b684931e5d0bfeae284270f821214102930701010b4617f82d10022073c038817f0d6602846f88ee7261e2c84808845d20150c0e25f92d285a30b4417fc0a100510b46008817f0d6602848098ee70cd612a42428021022300440bf8ee709761acc80883f10222402a131c0a7013e3f9a0bfc0a704c6027c05280670ade00440bf8a2b00e21acc1688571082a49148cb42d19cce01c43598b870646090c32f9196848701140428605097a11fcad389c52ba213e423280f10a2d05fe04f80a500ce15bc03280110d66467c0bf918308e2090c1198c2b232d090e00880a5233e05fc8c18263013e019c25d94fd0e3a2f24191417f8cd602940088263013e019c30582d121e615c412184f3017629e4254832308d21e840bf831d17f21a5a168c66b04c6027c0528067009e004425d941325fa53f4b25815904d202ec19185270aae1e848cb847f073e1b7c41a4263814a027c00885b8844b12a49614185802e0152098c56f03ed008625f85b709a9004600880a10041043e23f8511042d03be38383e680f34aac4e7404785a6090412582950e0a011c1818309021e25c4216880300f1038600488e681b70a643d94099889a59fc3a092990f51015623f95a7062e114a023c04704960152010c011013e0044044807b05a6090401080992c660a543828dc5178d0266008809909560084044807b00960b4c12086b301b637147a5866b0dc20af413e8a471e8612f423f8249138a569c9f08bcd0c12137418f8565126624f445d887904c6001426995fd0b8605644b08abc81b702642b78011011201ec01082f900960b4c12086b30496503421387c1090a4b1430895c9010203bc07995f3041e0a44199808913561ae4098409980420044044807b013258cca548f468133008404c8f4b1e8e1b84b3b8a471e8502660108011011201eca068a5723962d548da40218022022403d86b3004215bc2558233013258cca2e8bd71e8613ac6d88a471e921b9c2d88f4e81331acc008808900f600842b7823301323d2c5aa8f42813308cc0258bab0112092c3e08485258a0dd4040801f2be618ec17f8819033e0cca010c011011201ec01096330e0a371458f8f4680430044044807b0d6600847a58f470dc2291c7a1847f2b520922010c011011201ec02586b30496503421387c1090a0204962837516de1824af9872d003e013431d837905fe093413493c7060e1b7c383837b2c9a008404c90fe804319cc15e892b01b6469448691bc80230084052801128be004403382d3048200846f5807b0e0a0a54a398bc708ea11fc7de82251fd6048437384cb1fee16c47f84011830a0084496806b28264bf40ac8297002226ec7bd80a500ce43fc8c784f30df9004601080a525fa0a5c134941302b201ac49681e90042019c25480e1230a43d4018812109e6321c00888bb203e24cc011853881c301ac49684a90f4215bc35984150f5a03848c34265a91a0cec3a7959c8487102c0b3418580420614465421789ba4f820c2c021014a0612031c08700c620aa0c2c1e9030a012c01484a90cd61acc6f586e1044a099414881e10176155c24f8feb097a11fcad38249138a57449f08513061e085c3088367048611bc216838b003e556c5094265830a1b8411281e9009600a4254866b0ade008402784bb0d6625bc7f481d308fe569c12489c527c218243088367257a1594499887b117620cc15e827b013a02ec13281a1018e5692112c02108fa012c014856f00ca1acc09a8fbd046613cc0908feb17560fa431188f515fa240c38393e71fed061601080a500f50156184830308064f1c168835900aa1dba087c403278e1f1206ec8e304f653e448d40cbad060b32010c0cb125a043c0f480211b6a03743828155852a2f1a06ec0cb125a043c01082bd0ce600a477185e71b6a011c25d8ef30952) (ReplayFast.packedGroup 6 0xc8c3d08393134202947b58f190972154c2798b928727556c3ae438f84020e2e05283899ed612447b2437380220dcc1bdc0a51edd0dce0e2813506e62534a0992fd2bbe57b455787cf035a2b1a1b9c201129a0e741b98f65221a0de623e835486e7029478c847706a9080602286051022569a0bdc091039e01c40508011202a040c0bd820120221244805820984121662100c0711be2109c3e0874b09f212140df958109ba08041ce967d0f925794230900a82f7109c3e0874b09d618242428011202a130480984a90bce073c038817b027a59fc281836709c20b54253900b0cd2110c25a94e120225604100839d0916246c47583178dd61a3a048c0a101220c5c008835f05e2410218bc0910142004418b835f05e2412a18bc09101420c5a1aac4f302e6047c1aa4317862e0d7e035892d10110c5e00882f11642109c242902f08ee25a482384bf09aa1c1c973904f04231e643b28d69149e074eaad937e812302440e980a51f25074e04881d300d61c4c09a892d0022504c97e8159052e02947bd8f9d1eba3c9437f831d09e6224455c82e315bd074e04880a1014a3bca048c0a1062e074c108892d00d60e04022809125ca591c23a815904d20a5c0528f831e423d647bb860b063a283445488af117623bc46e8a310f121d4c1de82af1f2218745798f968423074c050821083a7028418b86ff0982179c0e9892d00d60e04022813501224b94b2384d708ea056414b8785014a0d7c1b9811f09e60de45808ae30916111c48b8af91202192a1bcc4a90f420c3c1e28f7286e73c744b48f2286bf1684889830f06be1bac3b28b011b56038c97385cc86bf179c1668f29145e3d820e9c0a1062e1bfc0e980a506e60d7a1bacdab14ee1e8a1b9c4c109ae2534b3e8ef70dd61d943cc8dab14ee556ca8b8b9d0f910d7e18b8edf06be0dbe23a838086bf13cc0b9811f129a3bdc1aad3e7283e0e42187c7a10f32032a0e9c4a901420c5c0e980a51de23b7c1aa8bc283a7028418b81e9014a3bc41aa891325923ba40e98b6712d23baa0e9c30f03a50d560d385e711fa14ccb238eea861f0be414880490dfe130423f96730eb6134422984f90bee184430387af08662cbc2578a1326421e34187802729f50d26042892d00d6011404892e5052e066c181814d29a2567218bc011062e02947ca43178022179c183892d00d601149728297014a3d7c7938a2f1ef90c1e0088301814a3bd2087c2d5021e16620e9c47f2ce6012427c81d308a508263e084f9090a109c01f84c105aa01743ad8bff13ba1b74104807e84bb134c123c6fb0bed078e0528f3683a71d2c26086ff09a209043ad942b25d617ec36a83010b8211aa0e2c11f0ae23c620bfc5f317690536b3f8bd281f70be4260847f2ce614ac3ad84f90c0d018e0438063286206fc33f953080c74d4402480c7286219fc30d874d01f658ec0f18062825f0124260847f2ce61d6c229850109f252ccb2e8300809b13f4026410188be23d4481854c80f7120402e84c508da0d8c26f94fa809b0f2c3c140118202013403380a3025e04040268067011201ec0bf80112c663cfa097c101009a019c051825c809b013409781c5294a15bc0a6803907c6066c04995c507a61acc00882cb010a040421387c1090a182435195c90c261a7c281830309be0dbc12382b503a608863748a3c83a743dc1e491a4838b04bc0a68093020205fc79e810102fe004479f814d025e01342b786b3062e09ac7a1414d825e01342b786b3065e053204bd0f3233e465c04b9182829b04040bf8f4b038a05320e6d2a706050716080817f00223cfc15a804d0ade1acc11981c4829b04040bf8f4b0952004479f82b51b8204bc026856f09763cf4141814d038b2eb47a1414d808a181425e847f00aa182423592c30c3a24cc47f8572825f040403d812f2c6604040bf801101d104be0e9825c81d325e479f404d8ade0534183812f06aa0404a5281830176571413480930d662e1c00882cb0082021415a84bb084e1f04242860d0d4613e498380e92a3623a426a82210102013425f9321038a525c2fb836f06920d041a184ef26361f540ee86c106be07341c282e719450d56183812f029a05fc0808dc51b821acc1218bb11e8504be183801106120c1c080817f1e9604bc25d84372c963d02075d4a50082021425e848300ba03aa183c14d020205fc03d8307014658cc7714329897a120c02e8a50860f05340e9c0a3020205fc77186b31642074a0a6c10102fe00440388e671e7e0c1c04294a52b8a060c0c7826901760c8c194919f0126460ca0582bd070a230446188a310fe4c3c0a6919c86530404183817f00223cfca5281830176063c1918159097619ac2428b532a36465c0268526860f0404008807b02fe3cfcb19825d820200440bf8f3f233e1acc5909197066e49520eac039161e52920bdc56f02ee0dca088c0a11dcd04060ea80110d6604040448045022209741e995c5084e1f04242963305461a8c5b786090c2604c449184d50a0612fc26f80a90c5e0c1c194817a860f0044191862f02f611dc3118969181a337212ec10102fe004412e80a9060d0976054825c862f011430284152b4e184c18b425d8bce15bc09a8101008a05fc00886b300e23c6412e811f09e63d945d5847707d2188c26588f5159e2bb47b58903099e444c09d839c865f)))) (q (q (ReplayFast.packedGroup 6 0x2742072c7f50d4a0d44993401b803653f4048801b01ca00441838301a8be0c02183c3070122006c07280872af20ecc21395c507121a7c0fa833d81520044919923709224882183d4db00350c06054837a832302a40c8401b81ca004400d8132836f0d3c1a581b71ff1006e04880870036109c24284bf06061a6c26a401b803603941f880a104a700448209047092240ba00dc0a101220394008963314ae006c05490148463158404384a709ee08c20d6c0a1060d04ce050830081cb021c04886790dee13046b984a70ad215840728399026655b4022832b018e060c22b95a710a61e2a0c1c33d162a140a063c679010e1304253856b29561bdc063818316ba094a099c0a1012252ac33c80870982129c2a88561026606b405280a10122130437b84d504ba11d45a88eea826700fc09942539392103c4f64111814a0442099c08709821bdcb1985a7090a11741a0834d0266509412940e5815203921c4c4270f82184c28140e5812203941c4945f06450e26151955081cb10d40728389014a02847744389812219e404384c1094e15842b486f71ae652ac1208b2b0f86029412e838881cb10d40488679010e1304253856101ca024433c80870982129c2b085690dee35cc1208b2b0f86115222ec67909821bdc6b98b2b084d1156050900e886b55b4048c0a901210b2637d85f3059110c6260843d1382201437d87e70be656042e785d109ca19dca07442d861e2c8a212c0850e6a573416a85870b76105e36387488797021c0e3819d135d0b06b39860505820f2a209d67704b90826ae0820887970214b3b83ca848f13acb3942078982134c12392b4838b08144c38a0b0a8a27f20a7c045010a13042ad85350bde27840e240df898214d41e8407b890a49243e084f5084e1d2c01f84c105a616643ad82d500ba1dfc6478517264601fc03d884f040e08140e080df029e29b44fd418588fe0e7c02986c708d60614237425d89820e7c23f825c838b536c0e19353267656743a280852a8619fc0df85ef0ab605ec4aa81c50f95070e029885308fe30ea081c1030385102e2f7855b262e578a081c475187617bc92495cd02061b34aa194312bc626e453e8995277a14fc4ce43ad93aa14b44ef41c38bde5734241810305e6550ca1886cd132226e4af141418312032a081d5cd0d8e0bca048c0110122050408181c306f6064600894a529ee05640c8915107a64884b26810b246d070e04881410206070c0e795430cfe06fc263855b00e2536c1ad86410bde56748d8817b27e21d144aa81c58df6201453e87710be1070e04881032606050408181c301220eb461081b3026a071420981a7081617d4557843d1529104e0528f6a881717840d38a9c875b040ca6d809085f7182c0dd41c38122040c260853482f70654af494d30b39040e0a080a1020602440a080a1002240542608df1039e01c43e08485070e134a0a0c091002205ec20580850282156cb26892d00d655dca6d84bf0bde4dbc3bb84a70f4e4bf46eb94d105f6567435880a51efa3e7c2f583ac8283102c0bd8091028224b40359577026a536c0d987a7014a00447cd8f5f1efa3c9c0d381c2881705ec04880a10022102cb268300881700442018a570601100e0089047034e3f3408f8301208e1f0424283f1064e40bc23b850914aa21045db43f78a121d94080436f8dd62dea0bdc09102f64c0c178809102f604d437f84c109ae4dbc3bb9577125a0114a09964725fa1de4a7a859104d206ccace860916ee14541b783e9023e1c4c09180e31e363c8c12f8f1287d32a8454c852315350dbe0d181a71e6e45040dd916682f70bc40bd42458a1204020bdc09102f6091423a896c848b05ec048967702f6091404880a1009a0b160528ef11dd63b842ac8b50848b0dcc04841b18ab617bc37f84c109fa257c5f1894523621d144aa81b113f2172c3f693f08363044c0d88519058a21120bdc36f02f507a612281e88613182c13b83f682f702841f3813501221bfc184817b08fe30ec0d987f7152d05ee050809102f6104a1f3c11f02463b7a1d4c5eb0eca2bc2184c6ff061205ec209936f03d313040438561094e1a0437f81e908fe13443ad83872b4e56b400b804b16ee11b45f38b7f0a2d0dce37f936e861305ec2098245ab7a13040438561094e19fc23f875b0c820fccad3844f0f6a012c5bb417b89821bfc9b7817b035b0294778417b8f12142405288f50eee3b7c77b8903023e1d5a048c0a1002202440e7817b2466403c2608309294a0f443e08485048a4e9c4a681bf243a545c5af95ef08ee35a40d6818f2bbe274a184c09102f602947b44245848a57920bdc09102f60dcc184801107520cbc1e8c48509824ad412393a687531f04213874b0a0659fc09e84eb0c122d4c24295c504d252940ac81cf097e07d49d384d50cd217cca8b86df25ce0e741d4923b243e1f4caef876508ee06b46b443a989521a4c1c5c9cb07210dce048817b06e602947b6437380220dec1d4837307161c7419180a50952179c1c4847f15210e2e0e7807107160f2e26080450c0a11fc3ad95a716ee1d2ca1594fb039217ec0c1851f13ba21220e5c47d0dd6072a1d4c01107520dea1dec9391232236a1d4c373129a592c1ce967d155e10f40d687cf0eca35121c7c76516090dce0088135038a0dcc1bd84a90bce073c260838f2bbe) (ReplayFast.packedGroup 6 0x11dc3b64033812202dc08183730065035e375890c806702dc048809f00363d2401980bb118a15641c0847500361bfc260964709ae03647a14033803613040c886791e9609f40268f15006612e437f964707021ddc26b8f4308ea3d3c2eb80570f1214243b288f111ea040443889032bf6035c0de4197814e4672081c09f003605a205bc01b01223b8c2dc801b01223b8c23e83730036040c05d80911dc606cc7f888c50ab2065c7f580b70fd5065e771967708fe04d47de8121152d040e00d84c1010e37a46f581910cfe190433c86810ac2040c8d89389031a0f5c37d86c9108a4fc4ad6840a8207006c0488ee30b723fc423e804d1f7a048426081910cf207a47f58e7f0a1223d43bb89030eae3fda048c01b0206065c2608427090a1f0452b82f10c121d2c92484f50eb202442ad85ef06b630ec0a586df00a657840d681b70fda137415480ed0ae906de40092be835b47645f891028123121492487c10eb213d452b84c1007e06cc04886792c66052c1bd85850b220c9c25392df060e01cc34c83ac812306cc24292490f821d641788a570982006c05d8091064e06b40db90fd1cf639e48ea847702c61d945a78a4f057106de46283e0835b465c8db91b921ee09bc25687de8123121492482f114ae1f04213801b017600fc2cc805d05aa14149918a69012201fc13781c4832f040c00d80870ac2130424287c105e2065c2f78c3b13c2014c9a94197832219fc04381b70c82028c7334103803637ac6f484c1084e12143e08a570e96492427a87591fee4bac3b28191032e17bcaa18a65149e150423b81031fd5065e00d84c11bd237ac0d98ff1118a177c4ef838717a106460438561094d044600d80bb233a465c4628559022104ce3b286f114ed0446a2585d72a9903662eb944a816f175c2ef83ed1fed024600d90f3073a03648ce401b8022024400d80b70602006c0d680b78266024400d8111016e55e40758427090a571435184d5097e0cf205bc01b002202dc048801b0222108c129411194ae04ca05bc0a91359006e048954d0392024433c84c10dee35cc09985ef0be6160c00d8085170e01ac0df85c50f9a1a8411795470d5202dc9fb401b812207242f981330bde10d426086f70cf2006c0c885bd256e08bc36a847f102e18c496b86a90e220a6408841918be60bac02485ef09821bdc33c93a104564b5c22986a9032211fc0cb81b5041908ae30693a1004a01242c1867909821bdc6b992b7073e111c42187ed0b825944114d5bb2049065e14c83db032e4e320c8c1910339072621a80910266006c16280d5aa9a00ae2608679010a129c37b8d7306e2072403580410452214c9118b2f165a0354015822b264d08a633c84c10dee35cc1b885f70b060214253806b08fe59cc03084f90ada2cbc3d586a1058e2fbc36d884a80571b5436c83b5165e08b41148b2d00550bce0a5847f0b0619e426086f71ae6257c27e860d27da165c3dd8480858b0244099801b086a4adc209847501420b12088c0a90221034e19c82f3072e034a19cc60d0cf2130437b8d7310721fb4968834d0841034e0a586f705aa01842e0833901a61a821cbc67909821bdc6b9834b16ca538a19cc6f70cf2171453580b70d410bce37b82d508460bcc2dd8431155e0f2ca4f4073803e009419c8072832f130437b86790b7e171c25387310d41064637b867925ae0f943544133832e04cc0c8809100220c020c8c133072e006c04881912c7e066a0c8c133012255e40cb819087cf1c144b94397a82604ce0cb80110266065c1cb80910766094a1e0ca85151a14b45434253802202a4050901504a612fc2d343978022065c0998485032e0284ad48402832f006c04886790dee13040cb8085094e01141c4941303c6066c17682a32c825674ad384812a8d0e26022956d0cf2130404284a70dee35cc2ad82ed2b3a569c3bd872285db13840c141e38cf2130404284a70b1255320cbc09109821bdc33c801b032e06640ef81e3071204d44a682eb07ce517420683972a9a0e7c2e286d5102e0bb21cbc2eb07820e5a1f3c6f70cf2060c26f880b03e90f06169824105d619e426086f71ae655341cf820d05324b5c39188390b82202a1cbc2d3048219e426086f71ae6551c354829927ee18341ea880b130226fc3f483670a7a26ca1c4c6f70cf20ecc1c48427090a1f0426f81f5140e26c43ac8339936a14b44df41e3803606cc0cb81df0332024419c813503c62a0405083e68673130437b867907660e24178803f084e1214b1987c10e4220e4593814b09c24c3441284a72a8e0a941cb801f06720faa176c40f0dee19e42e286a127261ffa106c7112446171c2e085c5271a209c40541e38346069c0f1419781221bdc9b78091003610d4176813509821bdc33c81b308ba065c106843d2a9a0e7c9c680e5894e0f042af80e50d51083626086f70cf20bac22f87b108aa0064232848125ae115c106858f0381120641c8b272a89119623f95a70b1e052a22ac4c10cf2129c1e084550aba162c28a852488bf0b4c120867909821bdc6b986a90c1a184c9f6859d088e4ada22ec09109821bdc33c80f70f8e1aa41cf8839164e103c38142ed89821bdc9f7420d8dee083417686a088ab130437b8679094e0f04352858b24c2052a207c0a9039d0dee3e0848505e2296c16a40e581ca20e2183c9b10d32)) (q (ReplayFast.packedGroup 6 0x65c076804f012e472c053919f125a01ac97e9413231e147438990ff17ee0a5c0ac806f09e63dec433831d1551025e076804f00360714030819700c600cc093817f01ea083405392fd28262f841538097144903d603592fd04d20a5c0c284a909821bfc26b85d700d619c41dd830f0f5a43c407a918d03da25343759192830b462c5f981c9047a182c963417f80c624b400d803300c207140768127096a021426080a72bbe466c19183930ce212a43d08437077602ec8ce94fd129a04d42b88107071e0e72093d1b50952029c8cb892d25fa461c14b8031047a182c8d287a1024d03b600d81c500c2065c0318f4b1e8603b479e860b04ee006c0e280331e8e015c25486710c7a3d2425a84431b8636fca09894d02b23d3c2f287650f321bac0a783b9126624e4478892f12ea22ec9bc89190ea655c411d881f1462155424586210c4e14341fa885681db006c0e280331e8e01847a180571e9612a40cb86710c7a3d24031892d1e7e3d2c7a3808509824bf4a0995df129a57b47a08393020e3d3c3d0876508363512031c01b038a018c9ba8ff280c7006c03081850066018c04f8fef1fca12a43388031047a182c0d681270f3225347fb4063803603a416982410dfe07140308197030a03b40198f471dc6371479e8f43037a12a4338817f006a110c25a806301764da42ab947d2bf506160c280e9838a006c0744185830a0e020cbc477078d061600d84750456080423a822b003600cc0e286ff030a0be40ef8197013e00cc00d894d020e06fc7fb422b803600cc0e286ff030a0be40ef8197129a3d2c0838f4f037f1d943cc86eb14ee36ac0df87c883bf01840e280330036065c0de81df003608020dec01b0066065c7718f4b1e923d0c2558b98830b01840e2801b037a06140bf8201013e071409a801b1f7a04844a681071fee08463b286eb15fd05fe7718f4b1e2a3d0c13e86710a1e02444378f4f11de05fa0c2c1bd003606140ef8201813e3fca0efc4a9003619c404f81ad9fd60eec7f841859dc63d2c78a8b9b1e91018623f84c10eb600cc03080850c0a1cbc3a5818504022ddca1582c10e4e17eca7d846b0b761ee20c2c06108fe0214260875b006608ac029812d17fe081a096c0530c0a11fc397874b008a0214260850300aa138420b846a80c311fc260803300c2114c00b801908da11bc95a86c7094e04b412e4061842211fc260875b00c20714019801b0c12094c0768b7704561b7c02986fb0dfe4b9c11682a904ba134c0c296730a021efc235846f0b76007ca7d418584ba13040c283cd0332077cb4081ac84a71824108847f09820714019801b00961864ad384eb04561b7c02986fb0dfe097426985d704b203ec05d8557045a12ac0b5857b123623ac129847d08e228a47a542538dfe1bec26080330036094a116cee308fa08b212cd5a708fe13042818055030a11b400f81f4845711fc95a4211837a071624292b705e21214019822b038a2f845be41c5890a130411584d500a600cc1e895812bde4e9c2eb95c504d202140df87c1294a208c0ac85a1038a109c3a584eb0c120bc400d82ff053a1844281856306ce07d436485d50d96068412c821104c6122c48d891311d621ec16282b110c10b168dc94392379098e216830f23b1084619b821084b300cc00d91cb2336473c8d482b10eca4ed4667422b84b21664178801b045611dc605833684b300cc00d822b08ee0b9402986fb04c60b1405186fb084e4b9c029803f098200cc00d8feb04b23fda162c4270c120bc401f8fe7233e0cdc1ce84ab0ce20b540a78055127203ec48c85b50175098e37d842725ce014c178803f098200cc00d919b236a473c12cc2b1105a0b543b286cf00aa286c104422b85e2121421384c10066006c17286fb045608b4129c0a304234b9c8cf8211073908b69738ff304223fda115c2f1045503a613180e8845700cc00d919b01463fba106c03300360ec20f4cf4f0242440a0e4cf47024243ea0e2c4250906081a0dec0330036065e0a18fee829f1e6418b40918dd62412019c01b002200cc048814f0ab612fc2f7853507f23d34880804f09ce040c49694db2aee464405d91af08fa2f920a7c0332606024400d801123a6053c7a681030036024400891d3029e3d348808033125a536cabb81492826464405d847d2376056424b414f8122006c0089101006653dca5283d3017605648dd80bd08ee2ef2081c0a72341024601980850122589c1b9814e82031b2420585cb108a137c8d8409180660514019930300360404032813500660244a6d810308fa065c00d80bb0066504c00d8159037a2ef405380bd21e506f6053919682071304032847f0eb6492403081030682014c744824104b211f4378898e812313040808033008a006c508892d29b60e0437f814928261ddc05d81b308ea135c0ac87790bae1644ace8b770a2a024400d80bb00ca04d446285590fd60fa409090f6828b078ca09410180664c0c019801b01be37046e28f49026a3c54a6d80bb017a040c7a184670201040e2608045010a11fc30295a724924b9c27a8641070e2ba42ff81448203505c5de4091a31a43f424b91b68067004400d80331fea024406cc09f1e990246b268011003600cc7fa91d3012202de05191a08123004400d8033090a1f0408684eb237611dc3c488f51206024442691da8123) (q (ReplayFast.packedGroup 6 0x137c0a7c5ef06f5033e01e809b281a12f402e84732b9a120c16a80d101120044067809f045618a48e18ec52452109c3e0805500f618641b392490c8217bc3b587ed036e4a0a067c09b090651ca04fc0a10022027c8c4809b05825034051409f8136034400881e5013e3d142cc810d0765026e04f80a100223d1405180a100220ed48d984430c46026c242842709b2182436f87050e0e470c8e384ad0cd6033c26991bf097e053c8e040cf802219ac21386092cbe469c25684bb2c9a47043eb80cf0d7a02ec4a091f30b924b0204dc0a1076a00448d983c50bde47042fa91c70fae1b9c31184bb05e2109c30495c901361c148e184ad0cd61af44a085c904fa0c7a1e2d1bf02fa109c30483c523860f1e37093fa878b1f0427584270c1212148df84ab06d258cc25f91890c2a211c8d3409b8dce188c42a8c7708222f6c04d8cc4876b0bc4050801123890ec630f8444875b19ac3708760866f12b413e833680f300d4146860b00f202321d1c5590ea10e5e2f383ae871f048423c84c91cfd0d96a7692bb17510d6e2ab844309663a9a004c0090e79056e0ad81a5150108be008822b05e208bc7c5945f1dd9086e029821a867b0284738422b8456028c11582f105810ac627c8450845708ac19c868505620cf41318be101150cf600882f100d64bf414b865b067a02948df9189185a08ea19ecf871eae3c7c2548a2285631a1418c84c10a6a011400886ff00d6536c508941326de196c29d8159056202948c490f912ee02ea158cf45180a3d5a115c22b0ade00442608339125a0ac405482632826577c3e093a702b2469c61686ed09d6175c464848a856324b426084a9002246641e795df090a4e9c4a185d7152108ae00884c1067224b41318535045646fa131c0110562098a19cc0111fda02940548eed05e2403219bc6712a0d0cd6263856713c252ca195d59708510c5e14c92d6860319e46b98b2a858f066c58442c594320e42161c18929490b0600880a1013e3d1215fc23f04723d5a158c01101520cd2154c01104c70f3c8cc40c782ee2962047cb870082023c15080c6829f1abc0a74259884655e48134253883e1bbc5618a8b16020f74607423b89521eb2117c0a52385053e499814e812319c413e8090845b0044115c0a924490836050918884030044100900c8147028c00880a1233108060548fec83bf012423f84bd2ce62714ae8866483a709242a541c989521bb4a8441038f32040a0e2c71f0efa488a0dfc4c10dee06f633c81b590722c9c4f44197832e0baa0d6c7650de2314a0cbc7b709821bdc33c88210ee21a541178d26830b1d64973959c825b04b41cf417f9bae1264253416989e61d0c0b341278f421eb2088c1210395040e0be84f3092a143a053c0a71ad103d648d88eb156903a63ac92e72b59036648d80b791d64cb2053c10926fd025e305823d04ee4b1a041c5090f01018e0c8867f0c8101862ef808280671bac315401b898218da008c0110036018403180331fea517c8d0897b0022018400d806300663fd4a2f91a1010a3a147438427090a1f04b1995c506ca0b2c31991bb0562074423b91d3064e1482019c01b0022018406c801b006600440308063016e58cc8c887c109d647342d384bf23a618542f691ae80c7006c008806100c63d34081801b00c200440318f4d08fa025c0228033239a475c2548349125a01ac8e9854b282644048dd81590789018e008801b00c2025c8eb8e85006647342428063294a571415f91a102b209a4b2594fd0dda46bc05d87a11621025e00d801100c2475c7fa80b70022006c0308ff501b2018e008801b00c200cc8e68427090a1f0459091bb08ee018c38392e723b617943b28799149e355c6b484cd03a5018e00d801100c246ec02b84eb0066473425484d509b212fc2eb91d3064e154c28487890c7a257447886870af10186030806328be011404280970cf2130437b8d73014e4bf4a09954d07c6090407494ab071225342e2843103a22c749a882eb073a208c0dc40e9812e029c12080610dee0e7c33c84c100c60214253945f08fa35cc019811129fa2cac176959c80c703a400d809700c21bdc2608033013e0b4c1208063256e553407a82eb1fee17dc3b294ab0176049c7f481b5033a0f541c28b44824f19e426086f71ae6036c14c92d728ce210ca718723088e170401284e881eb0184aa685d7003600cc04b80f5024e077433c823d013e3fbc018894d12a23fc47f485531cfe1fac13988f10136245445588bd2b6e09840f7848d074a0e8c2bf4127a8a6027c7f240f580c6025c00d809f1fd5018e0318060812f01840e280330036370404b945f06563cfc79e823901da065c030945f008a021437b8679038a1304019801b2a9a0f8c07a94ab071225342e28b1d0862160c1758f4f0f9a06e207ac1c50036011403083e31e8200cc6e080ed1e860cac79e945f1e7e3d1c7a494950f1202ec47894fd05863c52076c6790982021425380450dee35cc23f86052b4e13443f78b2b00560bb204bc1c500363b8c0b481c5003600cc03080631e86065c77194531e7a025c7a7876505d600d413a81dd00ae12d47a384ab0dee55342fb94ab01764da459f808d1e82548c14c8c98812f071400d806128a63cf477180331e8e19e44a689511e923d042fc878880c71bdc1cf406180c601840e280330036) (ReplayFast.packedGroup 6 0x3ec400686b31836013c21395c90d0a0b4cae28709218a188c165809f056620ec41e8cbf03b232c204fc00d0c4609a416986b305960acc135868d1992426c4a0829d041622f485c8c9f074a555a03bc00d1f61015e31a831100ed013e006804f0d6601d486f8c1b2226431486782fd21b1013e3fd93d50bee00ee25f95748023013c253400d8076033c1158685001a004402b809f24ee02941a49224814b027c054820e813f080402b803b019e08ac342801124fe17bc052922b00d60d84abb892d043a027c36f894303464a1430588df238902960678685015203c201dc0cf04561a14008803b034e0804052403b8076015c067822b125a068a01dc0a5019e08ac342800d007600440a281f7034f0af4078414580ae0294abb80cf04561a14006803b0022536c0fb80f122e2097c32d40a5841e015c0068011028a02941af8f86828b003411640cf80ae08840ea822f001a00ec0fb81452af2033a0a2c14504420044006803b03ee069c117c221001a00ec0fb8011238a051611081d5028a015a110c22103aa015c006803b00223e1cabc956d244a49ec054806684430294107c00d002246fa0eac1d5001a00ec0089279045e07dc940405780760044006802900ad083633c86f70d52052c22385968403003401d81f683ab004491480a92385068e006803b002247ec0fb91fe827f16a41c840eb8cd61b841f7404f8da20ac42e5400d81d6013c008800d027e01ac15e81a3009e04fc0358220834708ac027813f00d603ac0088256827f03ac09f81d50456068c02781d5008a130409f820f01d602142b780110cf20e2437b945f1ae6129c12a82ed2b4e567442981bf29ca0aa4b2080c103660afc10082c683ab03ac09f800d0022069e0528f8c827f013c2b7835f001a03ac067c0a90022033c915400d8ade013c0d3813f058200320d1c011072900360d3820f01d6013c00880a923c20034b2582e112850036008820f01d602a48f0804f079e069c0d18557027e15bc0ea9229095200320d3c20f01d6013c008820d034e098c8f0914b079e58fca7e8943221e10ac1e44263834e517c02741a7841a03ac0088313034e48a41ca804f0ade0d7a0d3c20f009e15bc00881a723c20d7c008820f05de03aa0d3c04f00220cb40d389430586098a0d3c32d034e12fc33580eb009e098c14584a9090a2f149d341a7895203ac00892270aa6069c006432d8cd612a4075804f0022557c4a1828b065a0ce42ee84f1014a045c53f4339809e01ac10780eb0ade004440480a51f110cb602786b30ade0d22189c20d009e15bc008914b058301ac2cf42bd815248aa107c04f125a03ac0088093041e08ac12bc0a92451083e2b7804f04ae024c496820e856b1c842b282b11326172a158c56521790966392868303e9095e027892d05fe098a107c32f04c5083605480ea840305e40b9911481d7013c2b7801104021a1411580eb01e208342a991c10692466415a896508ea0082106c011040203ac25a868501e2188c3708443095208ac027856f06da3f4c7a282b5041a0cba075c2010456013c2b780111cde46cc20a806b01d6098a100c201041e013c008945f238a0886ab68262841f03c4100c0110402470c31184bb009e0044a2f91990dd2098ca2f91992c661a2c8c442018d66013c2b78011040239c473791b304861052106c06b2331080600891c2836f188c2a984a90cd61b843d08e0911a6244c47889410afe53a423141b1922624cca8e836b0d6d013e01d80111fda080481a81a70aa6013c0d89039206e12a4054800d036e40347ff9027281a2db2100c03b00223fb45b6803b0022013c0d89039057a40dc10084bf1fda1214213860901524034077940d2076409c21c951c8403004401d8fff002200ec25f8fed009e06c481c90370cd612a46438277117624cc05280231dda40ec242842701de18241fd900c836300ec008822b206d0276ae48220809f013c01d8200809f00ec008804f00af0ce481c404f802200ec307803b002209642118057206a013c33982bd09761acc38286232c66109c2d384851ffe5724309849d0362118c10688c3117a21fc4a0809d0b5e1b12106c49d00760044a058a3b04d2406c36b8951062640ea0d8c673057a12ec01d801111e223dc45e894714761afc80d86e712a240ea02bc03b002212fc02b85a71dd9015e01d80110659013e01d8011009e015c12c8eec807700ec160412bacee06c2079c47f0147012415892d081431334452403b802200ec05182f10255026e2eb8b3280771acc0518011013600ec15e84270f82121452b86090de65724050820d04ae092c04092c5182e57cc079820f04d20a4432d8333067a0604934433d8666275c92b4257a3ea4d9c4eb91fc81431acc04d803b084e1bcc242801104ea02848d9833d04ad0836008963304190cf604d87c109f2140401d80a30d66109c3798a5705a6090400886df0dc2136426a84bf064e17dc062833d07560d0c2178771272e538c3f28b18867b004419e409b8022026c05090f8836f0af45cf825081a71f0427c8a57084e18343a584852b0252ac069409f8022027a078c011238608ac8e240cf802208acab69228813f4494115912281332714288847f05a6090402a80170a2631cc00c84bd0eb61c1407880992b59026e160809b01a20b5424180cf013e16641b183b30296))))) (q (q (q (ReplayFast.packedGroup 6 0x56049738439083e1bc43b28c311aca0ddc68e40a78052019412a80330992014421b83c9047210d42be8123129a10e40a781cb084500a601484350792098c217857d014e09a4084845505e21bfc22282770246108c07b85b1295619e496b86f905d6519c3aa8077087214340e886130c1a1e442f3876502c21f4411e802513e626742bf92f12ca1042621a8033099206b42228477021106b62be80330992266c1e440a7805210d42be8033099211dc08480a70889042625f80330992169c178964d0f8212144ad842308aa572403b874b01de042431184390f921e646b140a78066132423b83c900a200c409181bb248a025c3048455062e108a014c4bf086a00cc26481ad00ee00a42f7845508ee4d341e484dd097e156c13985ef04c610bc21b82a50472029c211860b058a550c99d8a3f0cfe1f04a69825517d10b164fe89e5090a0952053d6270dee51d40538a08835b137421a81ad09d613cc3e0857f088a4d44304857d079208f401984c908f200c4028812300de219c45582732a4106b626e84bf086a0f240d6843704fe15f40bc80b1088a12144ad84d30c12120c2f98423058a10e2241c48509aa00fc4ad803309924adc3518b6f121611520d6c1ad084612fc2be848308721c1c521448387920a2c01984c902f2008c22a82f1088a014409181ca835b12fc01984c90b4e11142be812308f2179c0bc85b108721e743f1414f886a1bdc21c82eb0359034e0148454814f1bc421c4033806615bc23f802908aa4924053403381a611141e4823d086a11f4019820d04aa053c1d9c701073d083623f85d2814f10d406984450afa048c23e83c9047a11fc0748439029e1d949898ad28067034c222843508fa01dc23f83c90846182c106826701d210e401987650f32029c6ae420d884612a41e4860b01a6111421a847d047a11fc21b825505061bb460a89eb029e1bec22a831f126639440108420829f10d423f80e90cea10e2069c26301a616641d987c105aa1664241895b0c1a0d9c26f877f0f6204340a7820c81a7034c2cc8483097a0da421b85f1256e11522f8c421090612f4ae5861d07921ba425b868a81a712f42cc85a70afa034c59045d5816210da2e8c45f289a0faa1c5c2732c15008e1c58022859f1d2c16744078ce216ac2ab8eaa801b003420345cf801a4e022e6c00d123d172e0068b748b8f003457045c5801a2e122e1c00d16b516fe006870a8b7b003459c45bb801a28da0f3c00d03cd16e600693c08b6f00349d445b5801a4f7a2d4c00d1c7916760068e388b17003471d4589801a38fa2c3c00d1bc115fe0068fa08afb00347d24579801a38d22bac00d20e515ce006907c8ae30034786456d801a3c3a2b3c00d21b5156600690748aab003470f40b5801a02d22a6c00d2191152e00690ae8a8f00348464545801a3c022a1c00d215115060068e208a7f0034833453b801a418a29cc00d20bd14be00690608a5700348284527801a414a291c00d20ad148600690588a3f0034707451d801a432a28bc00d217d144e006906e8a1b00347d14505801a41ea27bc00d20d913be0068efa89db003483844e9801a41aa273c00d20ed13960068e1289bb00347d544cb801a42e2264c00d1f59131e006905a898b003471444bb801a3c1225cc00d218512d600690c4895f0034715449f801a424a059c00d0165125e0068f02892b00346dd4491801a36f2246c00d212911ce0068efe88e3003484c4467801a4152232c00d1df9118e006909088bf0034840445d801a421a22ac00d1f6d11160068edc887300347dc4437801a3ea221ac00d1f5d10be0068de2885b0034867442b801a437a214c00d20c91096006905c884700347da4421801a3eca20dc00d21c5105e00690b0882700348754411801a423a207c00d21a9103600690dc8813003485b4405801a42d2201c00d21050fe6006908887eb003486843ef801a431a1f5c00d21590fa6006908a87c7003478543e1801a43621eec00d21c10f6e00690e487af003485343d1801a42121e7c00d21990f3600690e68797003477c43c9801a3e9a1e2c00d21410ed6006909e874b003483f43a1801a428a1cac00d212d0dfe006909a86f70034869436b801a43a21b1c00d1e210cf60068f068673003484e432d801a386a189c00d21ad0c460068db885fb003471942ef801a3912176c00d1c6d0b860068e2e858f003470b42bf801a392215ec00d1c610ac60068e26855300346ee4263801a377a12fc00d1c8d095e0068e42845f003470a422d801a38b2115c00d1b6d088642c944e80ff00fcaaa873f184a01fa107c6ed080908062f3811f006e07de27983ae83b31f3c21e8c2283ab0e841d28ab6834f12a404684b10a1212a42ec855310de21d447e837f123214cc2d9866d0cde50cc2a3857f07fe13b4aa741a396021ff457f41458a5e2c4c6a740f1809e56a435983f1001a42a485686b305fa429a030c589094d013e006804f00c242aa067c00d2155018600680a5219e018400686b31642431423b80a9801a431421384850f821acc31195c9015217cc20490d88153003486f8759299d018600690cf014a1acc3e084851642136426990c50e0e12fc23b90df0eb2018486c40a5801a3c22027c00d1e12003402786b321b6422403a80931836426c13590c4813f09bc32e868c809f0034844800d015e) (ReplayFast.packedGroup 6 0xacc63393e3180104ce08d8a7900aa119404584a9024e100a08dc08b023615bc160845e823702ec045855709520154232836d07a208bc08d856f0d66105208dc08b09520154232855706da0f4416986850d6602140ef811588fe0082045c08900ce01f4045404788ea011a045c08900ce022c02780d38162033a05ac0b107f1022e044806700fa24b402286850d66013c1bf834903a6198425a40558112571402a82930116019c03595c505261a142b789d280ab02d424292ff0c121cbc27594a502b2571413480650cd6021402a80f1064612a43d08697127224642c0848b0aae154c2eb84f7039a0faa03bc68d07a10156032807700aa15bc35982ff0d0a0cba02ac08900aa019a03bc0890116019c04580b5090a4bfc304872f09d652940ac95c504d2022425482251272246403b8402816b52943598c1b2b8a019414e82c3032a1f6c045804f07a2117c05d83a509520d6a045c06500aa121497f86090e5e13aca5281592b8a09a43598c1b0cd61a142b784a906be02d411289391232513404581292a3613e40408851044e4c8406983ef0aee0fd2069c4850041022e2b78685011502d62b7835f09521214ae282690a86127c2f38a7f06460b0cb2584f70402148a03bc06708ba1e8424594330bae561c1f4405580fa013a023c68908fe12148a64029816211ca00ec18f2949006e00e8423008e115402a84c9086a006c15b8436803700a43839113086a0154264804708aa006c03b801d084612a421085532936234c4784029886a011c22a8055099212cc00e8423003601dc21c85e5005210842a985090fae0aac2d9844511fa12140d8402981a6111421a847d097e006c03b84390bca00742118799008e115437180290eca15f4083811505f202d2069c4bf003601dc21a84390bca00742118799008e11543718055099200a438684770eca00f42428619014e135202ac57d00aa1434014847f27c2012cad38047049210d422a801d08461b8430484eb097a006c03b84a90bce0584507813f123610e447580ef145210da02ac029008e2714131804b2b4e11fc9f0861106ce09242b2801b046610d402a84bd003a108c03b842f010e0e34194955b09ba28742be84450f42305c0918ad480ab011c21a847d16421112023c4c1008e1bec18a80290096011c37d801d0846006c131811b05e2121421b86ed1496015400e842302360bc421b86ed0f8212140698047086a17cc21086fb174e132208dc01b00ee034c02385f30842154c21a801d084612a4222811b0992049622184b129fe39fa08dc0d3008e17cc00d825c808f0074211801b00ee10e43cc80d30bae1304014804b0dd610d40838765007a18640238451099e0dd2023c57d0872034c00d85f7022a00a400e84c108461bac03b87990bae041c21a8765007a18643048263085e011c27c86ff296610dc2868adb04e205841dc8974822b10d4014804b003a108c00d807704c610bc2bf835508ea11f423b8451088a132409e810e81a7034c084c4c109a5015616a820900a9034e2be8485088a446437f85d4816b0dd4053c07b0f46293c2678a6480f7364c2678d68807b31b49f08047099e299401e8d92808f29dc1118d90807b1d1c3d1401d8052007422a9453086e00a4b19814e803b00a401e864d2c66132400e8444807b00f40148705052a185c127403d807a11d43598263085e00a43828047088a0a5421a85d70c9a012c0aa945d0c2e1324109857f09d60c8409088f511f2240c436854f0fb208d40f5403da8e600a200ec815086d006e2b780d3086a00f400d84c9003a1114028847b09824fbc9b784d7087215f421085d70eca048c2588244807b007437f81090889007600d84c9005200f421a847700f6108428480a70df610e43b2870d090a293c6a894bd003a2cc2053c0a7086e006c264843500f6108428484c100524fbc21c870d0afa1d94378841f1b0a34fc427851a814f006c264843500f6108428484c100521bfc3bb824b08721c343b280a71b0a297c61f86eb0c9e108c0de8d7c814f52f428d811512c501ee03d8373086d01ee2f7843505a601ec2118271014e10e4019876526de15f420f85eb1a56322c21e883d07b2201a053c01b0052098c361407b8036589c37b867900f6281c37a407b887200cc099401b970200a400d8445281a15f421b864d00f5006e21a801b08722e0421084c10052098c21785df0eca11f4025847f020e569c6ab82df070d00ce3ac898b236100a601984c904c610bc21a80290842142423b80a708aa130405a8077023611143e084850afa0c9c2f08d4b148a0e1a08dc11b0213042421b411b814e115401984c9086a11dc014842107920bc42be844502460144018823d1fb502d605384550066132421a84770052108428484b107920aa42c385d90aa606b421b82f1088a0144018823d1cfe1fac47888f511f222ac492886d0b6601bc3ea83ff0246046c09280b511060774184833f0846189c34a82af043d06b605384550066132421a84770052108428483c90472053c3e0848512b600fc1938c272aaa089c6a88d4d0eca18fc21c86fb1a9d053e2228109816215f2053c033099210d423b8029084214241e486b30c461cec2229245024615f2014c029086e00cc26483c9014e09ac22a40a7805210dc1e482390066132421a8477014e1114242895b0afa)) (q (ReplayFast.packedGroup 6 0xdb44148404817312fc05c83e90bce0fd205cc5d90bba117204ac029008e0f72049c0ad07d5023e1c2840680e3556c3e540698c12109c2e240558a3a2e0c1ca4031806201a40d18b028063315c62987fd18a900ae0278f94805300c426080850cf2129c014856903221bdc01580d10306011401884c1010a19e425380290ad215ac37b8d7301265674ad3885329c500a659a80310982021433c86f7012600ac06880552a862c740cd8b5d2942527403885b500520fe405d81e7074a117c1368b42805300ac0498031166a015406880850cf2550c0cd94a1293a00a40b8831d011e13bc2a280a5017a106413f83850441023e0158031166a015406880850cf2550c0cd949d011e02c427b408f805605c4049803109822cd402a80d1010a19e4aa1819b094e5284a4e80290aa2235c44592b115b1015659a80930056034404a80d3011e5284a4e948d005206cc068805502e20c7458581352b3205b2047c09501a606cc59a80310dee19e4049802b01a24b5c9f2829b011e04d401480b9092e144c80f811d02b502e60d98171063a02e40608b0a81a72cd4018802b01a2078c0cd4095966a00c426080850cf2129c37b80930056034404a92d727ca023c24c80d4812b034c04a40d588ca02ec20183e9074a079c551831d1441034e01884c1010a19e4253855d0abe1bdc6b9822f29c5025601884c1010a19e425386f7012a1e1c1cf8838812b2cd401884c10cf21bdc04a954705422d7459a80930056034422e813508ca02ec20183e9074a079c090898d1545025659a802b01a21a9c0cd8094806300c4069945f082d034e0188093017f15b4059c0b10821024e01580312b8a5294abc826905420a8c0ac956d082e0b2c1e28517006e0c740ee80b3017e024c1c1823903de22a445788bb11ba098416d83b6817f55b4ae282a3005603441e984270f82121447495c90d4610ec17b82f4816703441324093884e1a8c35380b305ce0e6a047c6f70cf20a8c1509465291a1aa2015c08f2ada024c04780850cf200acaa1853907f2029403580d28057024c015852f26060f82049c08f0056024c297806b07d60fa4ab680b107c5024e04794ab010a13042b78679094e517cab6804507122e1c2c1843104361bdc33c81f509822c746b987230e561aa438881970be654ea047c02b0062106c2148031082201ac20b808504ae0bbc98780b10ad900ae018802b05de10a412b80bf28be2e1c20b8243081e145c208851d02f202c4085856d0b765292015c02b0b42023cab680d4805700aca2f956d0a4602c41e5402b8a4e19e404284c1094e1bdc6b985a100d6023c22f822f01260dc4ab683a508ba03b401583f904aa119411b85d907a21d8c59440bf806210349818428813b02c420b4031a8be00c201cc085003500c697e8031007202fc242809c817f1acc60d82a1074a09ac1e8409d806202743518426813b00c404e94fd00721acc60d82a10546135425f8115017e09ac1f740bf807200c43598c1b05460a8425f8115022e27dc05f411784d613b208ac48d09d227dc19c409d807200c43598c1b05960a8408a83950566109c351809c822b00c415082a3146a00e43598c1b022e1c0426a84d9093a1acc16580bf083204544e0883f25461aa417b8080822f00e401886b318360b2c151843d155e02fc08ac2b329da327445e831d12821a3426340bf84d61012059ccdb05ba327203ec56f061900e6018845f007201f406740398d66306c1eb82a30a820a8412094a502b200e40428485084e18cc5b786a703a20fac05994fd0a86042c27b40b3893e1acc60d83d7084e182431181dd0ce60c8c196855500ca022429185c304ca283467588a911661e7c3ca80b3076202fc44288fa80630a8401883a5005300a424f4031854600c4038c40300ab0c8c058849680630a8435980850062117c2a2825500aa0b441eb899b0a8501562a2823d08be0a8415185230b86099408e8135154900c611c82b304d200c4232841929da22ec46386e905d100c63598085006202c4a7688bf117a22b44a0838b063a149c1688076808f046c02a80472a1a045402a8283011612a45b14055822a022c2b780550d66045c2a28071024e0344330841507ad049e02a81170a8a045408d808b095219ac2a185e7024e0c8c2348a7f08fe19841eb4127822e148c02a8545022a022c254818f012a09a430582bb063d045e08d808b095215bc33586850d6601ac08b8349029e4bf4297852104d217742788a7f08fe131a08bc08b0ade053c09386b30cd60154045811b022a045c254856f0d0a0d2480f823b0f320b34383839f080a0eec4a1412782361acc33580550116045408b84a9024d045e254856f0d0a0d240a792fd07c6125c13485dd09e229fc5178116822b046c0458055022a0584aef802882c315bc0a795df093d053e035955f0b3d045608d808b0ade015433586850d660454099814f091a127c97e826906920ce437088ec829f24b4191892d0dc2090408d808b0ade19ac359827b0b5623b449983eb11de123c25f832109ee0f5c45c8414826715144968472822b046c04580550cd61a1435982d30dca04cc24b82852c9223b449983e311fe1a3408a84ba826702c408dc08b0ade015434286b3010a046c2328133074a24b4b1c845f08060a14b24823f0f4224cc477832107a212f430283930596) (q (ReplayFast.packedGroup 6 0xac10e8465067a0d8c2f584bb0ada12fc0078765007a02942f7803314ca004201ec33d0bd6001400d84ad001e05dc03c84730ade1b8413e84ad0ff61e640de8765020e00f400086090b45008e23f8005003609f4015856d08ca12fcad480a502ee03bc269833d06c6175c0818023048e0f2a015c005003600ac23286ff008601c427786eb00c24dbc05240618f32036446d40438d0219fc252802b0ff61bfc021869d014a1e6419e831109221fec25f800f009259f4a9884570dd61d940c1809e80871194015833d0bd6001400d827d094219a425284ad0622124400783cb001a04d49af887711d6040c05285ef156217bc25f935326764e2444483e500960ab2015c94d06c5003e0158473001e0cf4021806107c6030ca29856c8187010c052811b095611940bb945d0c9a05b2030d4530b620d8c2b683110922119438281550c9a012c5d58135001a12ec3738c888087003c382802b09222c7c239400b8566188c005402b801e010c380802b03ca125c3de829908661d541824043800a006c01584970086003c14c87050d660d8c37381e5067a1d941828275101a3262021c46502b6151401a80430056125c05283630ada0a6425581770eaa1e4459b85e902ee12ac53d899f07c652ac27740438056125c021856d01ee003a021c02b092e1f1c188849102361194007870507ce0a644b380c30dae265c2528275067a04d40068ab30dce0b3c1b185f50b2d00ae02180610e0200ac2328175129a0f8c19e80e309de042c1cf84ba81c705d4260867906220c040c886a9014a1e4425584c325c20efa015c061005612fcae7402b8ada01840218289006a0f8c232817501c600ac25584c30aa621dc43a88791232254c08a84eb017a094430495ad0975038e1f1856d0e0217d43dd80dd0976188c26b849b23da165cae4832729de0cf206ec4bd08fe1342030c46500c213040218363097e0f8c4d2802b037612f425d849b073205d420e80dd01c61a444e38187068e516c0a98b4681c70d8c03084bf07c6178c20e84c100862694015856d097a12ec31186e70376126c1cc81e507960c7407180f505c65234a328597099a47b207acce9099a33c2071c7f11bf61c3c38f833b0c5a336206ec3e309de042c19e406186c6010c06e86f70cf211940ba80e3014a064427780f507c606cc2f189d903220e641ea838517462c344e6806081eb4eac00740e3898626942f4879d10ea0f8c48c94ab133e13ba06ec04301ba00dc23240dd8e0a1194021836301ba0f8c4d2802b037615b43738311092229c4277833d010e08c44528135001a2c0a06ec3630ada1b9c021833d08ca10742f5876501ba00ac2f780331b210376261879d183e21da05ec8c311620774ab94071810e0c0a021c005003500de0578544801f049c2a24005800a04cc2a281a303ba00a42b8827709821bfc26b85d700d60f2c49692fd052e0cf42e2849727a622a445788bb1232558c3008385014a536c27740058052068c02180052c9653f4052818f08ca13bc19e85e7001e124c0b082cc801f1194277815f067a2534007825d02e1003e2f38492800b010c0528071001e00141e5400f929a068a002c037067a13cc232811f0bce02f4243815901c63e6480f81ed0e2a0b7448b80dd111e001400740e3831e068c0218037067a119405e848702b212a4ab589171202179c10384750a9214240968f730dda07b205ec1ef006f01c40218465006e577c7ae8f571eb23c5c07184a90bce13cc1389413031213bc1d780bd141e00143ee891b1eb6230c4a692cf1ebd01c60218465006e01c4aef8f5d1eae3d6478b8f61095205cc27986ef0f3203d41c8407188ca0b4c536843d067a4bf41538465026a041c1e5811f158a1d941b1404388ca0b4c98181350346130431b8201090e4c24af684c10c6e0804aef8487031602140bf8a6d09de01c402193092606052400681d480e302147c58f8f1eea50243cd838500e233da0eac159157608242f785910b2605c422b8ac704160752104c4c10c6e2b042f5836284030b4c18c403785a607940148319014a00dc0c741ef85a642ea01bc037092e1e8423284970832068c260802903ca0b4ca09878504aa1bb411c81d90df6315201bc4a92c960f2c01b820e813303b4014856f097e07bc2d38311013212ea0fac275072907be07681eb8052006c0f480af0a8a2c841eb41e988ca2c841e841c788ba02bc2a140ed81da00a400d856f0482079c04c80fd8156117a04cc47f0e6603a44e28511097e1d6c38280990092160c07984532926036c58e80fd038e06744de89b10cae26fa0f3c0290036078e05583d0839b023c2ba41698aae05a2008c4bf0ab6004415a82590a32102c1a987f28397211446c41bd8ce243020ddc36307c61f5c2b641b788020f0c33d412380ca06dc08e8123224d06de0f491c681b71c1406d41ad8156006a0d1c18f008e15b20cdd2fd28260614af68d1c832f02bc00d418f805215c20c1c7451b5505e622184b129c105c6798901f1ee6042c7ba416d89d636c425d40d181a205bc53a416184e219c41de942282b702bc232412788ca02bc08dc0290889045eb25804100d60a9c972409f8ff61e6437587650ed60dd2005c09f001620c208ac4ab077d03b601480ad0035035605683d681a719ac2a980d3092e12ec0c0828f257206da069c4ab005a) (ReplayFast.packedGroup 6 0x19fc2f7801b0052278402281c32c86190423f80dd2711002e25f85ef0ab627842b7822f001600e400d80670052011420893532712569c06e400b897e17bc005964d269a00f2005c52708be09bc005800f045e17bc3e08427090a13d427d86091876052c19a86df0a8e058c338893a8017117401e8411021a1ba41e8867308ee002a042c08507a6529406ec19526de17bc2ad84bf07da040206cc60b0da60c2206bc5e703ed035643c95fc81a706e450f89e881a3013c20640cd86a20d141a6835906ae0cc404040c38052065a046c01b00ca005600080ab015a03340618001015a02ac22f800101560f4404680cd0e0a0004055802d007a0044221805107d20b1c22e847d0a1239fc58f862311e223dc1d2885d248a08f408c81210a4e012427e895f0c12572433180150a7a076c5298b311ad9033600080ab00260fe2046c001015a02ac009808d016a030e25e803d0022000423f839f2cee271426983e908be117409a85270bea20bc23e81212b56118a05ac0ab07f1023600080ab00260fe4000803d002202b405583e908be151c22e83d10cd612b43708751075a142407584630b5a16945d7403d8026004400084bf007a006c0a180ab015a0a7c2f7936f2b520b1c22f92dd0dbe151c33584ad08fe0f44190866101d623c41d287d50b92301c205403d8052022c03e8566806702d4067401380260184000803300360044046803d06720fa40bb802d04920fbc1908a6711e100f6046803d000200cc00d806100221b8401688290956030c1d282c7080612fc06681e10176031c2ab836d07a211fc077846304fa06f2066c00108ba11f4019801b00c2012c0088685095615bc2938233026a2eac09084f307a201440f986230aa2266456e814d094d030e0008033035900f60008033003600f407e408d8066006c030828d002219ac25580010dc2182c18d406987ea01562f98312802700cc00d8001015a00442a985a100c219ac019801b0956000400985430ea20f5c2558249093e01e40bb845e802712ac034805508e20a34370860b047a004c4e740558dc219ac2a984ab0ea2176403484b7011a1f5c02a847f138a2d640d8408d80d219ac2a984ab0ea2015423f85a108fa02341928a4d12fa1c1c0ef83a10a7e05f403c408d8156023414683a4811b24cc2d0868529e2273c30581d30092119a02ac4ab072a0a34305823d00aa004e0098e51126501a62a985a10cd612ac12480690ea2078a034c36d097101860468001002200cc00d806100d2154c0618701019a21ac056854305560f5a066c06101861c040468001002200cc00d80690b4211fc4e2864d127e095443587d7015a127c2a1823d08fa30d2061c08d00020044019801b00d20e7c2a984ab14de035205fc0ab08b902de23f81e6811b00040088033003612ac034855314de0234055847f07a10236030808d00020044019801b00d202ac255855314de0a6438285a10ade02dc3de86d706d102de38283d10bee0372046c0690aa60184019801b095600040088a6f03ce00cc00d806100d2004400080ad095600b405b818104f2023443a891912fe08341d9839c816f12ac2a98a6f015a0c8c1068404814b24d4489406980d2018204ec0ad08bd01a6019801b00220004034809d014a02ce05583e8814b12fc05683210c4611ec47888f711f2223442e886d0156117422f8705014a0e9411e95cf08c61b9c58d40a5845e0b1c01681550a4e05f409087d9046a280a04ec0ed07dd01a6019801b00021164106809301da0002030c0010066006c021c0ab0a8d00f6019800f003500ce0148011008e00042a3803d0a7601ac019403d8022000401e8011008e00a42a38f7b0ade0004022837b0162152c496834903a60ed404a854d0e3652e473f403d808e00a42a3856f029e00ce058854a80230004008801b00520f3401e840d0952103c019802f09e6048403080430a2e062420883970a09010e01483cd0822179c517804280c30044a09801a8067004400d8001006610a2021c3c5125a027201ec40f0002004400d8029079a02fc20b892d2aee0f1428b828b0292104417d851c806f02c4000403380d602cc20b402ba606006a008c0110001008e0558000802302ac208400f815a0002002c3f3031a1ed450080cd29aa4bb2000c0050036119401b800f0ae2000400883e3067a1784232400180461c1c000856d0dc200cc25d802b0c4602942fa8d8b2b92096c2208d89188201a4329804b18da08546c8403384ce008a015c01107c6154c000856d0dc212dc002801b04fa008c38384bb01a6110c311833700d2012c148821319250006002801b04fa19c40118707095a00441f1849504561acc19e846507da17d40528177073e12ec23b863d0002069a011c33d06c600441f18023014a1e643758005003612b4015891b0d6e13ac27983cb2ce619c499681f1097500ae1b18023014a1e643758005016e006a011c01100460d8c19e876509de0f8c002801b08ca06cc4ec815d021612ecb3b80e9026a00345504023867a00441b180230dfe06ec2b6808707c6001400d85df0eca119401584cd099e22944b683cb001a04d40b788e1151e063424b402b97c6003409a8af12ac22bd2011c465004601341e540238ac2021c37580050036008c0c6849701ae2384334856d0982129a011c0050036034419e40118046)))) (q (q (ReplayFast.packedGroup 6 0x10b420784250026121402e837b0052006c02f895308b9017e014801b0956029202ec5530952011c00d817d1ca2244c2bd80458bae02e4269401f805210340458566803310943e08001005e014422e811d08f602ac058801b0a8600a4496837b002f025c238400b8af20bb439540058016005c00280870072006429784c7084a14aca288526803301f40228001090a005c00587c1064e001400f842700fe0bc401c8087004e00642608163038e0ff40394045800a021c0058065008a109409a89a308ba030408e8982808b001401c806d00fa01940028039003213040908135015618dc23187790eca2672006c4c1015602b426b86ff08bd001600b807d098200142138001008a003425784c501a60f42006c045000a109c000805d00fa11ec00680a1017e018a006c427000201442fa85d700fa1304005800d00be0b1c11781650061017e21380010bea175c260805f0af20bb4069c3870156018eace801a80bf109c000812100a213042588509015651b412280b100361d942e682412b3a0afc031400d8002014429785270a7e12c400683f6808b00142138001002e011400d805f00db02ac293405f80fa0014213801700ba0004005813500da0fbc26284b90a9a0f4402f81210bc231b4575860b072901b603e8005084e005c02e8001008a042400d800b026a130402880bf00da31b40558637006101b6000844910a60c9c260863709ae1de437f89b70242012c15c806302c62a345448529150d012e05582c6808b109c000800b00fa1304022959d10a60c9c025805f282653d40ac82b909ca0b84163810b05d9017e27584c1095e0fbc1e88063113a13b2025c00b026a14bc26384250a4e14242f0800d15c9001602e801700be17d497380d30f82000402588530009012e00b80450096006c05f81e300a202ac018c527074a118c0888546800b005c02f800b00fa17d497380d30f82000406e85d700ba13042288475099e06d4340867f01c601b407680e9006203942c993f129a62cc4a09800503f6180c00d81fd0156058c293406d8002005c21284b906f601b422e802f00a204740558097003624b4238403180be005c005807d0bea4b9c0698451099e11d43e0800101ba175c02e84c101da03a4072851b0a2a2cc41a98b7703f607fc4f492fd003602ac23185470dd600c2074c4c7079e03a42a640ed8a5e0f741ed80e982420842072c00100a22dec25885091cfe23d447c890310da039429f81230fb2196412240e58dd61c4c3ab40e38ebe0bb42c482e1095e0dbc15f40d380fa002c06e85f5098213d427d8327088e163c2c2844d0142129c340867f0b6e11dc069838705da147c1638509023e2b22069c07d0982002c1a0834b00a6097c4298203087e034a06ec4c1026a1f049aa8387069e0d0409b40a1898208b4170838680bf01f426084d3090a04d403e84c109a6112c22384850016017c37d92e70dfe017400b806d0a4a14543b18b3103961c945bb817b03fe006c29b827d0e2603742a3406d8002150c033c0b108b9017e88c807c80bb005c03e800b00ba121407586f70cf213042fa80e480bb130433c84a72492052c0df8585089d005e23f807d256e005c02f8038802f005c23f93e10c22012cad3800b00fa492407484c10eb60284320805d00a6097c2c5822d0272323c375814480bf005c02595a709ea11fc9f08611001601f492480e909821d6c00f846d08de323c4ee945506ce044c02f8591060e2da4b238001134e01b44c2405f810e13d403e92490016136437f86cd00be16543da9359235616f44d4405f894a128c260859b0f1e06dc0e092bf08c5005e23f800b00fa130400b872f00cd005e00b846f014218a400c89c2802f005c02f845328aa50ac314846a81431d6c236846f191e18a432040678036166400080a100ce0272050d64700fb03d4098800b00fa0fc400a407d814203d403e80ec8143038c26383d10972047c00583ef0bc21f0419384fb090a109c07a807d2b92006c0b780f10142164407b95f3262a2b2c5768649155503de07183d1090a03d43e0800b09f612e41f785e1098e047c03e801b02de0c9c21395c901e202842c884d90b1a141c28584c5095e0ac427a8ae927ba210407b852d0eca354c5dc83cf0c4a187c32381a90e0e30a410c92cb0eea085a07bc84109720f441f785e11aae36345e88649034a16bc62184ed1b2a0df4a2d89ff026d028625c80a116962a242968c2516c102861f785f50eb20f3c3b287d70dce26fc5bc80a116e103c625c80f101ee17d42c8875913ea0f3a07bcae51aee30943228d7a81c7002c3e08327090a109c07a95c901ee038c2979689084903de1f4968908b9038e07a807d0036188c3e084fb090a05bc07184772932047c1d38acf0b2230946a985291ac1038e07a807d003605bc31184270c121f0427d84f5090a08b417083c706f658cca9394e308e2038c204833b063a0a24637845b0d46164426c40e380fa006c2b780db01c503d60058011082210a420d83f10f82121428e8327081e12c428485e128da1414a7b801b02de11dc078cd4b0b222d22077c02901db005400d40eb8052006caa6801481c702bc03280f1082d019e011801a8017002cad48485000202ac03340dd86f60ea41b540858ce20a1c49d4067897e006c03385350079019e00d8029010a156c25f8039094e) (q (ReplayFast.packedGroup 6 0xcaba80070012149c00080270036027400d8001005e00f422e84f30062151ca2994ab129a0e9405d846304ea17945994031807a02444a68462804f001c004800308ba000423e8527024204d401e84f3000a00a42a3802708be08744969647030a03a40288030804f08fc3768aad15be2b4498a967f088e11fc57f8af7268218e457e400980120004001803b000d00260018007097e02ac058801b0052444c26a84750b8e009c017800906d60dec2a584f3125a04ec1da8909122208f4446886d01c201ba004c0b10156006c00180072226009c0b983610b8e019425f84d5026a11d4014803f00120d541ce403f895202c4055801b0006001c8898027005e0d842e384bf09aa11d42eb85a1125a00fc03483a101ae28bca0981410ae500fe25483550dd603642384027805214fc291853b125a12a437580d908cd000e0038003000200f437f805f004e001c001803d0dfe117c37b86fb0032118c0008005015a006c22e818525fa504c3b285e508fa229c03d4027800e000c01e86f70dfe1bec00080270a960e741bc8542804f00dc001c007000600a438286f70036009c293845f0822026413784590a1e21dc4a38076804f014c0018705000e109c34d80c30a82073c0e840038006001c2f984bf274d00662a3879908c5005e0ac8177008d000e0298007000a12143e084270006005c28f853f0f32109409e87590eca043c9bf8d6908ee131a00bc0030dbe018c00b84a9084e18243e084eb062611743cc8391123623ac5f640178006109c3e0848500a6001c00281f9027a1d64087937f004e179c003848500061f043ac800503f2014c09e810f084e4dfc01389d30032005a013c46307a21e64230401983f64b1200bc11f090a001c2b184bf0f8200fc031875900a60014b3f8427027a0d9c2698017094e19a43a5850309c64dfc4e981f9000612a430486df0b4203fc02c805b0032009c00d95c5065e0d7caef8269040a57b4365830f155e29fc65a82d703b1009e02986df011224ec0cf819904d257ac1ae81af02ad0066a52801b127609a4126863b0781005e01381ab00e5000e3e084270e961824275803f090a014c36f8007097e001429d85470b1216742d4836b00c617a409e837b13a61d64281810f023e1d940f284db0a9a11dc1ef80a716de242448787930f2e1e746b0888d10ba188400188630ccd00262f9805506f61e641298542800f00140038019000a001c29c80170012006c02b812d0969015e1f080df000239fc47c886d0fb208fc11e80cf125a0dfa004c005000e00242b383e1057a14e400b805700020bc43e08427090a033c09e967f0c120d9c16a84b50ce2142414384ad0dda0fec23b93fb126e353c48086fb010610aa02bc005000e02d2004c005000e00a400d8009019e55b40074009800a001c00b83e10a720bc4a29800106fe08f402b82f100021f64004405785e2000443288ef1cfe0026b2384b4800f005c0038057000201f4014801b005a01b4279812102fa01fca29808529e2143c19c887308fa08f4434888f001201ba042c07d002e015c000802900da01fca29801b0dee19e426082690b9e551c35595912c8e120203fc029003605f425586f70cf2130403f82692a8e4acc35587912c4605a418080ad09ed01fea78809280db01f402b8029000201b400d407d80ae000400b807d0a5e14ec2a984a900fe0494263407f80fa015c000847f00fe006c05683810a4501fe002812c80fb015c000802f002e0484279807d08ea11fc03f83ef07ba014404b83390166006c49683eb047e1bb43ec8867111a0b640b3901f2c72139a03fc001005e13cc2a985d9071e153403f8b9b003501fe33884a9000201fc1eb86ed041e19541ca95df080901fe254892d25fa0e5414b87ad0f42101203ec005040d015e00b800505e21f0421384850e96182428184df09c20b5402b806300fa0fac95b80df07ba006c376808480fb121495b82f101be006ca78806784fa09bc2a540578982005c29784c70a46154c22184b10a1211dc52284a70cf2072429d4007800a004c1f8803f1756001c20d80130a5e018c1f883ef002e015c1ee8095003614bc2138609078d015e04a801b0956018c2138609090a51cc19c8489203e025400d836504ea0fac14c890a800f004c1f880170f820c9c01f8485000a019c00384c70a122eaca4c400780ce001c00b80130f820014213874b0a06138c27083f1064e59fc01f848500ae00e400d88d100525a242a640578026018c21383f10f820c9c275803f090a12aca78805700fa1534a3981f480fb50cc48988fd096e17642a984430a1205e435a85b30cd21aec6bf8d7714ba1cda033c007002e004c2428429079a00a4a39801b17b20f12003c55300261f0400b83f109d612a400384290a3a110c2588063270e50ca031c15902fa011ea52801a800f12a400b85d90aa6004c3e08005084e1d2c28184e309c20fc4023801b000e05640be816b098e14ac4698151124206842994007808e006c33584b70952004c3e0801709d650cca70891d000e035202fc5230162149a02ec0ad01f90066068801f0119005e1fa8005085a005c00c801307e212e200cc00504ba12e400bc01900ba00040288425005e019c2a1845d0b8e02ac00d8029070224b41bd8475002d017600c82f10a86037c0cb845c803300642758443000a) (ReplayFast.packedGroup 6 0x9400e89b1088e03e200ec0050052067200bc0050c1a0b4c12080290006005ca71401985a6090426080050cf235cc00484590052000caa392d7038a210c593860d0602538c45b8017aa6203240ce80f8802b0b4c120800528a6002417284c10cf235cc22c8029003609a4aa392d7038a210c5938011116e173a008c003000a538c064860d0b06542cb2885c101d5003e002802900360b9400e400b801a002c9ea800e8017002422c80050052006c00595c9084e0052005c009000a1a14005842d081e0184b198471002209ac2a14011800a00a400d963308e200d400182e1045a1214051867d0012110c2d380db097e102448383f48017002422c80050052006c23b800b081a02a400a400b801211dc001804908b200143428061090a1f0400585a10a120c9c39d8d4f0c8618fc61395551aa1002e002868500c200a400d84ab001211dc005803b0835002e24280090c46357c37386e900160e742f983ea8017000c3e084f9000a109c30686092c6612142c180290036169c24e84bf00160f6c19c87ab01b600d43568d63019616e4134950f017a21da006c005001a133c24280ea801b000c00287012cfa012438286f700121164a3984532b921a8c006840f0a8609ac238400d800a1c0438286f7001200a400d8477001a105c20983c50eca0a0463f400d801211dc00287010e0a00a400d8623121635843b2839d05020e82004c005001200a4006801a801300240088001000a02dc009d2b700090046ab6800480130024002840d0022147404c83f080130014014801b0d0a000c35980090b06004c030809900ca12143e0963307e213ac27c8395097212bc26283ef0bda4b44a49840501b607aa009c6b3000a000c17e82bd096a013c07984bd138a11fc03287210e3e00f40eb400f81de0012004c6b3000f0014014801b0006295c00a4005800600140038a57002a0014001800714ae000402180070006013400284ad001e004c00483e914ae000400c80bb0ce20e8a004c0070006004c004812b08bd004e00280030026001a007c005000e00360018a57000259dc0f14009800a000c0038a57001d001e0048005028600240028065090a03441c08104800b000c004801b00d6001c00f8021001a001400b8000800b00240038003000a006a010c0030036002400383f900d6033c00f80df006d00660048003085a00ac004842d08ba000c009ca570045003600483f9097e033c2b380030072006c38e88b909961564218817f08320b241c285cb0f9e33da004c003001a006c00482ff022d00260048003001a006c00984a900020064201806b08be1944376941329fa056404780ba8033000c035845f0dda1c7406c83a48027000c006801b2c9600dc00985e70012000c006801b00d60c8c001806b29fa124c27b40098006003400d806b0a96151c01b8003001a006c2a3806b0a96004c02080092b8a12143e0842716a6546c7bd812909f215344288419010211dcaaa82f71a3234742988abe802f002415395c48027003400d837b000611740358543006e000c03585430dda117400495c5002e1024a7e826903990036010800d06f6004c178840f095611740bb8079005e11c2009c00d017e0002006c00d0a8e008c006854702ee000c0248021095612143e0842705e213ac1e686f316de153423b86231b620f7410e836b25ce533a006c003009200842b7800d00ca12143e0842705e2011428086f316de004c20881e90c461b8423b8a491aa6357c38384cd08c6006497387a30eca01ea009c00d084e00840018049090a0bc43798b6f0c121f0428084f909d601141698241095605dc009802f13e2596c38c8031043a01c4019813f00f20e82019c3c50a0a00d41468b328063000c28a80c507560d0c3b88d8100620f1420d830b006a0a340d34031895636c403c8338805f109c0018049090a0bc43798b6f0f8214041258081182e3094199401382ee12ac28e813f00f20f3c1ca87070496033427f8080801b000405580310026000401683a5051a00bc00683d0805f008437f82d30482000c23f9673025e00ba006c67100620e94009800109560eec1f4800d0be600643d640318042004c37f84c1000200b41698241000612ac2b782f90046027c13e867108c600c41e883bb129a0fa2018c00308fe59cc07d802f89b213ac04d80ba804300842a3801d005e00842b780030f82109c27584f90a02182401887fb0f321794117845f058e09bca1c85db12720fa448c84bf0916031ca598709013d00c60108463090a008422f8031097e17cc26940318062497c1e8403187d2154c13784270c121214255856f088612c4a828207082100be22e802180ce05dc255805d015e00042a584850f82109c33884eb0c1200bc49c8919072217441ce9581004100be34989cf0dbe4ad420b40278aa2154c2ab84a7010e139a00ec05d0001002600e8002800f00ac001400580d600ca001c0050006001c1fc85390012000408e803d004e006c0148567085a04d40178031129a10aa018c7fb0bd61d94375818515e2133c57f402f800a000c0048001085a11f40038135004e006c1fc8539023a00f4ac0842b030a28ca013c0090002001400180b48013000c00282bd0f82109c09e967f06ce0b5425a806501a20bc4067800707f21214ac0842b083e10b43b28477033601d2001c007097e))) (q (ReplayFast.packedGroup 3 0x2422c8b27108613f4024819105e617d441282eb01ce064c007832b143d003e004831307b615cc23181470599003600184fd14ae0124114400b801a002c002802900360b9400080b500120b9426080050cf235cc22c800f05a6090400a8013002e1be414c92d70022210a00bc00500522534a5584c10cf235cc001819d002e0744223802501f1005e00286790982002422c800326a21aa40e29446802b00540028029003612ac1728001005a19e42608003004e006414c801726a21aa427587910b72217a00bc00500320a64260867905a6090400482e5000211ec6b984590052006c0018843060216fc00b87e1037e) (q (ReplayFast.packedGroup 1 0x1834b3884cf0b2e00349f6400780160024003400d800a00a4025801a8013002c9b784c1000a19e4001858312be18346b9800d27da129c012896d08ea) (ReplayFast.packedGroup 0 0x14001800b000e014c2c18a5712be25b427e94a90002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37215 : (runProg 6 (evenMask 217) (s37215,get4 s37215 0) p37215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3935 := (m.poolC true [35] [4, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h52 h71 h80 h85 h98 h102 h104 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s37215 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3267,Z6953,(R u1 Z3 1)⟩,⟨Z918,Z4338,Z7552,Z918⟩,⟨(R u91 Z1580 91),Z5338,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2525 121),Z6080,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R Z192 u72 72),Z3390,(R (R Z7070 u71 71) u80 80),(R Z192 u72 72)⟩,⟨Z1107,Z4904,(R Z7830 u108 108),Z1107⟩,⟨(R u98 Z1848 98),Z5474,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u101 Z2740 101),(R Z6340 u80 80),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u27 Z515 27),Z3666,(R Z7200 u80 80),(R u27 Z515 27)⟩,⟨Z1249,Z5052,Z1249,Z1249⟩,⟨(R u98 Z2163 98),Z5691,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u104 Z2899 104),(R Z6736 u71 71),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z691,Z4050,Z7396,Z691⟩,⟨(R u91 Z1430 91),Z5206,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2354,Z5829,Z2354,Z2354⟩,⟨(R u121 Z3137 121),(R Z6849 u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3291,Z6989,(R u65 Z25 65)⟩,⟨(R u91 Z964 91),Z4423,Z7658,(R u91 Z964 91)⟩,⟨Z1627,Z5370,Z1627,Z1627⟩,⟨(R u52 Z2597 52),(R Z6124 u71 71),(R u52 Z2597 52),(R u52 Z2597 52)⟩⟩,⟨⟨(R u8 Z355 8),Z3445,(R Z7093 u71 71),(R u8 Z355 8)⟩,⟨Z1140,Z4934,Z1140,Z1140⟩,⟨(R u101 Z1901 101),Z5519,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2790,(R Z6466 u108 108),Z2790,Z2790⟩⟩,⟨⟨Z580,Z3752,Z7264,Z580⟩,⟨Z1330,Z5079,Z1330,Z1330⟩,⟨Z2225,Z5716,Z2225,Z2225⟩,⟨(R u121 Z2940 121),Z6758,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z724,Z4115,(R Z7432 u80 80),Z724⟩,⟨Z1504,Z5247,Z1504,Z1504⟩,⟨Z2382,Z5860,Z2382,Z2382⟩,⟨Z3178,(R Z6884 u71 71),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3307,Z7025,(R u65 Z66 65)⟩,⟨Z1010,Z4546,Z7699,Z1010⟩,⟨(R Z1658 u80 80),Z5399,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u52 Z2653 52),(R Z6161 u71 71),(R u52 Z2653 52),(R u52 Z2653 52)⟩⟩,⟨⟨(R u1 Z417 1),Z3522,(R Z7127 u71 71),(R u1 Z417 1)⟩,⟨Z1168,Z5005,Z1168,Z1168⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5572,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2830,Z6598,Z2830,Z2830⟩⟩,⟨⟨Z621,Z3820,Z7315,Z621⟩,⟨(R u91 Z1378 91),Z5133,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2241,Z5748,Z2241,Z2241⟩,⟨(R u121 Z2975 121),(R Z6782 u80 80),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z784,Z4182,(R (R Z7469 u80 80) u108 108),Z784⟩,⟨Z1528,Z5285,Z1528,Z1528⟩,⟨Z2414,(R Z5970 u80 80),Z2414,Z2414⟩,⟨Z3201,Z6906,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3339,(R Z7048 u71 71),(R u65 Z130 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4646,Z7726,(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1788,Z5426,Z1788,Z1788⟩,⟨(R u52 Z2670 52),Z6274,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨Z484,Z3613,(R Z7164 u71 71),Z484⟩,⟨(R u8 Z1215 8),Z5026,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u121 Z2096 121),Z5629,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u52 Z2860 52),Z6715,(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨Z675,Z3868,Z7352,Z675⟩,⟨(R u27 Z1396 27),Z5175,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2311 101),Z5780,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3052,Z6805,Z3052,Z3052⟩⟩,⟨⟨(R u65 Z866 65),Z4246,(R Z7505 u108 108),(R u65 Z866 65)⟩,⟨Z1544,Z5308,Z1544,Z1544⟩,⟨Z2442,(R Z6031 u71 71),Z2442,Z2442⟩,⟨Z3239,Z6929,Z3239,Z3239⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3271,Z6971,(R u1 Z9 1)⟩,⟨Z925,Z4354,Z7564,Z925⟩,⟨(R u91 Z1590 91),Z5349,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2541,Z6093,Z2541,Z2541⟩⟩,⟨⟨Z247,Z3403,(R (R Z7076 u71 71) u80 80),Z247⟩,⟨Z1112,Z4914,Z7835,Z1112⟩,⟨(R u37 Z1874 37),Z5487,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨Z2758,(R Z6346 u80 80),Z2758,Z2758⟩⟩,⟨⟨(R u91 Z544 91),Z3726,Z7212,(R u91 Z544 91)⟩,⟨(R Z1253 u72 72),Z5057,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2175,Z5698,Z2175,Z2175⟩,⟨(R Z2907 u116 116),(R Z6742 u71 71),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z705,Z4066,(R (R Z7404 u80 80) u108 108),Z705⟩,⟨Z1476,Z5223,Z1476,Z1476⟩,⟨Z2359,Z5839,Z2359,Z2359⟩,⟨(R u121 Z3144 121),(R Z6864 u108 108),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3295,Z7003,(R u65 Z31 65)⟩,⟨(R u91 Z973 91),Z4490,(R Z7670 u108 108),(R u91 Z973 91)⟩,⟨Z1631,Z5375,Z1631,Z1631⟩,⟨Z2632,(R Z6134 u71 71),Z2632,Z2632⟩⟩,⟨⟨(R u8 Z361 8),Z3488,(R (R Z7111 u71 71) u108 108),(R u8 Z361 8)⟩,⟨(R Z1144 u85 85),Z4944,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z1913 37),Z5530,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R Z2800 u102 102),Z6486,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z587,Z3757,(R Z7293 u80 80),Z587⟩,⟨Z1345,Z5084,Z1345,Z1345⟩,⟨Z2229,Z5732,Z2229,Z2229⟩,⟨(R u121 Z2944 121),Z6763,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z734,Z4130,(R Z7438 u80 80),Z734⟩,⟨Z1509,Z5255,Z1509,Z1509⟩,⟨Z2389,Z5868,Z2389,Z2389⟩,⟨Z3184,(R Z6889 u71 71),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3311,Z7030,(R u98 (R u65 Z70 65) 98)⟩,⟨Z1026,Z4570,Z7704,Z1026⟩,⟨(R u98 Z1753 98),Z5404,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u52 Z2657 52),(R Z6168 u71 71),(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R u65 Z441 65),Z3563,(R Z7142 u71 71),(R u65 Z441 65)⟩,⟨(R Z1196 u85 85),Z5013,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u104 Z2042 104),Z5579,(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨Z2834,Z6654,Z2834,Z2834⟩⟩,⟨⟨(R Z642 u5 5),Z3825,Z7334,(R Z642 u5 5)⟩,⟨(R u91 Z1382 91),Z5149,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2245,Z5752,Z2245,Z2245⟩,⟨(R u121 Z2979 121),(R Z6788 u80 80),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u8 Z788 8),Z4198,(R Z7474 u80 80),(R u8 Z788 8)⟩,⟨Z1532,Z5289,Z1532,Z1532⟩,⟨Z2427,Z5981,Z2427,Z2427⟩,⟨Z3205,Z6912,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3353,(R (R Z7053 u71 71) u80 80),(R u8 Z158 8)⟩,⟨Z1095,Z4670,(R Z7776 u108 108),Z1095⟩,⟨Z1801,Z5430,Z1801,Z1801⟩,⟨Z2700,(R Z6306 u80 80),Z2700,Z2700⟩⟩,⟨⟨Z492,Z3617,(R Z7171 u71 71),Z492⟩,⟨Z1223,Z5033,Z1223,Z1223⟩,⟨(R Z2112 u97 97),Z5637,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u52 Z2866 52),Z6720,(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨Z679,Z3879,Z7367,Z679⟩,⟨(R u27 Z1401 27),Z5181,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2320 101),Z5786,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3075,Z6823,Z3075,Z3075⟩⟩,⟨⟨Z896,Z4266,(R Z7515 u108 108),Z896⟩,⟨Z1548,Z5321,Z1548,Z1548⟩,⟨Z2451,(R Z6042 u80 80),Z2451,Z2451⟩,⟨Z3246,(R Z6935 u80 80),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3276,Z6977,(R u1 Z16 1)⟩,⟨Z931,Z4374,Z7637,Z931⟩,⟨(R u91 Z1597 91),Z5359,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u98 Z2577 98),(R Z6106 u71 71),(R u98 Z2577 98),(R u98 Z2577 98)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3417,(R (R Z7081 u71 71) u80 80),(R (R Z295 u72 72) u102 102)⟩,⟨Z1132,Z4923,Z7842,Z1132⟩,⟨(R u37 Z1880 37),Z5496,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2775,Z6382,Z2775,Z2775⟩⟩,⟨⟨(R u91 Z555 91),Z3732,Z7233,(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5066,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2207,Z5703,Z2207,Z2207⟩,⟨(R u121 Z2932 121),(R Z6747 u71 71),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z715,Z4082,(R Z7409 u80 80),Z715⟩,⟨(R Z1494 u85 85),Z5238,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2368,Z5847,Z2368,Z2368⟩,⟨Z3158,Z6869,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3299,Z7008,(R u1 Z38 1)⟩,⟨(R u91 Z982 91),Z4510,Z7675,(R u91 Z982 91)⟩,⟨Z1643,Z5379,Z1643,Z1643⟩,⟨(R Z2644 u116 116),(R Z6146 u71 71),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R u8 Z370 8),Z3495,(R Z7116 u71 71),(R u8 Z370 8)⟩,⟨(R u21 Z1151 21),Z4959,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1969 37),Z5537,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2805 u102 102),Z6512,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z605,Z3799,(R (R Z7300 u80 80) u108 108),Z605⟩,⟨Z1353,Z5099,Z1353,Z1353⟩,⟨Z2233,Z5739,Z2233,Z2233⟩,⟨(R u57 Z2949 57),Z6768,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z771 u71 71) u80 80),Z4150,(R Z7443 u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨Z1516,Z5263,Z1516,Z1516⟩,⟨Z2402,Z5872,Z2402,Z2402⟩,⟨Z3192,(R Z6895 u71 71),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3315,(R Z7037 u71 71),(R u1 Z92 1)⟩,⟨Z1036,Z4598,(R Z7716 u108 108),Z1036⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z5409,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R u52 Z2661 52),Z6225,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨Z459,Z3572,(R (R Z7153 u71 71) u108 108),Z459⟩,⟨(R (R Z1200 u71 71) u85 85),Z5017,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u104 (R Z2058 u102 102) 104),Z5591,(R u104 (R Z2058 u102 102) 104),(R u104 (R Z2058 u102 102) 104)⟩,⟨Z2840,Z6682,Z2840,Z2840⟩⟩,⟨⟨Z666,Z3835,Z7341,Z666⟩,⟨(R u91 Z1387 91),Z5159,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2276,Z5765,Z2276,Z2276⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6794,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z793,Z4214,(R Z7480 u80 80),Z793⟩,⟨Z1536,Z5295,Z1536,Z1536⟩,⟨Z2432,Z5986,Z2432,Z2432⟩,⟨Z3209,(R Z6917 u80 80),Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z175,Z3373,(R Z7059 u71 71),Z175⟩,⟨(R u21 Z1099 21),Z4690,Z7788,(R u21 Z1099 21)⟩,⟨(R Z1815 u97 97),Z5441,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z6324 u80 80) u108 108),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z499,Z3644,(R Z7188 u80 80),Z499⟩,⟨Z1232,Z5039,Z1232,Z1232⟩,⟨Z2129,Z5649,Z2129,Z2129⟩,⟨(R u52 Z2877 52),Z6726,(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨Z683,Z3883,(R Z7381 u108 108),Z683⟩,⟨(R u91 Z1422 91),Z5187,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2341,Z5793,Z2341,Z2341⟩,⟨(R (R Z3102 u108 108) u116 116),Z6828,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z906,Z4298,Z7520,Z906⟩,⟨Z1552,Z5326,Z1552,Z1552⟩,⟨Z2464,Z6056,Z2464,Z2464⟩,⟨Z3258,(R Z6941 u80 80),Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3282,Z6983,(R u65 Z20 65)⟩,⟨Z935,Z4398,Z7642,Z935⟩,⟨Z1620,Z5366,Z1620,Z1620⟩,⟨(R u98 Z2587 98),(R Z6114 u71 71),(R u98 Z2587 98),(R u98 Z2587 98)⟩⟩,⟨⟨(R u8 Z306 8),Z3434,(R (R Z7088 u71 71) u108 108),(R u8 Z306 8)⟩,⟨Z1136,Z4928,Z1136,Z1136⟩,⟨(R u37 (R Z1888 u5 5) 37),Z5503,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨Z2779,Z6398,Z2779,Z2779⟩⟩,⟨⟨Z565,Z3746,Z7243,Z565⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5073,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2220 u108 108),Z5709,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2936 121),Z6752,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z719 u80 80),Z4102,(R (R Z7427 u80 80) u108 108),(R Z719 u80 80)⟩,⟨Z1500,Z5243,Z1500,Z1500⟩,⟨(R Z2377 u102 102),Z5854,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3172,Z6875,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3303,(R Z7020 u108 108),(R u65 Z62 65)⟩,⟨(R u52 Z1002 52),Z4526,Z7681,(R u52 Z1002 52)⟩,⟨Z1654,Z5383,Z1654,Z1654⟩,⟨(R u52 Z2649 52),(R Z6157 u71 71),(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R (R u8 Z379 8) u40 40),Z3510,(R Z7122 u71 71),(R (R u8 Z379 8) u40 40)⟩,⟨(R u21 Z1161 21),Z4987,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u37 Z1973 37),Z5545,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2815,Z6578,Z2815,Z2815⟩⟩,⟨⟨(R Z615 u108 108),Z3814,(R Z7305 u80 80),(R Z615 u108 108)⟩,⟨Z1357,Z5112,Z1357,Z1357⟩,⟨Z2237,Z5743,Z2237,Z2237⟩,⟨(R u57 Z2955 57),Z6776,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z776 u71 71),Z4166,(R Z7458 u80 80),(R Z776 u71 71)⟩,⟨Z1524,Z5270,Z1524,Z1524⟩,⟨Z2407,(R Z5958 u71 71),Z2407,Z2407⟩,⟨Z3197,(R Z6900 u71 71),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3321,(R Z7042 u71 71),(R u65 Z116 65)⟩,⟨(R Z1040 u116 116),Z4622,Z7721,(R Z1040 u116 116)⟩,⟨Z1765,Z5415,Z1765,Z1765⟩,⟨(R u52 Z2665 52),(R Z6235 u80 80),(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨Z478,Z3598,(R Z7158 u71 71),Z478⟩,⟨Z1208,Z5021,Z1208,Z1208⟩,⟨(R u104 (R (R Z2063 u72 72) u102 102) 104),Z5603,(R u104 (R (R Z2063 u72 72) u102 102) 104),(R u104 (R (R Z2063 u72 72) u102 102) 104)⟩,⟨Z2855,Z6706,Z2855,Z2855⟩⟩,⟨⟨Z671,Z3859,Z7347,Z671⟩,⟨(R u91 Z1391 91),Z5169,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2291 37),Z5774,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6800,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u8 Z797 8),Z4230,(R Z7487 u80 80),(R u8 Z797 8)⟩,⟨Z1540,Z5302,Z1540,Z1540⟩,⟨Z2436,Z6022,Z2436,Z2436⟩,⟨Z3233,Z6923,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3380,(R Z7065 u71 71),(R Z188 u72 72)⟩,⟨(R u21 Z1103 21),Z4714,(R Z7820 u108 108),(R u21 Z1103 21)⟩,⟨Z1827,Z5467,Z1827,Z1827⟩,⟨(R u101 Z2729 101),(R Z6330 u80 80),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z507,Z3651,(R (R Z7195 u80 80) u108 108),Z507⟩,⟨Z1240,Z5045,Z1240,Z1240⟩,⟨(R u98 Z2152 98),Z5669,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨Z2889,(R Z6731 u71 71),Z2889,Z2889⟩⟩,⟨⟨Z687,Z3891,Z7386,Z687⟩,⟨(R u91 Z1426 91),Z5191,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2350,Z5819,Z2350,Z2350⟩,⟨(R u57 Z3112 57),Z6834,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z911,Z4322,Z7536,Z911⟩,⟨(R u27 Z1560 27),Z5333,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2511,Z6068,Z2511,Z2511⟩,⟨Z3263,Z6947,Z3263,Z3263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3268,Z6954,(R u1 Z5 1)⟩,⟨Z920,Z4342,Z7554,Z920⟩,⟨(R u91 Z1584 91),Z5339,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2529 121),Z6082,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R Z193 u72 72),Z3394,(R (R Z7071 u71 71) u80 80),(R Z193 u72 72)⟩,⟨Z1108,Z4908,(R Z7831 u108 108),Z1108⟩,⟨(R u104 Z1851 104),Z5476,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2748 u85 85),(R Z6341 u80 80),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u27 Z518 27),Z3668,(R Z7201 u80 80),(R u27 Z518 27)⟩,⟨(R Z1250 u72 72),Z5053,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2166 u108 108),Z5695,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2900,(R Z6737 u71 71),Z2900,Z2900⟩⟩,⟨⟨Z702,Z4054,(R Z7399 u80 80),Z702⟩,⟨Z1447,Z5214,Z1447,Z1447⟩,⟨Z2355,Z5830,Z2355,Z2355⟩,⟨(R u121 Z3138 121),Z6850,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3292,Z6990,(R u65 Z26 65)⟩,⟨(R u91 Z967 91),Z4446,Z7659,(R u91 Z967 91)⟩,⟨Z1628,Z5371,Z1628,Z1628⟩,⟨(R u52 Z2600 52),(R Z6126 u71 71),(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨(R u8 Z356 8),Z3446,(R Z7094 u71 71),(R u8 Z356 8)⟩,⟨Z1141,Z4935,Z1141,Z1141⟩,⟨(R u101 Z1902 101),Z5521,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2792,Z6474,Z2792,Z2792⟩⟩,⟨⟨Z583,Z3753,(R Z7275 u108 108),Z583⟩,⟨Z1331,Z5081,Z1331,Z1331⟩,⟨Z2226,Z5725,Z2226,Z2226⟩,⟨(R u121 Z2941 121),Z6759,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z726,Z4118,(R Z7433 u80 80),Z726⟩,⟨Z1506,Z5251,Z1506,Z1506⟩,⟨Z2383,Z5863,Z2383,Z2383⟩,⟨Z3180,(R Z6885 u71 71),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3308,Z7026,(R u65 Z67 65)⟩,⟨Z1016,Z4550,Z7700,Z1016⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5400,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2654 52),(R Z6162 u71 71),(R u52 Z2654 52),(R u52 Z2654 52)⟩⟩,⟨⟨Z429,Z3524,(R (R Z7138 u71 71) u108 108),Z429⟩,⟨Z1181,Z5008,Z1181,Z1181⟩,⟨(R u101 Z1995 101),Z5574,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2831,(R Z6630 u108 108),Z2831,Z2831⟩⟩,⟨⟨Z634,Z3821,Z7317,Z634⟩,⟨(R u91 Z1379 91),Z5134,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2242,Z5749,Z2242,Z2242⟩,⟨(R u121 Z2976 121),(R Z6784 u80 80),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u8 Z785 8),Z4186,(R (R Z7471 u80 80) u108 108),(R u8 Z785 8)⟩,⟨Z1529,Z5286,Z1529,Z1529⟩,⟨Z2415,(R Z5971 u80 80),Z2415,Z2415⟩,⟨Z3202,Z6908,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3341,(R Z7050 u71 71),(R Z139 u71 71)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4650,Z7730,(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1791,Z5427,Z1791,Z1791⟩,⟨(R u52 Z2671 52),(R Z6294 u80 80),(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨Z485,Z3614,(R Z7165 u71 71),Z485⟩,⟨(R u8 Z1218 8),Z5027,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u121 Z2100 121),Z5631,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2861,(R Z6716 u80 80),Z2861,Z2861⟩⟩,⟨⟨Z676,Z3874,(R Z7363 u108 108),Z676⟩,⟨(R u27 Z1398 27),Z5177,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2313 101),Z5781,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u52 Z3066 52),Z6818,(R u52 Z3066 52),(R u52 Z3066 52)⟩⟩,⟨⟨(R Z878 u85 85),Z4250,Z7507,(R Z878 u85 85)⟩,⟨Z1545,Z5310,Z1545,Z1545⟩,⟨Z2445,(R Z6032 u71 71),Z2445,Z2445⟩,⟨Z3240,Z6930,Z3240,Z3240⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3273,Z6973,(R u1 Z10 1)⟩,⟨Z927,Z4358,Z7565,Z927⟩,⟨(R u91 Z1591 91),Z5350,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2554 52),Z6094,(R u52 Z2554 52),(R u52 Z2554 52)⟩⟩,⟨⟨(R u8 Z261 8),Z3412,(R (R Z7077 u71 71) u80 80),(R u8 Z261 8)⟩,⟨Z1113,Z4917,Z7836,Z1113⟩,⟨(R u37 Z1875 37),Z5491,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2768,Z6354,Z2768,Z2768⟩⟩,⟨⟨(R u91 Z546 91),Z3727,Z7227,(R u91 Z546 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5060,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2177,Z5699,Z2177,Z2177⟩,⟨(R u57 Z2929 57),(R Z6743 u71 71),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z706,Z4074,(R Z7405 u80 80),Z706⟩,⟨Z1477,Z5225,Z1477,Z1477⟩,⟨Z2361,Z5843,Z2361,Z2361⟩,⟨(R u121 Z3149 121),(R Z6866 u108 108),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3296,Z7004,(R (R u65 Z34 65) u97 97)⟩,⟨(R u91 Z977 91),Z4498,(R Z7671 u108 108),(R u91 Z977 91)⟩,⟨Z1632,Z5376,Z1632,Z1632⟩,⟨Z2639,(R Z6136 u71 71),Z2639,Z2639⟩⟩,⟨⟨(R u8 Z364 8),Z3489,(R Z7112 u71 71),(R u8 Z364 8)⟩,⟨(R Z1145 u85 85),Z4945,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1914 37),Z5531,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R Z2802 u102 102),Z6490,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z588,Z3764,(R Z7295 u80 80),Z588⟩,⟨Z1350,Z5085,Z1350,Z1350⟩,⟨Z2230,Z5735,Z2230,Z2230⟩,⟨(R u121 Z2945 121),(R Z6764 u80 80),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z735,Z4134,(R Z7439 u80 80),Z735⟩,⟨Z1510,Z5256,Z1510,Z1510⟩,⟨Z2392,Z5869,Z2392,Z2392⟩,⟨Z3186,(R Z6890 u71 71),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3312,Z7034,(R u98 (R u65 Z71 65) 98)⟩,⟨Z1027,Z4574,(R Z7712 u108 108),Z1027⟩,⟨(R u98 Z1754 98),Z5405,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u52 Z2658 52),Z6170,(R u52 Z2658 52),(R u52 Z2658 52)⟩⟩,⟨⟨(R u65 Z443 65),Z3564,(R Z7143 u71 71),(R u65 Z443 65)⟩,⟨(R (R Z1197 u71 71) u85 85),Z5014,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u104 Z2043 104),Z5580,(R u104 Z2043 104),(R u104 Z2043 104)⟩,⟨Z2836,Z6665,Z2836,Z2836⟩⟩,⟨⟨(R Z643 u5 5),Z3827,(R Z7336 u108 108),(R Z643 u5 5)⟩,⟨(R u91 Z1383 91),Z5150,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2247,Z5761,Z2247,Z2247⟩,⟨(R u121 Z2980 121),(R Z6790 u80 80),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z789,Z4202,(R Z7476 u80 80),Z789⟩,⟨Z1533,Z5291,Z1533,Z1533⟩,⟨Z2429,Z5982,Z2429,Z2429⟩,⟨Z3206,Z6914,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3357,(R Z7054 u71 71),(R u8 Z159 8)⟩,⟨(R u21 Z1096 21),Z4678,Z7782,(R u21 Z1096 21)⟩,⟨(R Z1812 u97 97),Z5431,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u37 Z2703 37),(R Z6308 u80 80),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z496,Z3619,(R Z7172 u71 71),Z496⟩,⟨Z1228,Z5036,Z1228,Z1228⟩,⟨Z2117,Z5645,Z2117,Z2117⟩,⟨(R u52 Z2870 52),Z6722,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z680,Z3880,(R Z7377 u108 108),Z680⟩,⟨(R u27 Z1402 27),Z5183,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2322 101),Z5789,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R (R Z3099 u108 108) u116 116),Z6824,(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨Z898,Z4275,Z7516,Z898⟩,⟨Z1549,Z5322,Z1549,Z1549⟩,⟨Z2454,(R Z6044 u80 80),Z2454,Z2454⟩,⟨Z3247,(R Z6937 u80 80),Z3247,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3277,Z6979,(R u1 Z17 1)⟩,⟨Z932,Z4378,Z7638,Z932⟩,⟨(R u91 Z1598 91),Z5360,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u98 Z2584 98),(R Z6108 u71 71),(R u98 Z2584 98),(R u98 Z2584 98)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3418,(R Z7083 u71 71),(R (R Z296 u72 72) u102 102)⟩,⟨Z1133,Z4924,Z7846,Z1133⟩,⟨(R u37 Z1882 37),Z5499,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2776,Z6390,Z2776,Z2776⟩⟩,⟨⟨(R u91 Z557 91),Z3742,Z7237,(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5067,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2214,Z5704,Z2214,Z2214⟩,⟨(R u121 Z2933 121),Z6748,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z716,Z4090,(R Z7410 u80 80),Z716⟩,⟨(R Z1495 u85 85),Z5239,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2371,Z5850,Z2371,Z2371⟩,⟨Z3161,Z6871,Z3161,Z3161⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3300,(R Z7016 u108 108),(R u1 Z40 1)⟩,⟨Z985,Z4514,Z7676,Z985⟩,⟨Z1647,Z5380,Z1647,Z1647⟩,⟨(R Z2645 u116 116),(R Z6148 u71 71),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R (R u8 Z376 8) u40 40),Z3496,(R Z7117 u71 71),(R (R u8 Z376 8) u40 40)⟩,⟨(R u21 Z1152 21),Z4962,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1970 37),Z5539,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2806,Z6525,Z2806,Z2806⟩⟩,⟨⟨(R Z612 u80 80),Z3810,(R Z7301 u80 80),(R Z612 u80 80)⟩,⟨Z1354,Z5100,Z1354,Z1354⟩,⟨Z2234,Z5740,Z2234,Z2234⟩,⟨(R u57 Z2950 57),(R Z6772 u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z772 u71 71) u80 80),Z4154,(R (R Z7454 u80 80) u108 108),(R (R Z772 u71 71) u80 80)⟩,⟨Z1519,Z5265,Z1519,Z1519⟩,⟨Z2403,Z5954,Z2403,Z2403⟩,⟨Z3193,(R Z6896 u71 71),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3316,(R (R Z7038 u71 71) u80 80),(R u1 Z99 1)⟩,⟨(R Z1037 u116 116),Z4602,(R Z7717 u108 108),(R Z1037 u116 116)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z5412,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R u52 Z2662 52),Z6230,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨Z462,Z3574,(R (R Z7155 u71 71) u108 108),Z462⟩,⟨Z1201,Z5018,Z1201,Z1201⟩,⟨(R u104 (R (R Z2059 u72 72) u102 102) 104),Z5594,(R u104 (R (R Z2059 u72 72) u102 102) 104),(R u104 (R (R Z2059 u72 72) u102 102) 104)⟩,⟨Z2841,Z6701,Z2841,Z2841⟩⟩,⟨⟨Z668,Z3837,Z7342,Z668⟩,⟨(R u91 Z1388 91),Z5160,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2278 37),Z5769,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6795,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u8 Z794 8),Z4218,(R Z7481 u80 80),(R u8 Z794 8)⟩,⟨Z1537,Z5296,Z1537,Z1537⟩,⟨Z2433,(R Z6002 u108 108),Z2433,Z2433⟩,⟨Z3210,Z6918,Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z176,Z3375,(R (R Z7061 u71 71) u108 108),Z176⟩,⟨(R u21 Z1100 21),Z4694,Z7794,(R u21 Z1100 21)⟩,⟨(R Z1817 u97 97),Z5443,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6325 u80 80),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z501,Z3645,(R Z7190 u80 80),Z501⟩,⟨Z1234,Z5040,Z1234,Z1234⟩,⟨Z2130,Z5651,Z2130,Z2130⟩,⟨(R Z2883 u40 40),Z6728,(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨Z684,Z3886,(R Z7382 u108 108),Z684⟩,⟨(R u91 Z1423 91),Z5188,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2342,Z5799,Z2342,Z2342⟩,⟨(R (R Z3103 u108 108) u116 116),Z6830,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨Z907,Z4302,Z7521,Z907⟩,⟨(R u27 Z1554 27),Z5327,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u104 Z2469 104),Z6058,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3259,(R Z6943 u80 80),Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3283,(R Z6985 u108 108),(R u65 Z21 65)⟩,⟨(R u27 Z941 27),Z4410,(R Z7653 u108 108),(R u27 Z941 27)⟩,⟨Z1621,Z5367,Z1621,Z1621⟩,⟨(R Z2589 u116 116),(R Z6121 u71 71),(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨(R u8 Z308 8),Z3436,(R Z7089 u71 71),(R u8 Z308 8)⟩,⟨Z1137,Z4929,Z1137,Z1137⟩,⟨(R u101 Z1895 101),Z5506,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2780,Z6450,Z2780,Z2780⟩⟩,⟨⟨Z574,Z3747,Z7247,Z574⟩,⟨Z1307,Z5074,Z1307,Z1307⟩,⟨(R Z2221 u108 108),Z5710,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2937 121),Z6753,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z720 u80 80),Z4106,(R Z7428 u80 80),(R Z720 u80 80)⟩,⟨Z1501,Z5244,Z1501,Z1501⟩,⟨(R Z2379 u102 102),Z5857,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3173,Z6876,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3304,(R Z7021 u108 108),(R u65 Z63 65)⟩,⟨(R u52 Z1004 52),Z4530,Z7685,(R u52 Z1004 52)⟩,⟨(R Z1655 u80 80),Z5387,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u52 Z2650 52),(R Z6158 u71 71),(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨Z406,Z3517,(R Z7123 u71 71),Z406⟩,⟨(R u21 Z1163 21),Z4991,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u37 Z1974 37),Z5546,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2817,Z6589,Z2817,Z2817⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z3816,(R Z7306 u80 80),(R (R Z616 u80 80) u108 108)⟩,⟨Z1358,Z5117,Z1358,Z1358⟩,⟨Z2238,Z5744,Z2238,Z2238⟩,⟨(R u57 Z2956 57),Z6778,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u8 Z779 8),Z4170,(R Z7459 u80 80),(R u8 Z779 8)⟩,⟨Z1525,Z5272,Z1525,Z1525⟩,⟨Z2409,(R Z5959 u71 71),Z2409,Z2409⟩,⟨Z3198,Z6901,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3325,(R Z7044 u71 71),(R u65 Z117 65)⟩,⟨(R Z1041 u116 116),Z4626,Z7722,(R Z1041 u116 116)⟩,⟨Z1773,Z5417,Z1773,Z1773⟩,⟨(R u52 Z2666 52),(R Z6236 u80 80),(R u52 Z2666 52),(R u52 Z2666 52)⟩⟩,⟨⟨Z480,Z3601,(R Z7160 u71 71),Z480⟩,⟨(R u8 Z1209 8),Z5022,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2064,Z5604,Z2064,Z2064⟩,⟨Z2856,Z6710,Z2856,Z2856⟩⟩,⟨⟨Z672,Z3860,Z7348,Z672⟩,⟨(R u91 Z1392 91),Z5171,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2304 101),Z5775,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6801,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z830,Z4234,(R Z7488 u80 80),Z830⟩,⟨Z1541,Z5303,Z1541,Z1541⟩,⟨Z2438,Z6026,Z2438,Z2438⟩,⟨Z3234,(R Z6925 u108 108),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3382,(R Z7066 u71 71),(R Z189 u72 72)⟩,⟨(R u21 Z1104 21),Z4722,(R Z7821 u108 108),(R u21 Z1104 21)⟩,⟨(R u52 Z1828 52),Z5468,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u101 Z2732 101),(R Z6332 u80 80),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z509,Z3661,(R Z7196 u80 80),Z509⟩,⟨Z1242,Z5046,Z1242,Z1242⟩,⟨(R u98 Z2160 98),Z5684,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u104 Z2893 104),(R Z6732 u71 71),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨Z688,Z3903,Z7387,Z688⟩,⟨(R u91 Z1427 91),Z5192,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2351,Z5820,Z2351,Z2351⟩,⟨(R u57 Z3118 57),Z6836,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z913,Z4326,(R Z7546 u108 108),Z913⟩,⟨(R u27 Z1564 27),Z5334,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2516 121),(R Z6073 u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3264,Z6948,Z3264,Z3264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3269,Z6956,(R u1 Z6 1)⟩,⟨Z922,Z4346,Z7556,Z922⟩,⟨(R u91 Z1585 91),Z5340,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2532 121),Z6084,(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3395,(R (R Z7073 u71 71) u80 80),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1110,Z4911,(R Z7832 u108 108),Z1110⟩,⟨(R u104 (R u98 Z1857 98) 104),Z5478,(R u104 (R u98 Z1857 98) 104),(R u104 (R u98 Z1857 98) 104)⟩,⟨Z2753,(R Z6342 u80 80),Z2753,Z2753⟩⟩,⟨⟨(R u27 Z522 27),Z3670,Z7204,(R u27 Z522 27)⟩,⟨(R Z1251 u72 72),Z5054,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2170,Z5696,Z2170,Z2170⟩,⟨(R u104 Z2901 104),(R Z6739 u71 71),(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨Z703,Z4058,(R Z7400 u80 80),Z703⟩,⟨(R u21 Z1455 21),Z5215,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2356,Z5832,Z2356,Z2356⟩,⟨(R u121 Z3142 121),Z6853,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3293,Z6991,(R u65 Z28 65)⟩,⟨(R u91 Z970 91),Z4470,(R Z7667 u108 108),(R u91 Z970 91)⟩,⟨Z1629,Z5372,Z1629,Z1629⟩,⟨(R u52 Z2601 52),(R Z6128 u71 71),(R u52 Z2601 52),(R u52 Z2601 52)⟩⟩,⟨⟨(R u8 Z358 8),Z3447,(R Z7107 u71 71),(R u8 Z358 8)⟩,⟨(R Z1142 u85 85),Z4939,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1903 101),Z5525,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2794,Z6482,Z2794,Z2794⟩⟩,⟨⟨Z585,Z3754,(R Z7276 u108 108),Z585⟩,⟨Z1332,Z5082,Z1332,Z1332⟩,⟨Z2227,Z5729,Z2227,Z2227⟩,⟨(R u121 Z2942 121),Z6761,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z728,Z4122,(R Z7435 u80 80),Z728⟩,⟨Z1507,Z5252,Z1507,Z1507⟩,⟨Z2385,Z5865,Z2385,Z2385⟩,⟨Z3181,(R (R Z6886 u71 71) u80 80),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3309,Z7028,(R u98 (R u65 Z68 65) 98)⟩,⟨Z1018,Z4558,Z7702,Z1018⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5401,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u52 Z2655 52),(R Z6164 u71 71),(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R u65 Z434 65),Z3525,(R Z7139 u71 71),(R u65 Z434 65)⟩,⟨Z1183,Z5009,Z1183,Z1183⟩,⟨(R u101 Z1996 101),Z5577,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2832,(R Z6642 u108 108),Z2832,Z2832⟩⟩,⟨⟨(R Z639 u5 5),Z3823,Z7319,(R Z639 u5 5)⟩,⟨(R u91 Z1380 91),Z5135,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2243,Z5750,Z2243,Z2243⟩,⟨(R u121 Z2977 121),(R (R Z6786 u80 80) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u8 Z786 8),Z4190,(R (R Z7472 u80 80) u108 108),(R u8 Z786 8)⟩,⟨Z1530,Z5287,Z1530,Z1530⟩,⟨Z2416,(R Z5972 u80 80),Z2416,Z2416⟩,⟨Z3203,(R Z6910 u108 108),Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z141,Z3351,(R Z7051 u71 71),Z141⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4662,Z7731,(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1799,Z5428,Z1799,Z1799⟩,⟨(R u52 Z2672 52),(R Z6302 u80 80),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z486,Z3615,(R Z7166 u71 71),Z486⟩,⟨(R u8 Z1220 8),Z5029,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u121 Z2102 121),Z5634,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2863,Z6717,Z2863,Z2863⟩⟩,⟨⟨Z677,Z3875,Z7364,Z677⟩,⟨(R u27 Z1399 27),Z5179,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2316 101),Z5783,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u52 Z3069 52),Z6820,(R u52 Z3069 52),(R u52 Z3069 52)⟩⟩,⟨⟨Z883,Z4254,Z7509,Z883⟩,⟨Z1546,Z5313,Z1546,Z1546⟩,⟨Z2447,Z6034,Z2447,Z2447⟩,⟨Z3241,(R Z6932 u80 80),Z3241,Z3241⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3274,(R Z6975 u108 108),(R u1 Z11 1)⟩,⟨Z929,Z4362,Z7634,Z929⟩,⟨(R u91 Z1592 91),Z5353,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u98 Z2573 98),Z6098,(R u98 Z2573 98),(R u98 Z2573 98)⟩⟩,⟨⟨(R Z272 u5 5),Z3413,(R (R Z7079 u71 71) u80 80),(R Z272 u5 5)⟩,⟨Z1114,Z4918,Z7840,Z1114⟩,⟨(R u37 Z1876 37),Z5493,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2770,Z6366,Z2770,Z2770⟩⟩,⟨⟨(R u91 Z548 91),Z3729,Z7229,(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5061,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2179,Z5700,Z2179,Z2179⟩,⟨(R u121 Z2930 121),(R Z6745 u71 71),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z707,Z4075,(R Z7406 u80 80),Z707⟩,⟨Z1483,Z5230,Z1483,Z1483⟩,⟨Z2362,Z5844,Z2362,Z2362⟩,⟨(R u121 Z3150 121),(R Z6867 u108 108),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3297,Z7006,(R u1 Z36 1)⟩,⟨(R u91 Z979 91),Z4502,(R Z7672 u108 108),(R u91 Z979 91)⟩,⟨Z1634,Z5377,Z1634,Z1634⟩,⟨(R Z2641 u116 116),(R (R Z6142 u71 71) u108 108),(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨(R u8 Z365 8),Z3491,(R Z7113 u71 71),(R u8 Z365 8)⟩,⟨(R Z1146 u85 85),Z4948,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1915 37),Z5532,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R Z2803 u102 102),Z6492,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z591,Z3765,(R Z7296 u80 80),Z591⟩,⟨Z1351,Z5086,Z1351,Z1351⟩,⟨Z2231,Z5736,Z2231,Z2231⟩,⟨Z2946,Z6765,Z2946,Z2946⟩⟩,⟨⟨Z739,Z4142,(R Z7441 u80 80),Z739⟩,⟨Z1513,Z5257,Z1513,Z1513⟩,⟨Z2398,Z5870,Z2398,Z2398⟩,⟨Z3187,(R Z6892 u71 71),Z3187,Z3187⟩⟩⟩,⟨⟨⟨Z88,Z3313,Z7035,Z88⟩,⟨Z1029,Z4575,(R Z7713 u108 108),Z1029⟩,⟨(R u98 Z1758 98),Z5406,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u52 Z2659 52),(R Z6174 u80 80),(R u52 Z2659 52),(R u52 Z2659 52)⟩⟩,⟨⟨(R u65 Z450 65),Z3566,(R Z7144 u71 71),(R u65 Z450 65)⟩,⟨(R (R Z1198 u71 71) u85 85),Z5015,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u104 Z2045 104),Z5581,(R u104 Z2045 104),(R u104 Z2045 104)⟩,⟨Z2837,Z6666,Z2837,Z2837⟩⟩,⟨⟨(R Z644 u5 5),Z3830,Z7337,(R Z644 u5 5)⟩,⟨(R u91 Z1384 91),Z5152,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2248,Z5763,Z2248,Z2248⟩,⟨(R u121 Z2981 121),(R Z6791 u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u8 Z791 8),Z4206,(R Z7477 u80 80),(R u8 Z791 8)⟩,⟨Z1534,Z5292,Z1534,Z1534⟩,⟨Z2430,Z5983,Z2430,Z2430⟩,⟨Z3207,Z6915,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3359,(R Z7056 u71 71),(R u8 Z160 8)⟩,⟨(R u21 Z1097 21),Z4682,Z7784,(R u21 Z1097 21)⟩,⟨(R Z1813 u97 97),Z5432,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u37 Z2706 37),(R Z6314 u80 80),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z497,Z3620,(R Z7173 u80 80),Z497⟩,⟨Z1229,Z5037,Z1229,Z1229⟩,⟨Z2118,Z5647,Z2118,Z2118⟩,⟨(R u52 Z2872 52),(R Z6724 u108 108),(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨Z681,Z3881,(R Z7378 u108 108),Z681⟩,⟨(R u27 Z1404 27),Z5184,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2325,Z5791,Z2325,Z2325⟩,⟨(R Z3100 u116 116),Z6826,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z901,Z4290,Z7517,Z901⟩,⟨Z1550,Z5323,Z1550,Z1550⟩,⟨(R Z2459 u40 40),Z6046,(R Z2459 u40 40),(R Z2459 u40 40)⟩,⟨Z3251,(R (R Z6939 u80 80) u108 108),Z3251,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3279,Z6980,(R (R u1 Z18 1) u5 5)⟩,⟨Z933,Z4390,Z7640,Z933⟩,⟨Z1606,Z5361,Z1606,Z1606⟩,⟨Z2585,(R (R Z6110 u71 71) u80 80),Z2585,Z2585⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3420,(R Z7084 u71 71),(R (R Z297 u72 72) u102 102)⟩,⟨Z1134,Z4926,Z7852,Z1134⟩,⟨(R u37 Z1883 37),Z5500,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2777,Z6393,Z2777,Z2777⟩⟩,⟨⟨(R u91 Z558 91),Z3743,(R Z7241 u108 108),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5070,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2217 u108 108),Z5705,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2934 121),(R Z6749 u80 80),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z717,Z4094,(R Z7423 u80 80),Z717⟩,⟨(R Z1498 u85 85),Z5240,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2374,Z5851,Z2374,Z2374⟩,⟨Z3168,Z6872,Z3168,Z3168⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3301,(R Z7017 u108 108),(R u1 Z41 1)⟩,⟨Z989,Z4518,Z7677,Z989⟩,⟨Z1650,Z5381,Z1650,Z1650⟩,⟨Z2646,(R Z6150 u71 71),Z2646,Z2646⟩⟩,⟨⟨(R (R u8 Z377 8) u40 40),Z3506,(R Z7119 u71 71),(R (R u8 Z377 8) u40 40)⟩,⟨Z1158,Z4963,Z1158,Z1158⟩,⟨(R u37 Z1971 37),Z5540,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2808,Z6526,Z2808,Z2808⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z3811,(R Z7302 u80 80),(R (R Z613 u80 80) u108 108)⟩,⟨Z1355,Z5104,Z1355,Z1355⟩,⟨Z2235,Z5741,Z2235,Z2235⟩,⟨(R u57 Z2952 57),Z6773,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z774 u71 71) u80 80),Z4158,(R Z7455 u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨Z1520,Z5266,Z1520,Z1520⟩,⟨Z2404,Z5956,Z2404,Z2404⟩,⟨Z3194,(R Z6898 u71 71),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3317,(R Z7039 u71 71),(R u1 Z100 1)⟩,⟨(R Z1038 u116 116),Z4614,Z7718,(R Z1038 u116 116)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5413,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u52 Z2663 52),(R Z6233 u80 80),(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨Z471,Z3575,(R (R Z7156 u71 71) u108 108),Z471⟩,⟨(R u8 Z1204 8),Z5019,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u104 (R (R Z2060 u72 72) u102 102) 104),Z5595,(R u104 (R (R Z2060 u72 72) u102 102) 104),(R u104 (R (R Z2060 u72 72) u102 102) 104)⟩,⟨Z2853,Z6702,Z2853,Z2853⟩⟩,⟨⟨Z669,Z3839,Z7344,Z669⟩,⟨(R u91 Z1389 91),Z5162,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2284 37),Z5770,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6797,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u8 Z795 8),Z4222,(R Z7482 u80 80),(R u8 Z795 8)⟩,⟨Z1538,Z5299,Z1538,Z1538⟩,⟨Z2434,Z6018,Z2434,Z2434⟩,⟨Z3211,Z6920,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z181,Z3376,(R Z7062 u71 71),Z181⟩,⟨(R u21 Z1101 21),Z4698,Z7795,(R u21 Z1101 21)⟩,⟨Z1818,Z5452,Z1818,Z1818⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z6326 u80 80),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z504,Z3647,(R Z7191 u80 80),Z504⟩,⟨Z1236,Z5041,Z1236,Z1236⟩,⟨(R u98 Z2148 98),Z5656,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨Z2887,Z6729,Z2887,Z2887⟩⟩,⟨⟨Z685,Z3888,Z7383,Z685⟩,⟨(R u91 Z1424 91),Z5189,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2345,Z5809,Z2345,Z2345⟩,⟨Z3105,(R Z6832 u108 108),Z3105,Z3105⟩⟩,⟨⟨Z908,Z4314,(R Z7532 u108 108),Z908⟩,⟨(R u27 Z1558 27),Z5328,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u104 Z2475 104),Z6060,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3260,(R Z6944 u80 80),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3289,Z6986,(R u65 Z22 65)⟩,⟨(R u27 Z945 27),Z4414,Z7654,(R u27 Z945 27)⟩,⟨Z1622,Z5368,Z1622,Z1622⟩,⟨Z2594,(R Z6122 u71 71),Z2594,Z2594⟩⟩,⟨⟨(R Z326 u5 5),Z3441,(R Z7090 u71 71),(R Z326 u5 5)⟩,⟨Z1138,Z4930,Z1138,Z1138⟩,⟨(R u101 Z1896 101),Z5510,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2784,Z6452,Z2784,Z2784⟩⟩,⟨⟨Z576,Z3749,(R Z7258 u108 108),Z576⟩,⟨Z1324,Z5076,Z1324,Z1324⟩,⟨Z2222,Z5714,Z2222,Z2222⟩,⟨(R u121 Z2938 121),Z6755,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z721 u80 80),Z4110,(R Z7429 u80 80),(R Z721 u80 80)⟩,⟨Z1502,Z5245,Z1502,Z1502⟩,⟨(R Z2380 u102 102),Z5858,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3174,Z6881,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3305,Z7022,(R u65 Z64 65)⟩,⟨(R u52 Z1005 52),Z4538,Z7686,(R u52 Z1005 52)⟩,⟨(R Z1656 u80 80),Z5390,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u52 Z2651 52),(R Z6159 u71 71),(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R u1 Z411 1),Z3519,(R Z7125 u71 71),(R u1 Z411 1)⟩,⟨(R u21 Z1164 21),Z5000,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5548,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2827,Z6590,Z2827,Z2827⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z3817,Z7309,(R (R Z617 u80 80) u108 108)⟩,⟨(R u27 Z1365 27),Z5119,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2239,Z5745,Z2239,Z2239⟩,⟨(R u121 Z2973 121),(R Z6779 u80 80),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u8 Z782 8),Z4174,(R Z7460 u80 80),(R u8 Z782 8)⟩,⟨Z1526,Z5274,Z1526,Z1526⟩,⟨Z2411,(R Z5960 u71 71),Z2411,Z2411⟩,⟨Z3199,(R Z6902 u80 80),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3326,(R (R Z7046 u71 71) u108 108),(R u65 Z118 65)⟩,⟨(R u21 Z1044 21),Z4630,Z7724,(R u21 Z1044 21)⟩,⟨Z1786,Z5420,Z1786,Z1786⟩,⟨(R u52 Z2667 52),Z6246,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z481,Z3602,(R Z7161 u71 71),Z481⟩,⟨(R u8 Z1211 8),Z5024,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2086,Z5612,Z2086,Z2086⟩,⟨Z2857,(R Z6713 u71 71),Z2857,Z2857⟩⟩,⟨⟨Z673,Z3861,Z7350,Z673⟩,⟨(R u91 Z1393 91),Z5172,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2307 101),Z5776,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6803,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4238,Z7501,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1542,Z5306,Z1542,Z1542⟩,⟨Z2439,(R Z6029 u71 71),Z2439,Z2439⟩,⟨Z3236,Z6926,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3384,(R Z7067 u71 71),(R Z190 u72 72)⟩,⟨(R u21 Z1105 21),Z4726,(R Z7822 u108 108),(R u21 Z1105 21)⟩,⟨(R u52 Z1838 52),Z5469,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u101 Z2734 101),(R Z6338 u80 80),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z510,Z3663,(R Z7197 u80 80),Z510⟩,⟨Z1245,Z5047,Z1245,Z1245⟩,⟨(R u98 Z2161 98),Z5688,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨Z2894,(R (R Z6733 u71 71) u80 80),Z2894,Z2894⟩⟩,⟨⟨Z689,Z3935,Z7389,Z689⟩,⟨(R u91 Z1428 91),Z5195,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2352,Z5825,Z2352,Z2352⟩,⟨(R u121 Z3132 121),Z6837,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z914,Z4330,(R Z7549 u108 108),Z914⟩,⟨(R u27 Z1571 27),Z5335,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2519 121),(R Z6074 u108 108),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3265,Z6950,Z3265,Z3265⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3270,Z6958,(R u1 Z7 1)⟩,⟨Z924,Z4350,Z7558,Z924⟩,⟨(R u91 Z1586 91),Z5342,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2537 u97 97),Z6090,(R Z2537 u97 97),(R Z2537 u97 97)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3399,(R (R (R Z7075 u71 71) u80 80) u108 108),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1111,Z4913,Z7834,Z1111⟩,⟨(R u37 Z1873 37),Z5481,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2755,(R Z6344 u80 80),Z2755,Z2755⟩⟩,⟨⟨(R u91 Z541 91),Z3706,Z7209,(R u91 Z541 91)⟩,⟨(R Z1252 u72 72),Z5055,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2171,Z5697,Z2171,Z2171⟩,⟨(R u104 Z2905 104),(R (R Z6741 u71 71) u108 108),(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨Z704,Z4062,(R Z7402 u80 80),Z704⟩,⟨Z1470,Z5221,Z1470,Z1470⟩,⟨Z2358,Z5837,Z2358,Z2358⟩,⟨(R u121 Z3143 121),(R Z6863 u108 108),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3294,(R Z7002 u108 108),(R u65 Z29 65)⟩,⟨(R u91 Z971 91),Z4486,(R Z7668 u108 108),(R u91 Z971 91)⟩,⟨Z1630,Z5374,Z1630,Z1630⟩,⟨(R u52 Z2604 52),(R Z6133 u71 71),(R u52 Z2604 52),(R u52 Z2604 52)⟩⟩,⟨⟨(R u8 Z359 8),Z3449,(R Z7109 u71 71),(R u8 Z359 8)⟩,⟨(R Z1143 u85 85),Z4942,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),Z5527,(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨Z2797,Z6485,Z2797,Z2797⟩⟩,⟨⟨Z586,Z3756,(R Z7277 u108 108),Z586⟩,⟨Z1344,Z5083,Z1344,Z1344⟩,⟨Z2228,Z5731,Z2228,Z2228⟩,⟨(R u121 Z2943 121),Z6762,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z733,Z4126,(R (R Z7437 u80 80) u108 108),Z733⟩,⟨Z1508,Z5254,Z1508,Z1508⟩,⟨Z2388,Z5866,Z2388,Z2388⟩,⟨Z3182,(R Z6887 u71 71),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3310,Z7029,(R u65 Z69 65)⟩,⟨Z1021,Z4566,Z7703,Z1021⟩,⟨(R u98 Z1752 98),Z5403,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u52 Z2656 52),(R Z6166 u71 71),(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R u65 Z437 65),Z3545,(R Z7140 u71 71),(R u65 Z437 65)⟩,⟨(R (R Z1195 u71 71) u85 85),Z5010,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u101 Z1998 101),Z5578,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2833,(R Z6646 u108 108),Z2833,Z2833⟩⟩,⟨⟨(R Z640 u5 5),Z3824,Z7332,(R Z640 u5 5)⟩,⟨(R u91 Z1381 91),Z5147,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2244,Z5751,Z2244,Z2244⟩,⟨(R u121 Z2978 121),(R Z6787 u80 80),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z787,Z4194,(R (R Z7473 u80 80) u108 108),Z787⟩,⟨Z1531,Z5288,Z1531,Z1531⟩,⟨Z2418,Z5974,Z2418,Z2418⟩,⟨Z3204,Z6911,Z3204,Z3204⟩⟩⟩,⟨⟨⟨Z149,Z3352,(R Z7052 u71 71),Z149⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4666,Z7732,(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1800,Z5429,Z1800,Z1800⟩,⟨(R u52 Z2673 52),(R Z6304 u80 80),(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨Z488,Z3616,(R Z7170 u71 71),Z488⟩,⟨(R u8 Z1221 8),Z5032,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u121 Z2106 121),Z5636,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u52 Z2864 52),Z6719,(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨Z678,Z3876,Z7365,Z678⟩,⟨(R u27 Z1400 27),Z5180,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2317 101),Z5785,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u52 Z3072 52),(R Z6822 u108 108),(R u52 Z3072 52),(R u52 Z3072 52)⟩⟩,⟨⟨Z894,Z4258,Z7513,Z894⟩,⟨Z1547,Z5320,Z1547,Z1547⟩,⟨Z2448,Z6038,Z2448,Z2448⟩,⟨Z3245,(R Z6934 u80 80),Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3275,Z6976,(R u1 Z15 1)⟩,⟨Z930,Z4366,(R Z7636 u108 108),Z930⟩,⟨(R u91 Z1596 91),Z5358,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2574,(R Z6104 u71 71),Z2574,Z2574⟩⟩,⟨⟨(R Z294 u72 72),Z3415,(R (R Z7080 u71 71) u80 80),(R Z294 u72 72)⟩,⟨Z1115,Z4920,Z7841,Z1115⟩,⟨(R u37 Z1879 37),Z5494,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2774,(R Z6374 u108 108),Z2774,Z2774⟩⟩,⟨⟨(R u91 Z554 91),Z3730,(R Z7231 u108 108),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5065,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2181,Z5702,Z2181,Z2181⟩,⟨(R u121 Z2931 121),(R Z6746 u71 71),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z714,Z4078,(R Z7408 u80 80),Z714⟩,⟨Z1489,Z5236,Z1489,Z1489⟩,⟨Z2367,Z5845,Z2367,Z2367⟩,⟨Z3155,(R Z6868 u108 108),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3298,Z7007,(R u1 Z37 1)⟩,⟨(R u91 Z980 91),Z4506,Z7673,(R u91 Z980 91)⟩,⟨Z1641,Z5378,Z1641,Z1641⟩,⟨(R Z2642 u116 116),(R (R Z6144 u71 71) u108 108),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R u8 Z367 8),Z3493,(R Z7115 u71 71),(R u8 Z367 8)⟩,⟨Z1148,Z4957,Z1148,Z1148⟩,⟨Z1958,Z5536,Z1958,Z1958⟩,⟨(R Z2804 u102 102),Z6498,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z593,Z3794,(R Z7298 u80 80),Z593⟩,⟨Z1352,Z5097,Z1352,Z1352⟩,⟨Z2232,Z5738,Z2232,Z2232⟩,⟨(R u57 Z2947 57),Z6767,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z766,Z4146,(R Z7442 u80 80),Z766⟩,⟨Z1515,Z5262,Z1515,Z1515⟩,⟨Z2401,Z5871,Z2401,Z2401⟩,⟨Z3188,(R (R Z6894 u71 71) u108 108),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3314,Z7036,(R u1 Z89 1)⟩,⟨Z1032,Z4578,(R Z7715 u108 108),Z1032⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z5408,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R u52 Z2660 52),(R Z6206 u108 108),(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨Z455,Z3570,(R (R Z7152 u71 71) u108 108),Z455⟩,⟨(R Z1199 u71 71),Z5016,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u104 Z2054 104),Z5584,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨Z2839,Z6678,Z2839,Z2839⟩⟩,⟨⟨Z665,Z3833,Z7338,Z665⟩,⟨(R u91 Z1385 91),Z5154,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2249,Z5764,Z2249,Z2249⟩,⟨(R u121 Z2982 121),(R Z6792 u80 80),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u8 Z792 8),Z4210,(R Z7478 u80 80),(R u8 Z792 8)⟩,⟨Z1535,Z5294,Z1535,Z1535⟩,⟨Z2431,Z5984,Z2431,Z2431⟩,⟨Z3208,Z6916,Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z165,Z3372,(R Z7057 u71 71),Z165⟩,⟨(R u21 Z1098 21),Z4686,Z7786,(R u21 Z1098 21)⟩,⟨(R Z1814 u97 97),Z5438,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u37 Z2708 37),(R (R Z6322 u80 80) u108 108),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z498,Z3642,Z7182,Z498⟩,⟨Z1231,Z5038,Z1231,Z1231⟩,⟨Z2124,Z5648,Z2124,Z2124⟩,⟨Z2874,Z6725,Z2874,Z2874⟩⟩,⟨⟨Z682,Z3882,(R Z7380 u108 108),Z682⟩,⟨(R u91 Z1421 91),Z5185,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2329,Z5792,Z2329,Z2329⟩,⟨(R Z3101 u108 108),Z6827,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z904,Z4294,Z7519,Z904⟩,⟨Z1551,Z5324,Z1551,Z1551⟩,⟨(R u104 Z2463 104),Z6054,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3257,(R Z6940 u80 80),Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3280,Z6981,(R u65 Z19 65)⟩,⟨Z934,Z4394,Z7641,Z934⟩,⟨Z1619,Z5362,Z1619,Z1619⟩,⟨(R u98 Z2586 98),(R (R Z6112 u71 71) u80 80),(R u98 Z2586 98),(R u98 Z2586 98)⟩⟩,⟨⟨(R u8 Z305 8),Z3432,(R Z7086 u71 71),(R u8 Z305 8)⟩,⟨Z1135,Z4927,Z1135,Z1135⟩,⟨(R u37 Z1885 37),Z5501,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2778,Z6394,Z2778,Z2778⟩⟩,⟨⟨Z560,Z3745,Z7242,Z560⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5072,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2219 u108 108),Z5706,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2935 121),Z6750,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z718 u80 80),Z4098,(R Z7425 u80 80),(R Z718 u80 80)⟩,⟨(R Z1499 u85 85),Z5241,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2376 u102 102),Z5853,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3170,Z6873,Z3170,Z3170⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3302,(R Z7019 u108 108),(R u1 Z43 1)⟩,⟨Z1001,Z4522,Z7680,Z1001⟩,⟨(R Z1653 u80 80),Z5382,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u52 Z2648 52),(R Z6152 u71 71),(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨(R (R u8 Z378 8) u40 40),Z3508,(R (R Z7121 u71 71) u108 108),(R (R u8 Z378 8) u40 40)⟩,⟨(R u21 Z1160 21),Z4980,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z1972 37),Z5543,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2811,(R Z6574 u108 108),Z2811,Z2811⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z3813,(R Z7304 u80 80),(R (R Z614 u80 80) u108 108)⟩,⟨Z1356,Z5109,Z1356,Z1356⟩,⟨Z2236,Z5742,Z2236,Z2236⟩,⟨(R u57 Z2953 57),Z6774,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z775 u71 71) u80 80),Z4162,(R Z7456 u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨Z1521,Z5269,Z1521,Z1521⟩,⟨Z2406,(R Z5957 u71 71),Z2406,Z2406⟩,⟨Z3195,(R Z6899 u71 71),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3319,(R Z7041 u71 71),(R u1 Z101 1)⟩,⟨(R Z1039 u116 116),Z4618,Z7720,(R Z1039 u116 116)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z5414,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u52 Z2664 52),(R Z6234 u80 80),(R u52 Z2664 52),(R u52 Z2664 52)⟩⟩,⟨⟨Z472,Z3589,(R (R Z7157 u71 71) u108 108),Z472⟩,⟨(R u8 Z1207 8),Z5020,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u104 (R (R Z2061 u72 72) u102 102) 104),Z5601,(R u104 (R (R Z2061 u72 72) u102 102) 104),(R u104 (R (R Z2061 u72 72) u102 102) 104)⟩,⟨Z2854,Z6704,Z2854,Z2854⟩⟩,⟨⟨Z670,Z3854,(R Z7346 u108 108),Z670⟩,⟨(R u91 Z1390 91),Z5165,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2285 37),Z5771,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6799 u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z796,Z4226,(R Z7486 u80 80),Z796⟩,⟨Z1539,Z5301,Z1539,Z1539⟩,⟨Z2435,Z6021,Z2435,Z2435⟩,⟨Z3219,Z6921,Z3219,Z3219⟩⟩⟩,⟨⟨⟨Z187,Z3378,(R Z7063 u71 71),Z187⟩,⟨(R u21 Z1102 21),Z4710,(R Z7818 u108 108),(R u21 Z1102 21)⟩,⟨(R u52 Z1826 52),Z5462,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z6328 u80 80),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z506,Z3649,(R Z7193 u80 80),Z506⟩,⟨Z1238,Z5043,Z1238,Z1238⟩,⟨Z2150,Z5661,Z2150,Z2150⟩,⟨(R u104 Z2888 104),Z6730,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z686,Z3890,Z7385,Z686⟩,⟨(R u91 Z1425 91),Z5190,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2348,Z5818,Z2348,Z2348⟩,⟨(R u57 Z3106 57),Z6833,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z909,Z4318,Z7533,Z909⟩,⟨(R u27 Z1559 27),Z5330,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6066,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3262,(R Z6945 u80 80),Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3290,Z6987,(R u65 Z24 65)⟩,⟨Z959,Z4418,Z7657,Z959⟩,⟨Z1626,Z5369,Z1626,Z1626⟩,⟨(R u52 Z2595 52),(R Z6123 u71 71),(R u52 Z2595 52),(R u52 Z2595 52)⟩⟩,⟨⟨(R u8 Z354 8),Z3443,(R Z7092 u71 71),(R u8 Z354 8)⟩,⟨Z1139,Z4933,Z1139,Z1139⟩,⟨(R u101 Z1897 101),Z5516,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2786,Z6458,Z2786,Z2786⟩⟩,⟨⟨Z578,Z3750,Z7260,Z578⟩,⟨Z1329,Z5078,Z1329,Z1329⟩,⟨Z2224,Z5715,Z2224,Z2224⟩,⟨(R u121 Z2939 121),(R Z6757 u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z723 u80 80),Z4114,(R Z7431 u80 80),(R Z723 u80 80)⟩,⟨Z1503,Z5246,Z1503,Z1503⟩,⟨(R Z2381 u102 102),Z5859,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3177,Z6883,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3306,Z7024,(R u98 (R u65 Z65 65) 98)⟩,⟨(R u52 Z1008 52),Z4542,(R Z7698 u108 108),(R u52 Z1008 52)⟩,⟨(R Z1657 u80 80),Z5394,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u52 Z2652 52),(R Z6160 u71 71),(R u52 Z2652 52),(R u52 Z2652 52)⟩⟩,⟨⟨(R u1 Z415 1),Z3521,(R Z7126 u71 71),(R u1 Z415 1)⟩,⟨Z1167,Z5002,Z1167,Z1167⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5567,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2829,Z6594,Z2829,Z2829⟩⟩,⟨⟨Z618,Z3818,Z7314,Z618⟩,⟨(R u27 Z1377 27),Z5122,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2240,Z5747,Z2240,Z2240⟩,⟨(R u121 Z2974 121),(R Z6781 u80 80),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z783,Z4178,(R (R Z7468 u80 80) u108 108),Z783⟩,⟨Z1527,Z5282,Z1527,Z1527⟩,⟨Z2412,(R Z5969 u80 80),Z2412,Z2412⟩,⟨Z3200,Z6905,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3327,(R Z7047 u71 71),(R u65 Z129 65)⟩,⟨(R u21 Z1047 21),Z4638,Z7725,(R u21 Z1047 21)⟩,⟨Z1787,Z5421,Z1787,Z1787⟩,⟨(R u52 Z2668 52),Z6270,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z482,Z3604,(R Z7162 u71 71),Z482⟩,⟨(R u8 Z1213 8),Z5025,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u121 Z2093 121),Z5625,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2859,Z6714,Z2859,Z2859⟩⟩,⟨⟨Z674,Z3866,Z7351,Z674⟩,⟨(R u27 Z1395 27),Z5173,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2310 101),Z5779,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6804,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4242,Z7503,(R u65 Z859 65)⟩,⟨Z1543,Z5307,Z1543,Z1543⟩,⟨Z2441,(R Z6030 u71 71),Z2441,Z2441⟩,⟨Z3237,Z6927,Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z191,Z3388,(R (R Z7068 u71 71) u80 80),Z191⟩,⟨Z1106,Z4730,(R Z7825 u108 108),Z1106⟩,⟨(R u104 (R u98 Z1845 98) 104),Z5470,(R u104 (R u98 Z1845 98) 104),(R u104 (R u98 Z1845 98) 104)⟩,⟨(R u101 Z2738 101),(R Z6339 u80 80),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z512,Z3665,(R Z7199 u80 80),Z512⟩,⟨(R Z1248 u72 72),Z5051,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2162,Z5689,Z2162,Z2162⟩,⟨(R u104 Z2895 104),(R Z6734 u71 71),(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨Z690,Z3951,Z7395,Z690⟩,⟨(R u91 Z1429 91),Z5196,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2353,Z5828,Z2353,Z2353⟩,⟨(R u121 Z3136 121),Z6838,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z916,Z4334,(R Z7550 u108 108),Z916⟩,⟨(R u27 Z1572 27),Z5337,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2523 121),(R Z6075 u108 108),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3266,(R Z6952 u108 108),Z3266,Z3266⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37215 ok37215)
