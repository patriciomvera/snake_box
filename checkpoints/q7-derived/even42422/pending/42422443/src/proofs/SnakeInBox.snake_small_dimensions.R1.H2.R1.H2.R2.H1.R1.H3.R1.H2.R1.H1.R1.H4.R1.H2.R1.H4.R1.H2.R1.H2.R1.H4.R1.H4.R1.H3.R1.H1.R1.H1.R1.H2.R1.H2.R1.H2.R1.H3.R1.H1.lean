import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s27752 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3358995) (lf 57349) (lf 57349)) (node (lf 8117414155484147122316) (lf 6641602569237720039448) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953526441) (lf 7674638245168773726220) (lf 12953526441) (lf 12953526441)) (node (lf 53332555735073) (lf 120958090969136) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 92919001391241) (lf 3375433) (lf 92919001391241) (lf 92919001391241)) (node (lf 1351717) (lf 9298167905236374257692) (lf 1351717) (lf 1351717)) (node (lf 8523341883) (lf 107761669537806) (lf 8523341883) (lf 8523341883)) (lf 131956832239784)) (node (node (lf 5570207763) (lf 3375485) (lf 5570207763) (lf 5570207763)) (node (lf 6789194545579406164104) (lf 8264979110216524578862) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 876635) (lf 90170288537626) (lf 876635) (lf 876635)) (lf 1974511)) (node (node (lf 12416458905) (lf 85771571232796) (lf 12416458905) (lf 12416458905)) (node (lf 11216124835161333678120) (lf 103363220307976) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 12544308438262509879316) (lf 114360215797796) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16980599005))) (node (node (node (lf 1335435) (lf 3277083) (lf 1335435) (lf 1335435)) (node (lf 855771900802187414) (lf 756690507358601244) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 35738222026805) (lf 8707854071681992327180) (lf 35738222026805) (lf 35738222026805)) (node (lf 15504023779) (lf 130855037943876) (lf 15504023779) (lf 15504023779))) (node (node (lf 1206988891270258698) (lf 3490133) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 125906229436579) (lf 954849990474891294) (lf 125906229436579) (lf 125906229436579)) (node (lf 35738222010417) (lf 6051252713483388846100) (lf 35738222010417) (lf 35738222010417)) (lf 1941613)) (node (node (lf 83418980840616371454885892) (lf 116557897359444) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 130304812916909) (lf 1135032458745249864) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027432077) (lf 8117360110635189665818) (lf 14027432077) (lf 14027432077)) (lf 1666398940121808978)) (node (node (lf 8043618171440365453450) (lf 1134999474738790440) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106114751733905) (lf 78074720927756) (lf 106114751733905) (lf 106114751733905)) (node (lf 1761491) (lf 8117450188125295378468) (lf 1761491) (lf 1761491)) (lf 2089087))) (node (node (node (lf 13221568645) (lf 3457327) (lf 13221568645) (lf 13221568645)) (node (lf 10625756967207516225564) (lf 8264925057125391384604) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 33538661785629) (lf 6936669404126758780942) (lf 33538661785629) (lf 33538661785629)) (lf 15369789637)) (node (node (lf 6420178585566483398790) (lf 3457381) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 6912598055) (lf 8265096200508301541416) (lf 6912598055) (lf 6912598055)) (node (lf 12953559217) (lf 8707601874500905631764) (lf 12953559217) (lf 12953559217)) (lf 9298240007368016167084)) (node (node (lf 2080579607) (lf 1080949679992627228) (lf 2080579607) (lf 2080579607)) (node (lf 61027123601455) (lf 5903624711100845686792) (lf 61027123601455) (lf 61027123601455)) (node (lf 16040714383) (lf 90170691190816) (lf 16040714383) (lf 16040714383)) (lf 16980549861)) (node (node (lf 33537319477261) (lf 98965710766132) (lf 33537319477261) (lf 33537319477261)) (node (lf 103916265447573) (lf 84671790792716) (lf 103916265447573) (lf 103916265447573)) (node (lf 6241869851) (lf 120958090969136) (lf 6241869851) (lf 6241869851)) (lf 16980385985))) (node (node (node (lf 1122439) (lf 3440955) (lf 1122439) (lf 1122439)) (node (lf 123708011454617) (lf 954848888547246108) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557073053) (lf 90169483231246) (lf 106115557073053) (lf 106115557073053)) (lf 1892455)) (node (node (lf 97316510998665) (lf 3457393) (lf 97316510998665) (lf 97316510998665)) (node (lf 10920688686960707141640) (lf 837764096744439852) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 116561924366468) (lf 8117450179329202356244) (lf 116561924366468) (lf 116561924366468)) (lf 9372026984762366017742)) (node (node (lf 31338296188937) (lf 131948912115723) (lf 31338296188937) (lf 31338296188937)) (node (lf 1071961176731410574) (lf 8117306057544056471560) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5839167571) (lf 8117414157129253093408) (lf 5839167571) (lf 5839167571)) (lf 17114833147)) (node (node (lf 121506572230797) (lf 1135023663994601556) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564839) (lf 6493992581253686394892) (lf 1564839) (lf 1564839)) (node (lf 68725987057693) (lf 1704016) (lf 68725987057693) (lf 68725987057693)) (lf 3178761)))) (node (node (node (node (lf 155655) (lf 3490067) (lf 155655) (lf 155655)) (node (lf 18144022421519) (lf 1080947481506611224) (lf 18144022421519) (lf 18144022421519)) (node (lf 1531963) (lf 8781442889593360089100) (lf 1531963) (lf 1531963)) (node (lf 1843421) (lf 120958896275516) (lf 1843421) (lf 1843421))) (node (node (lf 756688309476966532) (lf 3539273) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 55528357404707) (lf 1026906485001322524) (lf 55528357404707) (lf 55528357404707)) (node (lf 12953575611) (lf 8781641049076476379150) (lf 12953575611) (lf 12953575611)) (lf 16107995304)) (node (node (lf 10403094675) (lf 3539325) (lf 10403094675) (lf 10403094675)) (node (lf 59926672416805) (lf 1144009971320029230) (lf 59926672416805) (lf 59926672416805)) (node (lf 1925325) (lf 90170288537626) (lf 1925325) (lf 1925325)) (lf 1974509)) (node (node (lf 17044376608787) (lf 1080949682140479516) (lf 17044376608787) (lf 17044376608787)) (node (lf 132503030849709) (lf 8707800026287440527368) (lf 132503030849709) (lf 132503030849709)) (node (lf 121510330785989) (lf 130852890460196) (lf 121510330785989) (lf 121510330785989)) (lf 139105067049149))) (node (node (node (lf 1409359877) (lf 3326241) (lf 1409359877) (lf 1409359877)) (node (lf 1318945) (lf 6641602571436743295004) (lf 1318945) (lf 1318945)) (node (lf 33539064504365) (lf 5903624714399380570126) (lf 33539064504365) (lf 33539064504365)) (node (lf 1053968771944571042) (lf 130855843250256) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 112711552966797) (lf 3277149) (lf 112711552966797) (lf 112711552966797)) (node (lf 125906229502117) (lf 774711499716657192) (lf 125906229502117) (lf 125906229502117)) (node (lf 11806208975238779502624) (lf 7231844334202947633172) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 62129722662957)) (node (node (lf 117108525670547) (lf 131951060148336) (lf 117108525670547) (lf 117108525670547)) (node (lf 130303739076749) (lf 8855464092651374805076) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906611405) (lf 8707709964190497603610) (lf 15906611405) (lf 15906611405)) (lf 2056419)) (node (node (lf 18143888236557) (lf 94567664255020) (lf 18143888236557) (lf 18143888236557)) (node (lf 7084346957107568115856) (lf 5903624713299868942348) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 15101255893) (lf 114360215797796) (lf 15101255893) (lf 15101255893)) (lf 210015244632126))) (node (node (node (lf 11074183301) (lf 3326257) (lf 11074183301) (lf 11074183301)) (node (lf 106113677910173) (lf 9371729701549977747484) (lf 106113677910173) (lf 106113677910173)) (node (lf 95509714830349899516968988) (lf 8781343811501069385742) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 125909316706469)) (node (node (lf 7600842271574514024582) (lf 3457383) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 15503532199) (lf 9298167911833444024360) (lf 15503532199) (lf 15503532199)) (node (lf 12953526433) (lf 107762072190996) (lf 12953526433) (lf 12953526433)) (lf 9298240007367613317292)) (node (node (lf 10671562903) (lf 1026913083346157608) (lf 10671562903) (lf 10671562903)) (node (lf 11142112670088899641358) (lf 8707529810309797806088) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1513271052884099144) (lf 8707601881097975398432) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 16443547829)) (node (node (lf 51129237020685) (lf 1008908580776837178) (lf 51129237020685) (lf 51129237020685)) (node (lf 134702859460757) (lf 84671790792716) (lf 134702859460757) (lf 134702859460757)) (node (lf 14832853203) (lf 107764756545596) (lf 14832853203) (lf 14832853203)) (lf 139654889996480))) (node (node (node (lf 1237127) (lf 3350935) (lf 1237127) (lf 1237127)) (node (lf 8265006124671624773784) (lf 1134992876326420508) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 139100905906333) (lf 114358739402766) (lf 139100905906333) (lf 139100905906333)) (lf 16040911075)) (node (node (lf 114909770817673) (lf 3473779) (lf 114909770817673) (lf 114909770817673)) (node (lf 11342766245) (lf 1080958476085690412) (lf 11342766245) (lf 11342766245)) (node (lf 15503908999) (lf 8781587009179482718228) (lf 15503908999) (lf 15503908999)) (lf 9372026984762097385646)) (node (node (lf 10268893333) (lf 1080989264223535204) (lf 10268893333) (lf 10268893333)) (node (lf 26941189365801) (lf 103363220307976) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698586323) (lf 8117450185926272122912) (lf 14698586323) (lf 14698586323)) (lf 17114816747)) (node (node (lf 121506840682645) (lf 1135030261064368224) (lf 121506840682645) (lf 121506840682645)) (node (lf 1515577) (lf 8117306059743079727116) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441861148) (lf 129757136912476) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3178765)))) (node (node (node (node (lf 548883) (lf 3326229) (lf 548883) (lf 548883)) (node (lf 88521357615247) (lf 6346436651858344083484) (lf 88521357615247) (lf 88521357615247)) (node (lf 1414197357364863002) (lf 7674728317161321299980) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 15101304993) (lf 130854501072956) (lf 15101304993) (lf 15101304993))) (node (node (lf 122891) (lf 3178833) (lf 122891) (lf 122891)) (node (lf 55528894341157) (lf 9298239962830412316700) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819325103) (lf 5903651739295679725588) (lf 12819325103) (lf 12819325103)) (lf 8255283307)) (node (node (lf 1220629) (lf 3441023) (lf 1220629) (lf 1220629)) (node (lf 33538124849165) (lf 1008901982096457774) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695883) (lf 103364428267546) (lf 1695883) (lf 1695883)) (lf 132507057660081)) (node (node (lf 85232590957989897477251082) (lf 756691608480841758) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 132504104607919) (lf 129751499767816) (lf 132504104607919) (lf 132504104607919)) (node (lf 14832803989) (lf 8117360116132747804708) (lf 14832803989) (lf 14832803989)) (lf 16980484317))) (node (node (node (lf 2483134469) (lf 3309861) (lf 2483134469) (lf 2483134469)) (node (lf 35736342749209) (lf 8264916049926136627228) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723570860077) (lf 7674512145478718750734) (lf 68723570860077) (lf 68723570860077)) (node (lf 64328745918533) (lf 8781713149551467921500) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 7527046286980976582794) (lf 3375457) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8412490009117514285188) (lf 8855211866882985787432) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575613) (lf 8707583860102396117012) (lf 12953575613) (lf 12953575613)) (lf 13429734148749317144620)) (node (node (lf 117110136348821) (lf 1080947480969371672) (lf 117110136348821) (lf 117110136348821)) (node (lf 1062946280693858444) (lf 1135030259722158176) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449747535) (lf 8781532969282489057306) (lf 7449747535) (lf 7449747535)) (lf 8121131109)) (node (node (lf 33537051025429) (lf 1080958478233501740) (lf 33537051025429) (lf 33537051025429)) (node (lf 8855301943827497287824) (lf 6936642381429482881036) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 15034138836) (lf 8707854084876131860516) (lf 15034138836) (lf 15034138836)) (lf 140204578824383))) (node (node (node (lf 1006706695) (lf 3522869) (lf 1006706695) (lf 1006706695)) (node (lf 106113677910161) (lf 7084387479601361141788) (lf 106113677910161) (lf 106113677910161)) (node (lf 103916399665325) (lf 87970459942926) (lf 103916399665325) (lf 103916399665325)) (lf 16443547845)) (node (node (lf 114908697059469) (lf 3260781) (lf 114908697059469) (lf 114908697059469)) (node (lf 15503515783) (lf 8264925065921484406828) (lf 15503515783) (lf 15503515783)) (node (lf 811075) (lf 129752305074196) (lf 811075) (lf 811075)) (lf 62129856700463)) (node (node (lf 10671546503) (lf 1135001673426501676) (lf 10671546503) (lf 10671546503)) (node (lf 131403519221927) (lf 8707556831907562078216) (lf 131403519221927) (lf 131403519221927)) (node (lf 132505178579089) (lf 107762877497376) (lf 132505178579089) (lf 132505178579089)) (lf 206716307144760)) (node (node (lf 88521223397525) (lf 105562780532800) (lf 88521223397525) (lf 88521223397525)) (node (lf 1098979476296204436) (lf 6493974566855176880140) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16846119067) (lf 129754989428796) (lf 16846119067) (lf 16846119067)) (lf 3162371))) (node (node (node (lf 9740061028098481635332) (lf 3522881) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1335331) (lf 954848890963263516) (lf 1335331) (lf 1335331)) (node (lf 9298023808193998979228) (lf 130851414065166) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1892519)) (node (node (lf 7674566190327676371080) (lf 3408249) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 97318121808009) (lf 9298113870836938735660) (lf 97318121808009) (lf 97318121808009)) (node (lf 15436791942) (lf 129752305074196) (lf 15436791942) (lf 15436791942)) (lf 62129856946225)) (node (node (lf 88520954912905) (lf 1080947483117223960) (lf 88520954912905) (lf 88520954912905)) (node (lf 62125695688745) (lf 1114120) (lf 62125695688745) (lf 62125695688745)) (node (lf 981902380739747986) (lf 120957017227296) (lf 981902380739747986) (lf 981902380739747986)) (lf 16846119099)) (node (node (lf 103914386137229) (lf 1080990364070707302) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362543129) (lf 103363488743436) (lf 4362543129) (lf 4362543129)) (node (lf 139103053717661) (lf 130857722298476) (lf 139103053717661) (lf 139103053717661)) (lf 3293453)))) (node (node (node (node (lf 1204357) (lf 3490073) (lf 1204357) (lf 1204357)) (node (lf 87421577519247) (lf 7822176177757792567324) (lf 87421577519247) (lf 87421577519247)) (node (lf 137451705696443) (lf 8117504218126684389388) (lf 137451705696443) (lf 137451705696443)) (node (lf 15101206689) (lf 8781587035567761784900) (lf 15101206689) (lf 15101206689))) (node (node (lf 1269899) (lf 3342673) (lf 1269899) (lf 1269899)) (node (lf 88255274414894044026257412) (lf 9372080982320913285148) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325167) (lf 8117261028144852451348) (lf 17114325167) (lf 17114325167)) (lf 15906726115)) (node (node (lf 46731190542357) (lf 86871083409438) (lf 46731190542357) (lf 46731190542357)) (node (lf 103915728511141) (lf 7084387492795500675124) (lf 103915728511141) (lf 103915728511141)) (node (lf 1053962173398220938) (lf 1261594) (lf 1053962173398220938) (lf 1053962173398220938)) (lf 16174948529)) (node (node (lf 102815008776339) (lf 86871083253790) (lf 102815008776339) (lf 102815008776339)) (node (lf 132503030833321) (lf 6051171644292049518604) (lf 132503030833321) (lf 132503030833321)) (node (lf 134705007206597) (lf 7231970443788607258660) (lf 134705007206597) (lf 134705007206597)) (lf 139104664527037))) (node (node (node (lf 4630814725) (lf 3457321) (lf 4630814725) (lf 4630814725)) (node (lf 53330676293661) (lf 9297933718055750565916) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723839311925) (lf 8781316789903305113614) (lf 68723839311925) (lf 68723839311925)) (lf 13134604257418382426148)) (node (node (lf 9961593097067773902854) (lf 3514795) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 2751782947) (lf 8264979106917989695528) (lf 2751782947) (lf 2751782947)) (node (lf 106115557171377) (lf 6936714443421567451156) (lf 106115557171377) (lf 106115557171377)) (lf 139104396091627)) (node (node (lf 7822230218758660702340) (lf 837755301926486044) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1433647) (lf 78074452492296) (lf 1433647) (lf 1433647)) (node (lf 16040730831) (lf 8707854079378573721626) (lf 16040730831) (lf 16040730831)) (lf 8389566549)) (node (node (lf 51131384569883) (lf 1080959577745129518) (lf 51131384569883) (lf 51131384569883)) (node (lf 11363716799950966136868) (lf 8707529812508821061644) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 15034122392) (lf 8781713118765142343716) (lf 15034122392) (lf 15034122392)) (lf 17114833089))) (node (node (node (lf 2617368583) (lf 3473719) (lf 2617368583) (lf 2617368583)) (node (lf 123705863938201) (lf 8855274910680699322396) (lf 123705863938201) (lf 123705863938201)) (node (lf 139100906021021) (lf 6493992582353198022670) (lf 139100906021021) (lf 139100906021021)) (lf 134706081079461)) (node (node (lf 97317584773263) (lf 3211631) (lf 97317584773263) (lf 97317584773263)) (node (lf 26940786663433) (lf 7084360466799689891884) (lf 26940786663433) (lf 26940786663433)) (node (lf 11953940559313576148996) (lf 96766955749396) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 110621361578709332567638062)) (node (node (lf 18143619768329) (lf 1135009370007896122) (lf 18143619768329) (lf 18143619768329)) (node (lf 131403384938639) (lf 87970057289736) (lf 131403384938639) (lf 131403384938639)) (node (lf 1080978823360118928) (lf 129753110380576) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 8389615707)) (node (node (lf 86322065875085) (lf 138548129792072) (lf 86322065875085) (lf 86322065875085)) (node (lf 1396149973103722518) (lf 8117288045344570212364) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 68725718605909) (lf 1605700) (lf 68725718605909) (lf 68725718605909)) (lf 3416479))) (node (node (node (lf 9740205152083657170948) (lf 3227973) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11208532131) (lf 8412724189696705167388) (lf 11208532131) (lf 11208532131)) (node (lf 4362592287) (lf 103363622961166) (lf 4362592287) (lf 4362592287)) (lf 15504023721)) (node (node (lf 7674638256168252833928) (lf 3506553) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11342749833) (lf 1026915281094344748) (lf 11342749833) (lf 11342749833)) (node (lf 180325276262408) (lf 6936696432321592819738) (lf 180325276262408) (lf 180325276262408)) (lf 1657386792662171696)) (node (node (lf 10268876937) (lf 783712106733486108) (lf 10268876937) (lf 10268876937)) (node (lf 62126769446953) (lf 96766150443016) (lf 62126769446953) (lf 62126769446953)) (node (lf 64327672045637) (lf 130852622024736) (lf 64327672045637) (lf 64327672045637)) (lf 14020088513050675347548)) (node (node (lf 6936696433977169445004) (lf 138548129792120) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8120639513) (lf 1146892) (lf 8120639513) (lf 8120639513)) (node (lf 9298167940976811278492) (lf 107763951239216) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3244303))))) (node (node (node (node (node (lf 155653) (lf 3391763) (lf 155653) (lf 155653)) (node (lf 8117414157133615890572) (lf 8855211858086892765208) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12953526425) (lf 8117360102938608271372) (lf 12953526425) (lf 12953526425)) (node (lf 193520556802080) (lf 129754184122416) (lf 193520556802080) (lf 193520556802080))) (node (node (lf 6198790635083801870468) (lf 3408201) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 24741763391523) (lf 9371954881531346681884) (lf 24741763391523) (lf 24741763391523)) (node (lf 4228243487) (lf 8707800029585975410702) (lf 4228243487) (lf 4228243487)) (lf 131956832239784)) (node (node (lf 1812127763) (lf 3391869) (lf 1812127763) (lf 1812127763)) (node (lf 1417261) (lf 8412553062806469427246) (lf 1417261) (lf 1417261)) (node (lf 12175328519692063621130) (lf 6493992588950267789338) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 16175194321)) (node (node (lf 12416393353) (lf 954848892573876252) (lf 12416393353) (lf 12416393353)) (node (lf 11216124835161333661736) (lf 8707709954294892953608) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14832804051) (lf 120957285662756) (lf 14832804051) (lf 14832804051)) (lf 16980598973))) (node (node (node (lf 1335443) (lf 3375389) (lf 1335443) (lf 1335443)) (node (lf 855771900802187406) (lf 9297915703657241051164) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 35738222026797) (lf 8781641047976964751372) (lf 35738222026797) (lf 35738222026797)) (node (lf 15772459235) (lf 120960238452816) (lf 15772459235) (lf 15772459235))) (node (node (lf 9887652997285959254020) (lf 3539285) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 99517413531813) (lf 1026907584512950302) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738221944865) (lf 87970862596116) (lf 35738221944865) (lf 35738221944865)) (lf 62129722712165)) (node (node (lf 83418980840616371656237060) (lf 123154967126112) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 130304007577741) (lf 1080990361923141704) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832738501) (lf 96767358402586) (lf 14832738501) (lf 14832738501)) (lf 2056437)) (node (node (lf 8043618172539877081226) (lf 810742500590780460) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 132504104607913) (lf 8707502790911056789516) (lf 132504104607913) (lf 132504104607913)) (node (lf 14430134423) (lf 107763145932836) (lf 14430134423) (lf 14430134423)) (lf 210015244730478))) (node (node (node (lf 10000375941) (lf 3178801) (lf 10000375941) (lf 10000375941)) (node (lf 10625756967207516225560) (lf 8412499009715336232988) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 68723570745373) (lf 7231817309306648477710) (lf 68723570745373) (lf 68723570745373)) (lf 15369789605)) (node (node (lf 7600770206283894702214) (lf 3359079) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11342766243) (lf 9298113868637915480104) (lf 11342766243) (lf 11342766243)) (node (lf 12953559201) (lf 8781388850795878055956) (lf 12953559201) (lf 12953559201)) (lf 8855504637150434525356)) (node (node (lf 1677910023) (lf 85771236081692) (lf 1677910023) (lf 1677910023)) (node (lf 61026184060943) (lf 81372987424776) (lf 61026184060943) (lf 61026184060943)) (node (lf 1712209) (lf 7674584212968361459744) (lf 1712209) (lf 1712209)) (lf 16980549845)) (node (node (lf 51129505521677) (lf 1080962876280012852) (lf 51129505521677) (lf 51129505521677)) (node (lf 101716973625493) (lf 6936669403027247153164) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107586587) (lf 1441840) (lf 6107586587) (lf 6107586587)) (lf 16175079617))) (node (node (node (lf 10134610055) (lf 3522875) (lf 10134610055) (lf 10134610055)) (node (lf 123708011454609) (lf 1008892084880998428) (lf 123708011454609) (lf 123708011454609)) (node (lf 139101174472861) (lf 8781388847497343172622) (lf 139101174472861) (lf 139101174472861)) (lf 196819964190818)) (node (node (lf 114908697043081) (lf 3482023) (lf 114908697043081) (lf 114908697043081)) (node (lf 10920724715757726105608) (lf 864785691287486508) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 125358017388676) (lf 107762072190996) (lf 125358017388676) (lf 125358017388676)) (lf 9372026984762366017710)) (node (node (lf 10330428900450345598996) (lf 1026937272601968724) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8781505959783715618958) (lf 90169080578056) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107603027) (lf 103364830920736) (lf 6107603027) (lf 6107603027)) (lf 16980599019)) (node (node (lf 121508719730843) (lf 1026938372449140822) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564823) (lf 6936714439023520940044) (lf 1564823) (lf 1564823)) (node (lf 68725718556701) (lf 129756331606096) (lf 68725718556701) (lf 68725718556701)) (lf 3211529)))) (node (node (node (node (lf 286727) (lf 3195157) (lf 286727) (lf 286727)) (node (lf 34636831121423) (lf 711654507863588892) (lf 34636831121423) (lf 34636831121423)) (node (lf 1414197357364871227) (lf 8117414146134136815628) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 15101304993) (lf 8707854098070271393852) (lf 15101304993) (lf 15101304993))) (node (node (lf 756688309946753158) (lf 3162443) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 29140078370853) (lf 9298185919634883772444) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575599) (lf 129751902421006) (lf 12953575599) (lf 12953575599)) (lf 1925227)) (node (node (lf 10403111059) (lf 3359103) (lf 10403111059) (lf 10403111059)) (node (lf 33538393350157) (lf 9298113871936450363438) (lf 33538393350157) (lf 33538393350157)) (node (lf 1679499) (lf 8707601877799440515098) (lf 1679499) (lf 1679499)) (lf 16175177937)) (node (node (lf 32437673631771) (lf 85771571626012) (lf 32437673631771) (lf 32437673631771)) (node (lf 106114751783081) (lf 8781587002582412951560) (lf 106114751783081) (lf 106114751783081)) (node (lf 121510330785941) (lf 6936768495413189017636) (lf 121510330785941) (lf 121510330785941)) (lf 16980549869))) (node (node (node (lf 2483101701) (lf 3359011) (lf 2483101701) (lf 2483101701)) (node (lf 18144022470681) (lf 6862963500321660567580) (lf 18144022470681) (lf 18144022470681)) (node (lf 33539064504349) (lf 6051198666989325418510) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876069) (lf 8781713142954398154832) (lf 1876069) (lf 1876069))) (node (node (lf 6346382602072256233604) (lf 3293533) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 125906229436549) (lf 7822194198753371848744) (lf 125906229436549) (lf 125906229436549)) (node (lf 11806208975238511067168) (lf 7674566191972782178324) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 68727060930605)) (node (node (lf 99516339658901) (lf 131951059927107) (lf 99516339658901) (lf 99516339658901)) (node (lf 130304812884109) (lf 9298185950421209350228) (lf 130304812884109) (lf 130304812884109)) (node (lf 14832738445) (lf 8117450182627737239578) (lf 14832738445) (lf 14832738445)) (lf 137455329886418)) (node (node (lf 33537319477275) (lf 954857688666898476) (lf 33537319477275) (lf 33537319477275)) (node (lf 8855301943827497320616) (lf 6051198665889813790732) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14430150809) (lf 8707800041680603316260) (lf 14430150809) (lf 14430150809)) (lf 17114816751))) (node (node (node (lf 13221666949) (lf 3375413) (lf 13221666949) (lf 13221666949)) (node (lf 123705863954589) (lf 6862999529118679597084) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557187765) (lf 87970459942926) (lf 106115557187765) (lf 106115557187765)) (lf 16443613413)) (node (node (lf 79724190736521) (lf 3178861) (lf 79724190736521) (lf 79724190736521)) (node (lf 11745419427) (lf 9298185926231953539112) (lf 11745419427) (lf 11745419427)) (node (lf 12953460897) (lf 114359142055956) (lf 12953460897) (lf 12953460897)) (lf 1957999)) (node (node (lf 14429659287) (lf 810742500255236140) (lf 14429659287) (lf 14429659287)) (node (lf 11142328850567662002214) (lf 84671522357256) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1513271053890756686) (lf 8781388857392947822624) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16443416757)) (node (node (lf 51131384569877) (lf 1026922979286351930) (lf 51131384569877) (lf 51131384569877)) (node (lf 846777897163456660) (lf 8707556834106585333772) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 16846135515) (lf 114361826410556) (lf 16846135515) (lf 16846135515)) (lf 1144052859925168320))) (node (node (node (lf 1368199) (lf 3375425) (lf 1368199) (lf 1368199)) (node (lf 8265006124671624773776) (lf 8265096193911231774748) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 7084401006900703232156) (lf 120955809267726) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1892579)) (node (node (lf 114910844559497) (lf 3506547) (lf 114910844559497) (lf 114910844559497)) (node (lf 11879653543) (lf 94566053642284) (lf 11879653543) (lf 11879653543)) (node (lf 15436792014) (lf 120956211920916) (lf 15436792014) (lf 15436792014)) (lf 9372022478413690945710)) (node (node (lf 88520954929289) (lf 125353654681700) (lf 88520954929289) (lf 88520954929289)) (node (lf 35737416622125) (lf 107761266884616) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916691) (lf 107762877497376) (lf 14295916691) (lf 14295916691)) (lf 17114816731)) (node (node (lf 103914654638221) (lf 1080989264559079524) (lf 103914654638221) (lf 103914654638221)) (node (lf 4362543157) (lf 90169349013516) (lf 4362543157) (lf 4362543157)) (node (lf 12839492372788973043740) (lf 130856648556636) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3195149)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375385) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105014166282395) (lf 6420223628153316507676) (lf 105014166282395) (lf 105014166282395)) (node (lf 105016045559963) (lf 8117450174931155845132) (lf 105016045559963) (lf 105016045559963)) (node (lf 1843409) (lf 8781713131959281877052) (lf 1843409) (lf 1843409))) (node (node (lf 221195) (lf 3211601) (lf 221195) (lf 221195)) (node (lf 88253503491431971867082756) (lf 9372026939125384740892) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819325087) (lf 6051225691885624573972) (lf 12819325087) (lf 12819325087)) (lf 7449960547)) (node (node (lf 15944596496403) (lf 3473791) (lf 15944596496403) (lf 15944596496403)) (node (lf 59927477723173) (lf 9298167915131978907694) (lf 59927477723173) (lf 59927477723173)) (node (lf 1925339) (lf 107762474844186) (lf 1925339) (lf 1925339)) (lf 1974481)) (node (node (lf 85232590957988797898440714) (lf 774706006990356510) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 132503030849681) (lf 130851011411976) (lf 132503030849681) (lf 132503030849681)) (node (lf 16443416773) (lf 96768029491236) (lf 16443416773) (lf 16443416773)) (lf 16980484285))) (node (node (node (lf 4630618117) (lf 3375401) (lf 4630618117) (lf 4630618117)) (node (lf 53328528793625) (lf 8412490002516081475612) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723570860061) (lf 8117234003248553295886) (lf 68723570860061) (lf 68723570860061)) (node (lf 59930162274341) (lf 130857722298476) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 7527046286980775231620) (lf 3440993) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8412526037914533249156) (lf 774711502937882664) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115691323553) (lf 8781370836397368541204) (lf 106115691323553) (lf 106115691323553)) (lf 13429788193594314407980)) (node (node (lf 6641530511650192507012) (lf 756690508633669660) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1062952877965025420) (lf 5903588682303826657288) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5436465167) (lf 8117504225823265783834) (lf 5436465167) (lf 5436465167)) (lf 8121131093)) (node (node (lf 51129237069845) (lf 94567664648236) (lf 51129237069845) (lf 51129237069845)) (node (lf 8855301943827363070096) (lf 7231790286609372577804) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 123159665344664) (lf 8781641061171104284708) (lf 123159665344664) (lf 123159665344664)) (lf 140204511707326))) (node (node (node (lf 1543577607) (lf 3359031) (lf 1543577607) (lf 1543577607)) (node (lf 123705863954577) (lf 7822257242551085383708) (lf 123705863954577) (lf 123705863954577)) (node (lf 139100906021045) (lf 8707583856803861233678) (lf 139100906021045) (lf 139100906021045)) (lf 16443547813)) (node (node (lf 88520417992841) (lf 3309933) (lf 88520417992841) (lf 88520417992841)) (node (lf 8486285992611741450374) (lf 8412499018511429255212) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1613893) (lf 130851816718356) (lf 1613893) (lf 1613893)) (lf 69826438291503)) (node (node (lf 14429708439) (lf 1026916381881040942) (lf 14429708439) (lf 14429708439)) (node (lf 105015240155279) (lf 6051252706886319079432) (lf 105015240155279) (lf 105015240155279)) (node (lf 132506252353681) (lf 114359947362336) (lf 132506252353681) (lf 132506252353681)) (lf 25233924152)) (node (node (lf 88521223397517) (lf 1080969473349779520) (lf 88521223397517) (lf 88521223397517)) (node (lf 1098981675319459988) (lf 6936696424625011425292) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1810525) (lf 130854501072956) (lf 1810525) (lf 1810525)) (lf 3195139))) (node (node (node (lf 9740205143286557491204) (lf 3547567) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 2617548835) (lf 9298113862040845713436) (lf 2617548835) (lf 2617548835)) (node (lf 1564735) (lf 96766553096206) (lf 1564735) (lf 1564735)) (lf 16040911075)) (node (node (lf 7674638247921714299016) (lf 3424633) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11879653541) (lf 8412724198492798189612) (lf 11879653541) (lf 11879653541)) (node (lf 126458200178822) (lf 130851816718356) (lf 126458200178822) (lf 126458200178822)) (lf 62129856716849)) (node (node (lf 101715631349909) (lf 711654512695427100) (lf 101715631349909) (lf 101715631349909)) (node (lf 35737416605737) (lf 129751499767816) (lf 35737416605737) (lf 35737416605737)) (node (lf 1744981) (lf 8707854082677108604960) (lf 1744981) (lf 1744981)) (lf 9372081034554964132026)) (node (node (lf 121506572181645) (lf 131951059992688) (lf 121506572181645) (lf 121506572181645)) (node (lf 8120705081) (lf 107761535320076) (lf 8120705081) (lf 8120705081)) (node (lf 9298167940976811344076) (lf 8707709976285125509168) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 3326221)))) (node (node (node (node (lf 1335429) (lf 3522841) (lf 1335429) (lf 1335429)) (node (lf 105014032031887) (lf 8264898035527627112476) (lf 105014032031887) (lf 105014032031887)) (node (lf 137451571470490) (lf 8707800028486463782924) (lf 137451571470490) (lf 137451571470490)) (node (lf 6913040483) (lf 120959433146436) (lf 6913040483) (lf 6913040483))) (node (node (lf 1155085) (lf 3375445) (lf 1155085) (lf 1155085)) (node (lf 88255274414894044227608580) (lf 7822176178857304195102) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114325151) (lf 84672327663636) (lf 17114325151) (lf 17114325151)) (lf 16846266603)) (node (node (lf 83417800140907063963435012) (lf 94567664803884) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 97318390243469) (lf 954865383637680186) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432133) (lf 129752707727386) (lf 14027432133) (lf 14027432133)) (lf 1007733)) (node (node (lf 6862900449933387776138) (lf 837761899331797032) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106114751766673) (lf 78074720927756) (lf 106114751766673) (lf 106114751766673)) (node (lf 121510330671253) (lf 8117414159328276348964) (lf 121510330671253) (lf 121510330671253)) (lf 139104664395965))) (node (node (node (lf 9463472261) (lf 3506473) (lf 9463472261) (lf 9463472261)) (node (lf 53330676293657) (lf 9371720694350722990108) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738221912093) (lf 6051225688587089690638) (lf 35738221912093) (lf 35738221912093)) (lf 13134604253569890156580)) (node (node (lf 9961593105863866925062) (lf 3342691) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 3154452519) (lf 8412553059507934543912) (lf 3154452519) (lf 3154452519)) (node (lf 106115557171361) (lf 7231862348601457147924) (lf 106115557171361) (lf 106115557171361)) (lf 130307900350637)) (node (node (lf 7822230220957683957892) (lf 954848892238331932) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 26941189316623) (lf 8117206978352254140424) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027448463) (lf 129752707727386) (lf 14027448463) (lf 14027448463)) (lf 8389566517)) (node (node (lf 18143888187405) (lf 1135002773273673774) (lf 18143888187405) (lf 18143888187405)) (node (lf 11363716799950966136852) (lf 8781316788803793485836) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1794139) (lf 103365904662576) (lf 1794139) (lf 1794139)) (lf 17114734785))) (node (node (node (lf 9597689991) (lf 3506487) (lf 9597689991) (lf 9597689991)) (node (lf 106113677893777) (lf 837755300651417628) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115557138605) (lf 6936714440123032567822) (lf 106115557138605) (lf 106115557138605)) (lf 130307497435301)) (node (node (lf 114909770817679) (lf 3285391) (lf 114909770817679) (lf 114909770817679)) (node (lf 31339370061861) (lf 8855247897879028072492) (lf 31339370061861) (lf 31339370061861)) (node (lf 11953940565910645915652) (lf 8707655917696434176020) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 110621361578709332299202606)) (node (node (lf 18143619751945) (lf 105557948629003) (lf 18143619751945) (lf 18143619751945)) (node (lf 855780697969049742) (lf 8707583853505326350344) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8855446076609906966672) (lf 130852622024736) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 8389615675)) (node (node (lf 103914386186389) (lf 1008922874427998292) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564857) (lf 87970325725196) (lf 1564857) (lf 1564857)) (node (lf 51133398294557) (lf 129755526299716) (lf 51133398294557) (lf 51133398294557)) (lf 3514795))) (node (node (node (lf 84122371432583) (lf 3260741) (lf 84122371432583) (lf 84122371432583)) (node (lf 15235063971) (lf 8486511165991677591580) (lf 15235063971) (lf 15235063971)) (node (lf 8523358271) (lf 8707709957593427836942) (lf 8523358271) (lf 8523358271)) (lf 16175128745)) (node (node (lf 1204243) (lf 3539321) (lf 1204243) (lf 1204243)) (node (lf 12416589993) (lf 1080958476622889004) (lf 12416589993) (lf 12416589993)) (node (lf 745551) (lf 7231844337501482516506) (lf 745551) (lf 745551)) (lf 1657386792661942320)) (node (node (lf 12416393365) (lf 810733704497758236) (lf 12416393365) (lf 12416393365)) (node (lf 11215908654132681343016) (lf 8781442887394336833544) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 51132995510293) (lf 96768029491236) (lf 51132995510293) (lf 51132995510293)) (lf 14020088513050675347516)) (node (node (lf 8117288054694580748428) (lf 6346382606463792283672) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12953526453) (lf 129751768203276) (lf 12953526453) (lf 12953526453)) (node (lf 9298154428528259072156) (lf 8707746005082144538672) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3260687))))) (node (node (node (node (node (lf 286725) (lf 3424531) (lf 286725) (lf 286725)) (node (lf 1302559) (lf 810731503863889944) (lf 1302559) (lf 1302559)) (node (lf 12416524441) (lf 96766418878476) (lf 12416524441) (lf 12416524441)) (node (lf 1585320401323032608) (lf 130853695766576) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 684626317392527492) (lf 3457353) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 29139809902627) (lf 8486529180390187106332) (lf 29139809902627) (lf 29139809902627)) (node (lf 8523341871) (lf 120955809267726) (lf 8523341871) (lf 8523341871)) (lf 15436906664)) (node (node (lf 10109185061857406386195) (lf 3416479) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 33538393350181) (lf 837765196256067630) (lf 33538393350181) (lf 33538393350181)) (node (lf 1695949) (lf 6936714446720102334490) (lf 1695949) (lf 1695949)) (lf 16175194289)) (node (node (lf 6789122479188201341064) (lf 1008892088102420508) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 97318524526761) (lf 8117450172732132589576) (lf 97318524526761) (lf 97318524526761)) (node (lf 14295916741) (lf 1343524) (lf 14295916741) (lf 14295916741)) (lf 139105067180253))) (node (node (node (lf 729663413244969092) (lf 3211553) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 855771900802154638) (lf 9371702679952213475356) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 35738222026781) (lf 129751768203276) (lf 35738222026781) (lf 35738222026781)) (node (lf 15369789603) (lf 8707854109065387671632) (lf 15369789603) (lf 15369789603))) (node (node (lf 95118293082253) (lf 3490139) (lf 95118293082253) (lf 95118293082253)) (node (lf 125905692598437) (lf 1134993975838441502) (lf 125905692598437) (lf 125905692598437)) (node (lf 11806208975238779568176) (lf 6493974571253223391252) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 68727060930667)) (node (node (lf 99516071190675) (lf 125353990381668) (lf 99516071190675) (lf 99516071190675)) (node (lf 103915460010125) (lf 131949449314376) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906480325) (lf 8707655920994969059354) (lf 15906480325) (lf 15906480325)) (lf 2007267)) (node (node (lf 1286173) (lf 837764098355052588) (lf 1286173) (lf 1286173)) (node (lf 132503030800529) (lf 8781289767206029213708) (lf 132503030800529) (lf 132503030800529)) (node (lf 1761431) (lf 8707745998485074772004) (lf 1761431) (lf 1761431)) (lf 1720444884832075838))) (node (node (node (lf 11074117765) (lf 3211569) (lf 11074117765) (lf 11074117765)) (node (lf 10625756967207516209176) (lf 783712105122873372) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 95507501207548606221221916) (lf 84671925010446) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 130307497681093)) (node (node (lf 7600842263877932630150) (lf 3408231) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11745435815) (lf 8412724196293774934056) (lf 11745435815) (lf 11745435815)) (node (lf 106115288670369) (lf 96766955749396) (lf 106115288670369) (lf 106115288670369)) (lf 9298240007368015970476)) (node (node (lf 2080563219) (lf 1134992877333479452) (lf 2080563219) (lf 2080563219)) (node (lf 61026049777679) (lf 8117233999950018412552) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192777) (lf 8117306070738196004896) (lf 62128917192777) (lf 62128917192777)) (lf 16980549813)) (node (node (lf 51131384602653) (lf 864793392700719162) (lf 51131384602653) (lf 51131384602653)) (node (lf 103915996881045) (lf 7231817308207136849932) (lf 103915996881045) (lf 103915996881045)) (node (lf 8255135771) (lf 129754184122416) (lf 8255135771) (lf 8255135771)) (lf 139654890127584))) (node (node (node (lf 11208351879) (lf 3195197) (lf 11208351879) (lf 11208351879)) (node (lf 7084274890716363292816) (lf 1026906483658915868) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 103915996946589) (lf 103363622961166) (lf 103915996946589) (lf 103915996946589)) (lf 196819494387750)) (node (node (lf 97317584773261) (lf 3359091) (lf 97317584773261) (lf 97317584773261)) (node (lf 10920724719606218145800) (lf 8855301941074556616748) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 125358554259588) (lf 114359142055956) (lf 125358554259588) (lf 125358554259588)) (lf 8855513644349823500462)) (node (node (lf 10330428900450345598984) (lf 1026943869671735392) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1071961176664227982) (lf 8707601867903835865096) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5704933395) (lf 8707709967489032486944) (lf 5704933395) (lf 5704933395)) (lf 16980599003)) (node (node (lf 88521223348365) (lf 1026943870007279712) (lf 88521223348365) (lf 88521223348365)) (node (lf 1368215) (lf 7231862344203410636812) (lf 1368215) (lf 1368215)) (node (lf 12839492374438441861204) (lf 130855843250256) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3227913)))) (node (node (node (node (lf 548871) (lf 3227925) (lf 548871) (lf 548871)) (node (lf 17044242358287) (lf 8264852999531353325596) (lf 17044242358287) (lf 17044242358287)) (node (lf 11585104751533025091610) (lf 8707709956493916209164) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 15101305041) (lf 8781641074365243818044) (lf 15101305041) (lf 15101305041))) (node (node (lf 756688309946753156) (lf 3195211) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 55528357437477) (lf 9371972895929856196636) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575583) (lf 130851414065166) (lf 12953575583) (lf 12953575583)) (lf 7449976939)) (node (node (lf 14161240211) (lf 3383707) (lf 14161240211) (lf 14161240211)) (node (lf 59927477755949) (lf 9371900848231422787630) (lf 59927477755949) (lf 59927477755949)) (node (lf 1794255) (lf 8781388854094412939290) (lf 1794255) (lf 1794255)) (lf 16175177905)) (node (node (lf 50029859659795) (lf 1134992877669023772) (lf 50029859659795) (lf 50029859659795)) (node (lf 97318524493969) (lf 120955406614536) (lf 97318524493969) (lf 97318524493969)) (node (lf 14832804037) (lf 7231916400593078714404) (lf 14832804037) (lf 14832804037)) (lf 16980549853))) (node (node (node (lf 4630585349) (lf 3195173) (lf 4630585349) (lf 4630585349)) (node (lf 35736342749213) (lf 7084324429206577840156) (lf 35736342749213) (lf 35736342749213)) (node (lf 68723570860085) (lf 81373390077966) (lf 68723570860085) (lf 68723570860085)) (node (lf 59930162520133) (lf 129757136912476) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 7526974222789667537028) (lf 3342685) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 6641602578041397330052) (lf 8264916056523206393896) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115691421873) (lf 8117288049742616723476) (lf 106115691421873) (lf 106115691421873)) (lf 68726792429613)) (node (node (lf 99516071190661) (lf 1026904287253135384) (lf 99516071190661) (lf 99516071190661)) (node (lf 846773498580074636) (lf 1026943868396666976) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15906480269) (lf 107762474844186) (lf 15906480269) (lf 15906480269)) (lf 2007157)) (node (node (lf 51129505521691) (lf 1008900884195442732) (lf 51129505521691) (lf 51129505521691)) (node (lf 8855234388183685070992) (lf 81373255860236) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 15101255833) (lf 8781587017975575740452) (lf 15101255833) (lf 15101255833)) (lf 17114816703))) (node (node (node (lf 13221798021) (lf 3391797) (lf 13221798021) (lf 13221798021)) (node (lf 88521357598865) (lf 7084360458003596869660) (lf 88521357598865) (lf 88521357598865)) (node (lf 106115557187757) (lf 6936696425724523053070) (lf 106115557187757) (lf 106115557187757)) (lf 15906676933)) (node (node (lf 88520417992845) (lf 3195245) (lf 88520417992845) (lf 88520417992845)) (node (lf 15503515811) (lf 1134999473396580392) (lf 15503515811) (lf 15503515811)) (node (lf 7121298999747529801888) (lf 120956211920916) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 62129856929839)) (node (node (lf 10671546515) (lf 837764098019508268) (lf 10671546515) (lf 10671546515)) (node (lf 91277957943850287122137102) (lf 8117261021547782684680) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1513271053890756680) (lf 96767761055776) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 1135041811574325428)) (node (node (lf 51131384569869) (lf 102264246042682) (lf 51131384569869) (lf 51131384569869)) (node (lf 1098981675520925860) (lf 6051252709085342334988) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14832853147) (lf 120958896275516) (lf 14832853147) (lf 14832853147)) (lf 139654084690112))) (node (node (node (lf 1122313) (lf 3408193) (lf 1122313) (lf 1122313)) (node (lf 8265006124671624741008) (lf 8412670146501176623132) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 9298023808194401697964) (lf 1163278) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1958119)) (node (node (lf 114910844690577) (lf 3252619) (lf 114910844690577) (lf 114910844690577)) (node (lf 11342766217) (lf 8265096202707324796972) (lf 11342766217) (lf 11342766217)) (node (lf 14362984582) (lf 8707854076080038838292) (lf 14362984582) (lf 14362984582)) (lf 1974385)) (node (node (lf 10805780631) (lf 1135032459752079460) (lf 10805780631) (lf 10805780631)) (node (lf 62125695688749) (lf 114358336749576) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698602707) (lf 8707745996286051516448) (lf 14698602707) (lf 14698602707)) (lf 17114816699)) (node (node (lf 121506840682637) (lf 125353990226020) (lf 121506840682637) (lf 121506840682637)) (node (lf 8120639541) (lf 8707601870102859120652) (lf 8120639541) (lf 8120639541)) (node (lf 12839492374438441811996) (lf 1933420) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3244301)))) (node (node (node (node (lf 1106053) (lf 3408153) (lf 1106053) (lf 1106053)) (node (lf 88521357582479) (lf 6862945485923151052828) (lf 88521357582479) (lf 88521357582479)) (node (lf 138001394393243) (lf 107761535320076) (lf 138001394393243) (lf 138001394393243)) (node (lf 15101206689) (lf 114362363281476) (lf 15101206689) (lf 15101206689))) (node (node (lf 1155211) (lf 3244369) (lf 1155211) (lf 1155211)) (node (lf 88255274414894044227608610) (lf 1134992876326813724) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114325179) (lf 84672327663636) (lf 17114325179) (lf 17114325179)) (lf 8255299691)) (node (node (lf 46730922074131) (lf 3539327) (lf 46730922074131) (lf 46730922074131)) (node (lf 59926403915789) (lf 9298185929530488422446) (lf 59926403915789) (lf 59926403915789)) (node (lf 1794187) (lf 114359544709146) (lf 1794187) (lf 1794187)) (lf 1974449)) (node (node (lf 87421711769747) (lf 1026907586123563038) (lf 87421711769747) (lf 87421711769747)) (node (lf 106114751766697) (lf 8781713103371979554824) (lf 106114751766697) (lf 106114751766697)) (node (lf 14295802005) (lf 8707655926492527198244) (lf 14295802005) (lf 14295802005)) (lf 16980353213))) (node (node (node (lf 2483200005) (lf 3408169) (lf 2483200005) (lf 2483200005)) (node (lf 53330676293663) (lf 8855211860285916020764) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738221977645) (lf 81373390077966) (lf 35738221977645) (lf 35738221977645)) (lf 64328208785445)) (node (node (lf 1171471) (lf 3473761) (lf 1171471) (lf 1171471)) (node (lf 8412526040113556504708) (lf 837761894499958824) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575601) (lf 90169885884436) (lf 12953575601) (lf 12953575601)) (lf 13429788191944845590572)) (node (node (lf 7822122132367603810436) (lf 774704907143184412) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1062952877763625100) (lf 8117197971152999383048) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7449731087) (lf 8781587012478017601562) (lf 7449731087) (lf 7449731087)) (lf 8121131061)) (node (node (lf 33537051025421) (lf 1135001673762045996) (lf 33537051025421) (lf 33537051025421)) (node (lf 1482805) (lf 8117234002149041668108) (lf 1482805) (lf 1482805)) (node (lf 14363033752) (lf 129753378816036) (lf 14363033752) (lf 14363033752)) (lf 17114833137))) (node (node (node (lf 2617319431) (lf 3408183) (lf 2617319431) (lf 2617319431)) (node (lf 88521223381137) (lf 8264979100320919928860) (lf 88521223381137) (lf 88521223381137)) (node (lf 103916399599773) (lf 8781370833098833657870) (lf 103916399599773) (lf 103916399599773)) (lf 15369543845)) (node (node (lf 97316511015049) (lf 3342701) (lf 97316511015049) (lf 97316511015049)) (node (lf 1384489) (lf 783720901215895596) (lf 1384489) (lf 1384489)) (node (lf 55531042054213) (lf 7674638249566820237332) (lf 55531042054213) (lf 55531042054213)) (lf 110621361578709332567834702)) (node (node (lf 1253401) (lf 1026919680415924276) (lf 1253401) (lf 1253401)) (node (lf 131404458762415) (lf 87970057289736) (lf 131404458762415) (lf 131404458762415)) (node (lf 1080987069898670284) (lf 120957017227296) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 2056315)) (node (node (lf 103914654638235) (lf 125353990062152) (lf 103914654638235) (lf 103914654638235)) (node (lf 516153) (lf 7231844329804901122060) (lf 516153) (lf 516153)) (node (lf 53332555817045) (lf 114362363281476) (lf 53332555817045) (lf 53332555817045)) (lf 3252619))) (node (node (node (lf 9740205152082650513412) (lf 3178821) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 6644080675) (lf 9371900838335818137628) (lf 6644080675) (lf 6644080675)) (node (lf 4362592315) (lf 8707655914397899292686) (lf 4362592315) (lf 4362592315)) (lf 16040911015)) (node (node (lf 7674638256168252850316) (lf 3449251) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101716168319113) (lf 1008900882584829996) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120437257) (lf 6051252716781923729434) (lf 44535120437257) (lf 44535120437257)) (lf 62129722499121)) (node (node (lf 10805780629) (lf 756690508969213980) (lf 10805780629) (lf 10805780629)) (node (lf 62125695672361) (lf 130851011411976) (lf 62125695672361) (lf 62125695672361)) (node (lf 51132995625029) (lf 8781641058972081029152) (lf 51132995625029) (lf 51132995625029)) (lf 2072701)) (node (node (lf 121508719730837) (lf 1135039057157390448) (lf 121508719730837) (lf 121508719730837)) (node (lf 3825541145) (lf 114358605185036) (lf 3825541145) (lf 3825541145)) (node (lf 8265136760400524181660) (lf 7674728336952530599984) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3162383)))) (node (node (node (node (lf 1204359) (lf 3162395) (lf 1204359) (lf 1204359)) (node (lf 7010483411371519295630) (lf 8412471988117571960860) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 137451705688218) (lf 8781587004781436207116) (lf 137451705688218) (lf 137451705688218)) (node (lf 6778806307) (lf 8707854102468317904964) (lf 6778806307) (lf 6778806307))) (node (node (lf 1206980094170578948) (lf 3391829) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 99517145063587) (lf 8855220868584682405918) (lf 99517145063587) (lf 99517145063587)) (node (lf 1581121) (lf 8707556838504631844884) (lf 1581121) (lf 1581121)) (lf 16040943843)) (node (node (lf 83418980732527781374738436) (lf 102264246198330) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 130304007577765) (lf 1026937269984591944) (lf 130304007577765) (lf 130304007577765)) (node (lf 14832771277) (lf 130852219371546) (lf 14832771277) (lf 14832771277)) (lf 1007715)) (node (node (lf 8043492070650799079562) (lf 92368640999464) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 132504104607917) (lf 6493893502061884063756) (lf 132504104607917) (lf 132504104607917)) (node (lf 134705007206549) (lf 8707709969688055742500) (lf 134705007206549) (lf 134705007206549)) (lf 139104127525053))) (node (node (node (lf 10000343173) (lf 3359023) (lf 10000343173) (lf 10000343173)) (node (lf 10625612834976808796184) (lf 6862972507520915324956) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 68723839311917) (lf 84671925010446) (lf 68723839311917) (lf 68723839311917)) (lf 13134604257418382180388)) (node (node (lf 9961593105864873598986) (lf 3375461) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 6912548903) (lf 837761897721184296) (lf 6912548903) (lf 6912548903)) (node (lf 12953559225) (lf 8117306064141126238228) (lf 12953559225) (lf 12953559225)) (lf 139104396091565)) (node (node (lf 7822230220957885309060) (lf 1026906486276390940) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 61026184060967) (lf 78074452492296) (lf 61026184060967) (lf 61026184060967)) (node (lf 1958095) (lf 130852219371546) (lf 1958095) (lf 1958095)) (lf 7852564565)) (node (node (lf 33537319477269) (lf 837768496401563700) (lf 33537319477269) (lf 33537319477269)) (node (lf 11363716799950764670996) (lf 5903651734897633214476) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 6241869907) (lf 107763951239216) (lf 6241869907) (lf 6241869907)) (lf 17114603713))) (node (node (node (lf 10134560903) (lf 3359035) (lf 10134560903) (lf 10134560903)) (node (lf 123705863938193) (lf 9297996768450533867548) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115557138589) (lf 7674584203072756809742) (lf 106115557138589) (lf 106115557138589)) (lf 134705543946405)) (node (node (lf 114910844559503) (lf 3309935) (lf 114910844559503) (lf 114910844559503)) (node (lf 26940786647049) (lf 810742498980167724) (lf 26940786647049) (lf 26940786647049)) (node (lf 125907840311429) (lf 8117414150532183326740) (lf 125907840311429) (lf 125907840311429)) (lf 140203907735727)) (node (node (lf 31338296188949) (lf 1026926277485690944) (lf 31338296188949) (lf 31338296188949)) (node (lf 1071961176731410598) (lf 90169080578056) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1080987069898670224) (lf 8117360113933724549152) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 8523833435)) (node (node (lf 121506572230805) (lf 1026937272937513044) (lf 121506572230805) (lf 121506572230805)) (node (lf 1515687) (lf 8707583855704349605900) (lf 1515687) (lf 1515687)) (node (lf 68725987057749) (lf 130855037943876) (lf 68725987057749) (lf 68725987057749)) (lf 3547567))) (node (node (node (lf 92919001325703) (lf 3293509) (lf 92919001325703) (lf 92919001325703)) (node (lf 15235080355) (lf 8855446047466539712540) (lf 15235080355) (lf 15235080355)) (node (lf 4228341807) (lf 8781496933888400261134) (lf 4228341807) (lf 4228341807)) (lf 16175112361)) (node (node (lf 1543675923) (lf 3187075) (lf 1543675923) (lf 1543675923)) (node (lf 11879653513) (lf 1144008871808794668) (lf 11879653513) (lf 11879653513)) (node (lf 876623) (lf 8117288053041151606810) (lf 876623) (lf 876623)) (lf 16175194349)) (node (node (lf 101715631349897) (lf 837755302262030364) (lf 101715631349897) (lf 101715631349897)) (node (lf 11216124826914795126824) (lf 7231970428395444469768) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 64327135043605) (lf 103365099356196) (lf 64327135043605) (lf 64327135043605)) (lf 14020088513050675216444)) (node (node (lf 8117414157133615939732) (lf 702645109585575960) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12416622761) (lf 130851279847436) (lf 12416622761) (lf 12416622761)) (node (lf 9298167940976408625308) (lf 8117504237917893689392) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3293455))))) (node (node (node (node (node (lf 90119) (lf 3473683) (lf 90119) (lf 90119)) (node (lf 18144022454287) (lf 8855392002071987912728) (lf 18144022454287) (lf 18144022454287)) (node (lf 864792845361676440) (lf 8707655913298387664908) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 15101305041) (lf 8117450201319434911804) (lf 15101305041) (lf 15101305041))) (node (node (lf 756683911430455428) (lf 3490121) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 55528088969251) (lf 8855464061865049227292) (lf 55528088969251) (lf 55528088969251)) (node (lf 8523341855) (lf 8707854072781503954958) (lf 8523341855) (lf 8523341855)) (lf 16108011688)) (node (node (lf 10134659219) (lf 3441021) (lf 10134659219) (lf 10134659219)) (node (lf 26941055082509) (lf 1135002771931070510) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794253) (lf 8117306067439661121562) (lf 1794253) (lf 1794253)) (lf 16175194289)) (node (node (lf 1269787) (lf 1026906486611935260) (lf 1269787) (lf 1269787)) (node (lf 97318524526737) (lf 107761266884616) (lf 97318524526737) (lf 97318524526737)) (node (lf 14295916693) (lf 129753378816036) (lf 14295916693) (lf 14295916693)) (lf 139105067180221))) (node (node (node (lf 872488965) (lf 3277089) (lf 872488965) (lf 872488965)) (node (lf 855771350710796430) (lf 6420241642551826022428) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 68723839311931) (lf 130851279847436) (lf 68723839311931) (lf 68723839311931)) (node (lf 15504007331) (lf 129756331606096) (lf 15504007331) (lf 15504007331))) (node (node (lf 112711552868493) (lf 3195229) (lf 112711552868493) (lf 112711552868493)) (node (lf 125906229469349) (lf 7084324435803647606824) (lf 125906229469349) (lf 125906229469349)) (node (lf 11806208975238779568160) (lf 6936696429023057936404) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 68727060930661)) (node (node (lf 99516339626131) (lf 131951059927051) (lf 99516339626131) (lf 99516339626131)) (node (lf 130304812884133) (lf 8412724220483030745172) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758931085) (lf 8117414153830718210074) (lf 13758931085) (lf 13758931085)) (lf 2007251)) (node (node (lf 18143888236565) (lf 864785696119324716) (lf 18143888236565) (lf 18143888236565)) (node (lf 132504104607889) (lf 5682263784414951669772) (lf 132504104607889) (lf 132504104607889)) (node (lf 14430134423) (lf 8117504231320823922724) (lf 14430134423) (lf 14430134423)) (lf 210015244730430))) (node (node (node (lf 13221601413) (lf 3309873) (lf 13221601413) (lf 13221601413)) (node (lf 88521357631633) (lf 9297942725255005323292) (lf 88521357631633) (lf 88521357631633)) (node (lf 95509714830349899919622172) (lf 8707556835206096961550) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 130307497681061)) (node (node (lf 7600842271574581174410) (lf 3424615) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 11342766215) (lf 1008898683561574440) (lf 11342766215) (lf 11342766215)) (node (lf 12953526449) (lf 103364025614356) (lf 12953526449) (lf 12953526449)) (lf 9298226494919463764140)) (node (node (lf 5838725143) (lf 1026907585788018718) (lf 5838725143) (lf 5838725143)) (node (lf 61027123585039) (lf 81372987424776) (lf 61027123585039) (lf 61027123585039)) (node (lf 1513262256791076936) (lf 90170691190816) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16443547861)) (node (node (lf 33537050976269) (lf 954865385248292922) (lf 33537050976269) (lf 33537050976269)) (node (lf 134702859460773) (lf 8117261023746805940236) (lf 134702859460773) (lf 134702859460773)) (node (lf 12765696388745191374874) (lf 130853695766576) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 139654890127552))) (node (node (node (lf 1171591) (lf 3309885) (lf 1171591) (lf 1171591)) (node (lf 8264866511433774596240) (lf 85769960620060) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 139100905971869) (lf 107761669537806) (lf 139100905971869) (lf 139100905971869)) (lf 196819964190758)) (node (node (lf 97317584773257) (lf 3391859) (lf 97317584773257) (lf 97317584773257)) (node (lf 92919941079177) (lf 1008900880974020652) (lf 92919941079177) (lf 92919941079177)) (node (lf 1026937276964839556) (lf 8707800032884510294036) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 9372026984762365821102)) (node (node (lf 88520954929301) (lf 1035953267949748324) (lf 88520954929301) (lf 88520954929301)) (node (lf 1450033) (lf 96766150443016) (lf 1450033) (lf 1450033)) (node (lf 14430150867) (lf 8781496943784004911136) (lf 14430150867) (lf 14430150867)) (lf 16980598971)) (node (node (lf 103914654638229) (lf 1080987065535823968) (lf 103914654638229) (lf 103914654638229)) (node (lf 104465954029718) (lf 7674584201973245181964) (lf 104465954029718) (lf 104465954029718)) (node (lf 12839366271999406669852) (lf 1802332) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3326217)))) (node (node (node (node (lf 286739) (lf 3277077) (lf 286739) (lf 286739)) (node (lf 88521357615255) (lf 9371657643955939688476) (lf 88521357615255) (lf 88521357615255)) (node (lf 1414197357230645274) (lf 8781496932788888633356) (lf 1414197357230645274) (lf 1414197357230645274)) (node (lf 123709890896033) (lf 129754989428796) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 106507) (lf 3342667) (lf 106507) (lf 106507)) (node (lf 55528894308389) (lf 1080949680529866780) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114341567) (lf 8781713106670514438158) (lf 17114341567) (lf 17114341567)) (lf 7315742819)) (node (node (lf 945840594210685075) (lf 3408255) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 59926672416781) (lf 8412724199592309817390) (lf 59926672416781) (lf 59926672416781)) (node (lf 1925327) (lf 96767358402586) (lf 1925327) (lf 1925327)) (lf 16175177905)) (node (node (lf 85232590831888008332066826) (lf 1144000076923781148) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106114751783057) (lf 8707854069482969071624) (lf 106114751783057) (lf 106114751783057)) (node (lf 16443482325) (lf 7674638258362913259556) (lf 16443482325) (lf 16443482325)) (lf 16980549821))) (node (node (node (lf 1409392645) (lf 3227941) (lf 1409392645) (lf 1409392645)) (node (lf 53328528793629) (lf 7822194192156302082076) (lf 53328528793629) (lf 53328528793629)) (node (lf 33539064438813) (lf 6936642382528994508814) (lf 33539064438813) (lf 33539064438813)) (node (lf 55531981545509) (lf 130856648556636) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 7527046280383705464964) (lf 3318163) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8412526040113757855906) (lf 8412490009113151242280) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115691421857) (lf 87970862596116) (lf 106115691421857) (lf 106115691421857)) (lf 13429788193594314408036)) (node (node (lf 117110136316053) (lf 1080947480969019403) (lf 117110136316053) (lf 117110136316053)) (node (lf 1062952877965025444) (lf 9298185957018279116896) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1695823) (lf 8707745992987516633114) (lf 1695823) (lf 1695823)) (lf 8389599349)) (node (node (lf 15944730714125) (lf 1026915282704957484) (lf 15944730714125) (lf 15944730714125)) (node (lf 8855301943827497320592) (lf 6493920523659648335884) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15101239449) (lf 120957285662756) (lf 15101239449) (lf 15101239449)) (lf 17114718399))) (node (node (node (lf 1105927) (lf 3424565) (lf 1105927) (lf 1105927)) (node (lf 106113677910169) (lf 8855247889082935050268) (lf 106113677910169) (lf 106113677910169)) (node (lf 139101174472891) (lf 8117288046444081840142) (lf 139101174472891) (lf 139101174472891)) (lf 15906676901)) (node (node (lf 97316511015053) (lf 3244397) (lf 97316511015053) (lf 97316511015053)) (node (lf 15503581351) (lf 783720897994670124) (lf 15503581351) (lf 15503581351)) (node (lf 565315) (lf 1212436) (lf 565315) (lf 565315)) (lf 69826572574767)) (node (node (lf 14429642899) (lf 1026915282369413164) (lf 14429642899) (lf 14429642899)) (node (lf 97318524477583) (lf 84671522357256) (lf 97318524477583) (lf 97318524477583)) (node (lf 123709085556881) (lf 103364830920736) (lf 123709085556881) (lf 123709085556881)) (lf 25233924212)) (node (node (lf 85837127663781805736280084) (lf 1135009370343440442) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1098981675520925844) (lf 87970325725196) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14698569883) (lf 1540156) (lf 14698569883) (lf 14698569883)) (lf 138554573062336))) (node (node (node (lf 40134926082057) (lf 3440961) (lf 40134926082057) (lf 40134926082057)) (node (lf 8265006124671490523280) (lf 8855392004271011168284) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 9298023808194401632412) (lf 129751902421006) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 16040911015)) (node (node (lf 6493974569610265067656) (lf 3375481) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 101716705222821) (lf 954857687056285740) (lf 101716705222821) (lf 101716705222821)) (node (lf 15436726406) (lf 8781641052375011262484) (lf 15436726406) (lf 15436726406)) (lf 62129856946257)) (node (node (lf 10268893321) (lf 1144039659006836836) (lf 10268893321) (lf 10268893321)) (node (lf 35737416622121) (lf 120955406614536) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430134419) (lf 8707800039481580060704) (lf 14430134419) (lf 14430134419)) (lf 16846250171)) (node (node (lf 121508719763613) (lf 1135032460087623780) (lf 121508719763613) (lf 121508719763613)) (node (lf 4362543145) (lf 96766418878476) (lf 4362543145) (lf 4362543145)) (node (lf 139103322218653) (lf 1949806) (lf 139103322218653) (lf 139103322218653)) (lf 3260685)))) (node (node (node (node (lf 1138821) (lf 3473689) (lf 1138821) (lf 1138821)) (node (lf 105014166282383) (lf 756690504137375772) (lf 105014166282383) (lf 105014166282383)) (node (lf 104466222637210) (lf 8707745985290935238668) (lf 104466222637210) (lf 104466222637210)) (node (lf 1843361) (lf 8707800059272789360708) (lf 1843361) (lf 1843361))) (node (node (lf 1171595) (lf 3293521) (lf 1171595) (lf 1171595)) (node (lf 88255274378863047984037892) (lf 1144000075715772444) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819226783) (lf 6936669407425293664276) (lf 12819226783) (lf 12819226783)) (lf 16040960235)) (node (node (lf 46731190509587) (lf 85771571781660) (lf 46731190509587) (lf 46731190509587)) (node (lf 59927477723149) (lf 1135002771931463726) (lf 59927477723149) (lf 59927477723149)) (node (lf 1925259) (lf 120956614574106) (lf 1925259) (lf 1925259)) (lf 16174948529)) (node (node (lf 102815008792731) (lf 1080950781652107294) (lf 102815008792731) (lf 102815008792731)) (node (lf 97318390276241) (lf 5460875833932270125068) (lf 97318390276241) (lf 97318390276241)) (node (lf 16443416725) (lf 8781442902787499622436) (lf 16443416725) (lf 16443416725)) (lf 139104664527069))) (node (node (node (lf 4630683653) (lf 3424553) (lf 4630683653) (lf 4630683653)) (node (lf 53328528777241) (lf 774704905868115996) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738221977629) (lf 8707529813608332689422) (lf 35738221977629) (lf 35738221977629)) (lf 13134604257418382426180)) (node (node (lf 9961448981879698046982) (lf 3490145) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8412526040113757855876) (lf 7822257249148155150376) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12953575585) (lf 6493992585651732906004) (lf 12953575585) (lf 12953575585)) (lf 13429788193594314358828)) (node (node (lf 7822230220957885309074) (lf 783712106397941788) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8707709976289488437388) (lf 76974940848136) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712335) (lf 120956614574106) (lf 1712335) (lf 1712335)) (lf 8389566565)) (node (node (lf 51129237069837) (lf 95667175882798) (lf 51129237069837) (lf 51129237069837)) (node (lf 33538661720085) (lf 81373255860236) (lf 33538661720085) (lf 33538661720085)) (node (lf 15034138776) (lf 130852890460196) (lf 15034138776) (lf 15034138776)) (lf 17114833121))) (node (node (node (lf 1543626759) (lf 3424567) (lf 1543626759) (lf 1543626759)) (node (lf 106113677893785) (lf 8412553052910864777244) (lf 106113677893785) (lf 106113677893785)) (node (lf 139100906021037) (lf 90169483231246) (lf 139100906021037) (lf 139100906021037)) (lf 134706081079493)) (node (node (lf 114908697059465) (lf 3162479) (lf 114908697059465) (lf 114908697059465)) (node (lf 22542605918217) (lf 6862999537914772619308) (lf 22542605918217) (lf 22542605918217)) (node (lf 11953868501719538221060) (lf 8117360107336654782484) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 110620845065368920025317422)) (node (node (lf 18143619768341) (lf 1026922978950807610) (lf 18143619768341) (lf 18143619768341)) (node (lf 131403519221903) (lf 6936696422425988169736) (lf 131403519221903) (lf 131403519221903)) (node (lf 1008921229322190992) (lf 1310752) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 8523849851)) (node (node (lf 121506840682651) (lf 131951059927112) (lf 121506840682651) (lf 121506840682651)) (node (lf 516135) (lf 7674566187574735667212) (lf 516135) (lf 516135)) (node (lf 68725987057755) (lf 120959433146436) (lf 68725987057755) (lf 68725987057755)) (lf 3326211))) (node (node (node (lf 9740205152083657170950) (lf 3195205) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1306097770557636643) (lf 9371909845535072895004) (lf 1306097770557636643) (lf 1306097770557636643)) (node (lf 4362592303) (lf 8117414147233648443406) (lf 4362592303) (lf 4362592303)) (lf 16175128805)) (node (node (lf 7674638256168252850312) (lf 3473785) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416524453) (lf 9298167914032467279916) (lf 12416524453) (lf 12416524453)) (node (lf 180324806459400) (lf 87971265249306) (lf 180324806459400) (lf 180324806459400)) (lf 1657386792662171728)) (node (node (lf 101715094446217) (lf 774704907478728732) (lf 101715094446217) (lf 101715094446217)) (node (lf 62126769446957) (lf 7674638242969750470664) (lf 62126769446957) (lf 62126769446957)) (node (lf 46734814781461) (lf 129753110380576) (lf 46734814781461) (lf 46734814781461)) (lf 68726792364093)) (node (node (lf 121508719730829) (lf 1144046256412147824) (lf 121508719730829) (lf 121508719730829)) (node (lf 8120639529) (lf 120955675049996) (lf 8120639529) (lf 8120639529)) (node (lf 9298167940976811344028) (lf 8117450194722365145136) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3211535)))) (node (node (node (node (lf 1335431) (lf 3195163) (lf 1335431) (lf 1335431)) (node (lf 720663361889681550) (lf 8855193845887406506012) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1548349) (lf 120955675049996) (lf 1548349) (lf 1548349)) (node (lf 106993846205060452603936802) (lf 129755526299716) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 1206988890263601156) (lf 3424597) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 99517413499043) (lf 86869472247838) (lf 99517413499043) (lf 99517413499043)) (node (lf 35738356260913) (lf 8781343814799604269076) (lf 35738356260913) (lf 35738356260913)) (lf 16846282987)) (node (node (lf 83418980840616371656237074) (lf 9664815176) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 103915728511117) (lf 1080987063388209224) (lf 103915728511117) (lf 103915728511117)) (node (lf 15906513101) (lf 7231916395095520575514) (lf 15906513101) (lf 15906513101)) (lf 811091)) (node (node (lf 8043618172539944263818) (lf 1080956279210246184) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 132503030833297) (lf 8117206980551277395980) (lf 132503030833297) (lf 132503030833297)) (node (lf 9003002017000365523092) (lf 8781496945983028166692) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9335178535360133824700))) (node (node (node (lf 11074084997) (lf 3408175) (lf 11074084997) (lf 11074084997)) (node (lf 10625756950164884652056) (lf 7822203199355556839452) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723839311901) (lf 6493947546356924235790) (lf 68723839311901) (lf 68723839311901)) (lf 15906676963)) (node (node (lf 96217938927759) (lf 3391845) (lf 96217938927759) (lf 96217938927759)) (node (lf 3154436131) (lf 1134999473396187176) (lf 3154436131) (lf 3154436131)) (node (lf 106115557105825) (lf 90169885884436) (lf 106115557105825) (lf 106115557105825)) (lf 9298240007368016167116)) (node (node (lf 1677910035) (lf 1080949681804935196) (lf 1677910035) (lf 1677910035)) (node (lf 34637904994319) (lf 8707502788712033533960) (lf 34637904994319) (lf 34637904994319)) (node (lf 1695887) (lf 8781713113267584204826) (lf 1695887) (lf 1695887)) (lf 7852564533)) (node (node (lf 51129505521685) (lf 864790094165835828) (lf 51129505521685) (lf 51129505521685)) (node (lf 103916265447589) (lf 6051225687487578062860) (lf 103916265447589) (lf 103916265447589)) (node (lf 8255152219) (lf 114361021104176) (lf 8255152219) (lf 8255152219)) (lf 16980517057))) (node (node (node (lf 11208302727) (lf 3391803) (lf 11208302727) (lf 11208302727)) (node (lf 106113677861009) (lf 9371783744745506291740) (lf 106113677861009) (lf 106113677861009)) (node (lf 139101174472885) (lf 8117306060842591354894) (lf 139101174472885) (lf 139101174472885)) (lf 9003074083391570215076)) (node (node (lf 88520417976457) (lf 3342703) (lf 88520417976457) (lf 88520417976457)) (node (lf 10920724719606218145828) (lf 7084387488397454164012) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 125358554316997) (lf 8707709960891962720276) (lf 125358554316997) (lf 125358554316997)) (lf 140203773452463)) (node (node (lf 31337759285257) (lf 1080969471201927232) (lf 31337759285257) (lf 31337759285257)) (node (lf 1071953480082833550) (lf 6936714436824497684488) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1080987069898653840) (lf 96767761055776) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 8523833403)) (node (node (lf 103914386186381) (lf 1080980468466057300) (lf 103914386186381) (lf 103914386186381)) (node (lf 1515671) (lf 90169349013516) (lf 1515671) (lf 1515671)) (node (lf 53332555767837) (lf 120960238452816) (lf 53332555767837) (lf 53332555767837)) (lf 3383707))) (node (node (node (lf 84122371432581) (lf 3342661) (lf 84122371432581) (lf 84122371432581)) (node (lf 124255955353763) (lf 1008892086491807772) (lf 124255955353763) (lf 124255955353763)) (node (lf 4228341791) (lf 7674728318260832927758) (lf 4228341791) (lf 4228341791)) (lf 16108011748)) (node (node (lf 1812111379) (lf 3219847) (lf 1812111379) (lf 1812111379)) (node (lf 12416524425) (lf 837765193034842158) (lf 12416524425) (lf 12416524425)) (node (lf 647179) (lf 8707583863400931000346) (lf 647179) (lf 647179)) (lf 132507192107185)) (node (node (lf 10805780617) (lf 864776900026302492) (lf 10805780617) (lf 10805780617)) (node (lf 11216124835161333678124) (lf 8117414143935113560072) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 12544308438262509879364) (lf 107763145932836) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 16980599021)) (node (node (lf 8117414157133615939724) (lf 8855193843688383250456) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12416622745) (lf 7231916387398939181068) (lf 12416622745) (lf 12416622745)) (node (lf 1843297) (lf 8707800048277673082928) (lf 1843297) (lf 1843297)) (lf 3326223))))))
set_option maxRecDepth 524288 in
private def p27752 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6dc67c4f6b861e2fc27b4c7e30fd723fc3f54f678c1a15527b2c30f1ba1236e02684e2915322a446d887a9ec71ddc3594f619cd20e0a7afc40307c606125decbbd038206ac0e28bc6977b3d7c0e681b917793d7e5ec81b519f9234627e84fb0eee2342223c775088d3d762c885f29eb7128c1bf48c791ea231a424c86910913d662b3872a91a3234435948e791ce1c827abc04303b2042409d4f558292125c10e4f53803e0ac2466c7c31469202e46688ff112501e647f880a80ef01e4000807687c70f8c2664f518fde23b64138244901b23b44064f4f91e622ca40ec81d11fa21d27a6c09700b6035c0614f4b8e2615527a4c05b019639ba7a3c05b0076032c043482990d220a27a2c5191e871a7c34e872a8483128c1204f419e1a1f3a79fc2510f913cf602084e29e770f0c1f34f398a3a183c2ab4f3782aa04d279ac7670831219647f88649e67100c2664ed9876a0a6a27fc4ff09f63b623f9c8690fe53cc62c685f4904f236c41348a791fe229a468c8d11cc617a2797c09500b6032c0614f2d838a17a2795c527008e19542714f29813204247424f2783da02b2792c027013d3c8e27e8f1485eb0bd40444f2183de09ba78fc02700e93b3e0d48f0301fe3b3a410c8db10413c7603384ec9e370104044478f8f061e3c3954f1980c213ba78bc5090a0a1c0433686e09e2b3c2c04f4f138b2a04d2787c7771e1d3c4638087ce9e1f0c5c0e686b31c7e0282455c8d311553c3625b84c907cd3c2e71f86b29e131dd43594847915e211a783c899115a151c27d85e69d9700cc7654f0585fe05dc044459b8096148c2cd84e09e07023c01781bb01393c0610a821707cd3bfe300854c91a722bc4694efd8a4e02ca77dc04d09c93be608480249def01042724ef58eae1b3c3d24ef382563bc61ff83ce9ddf05d41344ee78c2e1f3a48cc0951dde24645f781b71b81329603987f58fea23f43f04bd182ea09ba48cc919034a14542858baf8b2217ea48cceef034a246428a850b012a32945e88baf03663b9c6014ca59dde069448c85150a1606dc0d78cd71dce3292777c0991a1d223e44785029ddb21dc4494eeb8066027c2a38ee98fe621a444c4ee78c1617e24a6c493082d1f6604b87d89273027c3f680750fcb23b43f24443888624e42188934888710cc221894c9dcb0d6c16786e09d67025c04a8ec101e9242e759890a9dc323fc4664eb5812a025c75a49199dc224643898ec09dc7062c2064ee18c26246276ec08101dd246676e82290132025c10f89189dbf243448549198452025404b89189dbb026404b8d231db7081c639491981ea246276cc0ff031d3b5e764809e9dab1fdc43bc8ff10ed3b4e2c684e09da31c0c2aa4ecf831e3b3672087e89d97027426b8ec98fe621a443f485d90d6243442e840a9d8f05e4042484f91ea213a761c90d10b9213604c845308351f662458ec287170e2c1af43bb8fb221341dd4ec58c7e1caa761c2c507160d6a760c5110a16155275fc17f01093a9e39a8ea69d7b05fc1344ebb8b061caa753c3ed1d4d3ae624c86e48d7b025435e4e4f85be0f6472788329d6f1d141e84eaf83962f1a428c4951d5d1f763ee8850913b241444e4eb58aa603d240cc45f07f61d141e747db90321f6c47c87509d67243447742e587ee0b9241cc8e310713ac604c8097043d3abe04c876d08393a4643788f391ea23ca0b2c1651d2223e2472c09911c90b961728ead8ea23aae41c88e311ed3aa61fd83ce8d7b1af41994ea78ea20ee474e88f08447052424d821c843f087c1f182229d4b06cc5de4ea3847e3a863f588ff1049325e64b81b719b921c63ee88709d3f181c2fa48e58912105a464c8e311911f7e3ef88e50e413a76482884c90a71f7c42983d8906f23d441b48c3921a230a74dc1631d330f64727881291c3238c4704c918386324240bc3f505ca059441c88e3102d3a5e3a483d09d2b05fc0444e93836e06a4656483d85be20cc3ef883d06953a463ed88189d1f1db4395494b92960a3414589549297253c147894a9d1b05e40444e8b812a3a266bd8dc5062a2fba743c3171b750d8614682de86bf0d7c1f0836085a709e4169480f91b6203a742c5cd03393a0e109820f07cd106e3b3841a9d031d0c3cf447788ee12ac1ec8e4f10d538f60228e3c9cff079473ec095008602b273dc4c7096a0f9a73cc095065214b402280ae9cef233c43cc8ed10f139d6295804303e602b271cc0471c7139ce04a80470a4e02ba738c31b015d0d3624287a9069a244c420c8e3108139be04b80c49cdb00c4183809f1cd70df4734c7eb11fe2112733c09701860314043808502a6125c20282c89c7b025471e47d5813e1fb43ea887909b139963f78e6391b622a2730c4cf0c6600e426c4e5f8a3e008429c86970a313976388855a906322bc4184e5b8a7214ec1b24e59868602ea417c031105e027a72bc7770d69027e047809e8177024405d4e5585fa021a729c5d90d69394637886b09c9f24344294e4d86721bb41d64e4b85e2021a724c66d09dd391e17c80869c8b1fa4721c8fd0fe905ae0b583e69c8323f440e4e3f91a622bc3f84e3d8a4202ba417c2970abf1fb4476882e8abb1574282855e9c77177439c877c916f22e445b42c985920f9a71cc52709c509560528255040538de17d82eb07cd38d61f58421094928161f583f11409) (q (ReplayFast.packedGroup 6 0xa8401250678caa3bea832c2d50d11418e13c83e6a02b18242f94f999f321f427bec1bb202a412a450c04d0a0e17442e7864909cd171610d8f7c8b87170c2e2858111421c82830c04b0a4a3fc23fdc5c1040e1fec0c7505f82ee3e3282ec17b02d20f9a746c03d1d19416e03583e6a0b3081c27f80b8a0af03fc08e5055821200f4829c59102f204d2828c0b91c8a0272827c4931e6941360288072a06f40dc04e504b82b601ca824c66d0d05411e2968329008a02ca7d1c6971f45411629680e5064602c2821cec91f7d410640787eea07f0c1c04f500b8a4a402a81ec0e7011940ee14e80249f6715047d95039813e40de76484d8a06b1a6c819c6990e5540c609981350e960f32817c74907a540b63c886c49db315cc26a8ed9026d40ae7bd872b0d361462814c62b09b1409e2928518a04b0b5403a4f1380963c4a09ec52502793ebe34b853d0dfa3eba811c27b0cd618a232dc023056104f632d88da826f04f400c8136a0433c947b48f1ea03f060413747858a52196432387849e0b173c39540c581b23c141ab80c5042e08547808e37098a0ec280ec31d05e6406e02482b1004604d280cc5290c9618fc3c2cf7b0bf217d43c28ebaa02f124479a4fdf835e3f7a80acf6901393fe634b831d1ff1404e7b48f24a02307242bd88e6a01f15ec08e4fe980823fa275fc0d300b63afa806c78b0e55402e3268f3ca01315ec26b50078c9a38e2802c0e5064639ca801c61720031f3c3e687610f653ffe73782470191125624a876d0f653b163258ec49ffb18e445288569193141428786c290572324415406380c60f9a7fdc6971ff31bfc3614fcd8a6a3f327f6cfed1fef1a6c34c817d8b0a164c395416b82fa05aa7fac87f0fe602727f9c28d09b13fc62ca84e09fdf1fac04e4fed8a4a1c3432686c29fd7011418d80aa9fa700dc7e9456b8ad6043a7f4c06101093f9e0ba8fe58c2e16e27f1c0ff0366063a0a8c14d02a200927f0ce4301711fee41087fb01713f7e07f818e9fbb1bb416a83b09fb71d1c2cf4fd9803a02127ebc66d09d53f562d584ec9f4f3e9c26c4fd38d6239dc7df4fd18e2a0c6c17983b29f9f149c02380ac9f9b014472c4fcb866a0eca7c5c27b1f153f2630b85b686970aec1a54fc78a7e019c19c80c89f8b09e40124fc390c624527e0c1c9005e028a749c6b30cbb14042f441d183a23a4a324c6490cba1caa7dfc57b09b53ef646e86d69f77170407f81929f7300fc17880829f6f04240ce4f9789663e5a7dac02701393ece06c83571cdd3ec629e8faf8cda1b927c9c051017105ce1878f2482cf059c0b983e69f17190c33486289e0b03641ab8541018d3b3e02880ba9d9714fc03380c89d27042409a4e71813e000405d4e6785f2022271ac76d092a1062486c0090171241634683430db1240e033887291ff14fc03380c291fb01443f48e43017523d62918f3c91d7009c7c548e980b6399a473c08f1d95238e0498ece8fab00cc3ea48d7861a3daa460c4cf1f2522fe3098f4a917700f478248b9835e3a4a457c0951ce1135e26784d689b7133c26d44d9899e13620c9c093032506460498190831f024c0c740bd812202f205bc091016d02e604880b8913f11d471a409d811e0272050c08f0141028e04780a290e714f4724486390e6218a40dc8731035202647a8808900b23d4402486991ea227a3ebc8690fad204643488108fff21a43ff450391fe140a009c8ff002520b647f882c8b8f22e42e348039172200a450c8b91141221e45c8886914b238c460488591c62212446c90511cd1f4e48287d2911724144814867920a22fa42fc90510bd09de4868276820b2434082485b915e219a42ac8fd10a91f4647e87d090b323f446b472191d61c8242bc8e90e41187e45d861e8b8f22942e34503911a140a42ac88b0a050f6642d83d8905721641ec480990ae0f62400c85507b109de4158276820b20040824805900a0412403c8070209200e40481048fa7200c08240138fa6004a3ebc7d700251f463e880129f5b074c056850703393bf604a8efc9deb121477a4e8581323a120cfc099033d066e04c819a834302640d041a38132068a060c0970181032604b80c8940b0fcc502419d81320672058c095016102ce04a80b28157025405540c7812e031a061c097018502be04a80ae815b025405640c58a8203127a6c53b1e9939d604a8e749f5715cc2fa4fa981ce01840b8803d01093e9e43b87e29f4b1c543e64f318c163cc27d1c53d0a313dee2e58f7a9e63148c7984fa18a0a14342fa4f9f8eea17da7cec34f07cd237645788dc9f371904328872a9f330a1408d4f8982e23e227cbc4c51f193e560738f809f2700cc18a86330fa93e4604887e30fee01cc05c8155040a099a7c6c05d1f193e3e33086829f0b037c7c24f8d80be0f9a7c4cf8902693c9e04a80e50a563c9a7c5cf1f00e60fd47274f89803a020a7c3ce770d613e1604a852b03da00ec05647e790d21f9a7c1c3151af93e060bf808d85fa022e045801501193dfe291858d009a13821acc51d0c1a156a15bc2f707cd0abe15b801b055d031604b806506b203127bec21907cd3dee2e4872a9ef30bfc1f3481f91fe207a7bbc02302713dd64888f7391e61d3a7b8c52300823b4a7b7c51b09c13db630685f899f333e45e98bc3035a302a67cccf90352070c6934cf99ac2) (ReplayFast.packedGroup 6 0x147c2ac46478a3e1e7430781ef0d8e17e432c86471ef546b62988548a3571a3434a8ffca35324443d351a785620abc13d83c70e554696296832b0161468e2518382a34317040d6818ea33f0704051512f805a13d426b4f2f9e923cbc897519d8066135a8b6c58d22d9466e0289121051a3c7a7b3c51d1ecd1ae629485130d7217ea8ccc5370c0e155a8cbc30f013d3eae0d28faa9e470c3c79151958c2615728c9c64f0d814646076855ca31f1e4c360518d89720bbc1d950b98a5242e28bec52122f9416e034905aa317149c27050e183c243828c4c081080a0612750c2451d423c0a74dc4f500a214cc3f487ed1c861f9405d80b900ea458c0a0848305760fd474d44e7808e139a867c0510a66433c0394f7780923ddc15a4ead9d5a0b7a2b0c5610b01461e1468d48a30b06a488a518380ce14fc2764fd78a7a3f5a8c0c5ad09d945fe2a98688a2fb00ec056517b89ea151a8bcc7170d1145de29886f30a9145d6024813900460aca4dfc423137d45ce2998546a2e3071c04e516f8622028a8b6c52309bd2c664c0898309aa261a56cc1f5026d28b63998750935b14ac0fb80b28c9326b42a289a8809b192402684e6888310ec220842f163110de21b842b14521084516442b886e10942158ad8a2cf0c5c8b34adf80a23f8403a482197820c5c68d419381fe00bc410819295af019c277443794562b5c21b8adea2ab0c2c7438dc497c745545f1516b8f1a1f3a8b4c1ef08dd459e1888d86a2cb00b47d391629be704bc6f9516389ea00b403951618066027a8afc533017545762998ca580a2329405d515b8e021a228acc1ef22af1e542fb5155861e30328a9c7eb112615228a8c63f1ef540de0199036a29f21e426c482190421fbc0514df38e960f426c5c317062a362a606cc0d1be60c446ca4c0d86160c1c6ce4be397c630341828bec816f014405b48b19dbe22c223bc36f057611da8a6c5330179452e2998548a2933bb42a44be3861e0c241868be287db1cd41f651479d8624028a2c0331dae135a8a1c02b2283014403a513f80d213ba099c04902651f5626787d49da314e4768513d8d1a14c442a513b8dea152a89cc30f0de21aca89bc03b01be021289ac1c9223639942f345fd912621dc80445f78bee141c2fe5133892e0d7282cc1a720b144c62908558a1a300cc868512f810a021c16290788ecb00ec3b2512d8a76155a895c1f7063e02c2894c7f311bd3c2e78580a29f773eec090842d0bd53f8e2e08fe2915322a42f5512789ae22a42f351258a5a39f2891cee90a95448601380511d9e02e478f8073090605041b482bb11d505de0bb911f878204ca88ec7f10ffa027c00080b89f3f00cc04f87eb11261fb443c850709ae15342a485730bfe3e7c791511b805e072404e51199dda135a88bc1b7222b00cc04e5113802a00742e681e103423a1405985f90926115c79a508b8a8239ba3b2c52d21151b26398874e8d831b0428486c88597009416583e68ec71d8c3b28518a22312143d2510f8a5607b42fa510d899e13d43ea455b8a3a183c2ad510b8ebe1032884c0670a7e39ba883c7570f491f6e39987db02c511e623c84a6a20b146c79e510388ce3bca880c7451de53a461f987511d22129a87fc4fd112a152287ec5330a92430c05d50fb8d2e1b1287cc70b21ef147c2aa50f581ca02c2879c03121e30c5404f50ef863602ca876c49b0f6543ae2b89032a173182485c50e98d161dd436248af808a22ba873c7e51e6d42368468fb6906b0b7c41a8638818b1c1406250df8e1a182c86f50e58a261b0a871c1d721c317342fa50df89961e443e7483590ce20d286ec5130be9436e02181f30165412e014904aa1b3160c2c79034a1af07647db50d5a1a63ba485e50d3804e43460e1809ca19f42ec2a350cd83da4112865c18102da0f9a7f0cfe10fc14076327901ca0671b24361876320650c76179831d076543263c886110bf2144c35f50c7899609ba862cfe11121430e3ff8898a183039473f50bf9122390c7c950bd8c02151a85dc7e711311f4e3e988009efb009c7be50b98f2217ca85bc0270d6242d671f809ea1673ba404f50b18b82140a857c02f013d42b61be80bd0c4f390c42142f582a600940d08627059a124c13f83e702ee0bd2855c01d01113b5676a84d8a1371d2484d429789b221f443f88310fce0a5c0058074a153033c7f550a78eea1b1a093c025024e0ad2852c2d50759428e02185271fe1428601c863309b5427e2d284ec9e6f00b426b80730ae63cda84ec5ff0b71426e15483cc9e5f3cbc24b8f48a1330d0c05e504f8342413c0ce48e98a7e018427788e909d9425e03088729cb314d472c50958a56078405643ed87da1d42837d06f1d094246848811ca12717e42fa87430ec61caa848c00900e5423e2b984d6a11b124c0d05009806e4022845c0e121130c8c0574645840a08fa2e7c5d10b9e191432b872aa10f1b5c46e87fca10b0b3432a827ea0b300a4028904b0fc61f8440f8e4320b1420e1038f92a103011c2938ed2a0ff0b34313827ea0fb18cc728c68d1ca141ee0aa80889ef30bb47bc5079830605bc1f34f9d81863e7473748ad902222b283bc081056541d62c590349f3b125c7ce5073807e016c06a8e4aa0e3077408481a0a0df086c836c51903421dbc20c506b8fc61fac7da506989c2138c320817c8543))) (q (q (ReplayFast.packedGroup 6 0x25ac47d822907e6484a1b5c44f085a257404c813112da106c4ab8475012e1d7c1b5896906ee252c1c8437786d625a4227842d12ba0264098896d0836255c23a809506ee0de44a7892512920ccc90383990f2224544aa921510e2485a1b5c099026225b420d89570ebe113c216895d08ea025c35e894f08a20ee41b5886b12a63b7c1af86cb0f4911466dd844f885a25741b38391089b21bc479843c887f1d7c205443d92d60fcc3a9442d826225b404b87b912de10b44ab8481087a10fc265834b1d62243c4a3885f221631e41038d62887f04c44b687b912de10b44ab84810f821efc1a58925121e217c8858eb304a2096c9048946887b04c44b687c10f7e025404b84c109863b04228442d8132113c20d43b9877225941b58953087e10f211cc475077225942168239087b10f42534239826225b411c843f127a254c234836b129d0086098896d0132008400b8457109a106c3b3841d129e0ad43c984911d160dac4a9442d826225b423a889f077212a44aa896508ce08e449e4391813204c44b6841b12ae11d421e84a4869704c44b687b912de063e240818e826325ac39781310722088e7b989068263145c3ba850b0696088c4ae87bb0d7e1ef44288957012a107c218842d0866253c4aa893d0666132c09843918696088c4ae896b0e5e145c3ba850b0f761afc4b487bd12ca21444ab875b013202543be877b0ba61784355893d129e118419984cb03fd088e1a5885112ae109c23a839112ca088c496823b1d2225aa111c39112ca0d2c428895708ea109c04c809712d63a4411482350446251a21fc229047608d44968f55128d0e461a5885112ae11d4213843d087e0ee21a5c34b12ba0e444a98455083e109c226445586961dd43e4896f0696257423d83b910d60ef676f92028773185c21e8613012a025c22a439192de0d2c4ae847b012a025c1c883b9077a184c30b843d087e1156252836708a303d4492443f90de23cc90c896a887b0fcc4b543b9887a0ee44a743bd86961dd43e443b9883e10e41cc895487230e44397896a872325241a5895d06de0fbc4b5896f0696257423d8775013202543a887c911f6185c3048871094a107c21f81ff12790d2e1c8834b12a50e464b78757012e1f644a483b9072225ac1af872f07ee1b2c3a888ef1dbe1e8a1dcc48b07720e3c49243b98a2e144404b8ee506bd0d2e4b787570eea145c28580950a220ce4242845112d21b9c35f86cf1dea243c4898e9d10be222c420834b08aa370c1b68925129e0ee48fd833308c20cc44ab8955083e24f4140873b0efa10340d983bc88ab0e544a786ab1be10d2e4a4837106951146242875712d61cbc228894907ee1d444778edf0f4d089e0a9822688a325ac2288f7522211146369867b12cd11368f9895687d70fb44aa439f873e24921dcc85112de115c4b68757012a0ccc198841f089a1154228828112ba24f44aa847b12320fac39d83b910963a743ee8edf10da242488384a70ef63ad437889688e6b0d9c4ae885112de11ec4aa83eb094a21bc42789490e6a25aa906c41d09220eaa8fdc095073647ea83bc94f241a483a75ac39f012a008400b809704523ad40778965047208ec49e892d08ca41da90cc72f0ea1485e11483eb094d17be23485ef2429481e3af8475012e481c3d289530d960e1c1af5215813202540ff893d084a33e2909c871094d252e4358edf240e1e944a986cb06bd1cd61fb895512961cd41dc52118e8a0f32907c021002e0ad46a041f9825607e2906d20d062a3562906c095179d3d5604c80971ea9482e18a8d80a413062c49e52078d9e1d7c88851f3813247ca902c2610765480e3ab87a688af026422b841aa403222c47847fd8a6a1ff2878c03321e23b24850455f8abe0a62748c72f1d2147fe3ca85f8826314542858099012a07e40ff81310be541ae013805120d601d28fec3fd0e920a9c1e851fb88b60cca8fcc62b206d063e3af87a6828747e40c7405980ae016440441038286050408191f989f602e21ccc5170a1602541fe82a3065a0cd41e683990e921d1435f4ea98e9604c475451f7906e0b7a8f9c491082d096604c809503f209648f98200a3eb1e7436251f38256145428583ff03de0f3c880874b0be53eb610881d31f5a02b400e850501853b1e01e8ec6a3e30e0c73480a0a0a700f485590528c4f02f4313837ea3df070c05051ed86fa0fbc1bf51eb860a3d6a8f4c1f72399479e0f080b2a3cb0c2c0e680a0a07f00c481f51e385d20b4e33882d2a3c31e6c39551df85ba0c1c1c14103820605040c751dd81b644b28edc1d91cf9476618291a2a3af056c16e8070a3ab3f341a191d38c4e0df28e6c04523994746300854aa39f086c084906ca39b0c9405945578c2a155a39fc3ff07950eee39f83baa3970f9c83c82ff01151ff63fe80baa393018404351c786ae033c88451c580ae082405c4fe19fc201ca8e1c20502aa09a2845c35721153d4e00a8f528ffb1ff446e86d8a38314dc78c51bf840a09b60aa85ff04d946f629980510a9242ec03a51bb8fee1fac88d4f21897e3c82085c10b041e06728dcc3fd079546de0f580aaa36b071412042ad878a0ab212ed1232235092e12e824b11fd094e06482531cdd46ce2988e20a1cb141c8724f0b8eee1a3478551b1857a199630d86648417082c7c951af8a621bbc2a546598e16) (ReplayFast.packedGroup 6 0x479a911c1550b7119be3378686a443024c2e091d1243f44f444842b785d20ada903d2071bc1487646986b4a43704240ec8134a43304240ed8132a42f17340cf52158c1241c2909c53f00ce13bc338890301f244ca903cf2f240d483e3048456a41318cc18486b0a40f13d45b85093a1261462899c8ff22664422797c53f1e5e2fe2902c49303320882797c05b019600ec79748438dae216442151fba0e217d43cd8f7aa12341c43c68f7aa0e317e42fb858f1ef533f62e69090995717348384c918382071c65540c786a6031c24683ae855722e415581bb039233f2155c8b919223262150c2ab054147d615788190765196e00c865aa3e70bbc1e182aea04b013c8128f52a3d30c446c051cf8b8206dc2f4519f897e11c28ccc5070a261b126b0c0d900ce23fc10a8f9c8d7314a436086b90d8d329e6b081cd0392329a6b0cd61038e32b26b3cd67039a35d28bed17d1b11030606c8353042e03028c9c5c1169d2076804881d1fc5462e2988e2ea2fb0c446e95171898a0bec1d95165864245663ce86c0927b24f48045155806642ce8598548a14f14a43ce90a71e530c84794502b8a5240aa896c5290d7e144c2f94f3b8a0a3cea895c3c51eee0abc88fc15505aa01da889c15b2096002408d51118e1a464a1dfc2ef077d151e2f485ed09f613542a3510b8c02379a881c53119a533d66a281b719e9440606182191f39438679a81a0a19304240ed90c8a1b70424864c049078a04ea85fc5d11e09429e28985f8a14b141c28986c6a123025c4b381dd239d423e891809ca117168439543bf877e0aba83ec749079941de0a983e6a0df13041d747e18fa21f820a4c1491f39415e0278e8ca0a70f141574f0b9dd2474223bc3171e150fbe1f784768ff706b43fd4e718a6639c2220c52b222510ae220842aa08713d48b24193835e064a81ec52921911f6e1fc87da920b1bc44824f0f811e3c3a67cc0e919f1404601b91709fe3009c8cf4fc5883e45526c5c30f1b153a1e1878e8682ef00f40bb4f83862e3e0a18ec70d0639187e267901089a3134430f4fbf806e3efa4aac52d12a93eb60668fac9f8718448ac4fb98a5644aa7d5c04b1fe13e1e7c384d89f2314ac86d4f8b8a5647a27b9c0472315139e29384e69be70ffc6f94f558e8a440a34ec69d1f153cee28786c49dcb3b942a44f298a5247d2783c0e71dfb12fc1d94ef180c2254a772ceed09b13b4e3c886c09d830bf43868eb98c9e1a2275ac62b0d11196628f870d05fa03ac32c83b30aba143c3e086c490bb03b442e4eb38b9a075c2fc494b81d6252a758c70b1d5314dc7b34e9d8de21b5a107c20f04c93a4634686a90dad02360bc808c9cab03ac72a4e8b82f6447a4a9c03f12a5397602788729c973ae43704cf9a07a1c5c17e92050ab92ef610984b304d50bd6276803d013204242e682f51d090ab602482ac92df00cc821911a92db46747d5911492d7133c4734969808e3bf24b3c1dd1e5117f62fe90bc92cb1474303912c92c70c2483e495d8b9a078c2fd495783aa104c109819a92ab0cac057495381d6392a4a7c51d2331252e28f87110ab125260b88fb8928f0d0c736493d9d923f02496d079011124960bc905292330c3c48ad1d11dd247ba44fc0411ca913fe0d384fe90df14dc276486d81c645f20cec19d0a1a030a435c3391d9d217628f8e5c90a321d443f8e430fce4482427d08f1f4121360288f909097049401248419c6e0eca408c3a51e751f7e79a84190d361b123bec7df12021df23eec01920dd1f660ec81091e6d1ed62f4868b214d1e8e19486c68f07180427a802d0af6056c0df8f070fce20448484767834e415a39dc5370ab11cd629886ef0a911ba619c90a48dcf16a427546e38b9a075c79846bd8c2a43e22f7c5250c9a137a255c04109c112a62918ed2894b14cc85f90bc88b321d443f88791c861f9c44a80bb00ea0dc42a444578a56438222ad00902c5114629990bc889f010c059444d8c2a157221ec05b01aa422a216c4810ebe102c7e187a488371ba428786e287d714b405943b98212066a1d2c06b1f890e7e0728e7887331d6c3be43918e6e1d6c353877a82631cdc0984379813202541bbcbbd19f10dae3a5812f1de10966095825884731cc4116c3f70ea104c6356875b08621dea010c099026225b4010841f0836255c116894f084610a4217895d12aa24f411c8ea9220225ac4888963125a23cc1fc8a2c845b008420f822d12ba25ac11c891111e60d2c4a4839907d50d2e1fb875284730264098896d0042107c20d834b12ad08b6098896d0042107c116839f0d7908b6098896d0042107c04c841b12ae10844aa8425127a4404496823912ca08ec1f88399129208b44b7848112d20de4255886b1dbe481c4924239813204c44b68021083e106c4ab8425127a185c2f7422d813204c44b68021083e106c4ab87b90f6e1ed44ae896512d625a4212842308ea108421e83f3127a253c4aa88fb22020e64438892d129208ec1bc84aa804310b44ae836b004225bc428837680430084098896d06d61e4c3c1842d12ba02643d0823912ae115c4268459083a1cd449e8493128e08b483b861704d60e943e642398ebe10b44ae847b06d6217411c402186d610b44ae802106ef255c226823886d710b44ae813112da026420d895708ea113c1b5896f0f6e1ed421e89251d66)) (q (ReplayFast.packedGroup 6 0x32fa0aec53f00b613bc33889031b6e18cc85086b70ae616e43ba922d20f1055e29f805b09de13b403c80331bda465c3f888d3061e240c3388e670b5a41e40ab87752459055e359868d1bdd040634691970fe2234c89c87590fda2034423830f0376040408e823b02ba055c1bf838306820cf487f4101820203fc2e3419382f216442dc416b832637140b586ef1206371a126c5b9223e1a220b5c19312060f0c03c819302d6371448184ff00661524449889710ee23748ce84d90ae614fc0338dc72356198474883391d964424129824c89ff0f0c8aa42f59e1a185c4e8419380f20bd437a8033232e1fac449854d061e45142a48f230bba1dd42ff852f09f645dc3f888470ae605ac48180671c5e17dc1b981e903ae3ffc70891031a7a0ce40c9842706fd0dce0f785f682d701e40b5809b24250bd603c82f512063eb427f42f586e605ac03c80670a7e240c17a86ed2356185c33884ed0b4a3c344e8c7cf0f9a1d843d990ed09323b2a17ac90316e600cc27f82f5013a49444498877233a00cc26c873d0c5615cc44a87e5112e2374185830300ce0a046f88dd113a214c48d5912b06d2198466886d70aee1a4a17ac90305e9274618583031be237444e8917689ff00cc27f49d18066224c44a88770fca467426c80770ae618ac08c912b19a10dce03c803306e6240c7d684fe86e70dcc3798efe86e705ac03c809b01f2240c47f9109092e14fc033803309fe0c0c8d5867109da275c2d2867b0cee2674157837313a21c861fd83e689ff027c17ac7eb112649420b5c05b02d60bd470189030e4201e417a8e031182364c03c82f51206016c73381791a9a342c3f584fe9a173c0c66244ff91260f0c2a442f58a7e016c27685a509de01e401982f50dea0c3c4609197228a1fa43f585731c82224c8bb85490a9a3c8c2ff87750bba240c7178db71af248cc733867107ce05e49158cf31d9608142e284ff1a790bd648180790a7e016c277803324a2224c3f5903f013a06948db8d491e0643440d48cc11b620bd468551b780f2240c92888930fd6016c7338179236d49b617c8688a4d718ac3ea51b79ab23c0c6684e47807e391a7d6c3071b0d1b7602291b687830f0409b419d833a3eb2340c6dd0dbe1a02934c68d0dad22ae45586b68fb705043ed419d802a0064066821103a60672933c5c10af606cc2f3407980f22fe4932c903019a49260339249221146de19291b6a4c70c343bb86b6a4c30f04203421780b605ae069853f09de23fc3388217042a3de40b5808aa4bf034c0bf808b212e0bb4899525d83d204d292dc903184d49660ba81e7078a04da92bcf431c95493636b86612355093612685b8a35714fc27746938d2646aa903c50d0a0a0dac7aa85f2a1af0dac1e787450bed3d5e3ca87ce9e6f0bb483b85b69e5f122c1ae407980f23782784c7750bed2fbe0aa813695b3008c09948118b222b62159c049102101e6797920717de0acc4818079078714c4702407985664964481807924b63c221d2d1491cc101e61598d5f05664964481804516ce133c04b8f091126224444a807910ee1f9489785731c0a493492b8cc5021207647ab8f370786001c89e85bb21ae0e942e252579c024904691524d8f063802784c5490e431bbc7024079a4b20acc4818b67005a0114267889311222254770807910ee1f9489784d90ae618ac70286ef0d1a3c24390924c9e1314ac0f085cd01663c242fd524d8d1a1bbc7708cd9249a16ec89e80931a1d1c8634686ef0a56495c8258303000e1acc89e87750b7640522e3c5c70e41496e44988771cc235ea92cc2b31b89491e4818d788567355c15992471bd949563808680a49b3e449268f0986063c22923cf871b093bfe4818e329c2721cc70942b396e237b437a89030566491c8bb8eff1bd5491e44988a71dc2495492386f51bce18047498dcea48f00b443b84d90c5644bc2b99247199d49563c18de68567240c15991771bdd0ace4818ded16e200b4449887709b218ac8978573112a1f9403c8ee111221bd426782b31bde1a3492a8cce856714ac37a80452096001c6f7868d227a16ec92b83030d661dd42fd81a5014a0acc13c9132a4af056c03b82d5008a02cc15781a5076a444a92acf9103e60c0c35987750c1217da929c66109dd49468bb8e328567056c8898077076a0b5415951758ae645d2917d22f236948ee022923aa483024c920524f8a622e4a749c30d0eee0714749524d8a5607cc2fd5247808a0c940f883c50276008c15a4115822a1f425f7d24717dd3e1e37a8f86a48f240c5fd9207248e0ce437a8bfd0a621a348bb889711ba1b5c925c66115af14fc56b52498a7e44cc16784eea48f3cbc07c9108917b22f431c52458d1a3792921c05b1d8d399e01f8e66a483170489e523f90fa48f646986b69d573aac171523b864a48d291cc6011c01119615183fd08ca0f2a91bc1f7065d48d60f880aaa467060c30485b8a40b076c0d050ff90a620cc1714f5b861a3d6a83dc14d240923a616a907a8197032c01d88e89f0f398401c8633061221e487f8f86a463054c110449189220d72917c37f1f8f08147e34ad9878a2b62120c1ab0481204604b81dd12ce042409d821904362042916d22b1d96123424d87c8a457126424587c89ec70c347b152258b824892914c3392211489e0078120a44b06b42f351e78a56) (ReplayFast.packedGroup 6 0x3f060ab88dd112e1cd2764cfc11d923efa943c6330d614a163588e7709b542d685a86b6a47b48f43f844f180c213c23cdc7890f363dec39585830b423e842b89283803a13b2940c8eb013925261788f5301ce25225e8c61517a13f2e307851d0bf13c7e028904d1e3e055416a82651f960ea27f0c0511fc149fe047921fa43e1cd293ec453034149ee43b8891112a136472187e5233549e63f187f7224149de3829048a4eb182c1b952738bfe45ca938c5332296430c05e50e180324382937c33522e107a6307855b03d23e82934d05316d149768298c649ed33c947b4904ca48b23ac79250538632414a81cc62b207148ce29990b291d714d402887e90fda390c3f280b9017623ac03950b5806642d28dbc8c118b917c6315896e86a33e541a885f10e2a18645b6515b8e2a14f4336915b227e46dc71b45f18be20d4438a84cb24664914019809f0fe2234c30b87cf0eea2e4c92ac68d0dde1aca928c68d0dde1ac2927c61724461f3a922c31516b948ce38a84cb22b60bec30b87cd0f5e416c439521986720eaa845c8c116b917c62f886110e2a132c8b582f32432422c18183ab0f9a1f3c915c76109321eca845c2f30e2a00cc04f87ed10f21f343e786890ec218ac32184db0ae6422c2d8515b8e2a485a88cc57321db44642a44f419d6a1f5223bc20504d50ec60e6847686a345541d8835109ea3d042f8920b0be2014438a84cb0d4200cc2698f250fda1f948ad86170f9a1f3c3b0922305aa01c40aa85b91f921d0c74085670b3e079c8765223a3221d04344515b8e2a132c35084d30c2e3c443e687af22b60b5403881551f92169471b515ba3221d048ad45f18d4217c27a0c35109ea455463445f18e2a132c30b87cf0f9a1d8417986890d0e188432986710e561e7c2d083191f920eac24c90ca86a3455438a84cb06a217c4460922b1e812b660aa85731fc91a0618a8c568be30d4420ec8c118c10d461d891550e2a132c179841d0be21a0418183171e860eac6ef8dcb06a20d5430f8ad9199517c620e82f307621c5426585f106060c5c1d58c6b18ca0d441aa861f185a2b660b382ad03ce0f1456c45f18d02107617991550e2a132c20e922306063d0c1d583390c2e1f343d08de500a200cc34685350be21ff2911c41d1e8301440198f25228a1fb42b987e500e6185c911441d8762455420e8c688f97194c3a282ae883b31c4019808f099e1cd434685311126224442a87eb10ee3ed426b85db18d50ec68aa8715099618441d88317083a13d43e5441d87620c548aa8715099610747a0922b9b023d0e028830300661db419c83ab05aa46f403a86a91f4d3d0618b83030c221c5426582f307560ce43b687cb9eae372a3b6c051006614cc87e85f19d9e1aa476a441d87620c5c18a83030be2315c3088715099645ac34e82f318ca0eac0f7879522d23dec1a883550f961db420e810b1e8117c61d8831722aa00cc6348c710e6a224c43b84d70ae63f0c63243b18c221c54265916b22aa1a8401984d3013e1fb43f283b109ea31a40288f4324323c443e691910f5e0b5417582fb00e205542dc8fc90be241dc13452198e2a0bcc90bc66d0d0d46de1aa87af08353d0e0288033013e1fb43f287f111a6184438a84cb22d61a842698f430f9a1f3c3b0919105aa01c40aa85b90be243b68768268a3231a2434386210cbd3d0e27a871505e61f3c34487750c56491435a43b18066027c8a28f4307613f2e1028339016d3d0e3f687e50066014403985730c22488a72ec20504d123ae0a084830b4f0d1447543b18faa18ac019809f0fda1f943088715099645ac1d891910a7a19b492a82d5071a01d4372841b009e3d0c3d784f30b4e38da340c7d50c561c541799048876345142b98fc30066027c3f687e50e2a132c350809b23220ec47e582d51cba01d21d8d1910faa18ac308871509960bcc1d886810f9946464608033013e1fac44991552322317439a8c62a3231f548bac62b22af1c54179868892db21dc4b651558e2a186630c91909d77163c75d43598e260d628a4c713232944ae2e681e30bf1447e3898688a1ff184c2dc4fff878a48627aec7130c2609327a5c51d0c0e3d72306c51d0c1a3d2a77fc1af013939ae7748fb49c9300cc26c919d0c5645d2708c6ef0a6245226a1c6ef0a6242ca685cd6f0c66350a5cac2d5076a0aba4e8c1f522ad170e2e085c2917b05e473348b18daa1e843e445c79e1a40022a6c6170f9913fe0eb921689fb182c2c885f6878705d42c8925c822b0454039427784ee22f2129c5c51d9501e603c8de08477123c266407980f2370a0b5c60b04cd01e60b584f500f21bcc37a823b12062e5211dc0790de61bd46f8853f00b63922080c90b0f4901e603c816b09ea00cc04784cf020208a410b80670a7e13bc330823b061e465c3f887e90fd6234c46e88931206493c2a58b930d1a44f40ab86b30daa1d641a085d70f4e22c4301423b842e13d45b9415d9cd6465a080c07902d613d4019809b1bda465c3f888dd020203e4033853f09de4424481866106722e4c0abc53124d1040603c80331bda465c3f888d302d6055c48181011af2258c6a34101920600cc8cb87f111a6040427e8531241236da080c033232e1fac44987ed10f21fc446987e9061e13d404784cf0a9647442ff815d227a258c7288daf09aa18c431681010326)))) (q (q (q (ReplayFast.packedGroup 6 0x24b47bd811b01fe34540f1841303410efe0198dd3034a06ec0d481c3199a32541df84d910f222548a591730dda17fc2608f56877f173403982f1007e0c0c019862b0d520efc158865b107e452c13c81a1092641dc449841510ee469c26b85730ae123f603982f1060630b463481bb1e0640dc3f5862b0d52224c7a991ad10e631c22d3c47d02b201cc1818351006623f46518d530c3e374c6aa81a5035e33dc2d38879112a452c37790971ab5169e2e682f1007e13643158f530562196c41f8e6704f20684249907888fb056403982f106060ab400f88bc82b3056423e80730b4e0c546c08cb51c5306ec6e945a7862a317461581bb1e0640dc3f586a9112646b42d34dd38066027481b87eb0d52224c8a54159862a0d440ac8d4118ae36046c18cfd88a23ba4868415980e60c540fa847d02b206a482a8d0082b30c54019809d206e1fac354889302b2169c8a5920a8b4f425c6314159806602743f58893206e1aa48d6920a80e705642d3807305e620ec3ea49bb8382070c5bf483d8e2e3aa241dc62b223d05660ac85a700c60d44179883b13762d5241dc30300e61c5c2d382f307560c5c031835116aa2da441d90370c561aa435682af08be117454841598b4e018c19c815905e620f44ddcb6f0c3e070c5a189bb206d20f603185a705e601cc38b831716d20c0c019883b013a40dc3f8862b11ba3d4c41e887316e920ee0d281a903762d2c5a190c9195620ec7a149bb8c5649a241ec62b1ece14bc7c78e9082b3018c0ac45a780c6422a23ec351062a350220ece370d110d6602885350416169c05d406380e6018c063c033013e1fb43f291450ae61f543158f5c80c701cc23e841d062e0c0c1a8809b0e2e0bcc41e80dd0a760eb41d9834f00c640dc31586a91ea60abc4c480c307f611742e2835903fd018e179871701ba0eb41a7853b018e06a40e181bb1376331c64a918d00c644024ddc53b137634446e6851d19f926ee179871701ba0eb41a7853b018e0ab48c6801f018641dc276483d85e6107418b8303006620f404e90370fda18ac3f2880d1376333c18190370c563d4c18b836724ba414c71488731ba520f618181bb107a333a7a1c51d0b9a0bcc157865b0342114c7b6483d838606a40d282f3107a3a146888dcd12ce173465584931e6a3d2a742c03320a60f14156862b00461364099887f02aa1f9c826483d85e6319461e8c6b24ba32ac41d90da88fb23046c24191a106081c27d8191016e0aec23e883c9c5323044b6c0332501107618b830306a210744b680dd0e2e0bcc1d984c11a9d25b620e831711820d441b380330e2e0bcc7148c4b1946187c6aa851d0c0e3d9c768852f0a1a25b46ad4e29860600cc6258d4f20a60f14156862b0046136481b887f034a1f9c0998155209925b693c88eb12d926ee0ad89ba9a87027c3f588930fd2390c2998f69172b3e4c1199172967300cc0dd815b1e0640dc3f6862b0fca20344ddc077172a444a49cc681229520fe18c81e30cb63a1241dc58b0b3a190c3b6c4150e5501ce0398de08d471c541a4407380e62dc20acc35116a901ce039815905e64434172c62b05a71c54344407385ca0b4c4818367016a01cc6f742d385ca019c0ac82f3062e0c0c1a886a305a63b2c92382f306a200cc39a88930fd621dc7da84d90c56353c1df90530b8a328c0d78cf68d47019c1a8833906ae356c34685310dde1cd444b88dd24990566172890302b10d2626083aa82b30d9c17280b5083a01cc4608d8880e700cc04784cf0a6249fc39a90d51126225c44888950fd621dc46e87e51f6a3c0c26c84d7035218c42b1807300aa0d2444e858080e701d403981590b02226c44e810506920ae43e8441d91820d446a043498dde14c434688c5107e19940ab86d5090a0d22172c2e516da0b9404d835101e246dc634841d0066014479287ed0fca01d416a87d50c5623041b39277248a38a220ec8c106a20c0c18b8dcb24160bcc1d6870500a200cc6a98de51efa14d4665927920a621dc81442e5a36e026c1a880f1083a1a8c17287d50c5600cc91986ed1182350c5b182f320922e4a172c8c106ce00cc1818b5d05e60eb41d486ed2296224c43b84d90c5618c43569269055e20644dd89a105760b944fc46a3967210761b38033011e133c460841d0a6601443b68f43221a3da4792914524663bac49c83f50fd21fcc35182bb05be390c447883b0172175445b82330c053d0e181841d0a6623048db809b06a203c47a182f3075a1bb48a58891112a390c3f291209e870c5c20e88c10e2a3d0c2608d7c8d0314cc4498891112a1fac72187e51f6a3e4c115904c883b46dc04d835101e200cc340910d0c56350c20e82f30e2a4124646506f8e2a41ba340c3030d020bcc38a83aca36f4a3c5b6928f0e2a026c1a880f1006646dc02892911e4a1f543f6862b0fca419403a529181360d44078928f11824a446c051b78e2a46dc1798f4125230c0c18b928b0982372a947c71501360d44078928f11822d741798f4111822d741818317251613045b4528f8e2a0ce404d835101e21db494782f313ae1a1c377866d18e14a3e46083390eda1c544eb915b0dde318a47ec35118951db601985330eda23f404f528d837640da934c31724d10d461a880d922120d441a9835709961c54801528b85e61c541d9528986320efa756c3f71d59) (ReplayFast.packedGroup 6 0x17e17e892480bb0efc05e830305fa01746e5853300be1c346a78083807a00cc0738171075a020c19c804f01761fdc3f58877013a135c0d285731f11017e0398f951ac9017617e830300e6056402e870d1e0e354a02ec03d1ade079c0738171097e0ea40418265003a017c02e849702ee0f9a0acc3030fc21c346e982fd06061f843868f070a6600cc0d28b811aaa2dfc0ac905701752e06386847d214e18ac2ff84d91dda45ca5bfc7f71c8621dc44884d70bbe45ca3f0c7e105fa01cc1818033013a1fac449914b0dda3c1c6ac47e186060bf40d287e100e635623f0c0e702e212fc783826507521bb4102833924e10efe1df87e118c916ce32785a39ea622f2231c64f20a50efe05e803d060601cc17e83bf189a31ec07381710e1a020c7cb83b2877f01cc18182fd18de1c347838c4a84f7341481b41698fd649e205ec09b017a08a4078830300e60efc6e58463050201241798b7f1702193c888831d05621f2c13c827b1cf61dfc3e0872b0b4605a42c385b2970314cc0198b83046e3fbc93c4b7f85e6012463d870d0c9e444418e83ad0562122c13c847786ca1ee478b8ff888c702f41df8dcb013608a407883030066319429984630e1a2e0481b809d0c561fa43f687eb0d82390c3f2889308ee11443c88b7e97032da411bc53300661a0411b917a88c7372c039893917050efe04d822901e20c0c1df809b045203c403987e11702378c5b6870d060600cc2678c79206e0274473906b0c561fb42b982d50d821f941d9904d08c6117c5f74c79834a070c6ef8baf8e1a0c0c5d74b8186062e0438685a718f2374e81b862b231d31e618181a503862dbc3868baf8f3a14a48cc8bae8b4f0c0c386853300661a0486a882322e6136411b862b013a41ac23e87eb051a169a5c0c07316e624e6299830300e600cc49c86810dda45cc41184d9046e027483587eb051a3d2a11bc22f046e3f825abc62b0fde1fac3608e6311261dd42a347e180e631bc5ab87e1206d2d5e38683030352070c6358c3d08fa1e742948f290c9641d44ae414589b218ac0248dd3056209e47b640bd817a372c18180730066026c0a2828105e62e0462680f11aca2d5c299870d24f20eb441187eb0672135c04e915d0ae606940aa901c970331e45c082f300920c0c6e58e5d0c9e0ac413c870d0a6600cc7b68f8f034a02743f487ed1c861f9476784770672096c1d54f8f86060a046e580331f1e374a7b6c1671eda12cc1d94f8f8a6621427b6c15504be48648ae4f5d8efe1caa78fc64f0cb60f0a0a2c0bd028a353a411c87510fe390c3f38476828b02f46e58c651cba2da4181870d0a6600cc0a284d910ea21fc72187e71d9e450419c82d5104505162998033028a0694682c09d20d61fac1469278828b1c34181862b21ca14cc0888033011e3c7c6828289051a41ac56f8145036e08147db8d109a0b014429980331b3649e43f58877013a445c26b8d050bbe3d747db4f1f8c563bbe386903c9cbb01cc707482389960eaa3ead04d0a6645cc05c81550bfe397205ec7d51dde31b441180bd0dd300cc26c8879112a354c38691730bfe13043c987ce88ef45043748ece817b3bbc181870d097e0ebc19c803303ce136443f87e710ea390c78f8879112a2db42999173017a17fc23b48238066136443c889510fe1f9c43a8e43060601cc4118b5b1ade393602891410a66452c05d82d51c99208e01984d910fe1f9c43a8e43060601cc0f384bf1e3e208c5c44eef8066136404d80f103ce12fc6368f6d0e1a378443f87e7060600cc777833907560b548a08b709ddf21e444a91730bfe14cc43a8e43017a08147774f6d860601cc6f18823897e079c43c889510fe1f9c43a8e4300e600cc8b9914b0bfe1bb45b9904d2386208a7a5cdab0a663d2a7a6c6ed0e0a46b464747d58c560c0c3ea8f4c9ebb45cc7abc20521893d360398dec9e9749e45b24f43851a41aa0a2c4cf00a2051403a87e310ee004c2b284d691931c344644e9180e631ba3f0c62b06061f82714d06b16e523ae4758b649047014405b807506720b541d541cf9c863b3a0c4c5731f85051602880750fc6004c56f8189028a073c08288228fc331bc3eac70d231d169e93c8b608313014456f807503121f8223ec70d22b110f67de887c829300f4043905f011501ce03982fd08fa00fc0a480eb0e2e395402f805d087a0c0c9359178887b39ec1d9414980e611f483985a700660d440a48e910faa372c18b80a30fda21e421e84d88b4f169c748814906a20c5c6638c651c52353a748c07308fa018445e4dd389b2135c3158573203532561a88d4e99231c5447eceb509b120fe0308e8c8fab32446e5447d88fa169e3ea843d8c5610f4039447d9f06052603981490faa18ac21ec2fd05a50f1e0ed8fb682b30ce43514149829201cc8398158877f1304945414980e6056418183bf0a763d3402d80d50e2e0bf41d9808b097205221dfc31500e6056421e8d8906a2350406a8d810dde46b444987eb1e06490c65a41e38e3246520acc30300e605640f182f1007e03ac38b8e550766463402f805d095a0f9a0f1c07302b203ac35084d30e2e0bf491181e2811b03ac04641e393ae1aac4ec415982b211f42d3807305e200fc181803311fa0efc66581bb0c3e3c0c81b8ddf0fda18ac4068f5305620abc32d8e6704f209ec1da83c702aa)) (q (ReplayFast.packedGroup 6 0x2f674d8d0a811b01cc5c8811100663c9404687ed0fca450416a84d30996493a046d14500663c943f6887909b21cf47b487e522820fd43f48e4300a201cc267808f0dda1c149198e2b1b5614d416b82870c5e3b3c05c87d1068e05042b283d91002200c446818d0d2a2152041c7ed10f2136431587e520ca450202ec08300ba0c0c04682fd0cb216cc3868311060600cc62b80bd038240dc04e862b0fd61b0444981450f2236ba0a2c4511b5102f61888fa91a810236041870d0606017418884cf06ce31b40a2804905e6193c88890e50562196c3e582790292147c72f808d206602f40198d5b16aa4a040d281cd041e35520a4c14500920bcc18180830c9e0ac413c91110e1a026c0a4822901e20c741d6848b08ed0526181805d010605140a482f3062231b438683670c9e2dc4019809d02224a0474d90491bc9052617991110c9e47cc38681a5036a07340a487911aa90526024864f056209e487281491a2e3a0c7db414980923c7a0a2c30300ba0c440418c6d06ce051428f8149038205620a4c083028a147c181805d062231b41b38149039a056681b862b1ff612e45ae4149828a0c0c02e8311010631b43868d4116ba07a46c1414580ba0c440418c6d0066051404e87eb23d22d742999278828b1c34188841f060606d40e68d011b0632ac4b3852909261f7a05ec1c111ce15cc2d080bc811b193c28f8ff905e61c34076831d075a12cc1b240838606020c38b814901061c5c02e831100e600cc1b3808d03823a4481b862b028a0bcc5b99281209237c20a2c09d16ca23ac8358db905aa4122046c0830e2e01cc30c8d5881070174188830300e6023417e8083038240dc31585a31b69020e03983030622051417e81591bc63564299808282b301cc6c38159129235620acc6ed00e600cc31584d91f5221e46b78895229505167d48c52811b01740a281c1011905167488073006640dc04e87e90fda390c3f28de316e614cc8cd408d80ba01cc0d281b5039a31bc0468b7306220c0c039803322ce378c6ac82f30a6621440a2408d80e62dcc3768073013601446f18de9104214cc4b38f572295017602e81590e220c0c04680eb05fa0ecc4a5855d0f823cea046c30302b2017428f808d02ce0d9c1df8c65206e18ac7fd845308c70bcc8bc4453a2fa2da47a1896c877f070c0d28dcd0e22083a0acc08d02ce0174181807306ce31ec38b81591706052607582fd02910566181803302b240dc835862b05aa0a346ce92811ea6384a0acc1a50386083c705408d82b2023402e43a9834a47e20acc16700ba0efc16a82eb05f605646368b710a3e1c5c181803308a6450483587e3034a06a40e1887709b2135c315857321ca1b043cc8d17021248147db841320ee02f20acc07316e601740b383bf05aa3a4438b906b075205621dfc3bf18da2dc40b384630606017428f836708ce40dc835862b051a3fec25cc96d1b6d119e22981c31bcd114e38b83a8877f059c18180731d220efc02483c5055a414c01186250c56194c81b81a50352070c742813b16a22e3c2c5876d19550efe0398b7306ce01cc02e81670e2e3a4401983a902b240dc835862b051a4a048248db8875307d4107c5910c0e3e847b34149875a0ecc245814882cf083c0b38d4e841f455402e41e981da00cc0f4855b0ae614bc41184d682cf01740b380eb007a0c0c17e87171caa0ecc25684b91f19059e02e83a902ce147c10781a503ce114c17983be841f059c28f83a9041e114c1799155077d114e28f87170606118c02f83bfa06e0c0c1b3862b1ff60efc146906b16a90efe0198b532502352a107c167041e147c1d487170066119c16a82f322aa0efc6a08b5508a645043158fa688cf059c107851f07521c5c181803308c6017c1df8d4116aa0144229862b0c7e192c26c88751c8642fc04c8fb7040a02e429a8fa31ab5114e02883031ff643946ad8fb70a6a081456f80b9051a3b521dfcd5504cb06dc67b420f8a3e1c5c181847d0f3a09920b3c3a900e6059c0d281e716b641ac81b82d50c560a348298d4882cf0ea438b807302ce119c16a8e2882cf114c03983bf124a04246ac80ed097e255c1758e3702ce083a492c0731a3606dc6f447e19ae606dc67f4467860601cc02f8b5b1d0a41ac8c3903688a71c5c03983bf05d60c0c6ac80ed097e183c2ad83af04d6125c72d43bf8e2e0c0c039805f1ab10ea638b8619189502f687290ea80bf03b477e405d817a0efc02f805c82ef00cc5c0405f860601cc02f8dcb19fa383c3868177034a40dc31586c10f2238220bbccfd1c121c341818033099e14a40bb8d110352239c81b809d0ae618ac3f590e5112649cc2fa41778a521c3418185cd12ce32ac24981770c56136443c889522e617fc3c885f882ef3cd4360405f85fa00f418184cf00be1c340bb81a511ce40dc2b9862b0d82119c0bc8453027105de17e803d099e05dc5d783a911ce15cc0bc813508a7007474643a98386377a132cf290c7e192c8cc8f3b0a2e17ec2c5902a82ef1c341818dd300660c0c5c0853305fa1c3401e81a90386345c0bb887510f2390c44a9173045e415c05c41778212136426b862b0ae6439436081a108a604ea02fc0730066133c02f81a511ce02742b987eb1126389c8b981792139017e0398de300e600cc02f8159013a1fac44984511bd1056603981c31bd1) (ReplayFast.packedGroup 6 0x1440af8f7d194d0a261448b6906222d72144c07306ce01440af8f7d038e353a0b4c61f02d22dbc30f807306ce057c0e38dcc82bf00cc267815e82d30c0c046870d02d20ae40e38b6882d301cc01984cf06ce057c2998033034a05a4315831d09b105a6777808c822f0bcc157881902d20f3a009c1590c3e0174046827706061c3404d8177002603c45b783030752004c38681770c3e169c6aa40138e1a0c0c0bb861f097e2dbc30f83030e1a00cc267808f00a20afc0d2835909b2135c08c8117209a45743f1833900260eac14482f31b050ea638682f30c9e47d4888427b860609ea148c1bb038e313213bc2770c3e31ac181870d05220ae61d490368523071c63242778c3e0c0c13b8b3b04f708dc13d42778c3e0c0c019827704f6313c0dd8f03167240dc3f68c5f0fca2034148911284f71c348b2862b206e06ec62542778c3e0c0c6358237897e1c34294879d22ca07bc88890fb0c96467c8fe83d102d30eac1ee82b882b30454046805d013605a40788ccb0e1a05641df827b0a6608dc67e8ca704ed0efe29983030e1a00cc5a1882309b20ea63158ed282b30c0c0bb815904f72d0467e8b4482b30c0c29980331046056211bc533195a08dc13b4177a2ca0ea40bb4169a1be05a46654277806609ea0b4c3bf168614cc181870d006605a48b983d904ee073466643d989960afa13bc1a519ba177c2658276877f2d0c25f853306061c3401982bf034a0d6426b816922e6177c66642bf8a6641ac7da82d50fd20eac721886a84ef0d6426b4169806649ec449411580ba30b2046c05d011a0bf408a871702d23d020c4c09f0fda21e447e41698e2e0bf40758303075a0ecc245808b080612742ae85ff02aa01cc4ce81690c3e06240dd8ea083131c5c0758cf90aba181c6b9416981d63e344a98cc1051a0a2c4ea8e97138104560398de300ba02347488115077e0bf40b4818904173ad481b4189877e01cc0dd8d5882d301cc376914b11261fac7818d58822b3e54046c073172201740468e9100e600cc267808f06ce01440b481891ed23c948a287e90fda1f9443c807509b20fd439e811519e1062638b805100e600cc2678367077e3df430f8d730c0e3d9c0af852f0066069418e884e82d3014402e807301360d9c078816903123df41058d6e8313031c673416980e605a40288f7d1ab105a60398cb119ce24e429982371f6a0a040b4408da2aa01740c4808d00e600cc267808f06ce027c8a287e90fda1f9443c84d90e7a09dc5c48ce7050f3da4028914107ea045213bc22900e60d9c5c8820b8066027c8a287ed10f2136439e87e50fd2133c0478f6900a245041fa8e9b022b04540a4c287029102360c4805d00e630dc59f8c83011a3d34019809f0fda1f9443c84d90c56082c832807684172b648a2418980ba3a44039818904ee082c673861f1c49082e019853304f601cc10584bf057e187c0e38e0a857f337c0e68cec84ef2d2430f8b8e841706942998033099e023c028835909b2135c39e820b0232045c8268ca50fc6004c30e8289057e09da105c533006633b45bf85df233642ec8b9418980e600cc26783670312082c5c48ce71b96071c0afd03702be239a105c0730066133c1b3853307b240dc473809d0fd21fb472187e504162dcc0afc09d0fda1f943f4873d011e0144835904d022a0a340af43d980e60efc0e38dd0863b014401984cf011e21fc43b87e724f241348a0828302261f5a0c4c4cf063a0624473415f82be052218ec0731bc60c740398b730a6607bc25f830300e600cc267808f00a20d6426c84d7077e046408b904d194a1f8c19c801307560a241798d86877f01cc668435980a221d443f88791c861f9c44a87d4863b01cc01986ed0e0a0c7481b809d0fd21fb43f58e430fca224c8a58b891c5614d48cd431d80e6378c3768073006614cc8a588931122225443b8e430fca136426b820b023241345b9420ba3362d22046c61f190e00cc44988950fd621dc3f29011013a135c63d81a5023215cc93a91630c16013c7d084ef0cd61e6a041c5370aa90176041808d00ba082a041c08316e10b7e3868ea88107020c019805d18da3c943f6887909b218ac3f2914105aa45e215cc3db06c9020e0468c6d00ba044415c82df063a2db4386803301063c9218ec033013e1fac44980c716de11445aa42df80ba451416bc5731fcd04fe386813e857331b4046805d006640e46f0870d0a663bac8a285ff0ae6083e3c8912c841700cc04f87ed10f2136431581e985fa1c34344419186421b043cc9032831b070c0e68c4c82cf456c646415989b218ac09f41458c2e093209fc321231d041628985fa81f714c4646408d811a02de17e883e811b023402e8e91028a0bcc0248281022201cc01984cf0136023c1b38f691e4a01440aa87f10fd21fb48a2885b1c8639043f288790ae6450426c8e4907ea1cf41da83c502921f4407d8565027e04d40d2816702b216042e9810502c608a40ff8187100e2014452883910c218e416f871d07ae0aec05b82311ba2104422241058e2e026c4098105030e18640ff41678222031c6f14159827e0fd444d88a3020a206c0b183590321052615c861d1069031e79280331a863a6a046c05d011a031c0a2c073172102f6841820b0fa50236748805d00e602345c8811100e600cc79287ed10f2136405e8d431c4d))) (q (q (ReplayFast.packedGroup 6 0x3542d9814b171908fe1c98eca834f069c6f08063176e019c29f84ef1e3a025c11f8243235e224c3f590d31999090e3008cea847f009c377868d0a463dfc8b6858d0e7618ac2ff91af11261fac7708fb5013e1abc0e081a9062a1dd465c895d1925069e0318de10e2e056c033853f0dde14c434680971e3a13bc33087d5235e08fc44b8899037e069c46e882902ae1b5419c8ecb040a090c24e853f1e3a054c3d0806709de1b2c04b8563178e086c71b87888fab158c3e9423f8dde46bc44b88991052237411f8fc702ad1f4e3008c1e8ac71bbc26985d30e7645b42c685ff0b5a19dc33c8a07235e2824497893113fe2244399913d07ee1d442b188f1113a15fa39dc66b0b421cea3e5c88510ad1e2638a80670a7e13bc33586711e3a16942d087890b5a1db239dc52322da1634328873a8f130f9c34487c7080e1954328878f07a51db673d90010f9a0d4c24d8eca8e773dec39587630be5018e6f0806301aa2d0c39d80d5166d1cee033853f0dde14c43468f030fe21fac78e84ef11ba224c33086710a96055c36a85ff06721e8476581531cf63e92031cde100c633245f9871782b6019c29f86ef0a621a3478181bb0fe21fbc3f588dd104e224c2a585ff09de19840ab86d506721e847658205047a12747d240638dde14c406a84f5005a018c18e8549112621dc26c862b0e2e455c5d54717805a13d437785310a92224c43b88950fca056c03b82d519211c462e283e706a60322374ce7b20011ae692088908d2b195417992688c4b027c8f780a1006226ec3128b608cb3192c8a8464985ca4942223c49d088d18e6025859509c90c660d48d2a855b012418c82f3078a04ec01182ac8c4b0bcc32a905286b3010c1ac461d87fe435a16fc2df0fd918663878ed28bdb1c3c2c045b38c0209722d3c2f30e2a168e32a86888b0318243c88529225a436435f427b8a5209ea2b2cfed0bdd157e3268688871b03241c680c2880723cc364414b8b1a182438a85b90b62052c0c283db080640022adc78f0f9d14be292864d0e1a17bc2c2819089ff14b484444d18212481213ac27509a113f62958097212a17340f087dc81bb03748a444b98eee17b2259c74507a511f60208ebe88ef00c48b74467806a06f41db811a88a70c5c18a8d9885330edc14c43d9877e2ecc01a8be4877f00c40178cba875f071c1db855f01450ea6405925086b30c7c91a431d9c22398216fc87909b50afe3008bda857306bc6934291838633d2144c61104dd0a1e64b81b5039a326202ec0330fd621dc04e84d909ae069402e4283a0fa4844360427b8f3a44aa13bc78923c109b632489b0846f448c04f41899f06062206ac0d505fa022c47f9109092e0d3c83c418d831a313c0e08c76841f079c3ce84fc8417082c0da81cd1a71082e69481b71c1507a6028904a822703b40894189a2ce37420bbc2af0cb649f20b4c213082613fa0afc207121a46820acc159038207346b941599aca070c705411d82ea204208bc59113a1045628e85cd0b223a7a089c1e7097e2f42046d00910f6398c407857b103a03fc933820504da047202fc06110dd017631585730d71004e046870d0026017428f80eb0e750176009808d00ba017c0898115022e0bf438681590376082a0acc61f1aa9045e6728ca319fa333208ac11300be004c046811505fa1c3401981891d82045c0ac91e91b950566181847d0c5640dc0dd8d52822f1c3401981170c56136481b8879034a22548b985ff2031045e1818ed2822b02340098ec100be1c3402e8115199600cc04f87ed10f2136431587eb112645142b991730bfe083a08ac16906061c340bb8cca80bf004c046805d00be1c347ca8117186230a461981150c020c0c7759097220504566188c29186618040e190d116ae40da02fc013011a01740f4862b00be044c6168291206d044e7ca801280bf00cc0f4862b09b221fc3f98c2d04f6027a009c013022a08dc13b805f0c3e2dba02fc61f011a1c340398033099e023c1b380511efa0564181815f050e071c315864f09b221fc3f39141209a0b5408987d70506366c02f8d4482b300cc267809f228a1fb40ac914e850f01447be861f011a017403983670606057c46481af050e0ae430a885c850f069428f83031ff61c343608d550606017c0769171097e0bcc1758eb7075e11ac68b841306c909de02e8cce846f023416f801282d3331c1888cb4822b0234009805d022a05a4616893d18d505a6019805d011a004c08a809f0fda21e426c862b228a15cc3868607041d045608a8c2d022f187c6354115985a09ec08a862b206e455414841158606147c38686c11ff61e5c08b8c650622315a063c3b715b5004e0638b6d022a031c0198013013e1fb443c84d9228a017403984cf06ce056466540c78026023402e807306ce04540638169046e24f45b74237818e2d1a0b4c033013e1fac44991730bfe1fb443c84d90c5645142b9870d041d031e019809f0fda21e426c9145099e056406341158026045449e8c8500264514019809f0fda21e426c862b0ae6023438687910c1244b20acc73d013e1fb43f287e9011e0a1a009c05d011a056413b807306ce004c0b48dcb038e057c5b6416980260174046815904ee0c0c3868169046e4594315928d0dd105a630f8dde8027056402e808d04ee0c0c04d801302d203c41d482888573) (ReplayFast.packedGroup 6 0xb423bdc3ff09121dec5af83cc85a30b44163484b804e3da23bdc48911ca0ffc5b2877b10960f9a5c0c5e30bc2276a5bfc7150f892df63998eac86c70fdc1b14b698d5637425b2cb5f1de510de3bb84368ef72d94244877b1f6e105a3bdc50d0ef52d961ff8489079e2d7e391841896bb2d6c4c285dd13052d6e4c689e10bbe27a25abc777039615ec5394b419f8a30141868c24949728c451c85dd145d212e2449063049e089483d84cd00ca0354012804903091ea6150907c858f04b442542c3858e0b0a3c5c17f00c244da340c0270d011dee2838a4a8c7b434c0e18f508c6f0a8c5a044858c7a18dc140871d0796107c3bd42c3858600921b1c6cf090a1d4448587a8814718cc05142c58af644d214dc709053506ce1628362811b06cc04647298a12437214dc29b206a1e2c32586c085371b0c362864b0c7e3d7214ac02b00e1001614d80050529197e39187290cbd1bee36787a50df6113e470891283e307c42274a4b882e106408485d114952d561f083db06012d4e299815f08a12d4643b90e68d7b14dc35e41f5a27a07d25a4cec3087d0ea61d491ae82d705fc0b54b458c66052a051c31501451a7e284869e889f14b4195844e9687451c206436185760da41b04b4187fa484259fc3fd07cd2cee0c48bf0810f01840208fe9010e16ac33c84f0967301e44b68e3c94a30104044c0610111281e0e181bb19b927fe30b8a068faf3f144ff423187e208c22b5c3070ad515be2b787d6920b14d4482496d81a225b2240c109211910fe240843e877f00cc1df4a4d806a3e62525c09920d9283601c8ed88c8f0c9c32341278092049a504c6131da11b863d586e08423084406c88fe913f039c44f4a078992407a0abc6ef02ad27fe7438dd093ab018417c86551e36270679e8ef70a0a3f524ddc0611c8d057e449815f112126761038a0c80eb00ac16e807492db033c03c496785ba450a4b2c5492176413234fc69f20d125763ba895389961c54773494b83ca3faa4a4c02d0fca21e47f99140927b009c6a149399c960d6a498c68d2271214602588508aaf146c2ab492f8a3a183c8ee49258a6a4262486c5370c19113607487130899023601b808c91fb00647ec48eb861e3eb2473c3fd1e01232626a89aa9147006400e80869137362c606486f860e0c3c6d842df90de376a051c03305be028a437c315061e3632435c0331fea136a42ecddb17fe0c245f240bba3a602ea428c5951edd213e06b8964872717441c94835805e3f7c7668efe904706ec7518f0290430d0c1bf481f80f203ca40dc32b1359057e40f8e4302bd204e03084ef0cf2021a408c033099e023c2e088550fd21fea405c68d0de23d8a403c6010dea474444988a71dc23a4a402ce3f23dd1a6637985310a95197601380a288f3077c8e6443781421fc43f788d31cc6197435a4231846211e2215c43708561a64525842314991a6621a842914a115ae1888dba856b01241e282b4832b302c5d881b31785053634c8628825305340ca81290ad5125e73784970185200e0f280f6900314fc6b047fb836e02723efc1b50616028a2b7c0e51f71053e2b7814f021d1f7602290ee8faf07842e6852b0c163c9c07285f9177a43823eac60923fd1f4e01892328f1307ac823476d8a663b3a39dc5730fca051238bc52d019a39fa388c1eb23491a9627a917721863f3234ac2dd1cd918962b985fd82fe3f922e1c0d500f116ce384868888a71ecc3e244158a4a193435f43ab8c0200dc2fe857b09f6449a159c4f51f0d0ab628085ea853300d414c40118a66081c7c98e4311221fdc4538051012218040d685c10ff647442f480110d4a140a0fac891235d065e1ea840a82f70cac1f5414b862a43cc09dce3f24a1018e0318de103ea052c2cd87d300ce14fc27786611e3a1bbc298868d235e224c44b8ee111ba055c36a83390f423b2c0a986710cd6012c377868d1f56165431c85a10a0e142431586510cee19e435792510e561dd41818773075641ec24987210442065c09d414b8b3603540a5841511261fac31290f30d2a2d8a0a5c6ef0a62052c033853f09de19c478e859b0d9618e42d286550cee05ec15691af11261fac7da90f30352341a156c5ff0ed905ee29f8f1d0b4a165403381090e2205ec78985b9034a17fc15641f580c637840fa80d5166e018c6f081f508a60aca003c007001a44f2229cc150dde225c46e8067235619840ab83391d96224c43b8111099e13d4016912f09b218ac316863108a62f2410d853f1e3a16942b145919cf61f322b1ce3705a5114e44880930b8644f2159c73509ea3052156ce6b235d07d61598453082a224c3f580d503ea158c04e81c316dd07d687980d503ea16441568b5c8567114c20a88930fd603542d982b3137516ce88a80a1062e2df2159c453082a224c3f580d50b220acc2b1c033170d0ace87980d5013e027418b81a905662d7a229c45309721bbc298814b082a224c3f58fb521e606946eb8591055a35fa229c4b9004e1bbc298814b082a224c3f58fb5013e07040d484531c0e164415944b989ea01ca159c2b31a21105629f8f1d0b4a019c8d586710d9646bc2ff87150ed90e4e08484152409090e0e284b8847f08fc47f41a78a7e019c277859500961394310809702124214012414b9e16434a031c1a71bc2018c06a8b4701aa2cdc37785310d96)) (q (ReplayFast.packedGroup 6 0x1efc3e087211e1a206400d848d06f22eac00b82a901510b1e54b8a45151e28840c786cf05760dc448886fb069a20dc2a180b505c201b407b42a982f23b2c07b8521010509fe7aa83ff2422011431b808104fe02ca150ca5f14b61e9c48888f30d920d2c52b82a7142902a61ff92111eaa0114055863713161ccc4bc898f13120d8c4ba40a7814e05e4053812d07fe01343908f0d015212341bc801705520c0415182a085531c8478680a7025a0134054801b091a0de45d580170ef60aa427483ff06d602a427385fb223e373c28b8511152a297454c8a8b058e1b2228bcb8d1c36388c03c84f501ee2602288c9590eee2e446ed84f51c4d13a63e1868885530ffc84d82a1816602ac13fc5211d9603da12aca5505522a02053c04d1e1a02a400d8379002e1dec39f82b103360ffc0c2806d079e1d243969047008a0a041b584e7014e02ac15191c8814f029c8c48255142a286450e8a171446284421884d51b91095612a8a6714e22a2454a8a45146e135435683691bf509563a783f711ee23c441c888b05c60aec5218a3d148e04c4513419b87fe061439f8045012a02cc056829f00f60ae2071c2bb0e9e0fdc75540a9825607f2026c721091a1dec1b5804d0a12144c0cf81a304ae3d54779812b050e00643a4873f202a2d9413c865b04aa228a026c721091a005c3bd836b009a141c0cf81a304ae3bcc09582870e921cfc054820321720ccc07140a98152038e17c865a809b005c1b5804d04ae3d54779812b050e1d2439f803f04fe066c5b28279033600fc8e48f4704aa038c3638dcf18da379c6e18ded1bc2355c299880684ff0134143812b04ae1cfc7798749007e1f0c3048b650d1209e61519189015d066e2e685f2809b09fc3e1827f0ef61c84246819f0a1a066c00e83ff07720f3c3a4872d06d604342e8873f009a173400c881900362eac00b84ef0cf609e43848dcf066602b412f818510da379c27482a1195e35dc5ab8d6a89d329fc52a8a8305e71d3c163c90b031d0a863008ce51c2a2d5c713427f8ef61c84246819f0a1a066c00e83b910322eac8c087c480371c84246877b034a0a8400d819b033e16b400e81ab8a1a13b200dc2a104c2069415881ab012a09fc28482c70166005400d82b8858f0a8400b8261034a09fc28483ff03560254390909b0a221cfc73e82f30f8601ec5aa868884ff0ffc00b82a104c21f0c3e081ab058e09fc84d84e90c122282274c52d0d7d09fe158860904fe14b436242c7802e0a8413087c303560ac435084e90c1209fe1ff836b034a139c04a872704fe011459c80b30156148407b808100f61ea4344427f812a0ffc39f83cd025a1c9405980ab04fe14844b682c700f603da274c01709d214461ff909b05421f0c151868889d31a8419742a1834a1c84246877b0a22145c1dc82a1035713a42ac81ab036a2f3a2accbc1038233da274cbf11a2206a46a742a18ef61c842468517002e14441bc82a10ab23b2c0bc84e89143246c6e881c5037233fa2d8c5b10bbe178459545b1964e178c59744e9834a0ee41b585f707fe139c3938095025a03dc22191250156426c48d84e911422792274c3ff21360dac3198917053e0a8c2d882c709d21a1248dcdd11ae606ac69c48a19396265445089ee922f351468381ab1b352286219822f1ac5139e273909b12d117ee38487c48ab30a845d587130f890a8604a8721091a145c00b851106f20ffc90887bf054239d47c8829f058e01ec7658ea901ed0a860d283ff2422411c00b85110f7e1dec390848d0a2e0ee4092812d06d615641508081054622840598521122d0a86390848d0a22145c3bd81a50772005c3df855907fe48448238095024a04b41b585fb114202cc2908689054201ec48bc0f700f21c9e6e48dd7038a06e467d45fb8f7e0ffc84d86888ab306941ff812d0156426c31b86888a2f14440d2861d0a2e37346aa81bd1999145e6e781cb038a328a288c4b70e41110e0d28b8116b50e7656085e315910de6245872085e70ffc39f83cd058e1c9413f42b987fe0b1c012873f007e0612158c3ff024a1c9a10ec24f04390aa62188a30850f0ffc5c442798772066c32d873e84b309e4158419596be065414381c9057106565af8194802f0dac179850b0a2a096400b825f05520de42fd87c10be90aa600b83a7071e0e6c1d082f304b20d9c3bd836b07fe24ec499893705524844140895112850aa649f89350a2e142c22186c516d2251200bc2f3002e0dac28584e104b2145404c80950a221dec48f8917124224741ce855912520aa42fa89230bbe15146998dcb036a3062154c2f3002e0dac28584e104b2245c3bd891d073a14541ff826106f217ec1549210873b026404a839d123610bc3868d111b922fc46e881a91929298e15d8eac92a30aec5be42f38e2a0bca472c6ad131912d63e185f6820b142408243ad945e294c2188a7285e725443a48689096a38da154c2f30d121a1c15488e5075925665308a690bba298a4a8c3ff079a0bcc1ff8e7b079e0b3434348a192d222841bb421d891a0872221c44312a225642178944914322840d04bab891e1c82472c48b059e1c8210ec8e504392e2612b812b03092e0e77b818496cb04ac1014b5f96be2d945d381b917692d960d88eae96bf071c1434727879e1c9c08748e5844a066a168ca8b14ae10c451942cd859a) (ReplayFast.packedGroup 6 0x218c1dc8909079e1cb409540a7809a17841ff801700360f84266824f0ef60dac39780a704be1784397822d11e2222c4e3812b88660e62053ca9b156e11fc0c584330eb62d0c1cc404d87fe005c00d83e1099a095c12f836b13060ffc00b801b07c2133412b8261009a1dd412f82290ef6066c05387bb130a262c2ee874f11f222dc30289890a8a2602080c74f01c73d3c30140a793161dd40cd81f8809b005c00d877b07fe0f84266825f04ae0dac4c687b904720aa200dc04d014e038c00d872108e60de45d580170ef60dac1ff810124220a04095871b028e3c343df82a10472063c54482a7058d063e1b5871b0542051c3998a7514da063c1538911143223cc1a5423993061ccc4c5412b802e040440c804d014e038c00d8721091a0de45d5877b02563c340fc81791d9603ba0fcc27f12f904ae00d8721009a029c0718bab152e1dec52d875f06f229141ff810124220a04239801702563c343df8a8f0df6150c0fc898b05aa0b1a095ca5b152e29140c7890f10be10fc0958a37061a0c2c1b68bfb0e122a3a095ca970ebe0ffc90882810c6e0a7c12f87bf058d040602680a701c6006c5d5877b06d60ffc080909b0256295c5468a6d1512066c179412b86d6006c02680a701c604ac0a3c7310e7a29c2095c36b0ef6005c5d5872108e6006c02680a701c60404095837907fe426c0a382550f8a08e41518709066d08e61b582b906d60ac411c8a7285630b4452d8a950eb6063c2ee82b1121d0b463a782f311de0ef452e42b9952e29d452f8a990e9e17743ad88f10563222c3bc86a106650aa64be829f931609fe179898e84ab29ac53f8a8115061cf43a788ef1dbe3bd48838a7d0da629ec33d8254847329c411c8a1884ab29fc50d82391505051e51f8a3d1492290c39e82f3148904ae1ff81012136013405380e300361c84246847306f22eac00b877b06d609843e1812b028e28fc5248a4514861cf412a8239142509561518b55010225e20a3c3ff06d611cc84d812b028e2a345368a8715123bd40cd8f74828f0ffc239909b02561cdc0a38a8f152608e450f82a316aa02044c44239845a0ef4477414787fe11cc84d812b0e6e11cc11c8a97141e095451282bb07ee08b44778853028e16b453b425585462d54040898e84731a9c3678ef51222244c47988e10dee1be42a183710d9207e64c58a21010203e2095ca5d1532291c5458a91152a1d7c367827f0f49040602680a701c6006c1bc8bab002e1dec095862b047207e408082550f861b0414f8a3915221aa46e2429f853e1ab43eb8c06853f28ec51a86cf1dea1a9c22786f884ab0dac1d6873d0bee095414f85dd1b810a7e52e8a9905e62a52080c77b06f2006c02680a701c6005c5d5812b047207e41b583ad02020c2c1b68369053e1f0c2fb825517ee1774511898d04be020438980f8853f2a442188a58820304ac1b5877b0036013405380e3002e2eac11c83ad0e7a1c84239810084ff100c48842398c560dac13f8a39145e28ec515875b1692240471d8391047109fe13f82878e121b0213fcdbb1ed63742095c04d014e038c00d83791756005c3bd812b1b760dac1ff827f14ae290c5468a3306da0da42168a87143a1b4c33d8a8484ff41f415382791ed6193c6e84279947228bc51d8a2b146e284439c8b4911de08b2095c04d014e038c00d877b05a20ffc83e82a705020dac3bd801b009a029c07183ad0e4211cc1bc8bab033604aa11cc8cd146107e651e8a470862289a095c101025628f42188a4683371ccc39c8a94825704040958a5b08622a52095c74f033623bc50a8a251dbe063a080ca39147628dc7ba920281c7095c0fc40a7809a0ac4390848d08e60de45d580170ef60dac1ff8095014e174c295810104ae3d54779812b050e1cb43a4873f00da00fc7b882810c12405413c92070a263d243d1806105720a7c6e7823904fe121415482e101c62be2170cd1903360da45518c73040e357a154cb15160610c4569427f855212d413f8b17160a10c456a427f84fe244c45a860305c234641a683691db50b86570818f15f909fe15d8839110a0b841b48aef04fe2baa154c74f11de23dc76f8839110a139c27b84d506c60b8c1548aaa85c70fdc15d82e286c70d8c9018b0a89cf1d3c47b883909ce0fdc17182bb159e2bfc2188b0689cf0aa455444b595662af42188acc890b2b2c55d8431155d0d8e584827f16190d3654f8aa5154213543568dda855323dc47888a5110a222c15486ad0262121455a84d5156d0aa655f8ac304ff135427b4239847209fc5968ac503362c3a13fc27f16222b1c59883690d5a371213fc74f11ee23c441c888b04fe0aa45648ab908620e62154c3f706c109fe5808131162508e65688aad15ea2bcc15d83f71d5608e20cdc36914c50406053810104c2097c73a861c8203029c1b581010f7e12d2080c0a706f2006c02682b10a56066c7c8827f06d61c842398bab0ef618242fb8a55150618dc3af810084ff029c390848d06f2005c1b585ff0c3a17dc73a825f0f7e0aa2054c3f71459029e00d8721091a11cc1bc8bab002e1dec1b583ff014e1d147aa92110502411c3cf8f0d0f7e1d5413f82a1015228fc53a8a7114de28640c782bb07ee0dc48fb891082032a0c5208a6b14fe29f450d87330d9e0404116427f87fe48440228f550c6e09fc05540a9814e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a460f807b002e117422d845f05c20ffc095807b030a005c22e845b03f22e0c09880a908be0b1c0d0827f031e26320d0c6ad0d561f0c59485e3150d065e0cb8ea51751065e0df81ad174d04ae03d801708ba117c130819b0255062e744830917bd04ae00b84bf026201ec054807d03162fdc36e812a8317005c127807b015201f422d845d0896065c11c8c1309ca137c00c8507134a25dc4c981a103162f1a11cc9a9119226ba0cbcfcf047104c603d807d01c6005c0988261032d08e605580b10032141c0d082e6832f117422f819b1bd104c603d80a900fa038c00b845b08ba112c22f83ff030a2e0c0fc8bdd1842305c5dc8131032d07e601d80aa832f2f746108c17177215ec0df8a2e826315ec0df813114d904ae6e083091b0501ee1ff825f030a01ec03f9189002e1a142588671125902a603e80e3002e116c22e844b08be107c1ff812b04be02a40cb9189030a2e0c34483a7093a1a243dd8279013607e415081c30392154c1798ca883f31bb404d81f91ad232b46ae82f3215e1c0c06b87f11aea313c423882083f3026c0dd81f919c1065e095825f0136038c00b83ff025a04941e284e5014e065c34483a701361a246ed81f98e260bca053c25f01020e84053830101f214ec00d88be832f005c09583ff032e04b42728017024a02a4095825f00fa038c22d845d0896117c20f83ff03f20a4488f83c90136117422580f901ea0bcc04b814707720ac4246823885230a840db81c304be026c148917f05e703e42e180f4852333ec111848d077107e651b8a33147228ac50887310d4e0fdc51a87510f7623bc5a48a3a815304ac071801707fe02a41e2809b032e0952054c1f90256097c07183ff02aa0ed45c1829119a200bc054857b1bb50a461ff801702aa0ed41878197198a36f42bd802f015107e6095807d01c6005c1ff8de9061e37040cbc4ad074e08b2095c07d01c6005c22d845d0896117c24e83ff02aa04ac2ff8261032e0b840fc81850b5a04b409283c509ca0bcc14883b923060872179c98d130e2c6417986ad006236920fcc01708be117422d819705c204ac13085ff01c612740aa8ef702f207e41df82f303860724650831519610bce4c689871632027435687ef11da35b2148c1c305220c543f042e1936a25dc2f189aa8147072405142238f8608b20cbc12b04c2026c03e801708b61174225845f083e088c0cb898713da27744e589ef0e5e1d6c1a5831505c216b445c89e3081e2184434856103763552170c07d01c6005c1e282f302f20b820cbc017083e117c225845b044601f40718197063227e20cbc731002e107c22f844b08b6088c04d807d01c60d2c18783150d5a1aa413f89e113ea0d340cb83a30ea20fdc4d0434d85e63bec6fb412b802e116c22e844b08be107c09582a1044504ae00b845d08be066c095413194e6294c538813124021b22179c2b91b2104ae03e812b05e613946eb42f3802e038c03e812b1bd20c5418783ff025a0d3426082f2869b3bec5c184bf1b21065e47b88f1114a227431d871f0afd04ae00b845d0896117c20f8b1904fe0d2c35689ed13ba272c397875b0256241c48088f31d86065c516434b80fa038c6f443198d5a37a2179ce1d061e37da173c9a9135e26944bb89ab132613540c58d2a85c70ffc0bc81f907a10b8600b84bf07fe06141e2807d1b050a7e4b480b30a4203dc4b68d7e844726bc4da89b3053e1cdc11142d18a662592165c0791bf50b1e22e845f033501362d8804c8543292c16382a115ed0b1e2f185e115d90aa616382a90bc2177450c42c795862b242ef8a22857321bc610830917d10ac626883931e090aa61ce8a1a8543177c578429f936a26944d9872f073108b6116868884ff27844f784d513b1095e01d89ac84ab23ac74442398e423e3413e802480fb182403e422d859219fa03ec01708ba117c1ff85f7025e01f4087c4c3030901f600b845d08be17dc6f9845b007e01f4173825880fb005c22e845f0bee37cc01f812f08b6160c11685150b9a172c087807d234d08b600b845d08be17dc09785830b562eac6f9844b0bf214142848773045a4a0c0d0422d807e005c22d810f234e142c03ec03f00fa40ea0fcc2f91ea6391a0a3c3191ad1019603281468337110c5ae414787c2051a0c7cbd5037e2eca0a3c097059639ba071c01708be116c14340a98392446c8208122814f097c76e404d951629b42ee8a788037142c1614017802e0ffc00d83e1099a01340ba82e90e7d01361ff801700360f84266804d02ea2062026c3ff002e006c1f084cd04be1dec0538147139e0ffc00b801b07c2133412f877b139a01341ff801700360f84266825f0ef6266c1ff801700360f84266825f04c21dec4e4801707fe006c1f084cd0452178c07180a8828f029c1ff801700360f84266804d049e097c0a385e30e7210cc3ad812b120e24044798ec30336063c00b83ff00360f84266824f04be26620cdc47f1dc5063e0548a2d07aa10340c58990828f0ffc00b801b07c2133412f826113d20134053801707fe006c1f084cd02ea005c1ff801b07c2133412f8229079e1cb42ef810113f1029e1ff801700360f84266825f06d627841ff801700360f84266825704c20dac2fb825f13b601341ff801700360f842668257049e1dec1b585e1014e2a8458d847f031610cc3ad840d1a4e) (ReplayFast.packedGroup 6 0xf541dc83fb005e3b441ff86430cd6007c89f84eb0bea16ac34282b7095e09a41028f930fee1fac8cb8d1a87ff14d469e43fb835e0e8c41e8d0e87ef1e6c83843d5835e34041d181bb035e33dc28e860f0a6e3ce40768d0f0a6e1554376830705ba47547688d1c879f095479243b98f3a191c2898fca875b3dec84943a78e1614dc87b43a3839206bc68b4373a32e0d8e7228e5885d7130c3c98ee6823306bc08c81c91a2d04660e38dcf037606bc67b811905a316347e1426b8a4617242e58f9b09be166400f4119835e0e9c08c401f8a1a144c7bd866b003e18a20a6c5290f3a406483885f90cd614340a6801f803e13ba08cc26b037606bc67b81a5023234b43ce85290c160dcc2fc8573228a0c0c8528d230f0a0c1c6844119837606bc67b860b04d6150c036809b035e00bc0dd8cf705d603cc0d283630232347c6928c3f0a66213443b80ab09b1046601781af061e34bc62382e1225e0464168836d22b90d8e2a1806d01360bac079809f0fd6224c1b18c3f1886311c8bb91450dea0acc62485731f3e30ec34e91fa85d7150c03c8d2c84d706ec0d78cf7005e04440d284bf04d60c0c1d3860b05d60e8c06c8f21030220021d1c01318850bae04f87e91c8614cc0288f69238602e2135c79507460ee41d3919f097e0f3c1d683d50026036430583b304d60bac47343d59a5e1bbc69843cf8c163c421dcc3a30dda0e9c1d680c50026344a1d6cd1300e634fc298911924e90e9e27a8d12874712fc190879d233e45a438683211e52459434d91fd24190a1e3c9828687430f7c1ed8224873b14043574297805a0a5a1ccc3cd07fa0fec5534393819a1c421c8c0ff0b8215ec804887510f639044078e631f750d36296804303b2476c1a680f686f3077c18f8968816714ac059436b90f2225443f87e710ea390c72643638a6621321b0c8a70a0643a42f4434d86460faa1a5c0e512950cbe1878e511196235472187f306333964000919685cf0c246dd41a186360682171c2dd053d0a568df829485c30144299802d09ea1162166c10903b2010c5a842c789ea01444a487f922bd0b0e24b8220857700b47d39140856301ac33a84ee8557175c49842a5854a19fa154c70920590a869148e6c853f1bc48ea42918dea0162146c0a5040509fe3bb925484f3033c457426185fa4722127c5330a622e9211cc62b00fd088e3468535111d08760d4820712e507e60f58968835b039473941a1819e39ca0cdcf251c7e394205dc3430a6a02ea0cbc4f52379063e79e85051e3106164b180599196216446a88491c860d0c4828e5906fe47b423d800700b21d748d441479c860d0c4828e5906fe47b43ab847b00b246a2098c61b118a219c31d412f866211b2096c1eb1f9d04ae29980ba824b03347e78e731e5607ac197410f8fe201fc46985731e121ada071c873002a1a7a055c4f5005a014429986a90a9243f416891bd11220aec1fa8e4306c202e441984830282214a054c4f505a1029e0289042810336f41878bf280ff00cc76b84da802f005c1ff81791d2d01f6399874e80f737041838d82809b051c609401b8556065c5fb4017803604bc00b83ff021e005c22d801b009a1d2c1714065808a02aa026c01708b6097c00d812f231237cc1ff818500fe09642588720804306b44ce401b802e117c22e845b00420ffc03d812d024a0f14032807d0166020400d804d04be029c09880e302f20a7a040c07d012a063c032401b8102006c180404d802e1174010845f07fe0134053c4b1044501f6032802100f604b400b83c5024a117422f83ff014e01f4095804c80fb0ffc03d8125025a019400b83c5014e008427280a908b6117422f807d17ca04c4095d17f04be05e434483a701f101f607180a9002e01ec1e2812d00ca097c1ff8125014e0084095819b22fe01f20cdc45b08ba117c15084c1031504ae071801700f60f14054812d07fe049403280a70042116c22e845f17da04ac8bf813185420a34154412b87fe01ec092812d00ca005c1e280a704be038c03ec2f3074e1a22032c02100f604b42728017024a02a4071845b08ba112c22f83ff015601f4095806502620b8413f8b190d5a06b45e54131978a305c0d688e505c104ae00b845d0042117c4c389dd0bc627ba03ec13100fa01ec096801708b61174055802109ca0f1405480e308be2f540958bd702f22ccc27a8a65163a178c5904131802e1174010845f04c2066a095cbdd17aa18cc5e6407d802e1174010845f0c26066a010c07b025a005c054807d08b61174010812a80cb0ee4268821d0b8a1434032412b8156307a010c07b02f20084095801700f60f14092812d015201f4071845b07fe04c44b680a717d22cd42608c0305720b745574131815201f45fb825f002e01ec096845b08ba02cc29084c101ed0086095802100f604b42728017078a049403e80e308b60ffc70e8179031e2e146d080211bee0c2416e8aaf05860c02095c07b025a139400b83c5015201f4071845b08ba112c09580b30a0e13440988e1a831f01ec00b84ad07420e9c39082cd0d0504c605985210156097c0aa896d031e36c46b98e251a72321c01c8207026205e45c741318a6604c20c7c25f02aa18cc6a28da71a0e317c299820702f22d84016813189ea3f82095cc21182618cc5f4407b802e117422d807b07fe04ac0c281f900fa)) (q (ReplayFast.packedGroup 6 0x9241d946738ee21062057c0430a5a0fac40180ae86b7010c0ec83ea84fb14f4339862904fa1b921aac9030dfa14f434b866d1c963ebc1aa82b106b510864d189a50842269a1e0c1e707811bfe315867e86ab14f434b86ff06aa3ec23abc87300d21d5a1aac66d06aa44fc3abce37242d1d4616a807085870b0c06147478c0232123a2c30701091cfe0308ec68dd700f438d459fa0fe13ca2b5c03d20fe1c6a1ffc57307fd157601d847a897715ac62d830b18b1112609a8a0d05aa1572222c1cd036e31021ffc3b707fe0c4425d87ec88230ce437543278ace167a15ac175056903b629486bf01da17ca15ac3270266008c15a436f85b60dbc4048445089221843ad84108e7315dc2be888c8e633de4496472f840e2b7a393c52d21811c960f590448e3f411c4018e7882f705ec07b89548e37026477c46e592721b922e7c0990b9e1462388c3171b991bee73282ac8d371a6c75d46f98c560ad21e2c1751ffd064e304819282670f140f381328def05fc2db43f98dea0c3c1fc41c18386070470646d386163722327c64f05f216ca367c78120291ae631592628d6f185c86346ad8b8220d2355c7811f351a9e060869d8996400a324c2fd0c91000e1db81c7000517963ba88a70bc919d63bf87c6829b1dd40a6465b8c02070c84742ad8eee0ab478746478f2a053231dc25d198111a623084691dcd18de1db8a4e8ae315c4643461d83a603947e742cb859631d2307c715200118160668e7882f707ac0bd45fb86e245022fac4c31b9d17a68048c2c8bcf2ba457187c315cd178e0ec90468bc30be475c457180f238721cec777073a15c22efc7090ba1177638485808baf0bf491145d18b02196485c45b193a23742241c52b0905167637982dd23b116666d185c318c1162e1db89c315b60294527457f840e189a007c00f05310de61bc81df01ee3f3a13fc2e704fe36ea2b8c7771e5915867d58c368abb006485545598eca2f7a00bc9d3002e270a2abc6930aab024c85842a780820a9a259c98d096625ea153c59502f23bdc04588fd054e04e22a9c6b90e690eae90a83ab0f023aec2fa4517861211fa28ac03b03b204240bc88bb206114462bd85e68a1704840048e5889f7198434344e9903a33da273c5b9096a16da268c10900960092266c6df24550f463a583fd07a112ee4069226896b1d1c7ac423780be470488282370cf216ac52844af8b82238a256c02d09b50ee612e84fb2269048e6fc807918e5047e34686f10771000e0918003023d0aae1fe82a720f9023e04782ab22791246077894e890b0b3c248428d84b60a32173c31305cd120e0fb87d488ff1a3414886b0815300b4054428d88c20a321f1c3df07c511ee0ef817a88ef3de43444475a14239dc904446d8bae140a213c65f0f65102e3ad8475084e102a22fcdf50c6637fa188c0350621050e0d4814281d307bc074445d8c86408a22dc65511b5116629b84ee889f010c90d444b80d6478a158c53d0561110e17f8f36875f1bbc91043ab8a0e4242188c311075d06fe0df83aa80c708a403142df85be2172040c0811bb510fe3a1859e84a339bc12880c888671bcc859415f8c02057a218c95121f9101e8658406872339147924037836200dc1c84143801e002c7208e430285103e03084ec87ff071c23b4143840e050a0dec40f07fe07040e281bd176906ae00a80190b4206ac2b8439b87360e54045415d9ee638e42b9862b115617aa000c6f1061e02ec1a1800102b910b6245838f04bf097c79940598de2016492a440f994e0ffc5d481cb17b10ffe2078a0707fe302a207cca717a510363a585b887f3454c050416587f205943a84403859e0f9a1ffc1bf038a2ec20eec0310622027a0afc53302be152a08ac1dd02290fee2c5859d1e890ee67e683430a6a421a1d1c7f52281095625181c123e1062e0c5825517f5062e12a818a846f01047b742278066465a0d7c57300fd05362618ee6823305d42ca8fe4810b14cc11b401f835e007c0428b4a81d318448ff4085810a06bc68a80e9037606bc7ca8cf681d30e8c04281bb035e33dc0e381a501d2053408c8079044d09de282850d0fa9089e30582771ba21e54261817f1f923af43e4849b044d09de01791970fe21fa43f688d3108e237443c817f1fca15cc850830f0dea425c0308e67187634340a3893082330e8c0d7811884cf448c81f4239a32e3ba489d414d837606bc67b83a301d2069469281c71b76053468f817f04721fb443c80611f86399c2b990a11a0508e60bf90f31a06065601f816b85f202220a6c6110a46010479e84e10c8219442c48f7b04ee17e2074c1a5038e06bc0dd8cf701d20e8a08ccf711a2503b62b9823881d33444305814c810b007c0dd81af19ee0724088809b034a03b40ca8b4d01d205fc30a808b04ce09bc2ae82d5093a12fc25d848d0dda34847c68085007e341c1838f61207d03b600f81bb035e33dc0d28b4b01d2183c0bf816b109e09bc24682270b6d007e0dd81af19ee00bc0e381a507460ee408c801f125e310200fc51d0c1e0fec4978c4707ee007c61f80ed06a2310c798850d0aad007e39291970fe2234c187851d0c1e3b4462489311ca21dd4315801f1f950fee30783d58f3a3f2c28690f8823304640d78d14877304640d78d15035e071c68881a5074606ec0d78cf70c1e147429b83f70e4a) (ReplayFast.packedGroup 6 0x1a1c8c89223030605bc338916b0f8a123c1f341478c12120c2868404801f003c233411786060c3412b8dce80cb37b408b8de1002e0a8437a81b301ee019403ec29113ad019637a892b124e275c0ee860113ce01f40a38def07d214c41d781f5100e373c91d832500ca077c3a28d2c80fb27cc365866d0a7a0ac47eb921713e21b9c89f85ad13be25c403e88ef11f6230c76f88710cce198c1eb871d0f4a27dc3d787b70f7a089459f89f513a6265c21c82308367378437a81170542018484b81b31ad635c46288d790a660d0c34681851a8e0be445e86890d0e10f465741858dea0c240c241b39bc20a8484b8061022e051c6c282f9117a37bc29886870cc206cc885913a8367224c44b887711ba06cc160c34302ad06ce6408c850f3630d20a3c6f5061237bc0a386011c3606146424147861246bc1d48893112e22443198ee1108e2374640814724a9045e6f08017054237b471c862b0dea12d407b8e730606045c628847f07e635e208bc4b501ee39cc1818fcf0dea38e4315852708b6428c1f981170366267c16e8c6108fe36da0d9c3030dea18ac5aa84650cf227cc0d989c313e226e41f682c111de230c33383430e8e0ea225ac6f51c7218ac293845b212e12d46288d790a2e351a25ac527212e1bd471c845b096a0c0c184830d12d236bc6308dcf03be057c68444b58dea18ac25a8601190a11fc71744b58c560c061d48dee854301e46ec801704ef0254293853f1ee638e403384ef0cd6460c25a85ab0ca2098e3b185a90f8a1da41318518822f2e345c98b630c020c241d44017802e370a047c609022d005e6f080171aee30941508c8b01ea023c71683011c3e09dc5c884f505c201448978681127a45cc7be8573168217fc2d88cf084ef309484b89bb1c6636d4379830704ee26c2180c5231efe166c6da8cf1207e00c43f687e505b62e4402891d685b73cf404384aa811f14cc30081c3011e387c0198cfd09ea423c5c886f3212e38ca047c533011e1bcc1f98e32854335dc61280791c3e240c71985310de6023c7168f7f1ee236d407c8b9105ba0a82047c6010386099c8478db5004e27545c840179bc21bd400b808f073203d416d830113ae1284230c30f08c213d48b08b93167a1fc43f4856d80b2211c46e814688c30c3c6408e21170e0164239817285b71bd44dd82db04ef182419b840508c209da239c7f111ba211c3f48c81028e3882230c79508c21f3a1ccc0791bb10ba63159064811f005c6f086f505d203d449589d70602023c1cc89bb03ba0a4423984a1982a13d459b44738dea0c3c250853312290a466b584f516b107760ee8e1a811f1bd418484a1011e3054613829112c5023e37a903f0ce61fc43f488d3011e386c5a28e2e880b103c78c85a10ce219ac3c787cf096212f421743018dea275c4f99217212e19b429e82b109d644fc33f83010ca60fa66d184f516c50c06140830916aa0c044d8822507d210142008337132e1d4c4b889d3083e23ec438823085d31bd403c8d6b182a386c1878915120646ca00bc0170357148c8b6858d09521904328856d03561caa171c0f924910b6e4d88309061e2faa00bcde10dea005c07c892b05b627cc1f982e30732195422d8efb0b4627ac33f85050b0a164c17482f70d9219ac395842f11de1d543d684731dbe1e9c4fb42e38dea0c2425086e10ce62cdc1718c268dc31b84396c2bf183d1b8681f87f10fd2234c72186e1011f18040478d788dc338bc7e68b8c894332146468c51174214c448a43f390e63f5c336853d002a168433f869f0dc23e6a16dd213002f378484b89d5073201b426986f505b603d44eb8fe902de13dc4f9888711f21d4c1f683f3002d0e6637a8db71a8e36bc5f5853112310b6e6f0804115ae19c48c189d500c201b426986f50612169439884871b9e0cdc5748afb09ee221c47c875307da1d3c25082db15b61cb41cc44878b422b5c335878f245a12c42d487c709ca1eb47cd42bd861e1bc434683430a6a0cbc0008e59120a24948f686d7057a46c402b84871055189631290a08f3b0adc3d7854c83d7432c3cf8fe503d63a2c7ed443d8c56198421e8fbe8f373ad47df46538ca6495c15b43ff8c560ffa3cccf150f0b1dd477347818ae6419a372c2b10dc909ce1a182728ef700cc187923d232d1de60b881328ebf3fdc2f7475b8a6a420a3a6c02d09ea3b923a2d1930b821e0c64d473386aa2ff237ec0d51b851bde0da8fb48d9f0364400832122e10c4627a8eea84e70d7c4dc41dd89ea2e3208dcfcd16e1040e1db81c703ba1fb440687e91c82390c3f88831007203fc08d812102061354002831104e6205a339c0310e89172e5c98e2f19e634f427a8036864f16e419386f689d7168427545b583aa067a20bc673082e026428c443993a610e44e144338a6210ca0e0c1c11acd15b62e586ce85d71c2417542a98a520aa215dc4f50575134604c84d08ad3184c1d341478de2051a12ac30b04a904063998100875f14c41d742238122088a131c76b0e5615b42b485b484b7096c13185f88d2f1e643a6467580c23a5221dd2391abd10be82d909f07cd109668c8de7199e00dc6ec44238846109421d842f138910964d28425134d108e4be8977084625fa210c429084110d633a900d0f8d10a621a8429137d10d64de843513890ece50589fd14ce1f6c5304247848e))) (q (q (ReplayFast.packedGroup 6 0x139a06fc52705b5031e25585050082204c27240b382fa3f9203ec7ad0f9900d6184830f17cd005e1038240802b16ac77b400d9bc200347018017006a49946398533002a37e43c58b7909ea00b402880bb1c0a1bbc18e8b2521da10c48de40158a4e011c22d84e309c2364c3208651210204641f985851c02336470280150dde373c17383d30396162a01ac00d1bc2005c7018c05006a31cc03e8df901662de440f84f513ae1bbc70280bb8cda485c33f82d50c560aea059d0971c0a2d1401f8d9280fb31cc602822900fa2de407980270232185c1f98cd91c0a1bbc4f389f301663804080858d13bd02ce377892b0762446c0e48dcf0fd2262492081d51a4501f684b89d51c0a364c34686ef062a00c487980850fe217fc46986b10c563cf447a85051c02101413f40359c0602d4033812310e611f4702918315ae2de434686ef0ce219ac01381f90b4200547868e870f31005626181ae801b00d400680171bc2005470f861100f2322c03e809503da3e142958b9109ea00b417086a5225e136471985730c5614f488785f70e5217243c6827d075901f6612807d172213d417086a500a2467471985731f86373c5a0902105aa485a03ecc2500c2425c71986f302fe191c0c985fd1cce373c19b8cf10b1e36d41e9889b018d00566f08035001a005c37a807d03da3e1429583990c1602ec00a8c6d0a6602cc2a488911c86046c6f740b389ea2e4c1d581850cd60fa4321867e802b07b47c2852b0176182c37a85d304521b2c092866d10e6005402784410166037c58f8b2321fa180c19d88b3118e199a06fc873003a00541e1866d09ea191c5a78b471b9e1a1c33f811f03620aac31b8b628177182c37a8c81170e0eac32380510cd6373c343867f061a0b54311829f0256388419c8fb080fb378437a8035002e01f411d8061212e05fc7338147017630540a68ba0817702ec08b8c6081772d1464081171c4101f66f08035002e01e460a830f24be2e1c0b987f111a607e456b89030ce23884786878524a900d60068523002e378403e861105a209ac7bf859b006a07b48878e390bf2162435540359b6a33c401a8dcf060a309419b81c704da02ec0798f3d07fe12aa05dcdcf1b6a33c41db830501a6240c5c88e3305ba1bcc55891b915b501f600690811bc21bd400685d3002e08a47b8807d01e6182c2c689e713be04044f9407d8366005a006cded017601f400680171bc21e2c06f81eb1c5e321470d86a5171907ae37a8b71042a14cc02881eb09ea00b40548ad921d907ae0f58e20842b32046468617099e13d4016853112c2487c58f85d521d907e60b685a51f9107ae34683431cb21ff43fb87a11dc2153440585f4824b14f4336913f056208c47868c610f3a485a06fc873002a007429e866d227e13ac15886171e1a19fc788854d0e821ebc3d581eb20b502ee0068017019a14fc03388ff092e085456b89030c2e19c42e3407d801a005c6f0812500fa149c37a845b1c7218ac1f980df01761bd46368def1f9a1fdc770926324a2373c18181f881bf1bd459e8b630a2e2e4a05dcc851c5e145c6d7407d8a4e037c16d400d802e3784006807d184a38b45c880270176387c03c84f519161a941708e3309b219b437f40bb972230940d98c8b00a204641f98cf11c660d8c88d407d9bc2003437a807d017608ee07989d709421bd44eb830f08c226c4198811f8cda0a9490b40bb80fa003400b8079182a2e1c0b987f111a62b5c48191830ce238842d289311e1a1e1203ecde10dea003400b81b301e601f45d08b3707e60144613868d0686047c4dc87fd0cc21e84343838b0a9901f60d986f5061e26c411d80bb0d1a045c642807d1e1e0a042d189f31d4e0a8c4e140bb861e26c47178b93023205cc67987ef0392398c4c48469017508ee33683310caa19fa0d9c90315ae19c48c185a505e906be3c78ee68177373c19b8781055900366f08017001a309403090971c661bcc05d8e1f24be322c0bf85fd1cce15cc6da8307128e0ba403f40bba12e38cc379804113aa11f46da8c8b128e0b5433a400d9bc2005c92f800d212e018405d817f1cce051c08b8c15029b06145f5411780020b5408b4147984e38846db85fd061e18cc0d7411786860c3c197862b0d0619840ab88d911be1fac3ff8e708177425c03e803f807e0be433a400d88fa2754020909700fa19d416a800d17d600046db400d85aa14cc04886f50612051c3468343022e000405d837d183e0034422846d00b1051e18482d502fe134c37a806d0452309c71781190bfa40fc3e98e6d19e615cc1e887f10fde13dc19f81c9108e398c44482ad070621c450284a6822f0c2429986f50a96225c2b6889080fb1bd46428ba1191a3184187868d00623c3c78a814d1b9d019660a80791741005e6e18ded00ca0a8400b8de10dea051c628811701ee420403e41178dea425c08b8d7908fe18ac71c8d6b0c6649b46a341479bc21bd403282a1002e051c07b8e752102275c0d983e91f1601146e790950946087c4e989971ebe18244b8823313cd06ce84086f505020c244d881b3046209cc71082b3172508c664082b3167906ce2958873002a48dc05641478dea42040ee85310d1a31b41a181471f160be46e786871eb619844214147822e00ec30481470366016417f87750f9e08ec3e241dda12e37ba0d9c6090112) (ReplayFast.packedGroup 6 0x373a0a3c6ef076104be300815b0c7a127488d87eb11261fb43f287e91c8600bc02885330eda01c48e883391fb904a63b88518821f1c2475c40fd8eee18cc85080fd10fa140490e41038e02003207ec8a9214103a6030856a81a704a4012409f803a010412d867500af19ec33e818e807f08c410a401d84b61c2401f85c3003a36f201fc01d1bf21e2c15d801d180a05fc0ca803f003a364c84b8e05168a380a01fc057003a300404f81ef003a096c376817f0c16034c6ff845f007d027e00e8dfd1802015c0bf809f01a706546c7409f82fe00746ff845f062a3b241508cd480af0aec069809f003a096c0bf8057180e03a40ca8be081d32e7429986ed0749015e0bf81950066007412d86ed113648cc02b40d384b60074376817f01a6301c03090971cce30245f08fe50d1a00e417386330ae64a12069c0d3003a05fc0ca8337113645843f6887902fe36ec114806d1fca064c2b9858f07a603a463a8d9519b60edc08181c71452075c69240e9a14235ea069c01d180a05fc0ca817f1b76096c44d91610fda21e470186ed0e023f942b98033214236441d88d96813f00746df405798b22304165403f862a043a00ec03f003900d61858f64803b007401a80571f0a2fca02bc217006a319c12d870904b600d400e8f8500ae425c6ed82df01f9015e6ea8035803a034c01a80571f0a2f7a02bc25b1f0a034c5fa90971f0a2e6c5fe81850e122fea01ac25b0e12425c01a8033003a3e1412d86ed03160cc404f80e900ae315c6c482311b0d03a630881ef01d23f0c2618795081e3c642b3916908e219ac3a58e8f0f9100d601a80d381a601e4090c355249100d600e825b0e1200d207ec6ed1f0a01b40c983d9013e48cc3f884f711ba22044618e21065e00048d882c080af00cc04f87ed10f22034114806d02fe17f40c9858f0ae60f4c03f90a10c6a374402b81e7076e071c0018add024203f40b24057813e1fa472182291c66251c72c828f00ae28040b28adc806b17f42b98f85006a45841518e2681130c3c03f4035806a0b4460d401d8f16085c00e8bf3003a320415d9097003a376c0448061061e05fc73383d9013e1fc44698e2108e624c2044c08905aa0004710401d825e0acc12d801d173e05fc84b870900c2308473382aa803b096c3849097056604bc00e825b0dda051c6448571168a00fc62f4147807e0ae48b081470fda21e440687e91c861fc446e8847006614cc04285ff02fe17f47e485730ace10fc7ed814d00fe45348af837d06fe081400482d5093a09a434287c9034a19843d081210db60a3c6d9414799de33b45a28cbc825f0aec097801d0566096c37682b1007e051c5cc8ba3174a06cc5cb414797f60ab45f5412f84b61c24159812f007e425c2cc8c8b168a051a0f3cc2b18722d1461b412f807e04ba0b5c30f0462027a097c2b30a66096c376801d212e05ac0f3825d0bfe130c84b817f0bfa16dc1938567087e1d2c3e48495025d079e84b8cbf19e22d14679416b97c6079c2bd81c922c21fb440687e91c8600cc6e782db1c6605ac6da41e79b9e0b6c67841719c8a24920b5c3b70a1505361a1814d1c61007615d816b003a09c40b581e702e200f4159825b0dda1c0412784c30c2e09a4102867505aa062c5cd82e9215909c615d816b04b6130c01981e702e200f400e86170bfa3af42c3867505aa19ec33e84431e32124c24d850f0f921e3c3148331031609c42359161076a1fc441882931b0905ae15d816a85d30d0c5fe416b85d205c401e82b3212e05ac0448be305aa17f42b982f518420aac5cf42f584b61bb48b0807f05ea15c46d889471c610bd63f688790c6605341188c5e85d30acc12d86ed05d2425c6e78ded0eee0b6c6f7805917410b6e0e6877723ca0b6c37d42e991ae1f5c5fd42db806642d479184d507f10ace3c582b2811300f40b8808884631fc411887e885471fb443c90a105463172168c035060e36aa159c2b305771c2412d42b384b61bb415882b31c2e386410b868d182231fc1a18535065e000431582d50d0a198436b88d911be1fac3ff83188567096c15885fd02fe15cc37682b3183630743468475032a2f9a159c5fd0ae605fc0308e671c4e00d403f86331b510a860f382a085631c0412d42ad830a309a155cbe9030a308a152c2d5128d0a8e3f48e430fe223744239097057a36b2150d1610fda21e43f88831007a23048508573089100760bf8e67003a1de214fcc49187200dc63e427d80763de48e440fb8a6603ea12dc00d201605fc00683550c2e3f240fc8fe50b42096c13e883f0b2e0bb47bc8f0d00fa3b14148c1d50e55096e0bf86170a521e4477387c5035e1ecc3b58f7904b6022a13fce6906f509f630b817f1fca0c9c391874304e706bc229426d917a1452135c02d0dde1cd43a690ed112a18ac39d40879fd2018404340e98a0a1434074426389ea2132087c10f22c109062a080670cda3b2c279841b093648c211dc2c302a6460a118c84711ba390c15e4215861e42ba109c35f1539065e016819683d748fc85041d58cd619fa0e5c9031bb906ce18486330d1a3f4a0d7c7cf091e1f120a6c6251b6504ae33686e4824b1f34800849b04d1048e31d8db0818f0b748d14087818e021c2d58f3d0a0a13b208fc7cf099a1f3208dc5050955045e10984130b69040629f918315ae16a42d5862104c6)) (q (ReplayFast.packedGroup 6 0x3c543f887eb15ae1dd446e88930cc246bc36a85ff0f422dfa014c4c501b2084432a8ad72306419c94485ab0b5209bc01482008167000c05c80b281ff04ec79240f1862a0c5c6cf40d38376423a05cc1ab18d603fc0698bf701720c542d38dae81731304028802701f6150c79280850fd217fc721876d01720ce408c80f120de1c5408b89d30d1a08d46ba41199e4a1fc446989530eea49546f540d381a603fe3778e2e81a732145fb80270a86034c07885a70e2a03fc04289b10bfe045c3468e2e822f1c540138f15216e1dd431587cf072a0b4a07fc315062e366a069c051004e1a840698e0d022e0c5c80940d3804e1a344a987750e223c52059c0b3035637a2059c70d015b046432685ef0efe07540be40938932012e384843480371c041f940038006370a00cc5430dda0032001c00316e1004683f8ad68007376400180110166376400180110126012c00d854300c600646ab401b8032174c056801b03f614bc61280d30c0235da069c0270a5e460c0a7818f0a62423c37680ff230616842d28ad70a7e019c04b8ecb071a0d4c1c78387083a168c7cd907f004a13743b1846f0ede04a2056c0192306168429f80ad0c0235dc069813e81ff08146bb814d19e102b629880970a7e460c2d08ded0a4a0c8406980ad09be1bb42b98ff70a96409c36388930b76179200ccad70cc2019c06c80c122120ce400c80ff02ae237444b84bf0d9646bc2ff860e81ff036447f8205042234ec61286ad19e1012e2ca80e315ae012c27291830b4a03fc0ae81a7044219dc24340ff8b2a038c02584e520c2460c2d28ad70a62069c0c78d77184a009c32d86ed01fe3b2c243822081ff19e41a78353071e100c82e926081c720040c083c0815b149406981908127174c2a180e30dde018c56b815d015a024c0de80ff235e0afc6e78027076103fe44987eb025d024e05691830b4a2b5c2a180630dde174c025859509ca069c0ff822119ee0f8424d80930b8203fc33b85ff06ee25040fa415d8cc223fc11f8ecb06720e3c0ab88dd112e46bc2ff811e825f3ed45ed40e38a7e019c2e980ad15ae460c2d280e3037a057410281651ba219c40978c251f6a1fa47208cf11fc634ea097c5d30406025c10d85c50ac6194432a83d320fe0cd40978199028e1374012416595ae14fc04b85250cd617bc3af870d02fa1d8c20a40d38a4a195c069415d8406460c2d28ad70a7e019c47f823f1d960e341a9838f070e100c2b28dd10b46107432883d3025e38d480b87c681c7460c2d28ad70ba6012c2ca84e501c6069c0ff822107c20f6c24d80ff20ce19442d683cd026d038e56b804b0b2a139433c90610222019c2e988ff1d960d3c1a9838720ba419c83f84d103fe0ddc0718bfb031227ec0378a10829b18040ad8822828f10643b78416825f131c21540ff89ca19dc2c840e3876614c486a8bfa815b174c06c880104222b5c014820113fd00a6025859520c2139433b865524dd0046298854301c6004405680ff06f200a43778c4b0c02474444988a71ee615cc9128c44805304bc3008f730ae6149c8038561188e00a40ad8214825f401c62940ad81c6004409786ef015a14c471c862b189618048e88893114e3b841ce8c64825f401c63740ad808e149c30e81ad01ca401418180ad034a31bc3778c3d0b8205743bb8dce8023038c2a1812f028e03fc1bc8d57002234620a3cf730ae604bc0a386ef0a62355c30091d11126373c4538242828f38e4315852708b61bbc34686a100a2174c0d683030d62233c3f28d850056045a097d0071bd9038e071812f17f2009c298814d0dde051c32d8d4e829b150c071812f17f203c42e9814d1bda41842f7813d0406164c1e9897b1b9e36141db8cce829b06f48308158825f038c097814d17f104be0978dec81c7038c0b28bf90dde009c298865b1aad038e0b28bf901c6169c6c241658a5e37b2096c1b70392327208cc75f082903fe072812c81c7009c0b240d3a06a173a001c0031bdd02ce56b8067012e149c02381a1019e3dcc056907f01a623fa001c9030005006638686ce800737640fe800301c602cc5fe85a702ce04646db853322361fa47218ecf0fde398c3f6880d0fca009c0e4805120a21a8404882290ba60c54265871512a6153434e87750ec2045c00c8d3d0b82473c10680ff0bd615cc7f28155109601c4526854507de257a08bc9530e2a132c2a687611d021e7c7f2865102aa1d441694019822e255c28380188233046467941679be204be38685ef0c9a164c2c289530efe0a42059c0030c2e1c1c265854d0f5e1eac059864109ce05b48658e370cdd02ce38384cb0a9a1eac3d7841d0cfe05b433480b28033006483440e39bb2038c646400383fa150c0788167000604bc0718d78825f038c613812f1c664184679400383ce038c5d28c8f21a61fb44069061187204f40ad8c630bde14bc2b9800318f9059e2a181fd01e2059c0718d79002218040288533184e009c09781c320a2081469e8cf31f56165431c850720ce18ac1e38db71b9e0c5421b40e38a7a1c1433680e31c961d5a0fec1fd1bdd085691288ad0ecd07f629e80470e0a19b43ab869f1c95079e629835518a9075e0c7918283671bb434e418f8a7e019c2d282c282ff0c8c29684ff0162010c0fe41258c2e05d40924165862a1a34377895d1e29053601386ef0762) (ReplayFast.packedGroup 6 0x346a055c31b1cc23612054c1ed0a5613d4072803721820c6c0544095800e004c04a8d56815333c47308cbe812b14ac0f690f4811b1bbc29884f50e6a2244721831d00a2065c05490fd1f2605041fa8347068a393a014ce2f06aa38b2008c3551bd5001e0148007238e02340148007000602e40088323019e23fc884834f00ce14fc24b8095043202ac880409580ce14fc24b815d11fd004609f84f5012a14fc0678011215207640594095829e35da008c0cf012a010c0088148817300a40038003011a04fc067802d09ea200447f80bd21520c6c1cf834b05de02e412386ed21da15ec66840bd800e200426283df00ce0304014808d019e045c05e8e32822f001c40080670182045c0018029000e023409f80cf09ea134c0a9835900ce03040a6889310ee04b20a9c801098a0f7403380c1019e23fc884819d1ba22534865815302c20e241c283dd080e1a243a4919082c3108421183d3049610320a9c1e50d6d04fe0679109069e14fc033849711fe04fc0a98e2d234a077c0aec22107be10ba0a9c0cf22120d3c29f8067092e23fc09f8153043217146f483230157131c0554153819e05fc6f4413f819e200426283df00ce03046f480bd864602ae3868840811b00a400391c7000600a4003808d017a033c27a80ab04f242a418d8505027e02cc0ec8d79037e33ca09fc02d09ea14c437787350e9a225431587e5204a39bc061c339018502ae0018029000e023405e80cf09ea04fc055801102a3334c3c18d5a8023019c02180110e3502ae04a80ab00860526033853f11fe0b0c0a9859f02a104fe18e8d848187492c7e040bda316033c27a80bd04f214140598deb04f2141418d802d019e13d437787350e9a225431587e5204a39bc24b80c322020d3c10c82ef055e1c847e840b380ce08ec47f40ab89ea02ac47f820519a61e0c27440ab899e154c18e8cf7037e324a046c029000e033c00184f5033a02cc05583590dba12fc09f8d3d011a33ca09fc4cf029102ae0018029000e067427a813f0696134c055413f800600a400380b3033a033c09f800309ea133c6e785cb0293154c0a4413f83ca13d46e7813f1a7a052618e8d08827f13d40dc8980816713d405e90a9049602ca05ecdeb063a36ba003d15b000d02ee38280ba815710946e7404b8a6613d43198e61014e21d443c8e43112a2e5201bc533005a13d443c8877112a49cc13140079bce00a4001804b18e203ec27a8007015600dc05e889310ee17a201bc4f5208a1c940e98dcf186a00dc62240ab864600b427a85430e4e0d3405e870f015502f685e8c50815714b426780bc800f03ec0a480ab185a0574637802d09ea133c2a986ef21da311427a8735113220a444a87e5112621dc2b9889103b204fc22787dd000e055428385d50bb63edc3228c5082bb31bc27a831d18c102ae07d8149015630d20a4c02d09ea15ec87686ef191502ae07290c103ca0d642838c6f09ea133c2a980ab0212413c4a940e3914e17043da8554817b224c43b84d90c561b0c3458555187902ae29884f5188e1c54135404b9bce00a400180ab009635e402884f5037e2d4c2288d3d112622541668cf28097000c02580510a66024401684f5099e038c29683230e1a355c30081bf094a114410490cf1126224444a8161045621dc72187e506c2135c26c915f228216f42bc8149068a02f43e840e38096014427a80e316a6114469d8893112a21dc3f2813f029f06fc678413f80861f62071c04b1aed02ae05580e2825b402467840e381ca00b427a8ded06461c9c1b59009199d02ae6f7804b8a66024401684f5099e1bbc39a921f21da1d3444985d91dc202ac92a4029a2b6004c01480030096379c0718def027e13d429890d51aad038e6f38df109ea14c486a8d59005a13d403382110182053444987eb10ee445426b812d0ae6038c105414d836646b209fc8010a620364386917106060c442ff80b28097004c014800317ee2fec09f8c270a6200b427a80670a7e2b5c338866b23060afc2d285a122f6224c43b84d90c561c341698e7b083a0e3424d804a827f004c014813f17f5045e1ee83df0c2e045a09fc70d00ce1a9a024c175009200b427a85491dca43b4449862b0ae61fac15a81d1088a4452009c00309ea004c5fc4029800600a409f84b917f904fe25c84f5099e150c0318c1f0aa62f6c1088bc08053000c25c8bfd000612e4127802d005213d437791751dc900a60018029097213d461384cf0a860c740318be9179a154c1088bbe8053000c25c824f184e00b427a84cf063a1a34377873517d22e6477290ed112602440558ee10a0617643594003805236f40d580031b8200a609f802916d504062e8864b020104fe014800303562dba082c66d0e0a14ac29e80951cea07cc7c883871f62106c28983fb020a1edc394413b819e3ee429f84fd03ae033c29f9109069e019c24b880103da13148658288805300a40018dd9008e12a46f34029a2b600a2097c1a91f6904a630880b389961c5403380c1200100a66ec80b3000600a205cc5311c6500a60d580290171045e38786e8817314fc03391831bd2045c05c85a50aca0e5c7ce411785f602e6386855e805337ac2a180631aaa2fdc2a18063017200a440040b9817203648848339022e04663f888dd2496055a08bd0f31b0502e6377868d0a62009c6a2831521e6)))) (q (q (q (ReplayFast.packedGroup 6 0x39e482380f703a602f414f404b85ba0c140258c7d06da065a029c4f518c6330c170900880970b1c1828c7c808700a4003802d09ea150c29886f30d4a43b4021857b18d5010e1818367173602bc616403780960044025803706aa010c0f8839302a1012e01b800b000e1bcc298874d0c560c0c1434043800e00dc1b3854305d6014a01bc0491bce13d400386f30a6200b4876800b06ce15ec01b805d0086011403a8cc7050213d4379802d0a6243b42ba857b22ee2264414889711ba211c3a6873d0c56224c181836706aa1a842678ca30c02128c8da82051d960ce41c082d504b2012c1ae848b12b501d601b8043208e069400386f30a621d343158367001613d402e802d21da15cc03380970606049c6e79177113220a41818d570c02128c12281551eee0a740874043800e002c27a86f3005a14c4876857b0086373c1828cb48087001c1b3800b09ea45dc01b805d0a5a14c4379874d0c56224c181804306b60fac0d28dcf0606133c1828d411a021804071405d8a5a019c29f830306aa1c5c30280cd11fe02c424b9133028e09241ee83cb0852373a01bc02917f1002e01b805d00160044014800706ce13d42a1835505d603dc61391a503e2077c05d82e1201232cc5a98c9e801700dc00386a518d6001c29886f30e9a13d401690ed22ee224c44b8847112a1f9441686a500ba00dc01483670a8615ec00580f717360cac4d4400b883e08a40058b9b03e21e24615405d806e017400880750a6602ca03ac543000e0d9c03a80f706aa00a46138e7909ea01dc2a48897112a211c3f280b906aa1a8463e81e7018e318a03bc00706aa13d403b80bb017b0b848048cd281770d5435081e7037e30e203bc007005a150c1b380f706aa00a461384f5069a0d7c05989b706e234743978d5a80eb0d5407d8075005a13d41aa80770a9243b444a857b0fca334c00383670a860d5438f80b30173259c6c440b386aa31c203bc00700ea13d41aa8077191a0b84804835519a501de0ba800706ce150c38f81e500861bb401684f506aa01dc170912f09b215cc3158137026a1a2433f83fd020e2d54164407798c607e409282dd052e12dc264862b045901d6014800709ea0d545d282e1225e40242b98fe71775017601b80070d4a31ac00384f522ee225c42386a5006e00a41b3854300ba03dc5cd8e79189631942ce8c5680bb13d400386f3005a14c4876857b0ae61a9401b8fe7185901563158286806f00dc024c3551bdd00de01480070a621bcc3a6862b006e01245fb832b050d012600380290a621bcc27a9177112620b444b8847112a1f9401b804900aa07c4016853109ea1bcc876857b199d015600383670a86014e1aa82e28093107c3a6862b09ea00b4876822907262fdc2bd8bad00160ad45ef400b85ba01d403b83830016014c1f8816305260eec40a40379b9e13d40039177113220a444b88470a621bcc01690ed0052150c01b804900ba01540598d831aaa0ca4251910b0bcd02ce379857b0166128c885922e816735042f18ca280ab13d48bb88950fca225c423889310ee1bcc16e91d900ea01dc1c1805500a635541f88455093e3a6202ec007006e01746f384f50a6200b437990ed0aea45dc44c8829112e211c3a6873d1126133c05c837f06723b2c10280b3221646d205cc4a30167155c67b405d89ea45dc44b88470de60b748ec8d5680930d9c07c910906720dfc2518bce806f13d40039177112a1f94298802d0de643b42b980370e9900a61aa8def0052001c01684f522ee10cc44983030f220172014c00706aa00a402480b318e200b427a85330172452c0cb889106d2073a05cc36d06ea0e8c76740b386aa13d4792802d0fd2390c3f687e5191a48cc2fd876c80930d9c01684f50a621bcc8bb86a50866224c18587eb1f6a012463590d305d6355a024c4f518ee12ec0c6861f009230ba014c09b000e0d9c2a1802901f20d9c090402985d600a2025c6930a061b6436b875d0c363ff2014c09b000e0d9c27a854306aa00a407c88ff040a012c0e08fb5206e25ac3f687ef0fd618ac2b987e5104e224c05985ff0e120932059d17b2316373c8da8d78809700b427a853108660c2c6ab90d51b9900a600384f500960d543508dcf00520c2c30f914505ae33ca025c02d09ea14c437991770e9a43b4025889481571e5426087150c1206bc80040638b06018a054c5290025029e1899286812b001c5b8408d85ce18cc0f540638a521e4414d85dd0c121c2418186bb01d9001e0038dc280971f942b980378c561c240a240138e1e1e4430c86090d8a46642f986230d35001e00380130276004c00380370e1a14a404b81010bd900de0018007002600dc6f6854300c612e492d4037806e35640628128806f12e427a803704222f6a01bc067006e2f6c37780d90186442201bcbfd06ae3ecc3828240802731b40098007000600dc1918f910096333c191815b014e18ac30c404ba19a355a01bc013000e000c01b8ded01520c6c04a808d009604146db40a989ea3e4404a804523ce02a482c8d3b011a456c69e40a999e2023405d8cf2812b13d4016809502b607a482c90cf0fc617fc43b84d70ae6115c69d804b1a110256678804b197d00de0098007000602546ab831b063e14ac01684f501ca07b486080370ade182c26b85730bee1dd405480ab1b6a37441db84b30362) (ReplayFast.packedGroup 6 0x25bc0558db2808300cc299865b1b9e02ac6d740218006001c00c909705fa0d4403080151a822d143198e8d19661c54169896f0bae197c6ba860904e500660018007212e006c00182fd002a0064710401b802a368a00cc2e50295005e75a801a800f001c5fc8003019631b2003c017005600645fc804100420124022800300c214cc6f3800702be47446e78d19112e11e446e850524a60b02010c02100930774001402197f2005c7c580410a6600ac00c83430092373c18684a31eb6189c4228847040e3b8444b925522761dd42ff80211a31012601580458a86000c04f8d56804314ac01040418056370a00bc0030a862fe400b80410b8631b2020c003019600fe00a8c66804317340104017805600640018031212e00dc00b8def099e14cc048868d007e152c0fa88931dc221dc6c286332142258c35785d91c0100fe2a18003013e1804020401797f2005c0188003212e095c181803f1b0a18cc180403f83ee14ac00185ff07ee19ac78c850d0905005e01580190006373c0189097006e005c01f8e05000e38ba01fc5330a86000c04f803f235e4744020c43b030a36ba00bc02b17f200640188003212e373c02080370a66152c44988991dc221dc4148017007e36dc8508573241d00fe44b884711263b8434680a7008a364a00bc03f1c0a005c69e403f8d1a029c01f404197f200ac00c80310006425c01b8dcf0a6601046f7868d007e029c46a88491b8601161a18f5a808317fc29580030076173422b81e123ce15cc2fc83030eea02346c980591b6d00fe6c98d09061a128c1a1857e806f150c001809f1abe351c0c28d78806300546ec402b800600ac5fc40078c021bd4003402b81c200ec1304025802a36f2010c1e10bf1003e0aa800e803b000c00a8543003a039c00180150a863e0400e40158006425c00a401b8d6214cc46a88d30fe6225c88e80a1045e152a00ac0031ee2000c80580210a86005401b80210a86006a010c0032016008401b802b1bd10086001900b004200dc0158d588043000c805800301aa00dc0158c8b0006018417e8e8d0006018417e8f1b13aa012430080d501f6011401b802b0062012c012821f03f6008469d40258006018417e8f1b00961bb4343867102de060c1f3803f13aa02643768003008241fc73d802500fa04347cd404b800616b42d7811b081d00c6300865b0062048a024c003008a00dc015900b184900de00180610a86227c04f402b80561a842a180370037012400d80f48093021c00140379bce37bc00189d5006d011607080de806f355c01580fb0dde474444b88dd11263b8445386010dde1a840018061010e0bf40708f1b006e0c0c01f862b073a2cec38a86a3067213ec0ab403f80c2270201bc00305fa0b941d4402b8d42000c2a180d5002b0054006401b801a000c7b98e3900c2015c33b8f1b0b5613c200ac00315ae460c030867b0cee005478d400b967a00fc5a3400380062dc2003c30d0089000e0158bf9006e006c7958049000e000c00586f51bde361418482dd23aa31b2024c049006d011640381c511a100ae04d800b000e000c0b987f1108e0c3c02586f506ce150c02e80f300a600ac32a845b20ce1414284845d1bde21cc33680690d0a0b5415b817d06fa1ec4208402b80561a84022402b82e61fb43f287e91c861fc4423830f004e1bd407d8db70472477c07d8c8d1f2600ac11a8d7880a7150c003800306ce0174079804b001605cc3f588930fd2390c3f888dd11a60c3c37a85310d1a03fc7e689310d321dd439b85ff00a60a047bf845b20ce01943a385050a0e142419c833d08ba112c02a86d50f4205f43b987c9091210bc2648c4a80a7001c001800b061e03fc0b987eb11261a643f888d312621fa47218fcd0d1a237442386f518c217fc39b87750a621b2c34a91df067a1274029402b85ba477c24e802a80bb01744818dee80bb2b5c330800b000e000c0b987eb11261fc446e88d30dea0d9c2a185310d1a017449886990daa0ce43ba85ff0f4244247658f3f01f1012e0038bf30096001c001800b0d420d9c2a181730fd2390c6408fcd02063882032c30f01fe05cc3f888d312621cdc46e88470dea055c1be82d900a9012e00381cb016a001c001800b0d420d9c2a1804b01f2442419c806500bb04640b9404b800e012c5f9405582621992025c00b0d1a14c4033853f000e000c37a802702e60c3c11c8f150fe2012c08c402b805614cc0288f93052a0212029c7c90f42125436a8665118a230c42f88ef08161d3c4e6404b8bfe1dd419c88dd15ae094433088b0801737b40058036809338e456b867704ed010e574806f140500de0038dd880171c240564007800e02541b3800b0085001e003803716e9001e01b800b0a86001c1b381031bdd01161b380438a86040a01bcb710a86001c1b3800b00f21a94636402da30a081c0b840298f22177415487090c9618fc1818f7b01d9002e5b88049000e002c37985310e9a18ac2ee400b8052001c1b3854300160c0c01b8043009600b40bd8045002207c41aa805305ba01540cb8c7080ab0d541b682c718e100b601684f506aa2e94170805509b1012e01b80070d4a31ac00385310de613d401690ed0d4a010c01b857b009607c4616404b800e1a9401b80291735010e01b800b008600442a18355000e012c181802906ce13d439980af00a6)) (q (ReplayFast.packedGroup 6 0xc0c28e8615005e007c75990e30f2e15cc2c186d309b618ac28e870b2065012602883911cb10086007813d0dc6007c32e83071af9006e017800b00a20dcc35e8de8801f071c024400b80164554010801a8017002c0108b66801700840078111016a002c010806f0ad2006a037cb7300433e54029400f80de00847ca844d001d00860378059004245545bd406f80b20d9c034844d16e901a604f802080cb0c2c7f8405d8946095402e837b0da2204202ec37b0d9a0e0a02dd0d11aad014e226809e809b026c026805304c9016602e801522b60164036805b016a018e077914880bb425c5b840598c2a02d402c405b8a422822007c09f001d01663818ed10a1214e40954057861e37c202ac70b0bc1014e04d81c30099012e1a18dc280930c2c32e40378dda00da022c68d1d39010618980fc806f0d9c0064025806e05ac012403f803e027201dccd90146380a01cccb702d63302001c0031c4d00de0018ce68063000c27c402b80063392014c00319d100960018cd48043000c5c5401d800634d200dc00316d900660018dbe802f000c6ea401580063782009c00318d100460018de4801f000c5bb40079b02000e00880032306168402d800f1d1a2b5c33d866b000e0bb445d853f002610ba007c0110a7e000c02d801b000e0d5400b800f15ae19c48c185a5002a008405f85a10cd600c400e90d10fd6224c3f78e630c02070c06a801919e601242bd82c524ce18ac2a383b90b7634f43ba86ed0d8212140cf8477051a024a010c00300222b5c3388017001e00c400e80190036001c1aa8ecb040a33cc02484af0c5634f412982ff0b65007600c8de68037005c00d86f3003214c40188033001e196c6f3401b80061bf40084019802e0064018401780062fe40658011802231b200ac003092e472a009c0131d96126424584348027001c24d848d0869004600180110c9e001a008c00706aa37bc00886f31b86001c001802b00620bf4009883f199e17c42d940139bce005400c80110de6004c0124015801e08a400b80110de63014009c00700221bb43c88609003a000c17e86870f9e06bc33890790735004600785330026006c00a8041002200e4133803e8023003c00d8015008214cc01b80290042152c4498897112221944238e43238a00440af80030076001c1aa8d3d00c211ec6e7826d060a47ac8ec81c519e60cec19f83b706dd004600880068083001c1aa86011c5d00a600d803e802b00a400c8014807f001c1aa8db6802b006c0038355002a388201cc00706aa3812014c00f004208a400b402180361ccc003401b8026003c1148533016a005400185430036008404d80f50e7e0efc32d8039005236ba01cc65b045210ec0698cd68043006c009800f0a66001c0018021006e0d0c5fc80390aba00fc2a588911c8624941038d18807f08a405a821f000e0d543008d370e12081c1094039868614cc6e791eb108e225c8e88de6806f004c6e140218036003c299800700062fac01d8021068601846d7860102be47446848897113211ec42388291b9e128c0e2838111d2091200dc037003200dc009800f002a006c0148dbc806f003c1148bf9002f001c3848016805319cc81f83070fe21fa44238e43008900866bd80138062000c00785330026008401c80290cb60bf441f910b01a63332014c00f0042004c00180070eca08a429980b506aa1c3417e883f0e5a152c449882d0d0e1a243388029064213041a4879306ca12643e340298c56080c0de902f149e287c142828b17e20a645d64021802600c40078533004200cc32d8dae802700c4009802a8043000c2ac8006803b02a40034019800e1c242c085df0cb2018a009c0070a52000c17e870d0d12004c30486bb0051005e00180070eca14b401d881b0f2217742ef86090b061f3c80c81af05360f8c052827c801f00746ab40079bda001c00185430b86003c63640078032000c003800f002e00fc02d830f0dea00544398ad72366198448a80211c36064c6714021802a00847104019800600542a18019002d00863468531061e1bd4001806d005e3c0c2198f150fe2237427b81570daa22041a083bc802f0054001801701aa37e200bc0151902003e001800f016a001c04d801706ce150c010400f816a001c04d801706ce150c001809f01ea01847638003212e001c00b8041044e1fb443c880d0fd2390c3f88831108e234c2998033047217fc18786f5006e24540228db7001e33ca01bc003212e005c0208367006d003e319920921421dec34786910ae615dc2be85b9001e1df2022c343124a08d41bf4041816a001c04d801706ce150c001809f01ea1cfc00b8007002a000c1df9197212e08c4710401986ce027c6a84017800e02d404d80030a86006400b8021813e03d44dd4017800e006401880030042425c001853300660bc46f7868d0dde196c6f380ab0e2a373c18b801680430d446ab4019800e000c00c8021212e01045a28e04808300646bd4021804a00660018061000e14cc00c82fd212e008418a90f30c661fac4498e8d008a152c376804b00060bf400a82d30c12175c020404b968a18cc024ccf312de38ba022c00305fa001c03980150bfe151485a871505a61dd4020c7c5035e109a010c0210006001c00c909705fa0184746804122c21fc44698db70c92000a020c31700821bbc35480f11986) (ReplayFast.packedGroup 6 0x36f2019c0211b8500660108018806300846a6402f81ae0002016c0211b2500ae06d800080530084602402781a20002012c0670001008e48180008043005406e8000803f0c3c0cd401d8a76034489840138a6e14fc009401b9e56005a000c00118d9004e000801280231c4c3e64001802a0004005c52100ed0026035867108b100065fc80010035001618b8805007d000600080b700160084000c0050ad20002002c00b00a6026c05a800501ea1cfa002c0010a3e05e40028053013601848e0802300be41fc2d086eb0e160e9c33588bb1d5216a4004832d03fe0a0c09b4009801240d439587870d7d00261e48696800b018445e800100aa002a000c00902f206540008011062a00146c940119c0600160008053000a00240bc801101360c3c01a8d57005a346c7ff818a8003007402980050012004400f91610fd2390c72c804f1d1a0b5400080251a7600b46bb4025a38205e43758e6720fd007e6e2801f00a6353200fc0050d1a007429a800902f20044267809122c21fc43f488d310aa20fc8e081950cf63aa400f80311c0218cc72990f0803f03a48e0401d80a60024008809b05e61cfa002c05900da00142268068800b001400e805900ad007602c8dc6800b001402c800902f206546db40058022001431980591be100160048179007a004402c801f0092458403f882f0fe21fa42b98143106200141da8139021243fc00e401f85aa20fc004c0590012334c29a801100b200cc01291c10cc2002400f834319e2089c8948044804b00240128028802300240138dd910a233146ec8027220a18ac428801100120cbc668900b1bb1009e00b809f013602d407a8011001200ac00c8179054e41840458007006e0a92008c059002201646ee8059001221446694023907e19e48e0401b804e02d404d803b002a20f400a804b10a2376402580230212006c29a8b71009a00bc6e783171e4a1fa47218f93040a1fc442d80150e32184c34686cb0122133c42a85bb1f6e068c0d28409092a1f3422387c48047006c5b8804d005e373c18b8f250fe2234c00a804b10a2008c6968d37007e003c31584631a1100be0118d19002a1c643098027009602d429b80830a0e0142013c027005e370a028c1db078e12041d0822507ca10ba026c0971bd9009e5b8801b1f9a1fdc3f58023002a00240138dcf009a333c68c8115207e379c6c283c500b5013600a804b10a23762025c009199d009e18580650cba45840e68027193633ac65786e319c5009e4288d2d022a386a011cb71004e006c0118dcf00963f3472287de8097008c6e781b5009a00545b8801b0a6a002466c88511bf244543f48e4300963b3a026c01522aa2dc400d8023009a1fa4721875b1aad013637b8dce805f455400a40238012333c0178b710036008c3f48e430eb600540898d56805f2dc400d80230fd2390c7e68dc2804700540119155005e01340048ca2809b04bc5b8402f811e008c5b880270ff60054017804d230a044c6aa404d802a00bc428802316e2009c0c39155009a0272017cb71004e1fec0048cea80472dc401387fb001200bc666801b16e2009c3fd802f00de1fdc43b8051002a21446eb817516e23c94031830324b204cc2b980230df212b2037cfcd1c01018e5b8807b1e4901460178b71004e1fec0c38015013602d4077821f00a221446ab91851bad01460c38009013632b40fd821c805f00bc05a809b007703bc01cd149002900be01c811d00760054303802f1bd900ee5b8802700a2006c004837319b100e600a8b710036026c01c820f079d00e630380270012007c017903f007100be0f783d4803f0024662400f8c6600fa005c02b0013026c05a800b002a002403a800f003e00240408b86801f025c00f805900122e445c980731e061fcc267801f0012088c5b780731e061fb443c800f003f01cc0ad8051005e3c0c3f687e500e20054040803b1bb20b5400f403b8076005441e8de68077005400580b501360024031400f805e15ec007896e8013016400a85370c1a0022018cd93005a3422004c0730376021400a806d022200840498f030fd21fb43f78e43101a21e4731808d0af6187c4b78031110a025404b80990c5e18d401d8e59124a021c0048511046601ba04ccf030fd2390c3f888dd108e02146da82bd1b25025e2b48014812b15ec6db90a10c5e18d47198087074e17fc288408d9c5e01cc0498f030fe2234c3f98015010a36bc04685691c59024e00a82371bb10236267801523821984036868d04460c54878863311821ad413a80310eb21ce444140878b7a16fc42b4085a12e37bc00a856900e63c0c00a85350fe2237404291c10cc20d0c0228dec810b3bc46e14081802a01f628d80778a6e22fa03ac83d092101ce0058d5680df00bc0e4900e809301646ad403f8d1a0c5c72b402181d6078a00fc83b12dd003e007862d0c6216f42df87ca801f00c426b400b802a003c005801a801f45546e1400b8016003c8dd8fcc803701646f7400f8016014401783731cb21fdc3f588770036003c0108f2503de14741b38615005e0c0c183803f222a007c2e68eb321c605a4085857309b618ac6c385cd056e05da01fc03f0136020201fcf7f1b690086007800b00a239643fb87eb0c2a00bc13d803e801f002c0288e590fee1fac0078877005e0dcc6e88021009201bc88a86d280df))) (q (q (ReplayFast.packedGroup 4 0x11e01d838280631c4c00a4027804e0052005c6130029002601180191c66003400a80091ba2002c023803702b2014401280491aee38b488a86130e2645243f887ef108e209c00990ff0ae621ac315868905aa007402e83391a76013c02d804d08024002009c03b0026055411e8205009610b408f4019802a002400c84b1097a00c2023c0811bb500f6010811e801700540058bfa807700ec00a401980aa168430987130032156a01dc49d229200f403b402f805e0052019c00d17ed006e0068d54802f001c01d400d8356003400d851d002d006e03b8016801b00344868052803319ac028400d9d620052003c00b00a6005c293804709c6014433b800c800700cc02f805300060064184801b000d017e005803397f237b41878032807b15442a787cd0a9e154401e849b0f9e1d8401187b2807b014402782cf09321b7c01e402f805e2dc202ec30b00b9007620f801c8063004c21740118c260042015c019007200ac01840378056452201ac03700fa006200ec4a3006a09fc0324001803a0002010c0211e5d0036010800c80b7094c00040598042097a02bc0211b7501568c1800080a70004010807880a32b5c000404f9d960002026c21b0001012e06480008093008470140458042380201fc0211c0900f6010835c8077008419940378042) (ReplayFast.packedGroup 3 0x600680090de2004c0e281c30dda008c0008019181d004e00486f10dda008c0008c27001205cc3f78e6300a219c401186f10dda009400686a1009a002c01c80190026373c02987770ae6022402085eb0c5636dc2e080451a7a0b5417b805b0039003601c801500360034018803700121a8401180510ce2000c00c801700921bc401d8021009e00cc025848d04aa016402140498046012202dc33900b5007e378801f008e18ac16a8044806f002435080068013025c0044015806e0052000c00100290046008801480a743fc00a4045a23e005201dc03b15c900360068044809b0204710404b801a3732024c00d1bd5)) (q (ReplayFast.packedGroup 2 0xb40228007056e013c24d848d0021001e167803c8007000401c8027005100060008023006e00545e78d79001205cc3f88847061e007a000c0090d42001c0048001104a1fac0b98bf88003000400486a10005000600486a10002001c5fc40018002003400481730fe2234c423804705aa006402286b91b9d) (ReplayFast.packedGroup 1 0x1c802f000200ac01a800d000643443f888d30012014402a85a50016008c0188019007e015c002800f0c56))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27752 : (runProg 6 (evenMask 217) (s27752,get4 s27752 0) p27752).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6431 := (m.poolC false [20, 46] [58] 0 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h38 h47 h52 h85 h99 h108 h111 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u100 := (R u116 (R u108 (R u99 Z1852 99) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u25 := (R (R (R (R Z6429 u21 21) u47 47) u85 85) u111 111)
  have u89 := (R (R (R (R Z6430 u21 21) u47 47) u85 85) u111 111)
  have u59 := (R (R (R (R Z6431 u21 21) u47 47) u85 85) u111 111)
  have u123 := (R (R (R (R Z6432 u21 21) u47 47) u85 85) u111 111)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s27752 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3401,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z722,Z4953,Z722,Z722⟩,⟨(R u91 Z1425 91),Z6974,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2450,(R (R Z7673 u47 47) u111 111),Z2450,Z2450⟩⟩,⟨⟨Z184,Z3652,Z184,Z184⟩,⟨Z883,Z5176,Z883,Z883⟩,⟨(R u27 Z1566 27),(R (R Z7132 u47 47) u111 111),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R (R u116 Z2695 116) u124 124)⟩,⟨⟨(R u1 Z415 1),Z3873,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1036,Z5525,Z1036,Z1036⟩,⟨(R u37 Z1885 37),(R (R Z7307 u21 21) u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u128 (R u116 Z2890 116) 128)⟩,⟨⟨(R u108 Z610 108),(R (R Z4758 u8 8) u100 100),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1226 u8 8),(R (R Z6834 u47 47) u111 111),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R Z2140 u44 44),(R (R Z7493 u21 21) u85 85),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u128 Z3187 128)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3446,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z773 u111 111),(R Z5085 u124 124),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1501,Z7024,Z1501,Z1501⟩,⟨(R u121 Z2516 121),(R (R Z7761 u47 47) u111 111),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3713,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z918,(R Z5282 u124 124),Z918,Z918⟩,⟨Z1617,Z7188,Z1617,Z1617⟩,Z2753⟩,⟨⟨Z484,(R Z4014 u8 8),Z484,Z484⟩,⟨Z1136,(R Z5777 u100 100),Z1136,Z1136⟩,⟨(R u101 Z1935 101),Z7337,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨Z669,(R Z4797 u8 8),Z669,Z669⟩,⟨Z1244,(R (R Z6896 u47 47) u111 111),Z1244,Z1244⟩,⟨(R u108 (R u99 Z2198 99) 108),Z7525,(R u108 (R u99 Z2198 99) 108),(R u108 (R u99 Z2198 99) 108)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3540,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z801 u8 8),Z5108,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1517,Z7057,Z1517,Z1517⟩,(R u116 Z2570 116)⟩,⟨⟨Z347,Z3780,Z347,Z347⟩,⟨(R u27 Z954 27),Z5383,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u128 Z1647 128),Z7212,(R u128 Z1647 128),(R u128 Z1647 128)⟩,Z2801⟩,⟨⟨(R u27 Z518 27),Z4175,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1157,Z6749,Z1157,Z1157⟩,⟨(R u101 Z2000 101),(R (R Z7398 u21 21) u85 85),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2977 121)⟩,⟨⟨Z685,(R (R Z4828 u8 8) u100 100),Z685,Z685⟩,⟨Z1345,(R (R Z6919 u21 21) u85 85),Z1345,Z1345⟩,⟨(R u37 Z2285 37),(R (R Z7572 u21 21) u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3593,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z822,(R Z5148 u100 100),Z822,Z822⟩,⟨Z1540,(R (R Z7090 u47 47) u111 111),Z1540,Z1540⟩,Z2594⟩,⟨⟨Z391,Z3829,Z391,Z391⟩,⟨(R Z1012 u52 52),(R Z5451 u124 124),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R (R Z1760 u97 97) u100 100),Z7251,(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩,Z2853⟩,⟨⟨Z582,(R Z4573 u100 100),Z582,Z582⟩,⟨(R Z1198 u85 85),Z6800,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u57 Z2067 57),Z7438,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z3132 121)⟩,⟨⟨Z706,(R Z4874 u8 8),Z706,Z706⟩,⟨(R u91 Z1387 91),Z6947,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2345,(R (R (R (R Z7607 u21 21) u47 47) u85 85) u111 111),Z2345,Z2345⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3408,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z729,(R Z5051 u124 124),Z729,Z729⟩,⟨Z1447,Z6980,Z1447,Z1447⟩,⟨(R u128 (R u108 Z2473 108) 128),(R (R Z7718 u47 47) u111 111),(R u128 (R u108 Z2473 108) 128),(R u128 (R u108 Z2473 108) 128)⟩⟩,⟨⟨(R Z191 u100 100),Z3660,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z890,(R Z5180 u124 124),Z890,Z890⟩,⟨(R u91 Z1580 91),Z7161,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R (R u116 (R Z2699 u100 100) 116) u124 124)⟩,⟨⟨(R u65 Z437 65),Z3879,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1108,(R Z5550 u100 100),Z1108,Z1108⟩,⟨(R u101 Z1892 101),(R (R Z7315 u47 47) u111 111),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u128 (R u116 Z2896 116) 128)⟩,⟨⟨Z619,(R Z4764 u8 8),Z619,Z619⟩,⟨Z1231,Z6860,Z1231,Z1231⟩,⟨Z2148,(R (R Z7499 u21 21) u85 85),Z2148,Z2148⟩,Z3194⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3475,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z777,Z5089,Z777,Z777⟩,⟨Z1505,Z7038,Z1505,Z1505⟩,⟨(R Z2537 u97 97),(R (R Z7810 u47 47) u111 111),(R Z2537 u97 97),(R Z2537 u97 97)⟩⟩,⟨⟨Z293,Z3746,Z293,Z293⟩,⟨Z927,(R Z5317 u100 100),Z927,Z927⟩,⟨(R Z1630 u64 64),Z7192,(R Z1630 u64 64),(R Z1630 u64 64)⟩,Z2766⟩,⟨⟨Z492,(R Z4034 u8 8),Z492,Z492⟩,⟨Z1140,Z5803,Z1140,Z1140⟩,⟨(R u101 Z1939 101),Z7350,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 Z2939 121)⟩,⟨⟨Z673,(R (R Z4803 u8 8) u100 100),Z673,Z673⟩,⟨Z1248,Z6902,Z1248,Z1248⟩,⟨(R u108 Z2250 108),(R (R Z7541 u47 47) u111 111),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R (R (R Z3236 u47 47) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3551,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z806,Z5114,Z806,Z806⟩,⟨Z1526,Z7066,Z1526,Z1526⟩,Z2577⟩,⟨⟨Z352,Z3789,Z352,Z352⟩,⟨(R u91 Z971 91),Z5401,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u128 Z1651 128),(R (R Z7217 u21 21) u85 85),(R u128 Z1651 128),(R u128 Z1651 128)⟩,Z2805⟩,⟨⟨(R u91 Z544 91),Z4290,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1169 u21 21),Z6761,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R (R Z2034 u8 8) u38 38),Z7408,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u121 Z2981 121)⟩,⟨⟨Z689,(R Z4842 u8 8),Z689,Z689⟩,⟨Z1352,(R (R Z6927 u47 47) u111 111),Z1352,Z1352⟩,⟨(R u101 Z2307 101),(R (R Z7578 u21 21) u85 85),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3613,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z826,(R Z5155 u100 100),Z826,Z826⟩,⟨Z1546,(R (R Z7099 u21 21) u85 85),Z1546,Z1546⟩,(R u116 Z2621 116)⟩,⟨⟨Z397,Z3839,Z397,Z397⟩,⟨(R u116 Z1019 116),(R Z5469 u100 100),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u99 Z1811 99),Z7270,(R u99 Z1811 99),(R u99 Z1811 99)⟩,Z2857⟩,⟨⟨(R u108 Z595 108),Z4678,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1202,(R (R Z6807 u21 21) u85 85),Z1202,Z1202⟩,⟨(R u121 Z2096 121),Z7447,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z3142 121)⟩,⟨⟨Z710,(R Z4887 u8 8),Z710,Z710⟩,⟨Z1394,Z6953,Z1394,Z1394⟩,⟨(R Z2353 u38 38),(R (R Z7620 u21 21) u85 85),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3420,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z752,Z5073,Z752,Z752⟩,⟨(R (R Z1473 u21 21) u25 25),Z6993,(R (R Z1473 u21 21) u25 25),(R (R Z1473 u21 21) u25 25)⟩,⟨(R u128 Z2477 128),(R (R Z7725 u47 47) u111 111),(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3689,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z901,Z5188,Z901,Z901⟩,⟨(R u91 Z1590 91),Z7173,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u37 Z2708 37)⟩,⟨⟨Z459,Z3883,Z459,Z459⟩,⟨Z1112,(R Z5569 u124 124),Z1112,Z1112⟩,⟨(R u101 Z1897 101),(R (R Z7321 u21 21) u85 85),(R u101 Z1897 101),(R u101 Z1897 101)⟩,Z2901⟩,⟨⟨Z642,(R Z4768 u8 8),Z642,Z642⟩,⟨Z1236,(R (R Z6875 u47 47) u111 111),Z1236,Z1236⟩,⟨(R u108 Z2156 108),Z7506,(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3495,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z783,Z5095,Z783,Z783⟩,⟨Z1509,Z7045,Z1509,Z1509⟩,⟨Z2558,Z7840,Z2558,Z2558⟩⟩,⟨⟨Z297,Z3758,Z297,Z297⟩,⟨Z932,Z5323,Z932,Z932⟩,⟨(R u128 Z1636 128),Z7199,(R u128 Z1636 128),(R u128 Z1636 128)⟩,(R Z2776 u38 38)⟩,⟨⟨Z504,Z4107,Z504,Z504⟩,⟨(R Z1144 u85 85),(R Z5850 u124 124),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z1961 37),Z7360,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z2948 57)⟩,⟨⟨Z677,(R Z4809 u8 8),Z677,Z677⟩,⟨Z1252,Z6906,Z1252,Z1252⟩,⟨(R (R u108 (R Z2270 u100 100) 108) u124 124),Z7554,(R (R u108 (R Z2270 u100 100) 108) u124 124),(R (R u108 (R Z2270 u100 100) 108) u124 124)⟩,Z3252⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3570,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z811,Z5127,Z811,Z811⟩,⟨Z1531,(R (R Z7077 u47 47) u111 111),Z1531,Z1531⟩,(R u116 Z2581 116)⟩,⟨⟨Z383,Z3814,Z383,Z383⟩,⟨(R u91 Z982 91),Z5424,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z7224 u21 21) u85 85),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2816⟩,⟨⟨(R u91 Z555 91),Z4362,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1181,Z6776,Z1181,Z1181⟩,⟨Z2053,(R (R Z7413 u21 21) u85 85),Z2053,Z2053⟩,(R (R (R Z3076 u44 44) u52 52) u59 59)⟩,⟨⟨Z698,(R (R Z4849 u8 8) u100 100),Z698,Z698⟩,⟨(R Z1357 u89 89),Z6934,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u101 Z2322 101),(R (R Z7585 u21 21) u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3317⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3619,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z830,(R Z5162 u124 124),Z830,Z830⟩,⟨Z1552,(R (R Z7105 u21 21) u85 85),Z1552,Z1552⟩,(R u116 (R u99 Z2630 99) 116)⟩,⟨⟨Z401,Z3859,Z401,Z401⟩,⟨Z1027,Z5479,Z1027,Z1027⟩,⟨(R (R u99 (R Z1815 u97 97) 99) u100 100),(R (R Z7284 u47 47) u111 111),(R (R u99 (R Z1815 u97 97) 99) u100 100),(R (R u99 (R Z1815 u97 97) 99) u100 100)⟩,Z2863⟩,⟨⟨Z602,(R Z4747 u8 8),Z602,Z602⟩,⟨Z1208,(R (R (R (R Z6813 u21 21) u47 47) u85 85) u111 111),Z1208,Z1208⟩,⟨(R Z2112 u97 97),(R (R Z7474 u47 47) u111 111),(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 Z3150 121)⟩,⟨⟨Z714,(R Z4894 u8 8),Z714,Z714⟩,⟨(R u27 Z1400 27),(R (R Z6960 u21 21) u85 85),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2374,(R (R Z7630 u21 21) u85 85),Z2374,Z2374⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3437,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z761,Z5079,Z761,Z761⟩,⟨(R (R Z1495 u85 85) u89 89),Z7010,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R u128 Z2481 128),Z7746,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3696,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z908,Z5192,Z908,Z908⟩,⟨(R u91 Z1597 91),Z7182,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u101 Z2732 101)⟩,⟨⟨Z472,(R Z3982 u8 8),Z472,Z472⟩,⟨Z1132,Z5587,Z1132,Z1132⟩,⟨(R u101 (R Z1904 u97 97) 101),(R (R (R (R Z7327 u21 21) u47 47) u85 85) u111 111),(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,(R u128 Z2905 128)⟩,⟨⟨Z656,(R (R Z4781 u8 8) u124 124),Z656,Z656⟩,⟨Z1240,Z6887,Z1240,Z1240⟩,⟨Z2160,Z7512,Z2160,Z2160⟩,Z3202⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3512,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z793,Z5100,Z793,Z793⟩,⟨Z1513,Z7051,Z1513,Z1513⟩,(R Z2563 u52 52)⟩,⟨⟨(R Z322 u8 8),Z3763,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u27 Z938 27),Z5356,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1643,Z7204,Z1643,Z1643⟩,Z2781⟩,⟨⟨Z509,Z4142,Z509,Z509⟩,⟨Z1148,(R (R Z6735 u21 21) u85 85),Z1148,Z1148⟩,⟨(R u101 Z1987 101),Z7385,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u57 Z2952 57)⟩,⟨⟨Z681,(R Z4822 u8 8),Z681,Z681⟩,⟨(R Z1329 u25 25),Z6914,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R (R u108 (R Z2275 u100 100) 108) u124 124),Z7564,(R (R u108 (R Z2275 u100 100) 108) u124 124),(R (R u108 (R Z2275 u100 100) 108) u124 124)⟩,(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3577,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z816,Z5134,Z816,Z816⟩,⟨Z1536,Z7083,Z1536,Z1536⟩,Z2585⟩,⟨⟨Z387,Z3820,Z387,Z387⟩,⟨Z995,Z5432,Z995,Z995⟩,⟨(R Z1735 u38 38),(R (R Z7233 u47 47) u111 111),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2830⟩,⟨⟨Z570,Z4506,Z570,Z570⟩,⟨Z1193,(R (R Z6788 u47 47) u111 111),Z1193,Z1193⟩,⟨(R Z2060 u100 100),(R (R Z7420 u21 21) u85 85),(R Z2060 u100 100),(R Z2060 u100 100)⟩,(R u57 Z3111 57)⟩,⟨⟨Z702,(R (R Z4866 u8 8) u100 100),Z702,Z702⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z6940,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2335,(R (R (R (R Z7592 u21 21) u47 47) u85 85) u111 111),Z2335,Z2335⟩,Z3331⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3635,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u65 Z859 65),Z5172,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1559 27),(R (R Z7123 u47 47) u111 111),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u116 Z2677 116)⟩,⟨⟨Z405,Z3863,Z405,Z405⟩,⟨(R u116 Z1031 116),(R Z5496 u124 124),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R (R Z1843 u35 35) u44 44) u52 52),Z7296,(R (R (R Z1843 u35 35) u44 44) u52 52),(R (R (R Z1843 u35 35) u44 44) u52 52)⟩,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u108 Z606 108),(R Z4754 u8 8),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1219,(R (R Z6824 u47 47) u111 111),Z1219,Z1219⟩,⟨Z2134,(R (R Z7481 u47 47) u111 111),Z2134,Z2134⟩,(R Z3179 u64 64)⟩,⟨⟨Z718,(R (R Z4901 u8 8) u124 124),Z718,Z718⟩,⟨(R u27 Z1404 27),(R (R (R (R Z6966 u21 21) u47 47) u85 85) u111 111),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2379,(R (R Z7647 u47 47) u111 111),Z2379,Z2379⟩,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3403,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z723,Z4962,Z723,Z723⟩,⟨(R u91 Z1426 91),Z6976,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R Z7679 u47 47) u111 111),(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64)⟩⟩,⟨⟨Z188,Z3653,Z188,Z188⟩,⟨Z884,Z5177,Z884,Z884⟩,⟨(R u27 Z1570 27),Z7149,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u116 (R Z2696 u100 100) 116)⟩,⟨⟨(R u1 Z417 1),Z3874,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1095,Z5526,Z1095,Z1095⟩,⟨(R (R u37 Z1888 37) u38 38),Z7308,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u116 Z2891 116)⟩,⟨⟨(R u108 Z611 108),(R Z4759 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1227 u8 8),Z6836,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u108 Z2144 108),(R (R Z7495 u21 21) u85 85),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u128 Z3188 128)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3451,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z774 u111 111),Z5086,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1502,Z7025,Z1502,Z1502⟩,⟨(R u121 Z2519 121),(R (R Z7803 u47 47) u111 111),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R Z272 u38 38),Z3715,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z920,(R Z5300 u124 124),Z920,Z920⟩,⟨Z1620,(R (R Z7189 u21 21) u85 85),Z1620,Z1620⟩,Z2754⟩,⟨⟨Z485,(R Z4022 u8 8),Z485,Z485⟩,⟨Z1137,(R Z5779 u100 100),Z1137,Z1137⟩,⟨(R u101 Z1936 101),(R (R Z7338 u47 47) u111 111),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u121 Z2931 121)⟩,⟨⟨Z670,(R Z4800 u8 8),Z670,Z670⟩,⟨Z1245,Z6898,Z1245,Z1245⟩,⟨(R u108 Z2200 108),(R (R Z7526 u47 47) u111 111),(R u108 Z2200 108),(R u108 Z2200 108)⟩,(R (R (R Z3232 u47 47) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3545,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z802 u8 8),Z5109,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1520,Z7058,Z1520,Z1520⟩,(R u116 Z2571 116)⟩,⟨⟨Z348,Z3784,Z348,Z348⟩,⟨(R u91 Z964 91),Z5388,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u128 Z1648 128),Z7213,(R u128 Z1648 128),(R u128 Z1648 128)⟩,Z2802⟩,⟨⟨(R u27 Z520 27),(R Z4178 u124 124),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1158,(R (R Z6751 u21 21) u85 85),Z1158,Z1158⟩,⟨Z2011,Z7403,Z2011,Z2011⟩,(R u121 Z2978 121)⟩,⟨⟨Z686,(R Z4834 u8 8),Z686,Z686⟩,⟨Z1347,Z6921,Z1347,Z1347⟩,⟨(R u37 Z2294 37),(R (R (R (R Z7573 u21 21) u47 47) u85 85) u111 111),(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u128 Z3310 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3596,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z823,(R Z5150 u100 100),Z823,Z823⟩,⟨Z1542,Z7093,Z1542,Z1542⟩,(R (R (R Z2615 u35 35) u52 52) u59 59)⟩,⟨⟨Z392,Z3830,Z392,Z392⟩,⟨(R Z1013 u52 52),(R Z5454 u100 100),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R (R Z1761 u97 97) u100 100),(R (R Z7252 u47 47) u111 111),(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩,Z2854⟩,⟨⟨(R Z588 u44 44),Z4598,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1199,(R (R Z6801 u47 47) u111 111),Z1199,Z1199⟩,⟨(R u57 Z2070 57),(R (R Z7439 u47 47) u111 111),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z3136 121)⟩,⟨⟨Z707,(R Z4877 u8 8),Z707,Z707⟩,⟨(R u91 Z1388 91),Z6948,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2348,(R (R Z7609 u21 21) u85 85),Z2348,Z2348⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3413,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z732,(R Z5063 u100 100),Z732,Z732⟩,⟨(R (R Z1469 u21 21) u25 25),Z6986,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨(R u108 Z2474 108),Z7720,(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨(R Z192 u100 100),Z3661,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z894,Z5181,Z894,Z894⟩,⟨(R u91 Z1584 91),(R (R Z7164 u47 47) u111 111),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2700⟩,⟨⟨(R u65 Z443 65),Z3880,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1109,Z5557,Z1109,Z1109⟩,⟨(R u101 Z1893 101),Z7317,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u116 Z2897 116)⟩,⟨⟨Z621,(R (R Z4765 u8 8) u124 124),Z621,Z621⟩,⟨Z1232,Z6861,Z1232,Z1232⟩,⟨Z2150,Z7501,Z2150,Z2150⟩,(R u128 Z3195 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3477,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z778,Z5090,Z778,Z778⟩,⟨Z1506,Z7039,Z1506,Z1506⟩,⟨Z2541,Z7815,Z2541,Z2541⟩⟩,⟨⟨Z294,Z3747,Z294,Z294⟩,⟨Z929,Z5318,Z929,Z929⟩,⟨(R Z1631 u64 64),Z7194,(R Z1631 u64 64),(R Z1631 u64 64)⟩,Z2768⟩,⟨⟨Z497,(R Z4035 u8 8),Z497,Z497⟩,⟨Z1141,Z5805,Z1141,Z1141⟩,⟨(R u101 Z1940 101),Z7356,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨Z674,(R Z4804 u8 8),Z674,Z674⟩,⟨Z1249,Z6903,Z1249,Z1249⟩,⟨(R u108 Z2253 108),Z7543,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u128 Z3239 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3563,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z807,Z5115,Z807,Z807⟩,⟨Z1527,(R (R Z7069 u21 21) u85 85),Z1527,Z1527⟩,(R u116 Z2578 116)⟩,⟨⟨Z380,Z3810,Z380,Z380⟩,⟨(R u91 Z973 91),Z5406,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u128 Z1652 128),(R (R Z7219 u21 21) u85 85),(R u128 Z1652 128),(R u128 Z1652 128)⟩,Z2806⟩,⟨⟨(R u91 Z548 91),Z4318,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1170 u21 21),(R (R Z6766 u21 21) u85 85),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R Z2035 u8 8) u38 38),Z7409,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 Z2982 121)⟩,⟨⟨Z690,(R Z4843 u8 8),Z690,Z690⟩,⟨(R Z1354 u89 89),Z6929,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u101 Z2310 101),(R (R Z7580 u21 21) u85 85),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u128 Z3314 128)⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3614,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z827,Z5158,Z827,Z827⟩,⟨Z1547,(R (R Z7101 u21 21) u85 85),Z1547,Z1547⟩,(R u116 (R u99 Z2623 99) 116)⟩,⟨⟨Z398,Z3840,Z398,Z398⟩,⟨(R u116 Z1022 116),(R (R Z5470 u100 100) u124 124),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u100 100),(R (R Z7278 u47 47) u111 111),(R (R u99 (R Z1812 u97 97) 99) u100 100),(R (R u99 (R Z1812 u97 97) 99) u100 100)⟩,Z2858⟩,⟨⟨Z596,(R Z4682 u124 124),Z596,Z596⟩,⟨Z1203,(R (R Z6808 u21 21) u85 85),Z1203,Z1203⟩,⟨(R u121 Z2100 121),(R (R Z7448 u47 47) u111 111),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z3143 121)⟩,⟨⟨Z711,(R Z4890 u8 8),Z711,Z711⟩,⟨(R u27 Z1395 27),(R (R Z6954 u47 47) u111 111),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2354 u38 38),(R (R Z7621 u21 21) u85 85),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3432,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z753,Z5074,Z753,Z753⟩,⟨Z1476,Z6995,Z1476,Z1476⟩,⟨(R u128 (R u108 Z2478 108) 128),Z7730,(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3690,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z904,Z5189,Z904,Z904⟩,⟨(R u91 Z1591 91),Z7174,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u37 Z2712 37)⟩,⟨⟨Z460,Z3884,Z460,Z460⟩,⟨Z1113,Z5570,Z1113,Z1113⟩,⟨(R u101 Z1901 101),(R (R Z7322 u21 21) u85 85),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u128 (R u116 Z2902 116) 128)⟩,⟨⟨Z643,(R Z4769 u8 8),Z643,Z643⟩,⟨Z1237,(R (R Z6876 u47 47) u111 111),Z1237,Z1237⟩,⟨(R u108 Z2157 108),(R (R Z7507 u47 47) u111 111),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3508,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z784,Z5096,Z784,Z784⟩,⟨Z1510,Z7047,Z1510,Z1510⟩,⟨Z2560,(R (R Z7846 u47 47) u111 111),Z2560,Z2560⟩⟩,⟨⟨Z298,Z3760,Z298,Z298⟩,⟨Z933,(R Z5324 u124 124),Z933,Z933⟩,⟨Z1640,Z7200,Z1640,Z1640⟩,(R Z2777 u38 38)⟩,⟨⟨Z506,Z4126,Z506,Z506⟩,⟨(R Z1145 u85 85),Z6716,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1962 37),Z7371,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z2949 57)⟩,⟨⟨Z678,(R (R Z4810 u8 8) u124 124),Z678,Z678⟩,⟨Z1253,Z6907,Z1253,Z1253⟩,⟨(R (R u108 Z2272 108) u124 124),Z7555,(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,(R (R Z3263 u111 111) u123 123)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3572,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z812,Z5129,Z812,Z812⟩,⟨Z1533,Z7079,Z1533,Z1533⟩,(R u116 Z2582 116)⟩,⟨⟨Z384,Z3816,Z384,Z384⟩,⟨Z985,Z5425,Z985,Z985⟩,⟨Z1712,(R (R Z7225 u21 21) u85 85),Z1712,Z1712⟩,Z2824⟩,⟨⟨(R u91 Z557 91),Z4398,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1182,Z6779,Z1182,Z1182⟩,⟨Z2057,(R (R Z7415 u21 21) u85 85),Z2057,Z2057⟩,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z699,(R Z4855 u8 8),Z699,Z699⟩,⟨(R Z1358 u89 89),Z6935,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2329,(R (R Z7586 u21 21) u85 85),Z2329,Z2329⟩,Z3319⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3620,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u1 Z833 1),Z5163,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1553,(R (R Z7113 u47 47) u111 111),Z1553,Z1553⟩,(R u99 Z2632 99)⟩,⟨⟨Z402,Z3860,Z402,Z402⟩,⟨(R u116 Z1028 116),Z5488,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u99 (R Z1817 u97 97) 99),(R (R Z7285 u47 47) u111 111),(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,Z2869⟩,⟨⟨Z603,(R Z4751 u8 8),Z603,Z603⟩,⟨Z1212,(R (R Z6815 u21 21) u85 85),Z1212,Z1212⟩,⟨Z2117,Z7476,Z2117,Z2117⟩,Z3155⟩,⟨⟨Z715,(R (R Z4898 u8 8) u124 124),Z715,Z715⟩,⟨(R u27 Z1401 27),(R (R Z6961 u21 21) u85 85),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2376,Z7640,Z2376,Z2376⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3439,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z764,Z5081,Z764,Z764⟩,⟨(R (R Z1498 u85 85) u89 89),Z7013,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨(R u57 Z2490 57),(R (R Z7754 u47 47) u111 111),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z247,Z3707,Z247,Z247⟩,⟨Z909,Z5199,Z909,Z909⟩,⟨(R u91 Z1598 91),(R (R Z7183 u47 47) u111 111),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u101 Z2734 101)⟩,⟨⟨Z480,(R Z3990 u8 8),Z480,Z480⟩,⟨Z1133,(R Z5677 u124 124),Z1133,Z1133⟩,⟨(R u101 Z1932 101),(R (R Z7329 u21 21) u85 85),(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u57 Z2915 57)⟩,⟨⟨Z665,(R Z4787 u8 8),Z665,Z665⟩,⟨Z1241,(R (R Z6888 u21 21) u85 85),Z1241,Z1241⟩,⟨Z2161,Z7516,Z2161,Z2161⟩,Z3203⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3514,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z796,Z5101,Z796,Z796⟩,⟨Z1514,Z7054,Z1514,Z1514⟩,(R Z2565 u52 52)⟩,⟨⟨(R Z323 u8 8),Z3774,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u27 Z941 27),Z5357,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1644,Z7205,Z1644,Z1644⟩,Z2786⟩,⟨⟨Z510,Z4154,Z510,Z510⟩,⟨Z1154,Z6742,Z1154,Z1154⟩,⟨(R u101 Z1988 101),(R (R Z7389 u47 47) u111 111),(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u57 Z2953 57)⟩,⟨⟨Z682,(R Z4824 u8 8),Z682,Z682⟩,⟨(R Z1330 u25 25),Z6915,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2276,(R (R Z7567 u21 21) u85 85),Z2276,Z2276⟩,(R u128 Z3299 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3578,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z817,(R Z5135 u124 124),Z817,Z817⟩,⟨Z1537,Z7084,Z1537,Z1537⟩,Z2586⟩,⟨⟨Z388,Z3823,Z388,Z388⟩,⟨Z1000,Z5439,Z1000,Z1000⟩,⟨(R Z1737 u38 38),Z7235,(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2831⟩,⟨⟨Z576,(R Z4513 u100 100),Z576,Z576⟩,⟨(R Z1195 u85 85),Z6790,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2061,(R (R Z7421 u21 21) u85 85),Z2061,Z2061⟩,(R u57 Z3112 57)⟩,⟨⟨Z703,(R Z4869 u8 8),Z703,Z703⟩,⟨(R u91 Z1379 91),(R (R Z6941 u47 47) u111 111),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2336,(R (R Z7594 u21 21) u85 85),Z2336,Z2336⟩,Z3337⟩⟩,⟨⟨⟨Z172,Z3637,Z172,Z172⟩,⟨(R u65 Z866 65),Z5173,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1560 27),Z7125,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u116 Z2680 116)⟩,⟨⟨Z406,Z3864,Z406,Z406⟩,⟨(R u116 Z1033 116),(R Z5503 u124 124),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u37 Z1879 37),Z7297,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u108 Z607 108),(R Z4755 u8 8),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1222 u8 8),Z6827,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2135,(R (R Z7489 u21 21) u85 85),Z2135,Z2135⟩,(R Z3180 u64 64)⟩,⟨⟨Z719,Z4906,Z719,Z719⟩,⟨(R u91 Z1421 91),(R (R Z6968 u21 21) u85 85),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2380,Z7649,Z2380,Z2380⟩,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3405,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z724,(R Z4988 u124 124),Z724,Z724⟩,⟨(R u91 Z1428 91),(R (R Z6977 u47 47) u111 111),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R Z2461 u44 44) u64 64),(R (R Z7680 u47 47) u111 111),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩⟩,⟨⟨(R Z189 u100 100),Z3656,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z885,Z5178,Z885,Z885⟩,⟨(R u27 Z1571 27),(R (R Z7158 u47 47) u111 111),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R (R u116 (R Z2697 u100 100) 116) u124 124)⟩,⟨⟨(R Z429 u25 25),Z3875,(R Z429 u25 25),(R Z429 u25 25)⟩,⟨Z1106,(R Z5529 u124 124),Z1106,Z1106⟩,⟨(R u101 Z1889 101),Z7309,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u116 Z2892 116)⟩,⟨⟨Z612,(R Z4761 u8 8),Z612,Z612⟩,⟨Z1228,Z6842,Z1228,Z1228⟩,⟨(R u108 Z2145 108),(R (R (R (R Z7496 u21 21) u47 47) u85 85) u111 111),(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3192⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3470,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z775 u111 111),Z5087,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1503,(R (R Z7028 u47 47) u111 111),Z1503,Z1503⟩,⟨(R u121 Z2523 121),Z7805,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z287,Z3739,Z287,Z287⟩,⟨Z922,(R Z5310 u124 124),Z922,Z922⟩,⟨(R Z1628 u64 64),Z7190,(R Z1628 u64 64),(R Z1628 u64 64)⟩,Z2755⟩,⟨⟨Z488,(R Z4026 u8 8),Z488,Z488⟩,⟨Z1138,(R (R Z5783 u100 100) u124 124),Z1138,Z1138⟩,⟨(R u101 Z1937 101),Z7340,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2932 121)⟩,⟨⟨Z671,(R Z4801 u8 8),Z671,Z671⟩,⟨Z1246,Z6899,Z1246,Z1246⟩,⟨(R u108 (R u99 Z2205 99) 108),Z7528,(R u108 (R u99 Z2205 99) 108),(R u108 (R u99 Z2205 99) 108)⟩,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3546,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z803 u8 8),(R Z5112 u124 124),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1521,(R (R Z7063 u47 47) u111 111),Z1521,Z1521⟩,Z2573⟩,⟨⟨Z349,Z3786,Z349,Z349⟩,⟨(R u91 Z967 91),Z5397,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1649,(R (R Z7215 u21 21) u85 85),Z1649,Z1649⟩,Z2803⟩,⟨⟨(R u27 Z524 27),Z4182,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1167,Z6758,Z1167,Z1167⟩,⟨Z2028,Z7405,Z2028,Z2028⟩,(R u121 Z2979 121)⟩,⟨⟨Z687,(R Z4838 u8 8),Z687,Z687⟩,⟨Z1350,Z6922,Z1350,Z1350⟩,⟨(R u37 Z2296 37),(R (R Z7575 u21 21) u85 85),(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3599,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z824,(R Z5151 u100 100),Z824,Z824⟩,⟨Z1543,(R (R Z7096 u21 21) u85 85),Z1543,Z1543⟩,(R (R (R Z2618 u35 35) u52 52) u59 59)⟩,⟨⟨Z393,Z3833,Z393,Z393⟩,⟨(R Z1014 u52 52),Z5460,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R Z1762 u97 97) u100 100),(R (R Z7267 u47 47) u111 111),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,Z2855⟩,⟨⟨(R Z590 u44 44),Z4650,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1200 u85 85),Z6803,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u57 Z2074 57),Z7441,(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u121 Z3137 121)⟩,⟨⟨Z708,(R Z4883 u8 8),Z708,Z708⟩,⟨(R u91 Z1390 91),Z6949,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2350 u38 38),(R (R Z7610 u21 21) u85 85),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3415,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z735,Z5066,Z735,Z735⟩,⟨(R Z1470 u25 25),Z6989,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R u128 Z2475 128),Z7721,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨(R Z193 u100 100),Z3663,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z896,Z5182,Z896,Z896⟩,⟨(R u91 Z1585 91),(R (R Z7165 u47 47) u111 111),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u37 Z2703 37)⟩,⟨⟨(R u65 Z450 65),Z3881,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1110,Z5558,Z1110,Z1110⟩,⟨(R u101 Z1895 101),Z7318,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u116 Z2898 116)⟩,⟨⟨Z631,(R Z4766 u8 8),Z631,Z631⟩,⟨Z1233,(R (R Z6869 u47 47) u111 111),Z1233,Z1233⟩,⟨(R u108 Z2154 108),Z7502,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u128 Z3196 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3489,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z780,Z5091,Z780,Z780⟩,⟨Z1507,(R (R Z7040 u21 21) u85 85),Z1507,Z1507⟩,⟨Z2547,(R (R Z7834 u47 47) u111 111),Z2547,Z2547⟩⟩,⟨⟨Z295,Z3749,Z295,Z295⟩,⟨Z930,Z5320,Z930,Z930⟩,⟨Z1634,Z7196,Z1634,Z1634⟩,Z2771⟩,⟨⟨Z499,Z4098,Z499,Z499⟩,⟨(R Z1142 u85 85),(R Z5840 u124 124),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1941 101),(R (R Z7357 u47 47) u111 111),(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2946⟩,⟨⟨Z675,(R Z4806 u8 8),Z675,Z675⟩,⟨Z1250,(R (R Z6904 u21 21) u85 85),Z1250,Z1250⟩,⟨(R u108 Z2256 108),Z7544,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u128 Z3241 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3564,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z808,Z5116,Z808,Z808⟩,⟨Z1528,Z7071,Z1528,Z1528⟩,(R u116 Z2579 116)⟩,⟨⟨Z381,Z3811,Z381,Z381⟩,⟨(R u91 Z977 91),(R Z5415 u124 124),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1653,(R (R Z7221 u21 21) u85 85),Z1653,Z1653⟩,Z2810⟩,⟨⟨(R u91 Z550 91),Z4322,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1173,Z6773,Z1173,Z1173⟩,⟨(R (R Z2037 u8 8) u38 38),(R (R Z7411 u21 21) u85 85),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R Z2998 u124 124)⟩,⟨⟨Z691,(R (R Z4846 u8 8) u124 124),Z691,Z691⟩,⟨(R Z1355 u89 89),Z6932,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u101 Z2311 101),(R (R Z7582 u21 21) u85 85),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u128 (R Z3315 u124 124) 128)⟩⟩,⟨⟨⟨Z141,Z3615,Z141,Z141⟩,⟨Z828,Z5159,Z828,Z828⟩,⟨Z1548,(R (R (R (R Z7102 u21 21) u47 47) u85 85) u111 111),Z1548,Z1548⟩,(R u116 (R u99 Z2626 99) 116)⟩,⟨⟨Z399,Z3854,Z399,Z399⟩,⟨(R u116 Z1025 116),Z5474,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u100 100),Z7280,(R (R u99 (R Z1813 u97 97) 99) u100 100),(R (R u99 (R Z1813 u97 97) 99) u100 100)⟩,Z2859⟩,⟨⟨(R u108 Z598 108),Z4686,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1205,(R (R Z6810 u21 21) u85 85),Z1205,Z1205⟩,⟨(R u121 Z2102 121),Z7450,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z3144 121)⟩,⟨⟨Z712,(R (R Z4891 u8 8) u124 124),Z712,Z712⟩,⟨(R u27 Z1398 27),Z6956,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2355 u38 38),(R (R (R (R Z7624 u21 21) u47 47) u85 85) u111 111),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3433,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z755,Z5076,Z755,Z755⟩,⟨Z1483,(R (R Z6996 u47 47) u111 111),Z1483,Z1483⟩,⟨(R u108 Z2479 108),(R (R Z7743 u47 47) u111 111),(R u108 Z2479 108),(R u108 Z2479 108)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3691,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z905,(R Z5190 u124 124),Z905,Z905⟩,⟨(R u91 Z1592 91),(R (R Z7175 u21 21) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u37 Z2714 37)⟩,⟨⟨Z463,Z3886,Z463,Z463⟩,⟨Z1114,Z5575,Z1114,Z1114⟩,⟨(R u101 Z1902 101),(R (R Z7324 u21 21) u85 85),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u128 (R u116 Z2903 116) 128)⟩,⟨⟨Z645,(R Z4778 u8 8),Z645,Z645⟩,⟨Z1238,Z6881,Z1238,Z1238⟩,⟨(R u108 Z2158 108),Z7509,(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3509,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z787,Z5098,Z787,Z787⟩,⟨Z1511,(R (R Z7048 u47 47) u111 111),Z1511,Z1511⟩,Z2561⟩,⟨⟨Z300,Z3761,Z300,Z300⟩,⟨Z934,(R Z5353 u100 100),Z934,Z934⟩,⟨(R u128 Z1641 128),(R (R Z7202 u21 21) u85 85),(R u128 Z1641 128),(R u128 Z1641 128)⟩,(R Z2778 u38 38)⟩,⟨⟨Z507,Z4130,Z507,Z507⟩,⟨(R Z1146 u85 85),Z6725,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1974 37),Z7375,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z2950 57)⟩,⟨⟨Z679,(R Z4811 u8 8),Z679,Z679⟩,⟨Z1307,Z6911,Z1307,Z1307⟩,⟨(R (R u108 (R Z2273 u100 100) 108) u124 124),(R (R Z7558 u47 47) u111 111),(R (R u108 (R Z2273 u100 100) 108) u124 124),(R (R u108 (R Z2273 u100 100) 108) u124 124)⟩,(R u128 Z3292 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3574,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z814,Z5131,Z814,Z814⟩,⟨Z1534,Z7080,Z1534,Z1534⟩,(R u116 Z2583 116)⟩,⟨⟨Z385,Z3817,Z385,Z385⟩,⟨Z989,(R Z5428 u124 124),Z989,Z989⟩,⟨Z1726,Z7230,Z1726,Z1726⟩,Z2827⟩,⟨⟨Z565,Z4446,Z565,Z565⟩,⟨Z1183,(R (R Z6780 u21 21) u85 85),Z1183,Z1183⟩,⟨(R Z2058 u100 100),(R (R Z7417 u21 21) u85 85),(R Z2058 u100 100),(R Z2058 u100 100)⟩,Z3105⟩,⟨⟨Z700,(R (R Z4862 u8 8) u100 100),Z700,Z700⟩,⟨(R u27 Z1363 27),Z6936,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2330,(R (R Z7589 u21 21) u85 85),Z2330,Z2330⟩,Z3322⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3632,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u1 Z840 1),Z5164,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u27 Z1554 27),Z7115,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u99 Z2639 99)⟩,⟨⟨Z403,Z3861,Z403,Z403⟩,⟨Z1029,(R Z5491 u124 124),Z1029,Z1029⟩,⟨Z1831,Z7293,Z1831,Z1831⟩,Z2875⟩,⟨⟨(R u108 Z604 108),(R Z4752 u8 8),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1214,(R (R Z6816 u21 21) u85 85),Z1214,Z1214⟩,⟨Z2122,Z7477,Z2122,Z2122⟩,Z3158⟩,⟨⟨Z716,(R Z4899 u8 8),Z716,Z716⟩,⟨(R u27 Z1402 27),(R (R Z6963 u21 21) u85 85),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2377,Z7644,Z2377,Z2377⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3441,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z771,Z5082,Z771,Z771⟩,⟨(R (R Z1499 u85 85) u89 89),Z7014,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨(R u57 Z2497 57),Z7756,(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3708,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z911,Z5231,Z911,Z911⟩,⟨Z1606,Z7185,Z1606,Z1606⟩,(R u101 Z2738 101)⟩,⟨⟨Z481,(R Z4002 u8 8),Z481,Z481⟩,⟨Z1134,(R Z5755 u100 100),Z1134,Z1134⟩,⟨(R u101 Z1933 101),(R (R Z7330 u21 21) u85 85),(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u57 Z2923 57)⟩,⟨⟨Z666,(R (R Z4789 u8 8) u100 100),Z666,Z666⟩,⟨Z1242,Z6889,Z1242,Z1242⟩,⟨Z2162,Z7519,Z2162,Z2162⟩,Z3204⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3536,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z798 u8 8),Z5103,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1515,(R (R Z7055 u21 21) u85 85),Z1515,Z1515⟩,(R Z2567 u52 52)⟩,⟨⟨(R Z324 u8 8),Z3775,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u27 Z945 27),(R Z5360 u124 124),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u128 Z1645 128),Z7209,(R u128 Z1645 128),(R u128 Z1645 128)⟩,Z2794⟩,⟨⟨Z511,Z4166,Z511,Z511⟩,⟨Z1155,(R (R Z6743 u47 47) u111 111),Z1155,Z1155⟩,⟨(R u101 (R u99 Z1996 99) 101),(R (R Z7390 u47 47) u111 111),(R u101 (R u99 Z1996 99) 101),(R u101 (R u99 Z1996 99) 101)⟩,(R u57 Z2954 57)⟩,⟨⟨Z683,(R Z4826 u8 8),Z683,Z683⟩,⟨(R Z1332 u25 25),Z6917,(R Z1332 u25 25),(R Z1332 u25 25)⟩,⟨(R u37 Z2281 37),(R (R Z7568 u21 21) u85 85),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u128 Z3300 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3589,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z818,Z5136,Z818,Z818⟩,⟨Z1538,Z7087,Z1538,Z1538⟩,Z2587⟩,⟨⟨Z389,Z3824,Z389,Z389⟩,⟨Z1001,(R Z5440 u124 124),Z1001,Z1001⟩,⟨Z1757,Z7242,Z1757,Z1757⟩,Z2841⟩,⟨⟨Z577,Z4530,Z577,Z577⟩,⟨(R Z1196 u85 85),(R (R Z6793 u21 21) u85 85),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2062 u100 100),Z7428,(R Z2062 u100 100),(R Z2062 u100 100)⟩,(R u57 Z3117 57)⟩,⟨⟨Z704,(R Z4870 u8 8),Z704,Z704⟩,⟨(R u91 Z1380 91),Z6943,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2341,(R (R Z7595 u21 21) u85 85),Z2341,Z2341⟩,Z3339⟩⟩,⟨⟨⟨Z175,Z3639,Z175,Z175⟩,⟨(R u65 Z872 65),Z5174,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u27 Z1564 27),Z7126,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u116 Z2686 116)⟩,⟨⟨(R u1 Z408 1),Z3866,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u116 Z1034 116),(R Z5507 u124 124),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u37 Z1880 37),Z7301,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u116 Z2886 116)⟩,⟨⟨Z608,(R Z4756 u8 8),Z608,Z608⟩,⟨(R Z1224 u8 8),Z6829,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2137,(R (R Z7490 u21 21) u85 85),Z2137,Z2137⟩,(R Z3181 u64 64)⟩,⟨⟨Z720,(R Z4911 u100 100),Z720,Z720⟩,⟨(R u91 Z1422 91),(R (R Z6969 u21 21) u85 85),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2381,Z7661,Z2381,Z2381⟩,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3407,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z726,Z5025,Z726,Z726⟩,⟨(R Z1446 u124 124),Z6979,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R u108 Z2472 108),Z7691,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R Z190 u100 100),Z3658,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z887,Z5179,Z887,Z887⟩,⟨(R u27 Z1572 27),Z7160,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R (R u116 (R Z2698 u100 100) 116) u124 124)⟩,⟨⟨(R u65 Z434 65),Z3876,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1107,(R Z5549 u100 100),Z1107,Z1107⟩,⟨(R u101 Z1891 101),Z7314,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u128 Z2894 128)⟩,⟨⟨Z618,(R Z4762 u8 8),Z618,Z618⟩,⟨Z1230,(R (R Z6843 u47 47) u111 111),Z1230,Z1230⟩,⟨(R u108 Z2147 108),(R (R Z7498 u21 21) u85 85),(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3193⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3472,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z776 u111 111),Z5088,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1504,(R (R Z7029 u47 47) u111 111),Z1504,Z1504⟩,⟨(R u121 Z2529 121),(R (R Z7809 u47 47) u111 111),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z289,Z3743,Z289,Z289⟩,⟨Z924,Z5316,Z924,Z924⟩,⟨(R Z1629 u64 64),Z7191,(R Z1629 u64 64),(R Z1629 u64 64)⟩,Z2764⟩,⟨⟨Z491,(R Z4033 u8 8),Z491,Z491⟩,⟨Z1139,Z5796,Z1139,Z1139⟩,⟨(R u101 Z1938 101),Z7347,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u121 Z2933 121)⟩,⟨⟨Z672,(R Z4802 u8 8),Z672,Z672⟩,⟨Z1247,Z6901,Z1247,Z1247⟩,⟨(R u99 Z2211 99),Z7540,(R u99 Z2211 99),(R u99 Z2211 99)⟩,(R (R (R Z3234 u47 47) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3550,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z805,Z5113,Z805,Z805⟩,⟨Z1524,Z7065,Z1524,Z1524⟩,Z2574⟩,⟨⟨Z350,Z3787,Z350,Z350⟩,⟨(R u91 Z970 91),(R Z5400 u124 124),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u128 Z1650 128),(R (R Z7216 u21 21) u85 85),(R u128 Z1650 128),(R u128 Z1650 128)⟩,Z2804⟩,⟨⟨(R u27 Z531 27),Z4230,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1168,(R (R Z6759 u47 47) u111 111),Z1168,Z1168⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z7406 u47 47) u111 111),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 Z2980 121)⟩,⟨⟨Z688,(R Z4840 u8 8),Z688,Z688⟩,⟨Z1351,Z6926,Z1351,Z1351⟩,⟨(R Z2299 u47 47),(R (R Z7576 u21 21) u85 85),(R Z2299 u47 47),(R Z2299 u47 47)⟩,(R u128 (R Z3312 u124 124) 128)⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3603,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z825,(R (R Z5154 u100 100) u124 124),Z825,Z825⟩,⟨Z1545,(R (R Z7097 u21 21) u85 85),Z1545,Z1545⟩,(R (R (R Z2619 u35 35) u52 52) u59 59)⟩,⟨⟨Z396,Z3835,Z396,Z396⟩,⟨Z1018,(R Z5466 u100 100),Z1018,Z1018⟩,⟨(R Z1763 u97 97),Z7269,(R Z1763 u97 97),(R Z1763 u97 97)⟩,Z2856⟩,⟨⟨Z592,Z4674,Z592,Z592⟩,⟨Z1201,(R (R Z6806 u21 21) u85 85),Z1201,Z1201⟩,⟨(R u121 Z2093 121),Z7442,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z3138 121)⟩,⟨⟨Z709,(R Z4885 u8 8),Z709,Z709⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z6951,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R Z2351 u38 38),(R (R (R (R Z7618 u21 21) u47 47) u85 85) u111 111),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3417,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z751,Z5072,Z751,Z751⟩,⟨(R (R Z1472 u21 21) u25 25),Z6990,(R (R Z1472 u21 21) u25 25),(R (R Z1472 u21 21) u25 25)⟩,⟨Z2476,(R (R Z7724 u47 47) u111 111),Z2476,Z2476⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3670,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z898,(R Z5187 u124 124),Z898,Z898⟩,⟨(R u91 Z1586 91),Z7170,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u37 Z2706 37)⟩,⟨⟨(R Z455 u89 89),Z3882,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨Z1111,Z5566,Z1111,Z1111⟩,⟨(R u101 Z1896 101),(R (R Z7320 u21 21) u85 85),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u128 Z2900 128)⟩,⟨⟨Z640,(R Z4767 u8 8),Z640,Z640⟩,⟨Z1235,Z6871,Z1235,Z1235⟩,⟨(R u108 Z2155 108),Z7504,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u128 Z3197 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3491,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z781,Z5093,Z781,Z781⟩,⟨Z1508,Z7042,Z1508,Z1508⟩,⟨Z2551,(R (R Z7835 u47 47) u111 111),Z2551,Z2551⟩⟩,⟨⟨Z296,Z3756,Z296,Z296⟩,⟨Z931,Z5321,Z931,Z931⟩,⟨Z1635,(R (R Z7197 u47 47) u111 111),Z1635,Z1635⟩,(R Z2774 u38 38)⟩,⟨⟨Z501,Z4105,Z501,Z501⟩,⟨(R Z1143 u85 85),Z5841,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1958,Z7359,Z1958,Z1958⟩,(R u57 Z2947 57)⟩,⟨⟨Z676,(R Z4807 u8 8),Z676,Z676⟩,⟨Z1251,Z6905,Z1251,Z1251⟩,⟨(R u108 Z2262 108),(R (R Z7552 u47 47) u111 111),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u128 Z3246 128)⟩⟩,⟨⟨⟨Z88,Z3566,Z88,Z88⟩,⟨Z809,Z5123,Z809,Z809⟩,⟨Z1530,Z7076,Z1530,Z1530⟩,(R u116 Z2580 116)⟩,⟨⟨Z382,Z3813,Z382,Z382⟩,⟨(R u91 Z980 91),(R Z5421 u100 100),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R (R Z7222 u21 21) u47 47) u85 85) u111 111),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2815⟩,⟨⟨(R u91 Z554 91),Z4346,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1180,(R (R Z6774 u47 47) u111 111),Z1180,Z1180⟩,⟨Z2052,(R (R Z7412 u21 21) u85 85),Z2052,Z2052⟩,(R (R (R (R Z3073 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z694,(R Z4847 u8 8),Z694,Z694⟩,⟨(R Z1356 u89 89),(R (R Z6933 u21 21) u85 85),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u101 Z2320 101),(R (R (R (R Z7583 u21 21) u47 47) u85 85) u111 111),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u128 (R Z3316 u124 124) 128)⟩⟩,⟨⟨⟨Z161,Z3616,Z161,Z161⟩,⟨Z829,Z5161,Z829,Z829⟩,⟨Z1550,(R (R Z7104 u21 21) u85 85),Z1550,Z1550⟩,(R u116 Z2627 116)⟩,⟨⟨Z400,Z3858,Z400,Z400⟩,⟨Z1026,(R Z5478 u124 124),Z1026,Z1026⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u100 100),Z7281,(R (R u99 (R Z1814 u97 97) 99) u100 100),(R (R u99 (R Z1814 u97 97) 99) u100 100)⟩,Z2862⟩,⟨⟨(R u108 Z600 108),Z4690,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1206,(R (R Z6812 u21 21) u85 85),Z1206,Z1206⟩,⟨(R u121 Z2106 121),Z7465,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z3149 121)⟩,⟨⟨Z713,(R Z4892 u8 8),Z713,Z713⟩,⟨(R u27 Z1399 27),(R (R Z6959 u21 21) u85 85),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2371,(R (R (R (R Z7625 u21 21) u47 47) u85 85) u111 111),Z2371,Z2371⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3436,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z758,(R Z5078 u100 100),Z758,Z758⟩,⟨(R (R Z1494 u85 85) u89 89),Z6998,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R u128 (R u108 Z2480 108) 128),Z7745,(R u128 (R u108 Z2480 108) 128),(R u128 (R u108 Z2480 108) 128)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3694,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z906,(R Z5191 u124 124),Z906,Z906⟩,⟨(R u91 Z1596 91),Z7177,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u101 Z2729 101)⟩,⟨⟨Z466,(R Z3978 u8 8),Z466,Z466⟩,⟨Z1115,(R Z5584 u124 124),Z1115,Z1115⟩,⟨(R u101 Z1903 101),(R (R Z7326 u21 21) u85 85),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u116 Z2904 116)⟩,⟨⟨Z647,(R Z4780 u8 8),Z647,Z647⟩,⟨Z1239,Z6884,Z1239,Z1239⟩,⟨(R u108 Z2159 108),Z7510,(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3201⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3510,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z790,(R Z5099 u124 124),Z790,Z790⟩,⟨Z1512,Z7050,Z1512,Z1512⟩,(R Z2562 u52 52)⟩,⟨⟨(R Z321 u8 8),Z3762,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z935,Z5354,Z935,Z935⟩,⟨(R u128 Z1642 128),Z7203,(R u128 Z1642 128),(R u128 Z1642 128)⟩,(R Z2779 u38 38)⟩,⟨⟨Z508,Z4134,Z508,Z508⟩,⟨Z1147,(R (R Z6726 u47 47) u111 111),Z1147,Z1147⟩,⟨(R u101 (R u99 Z1985 99) 101),(R (R Z7383 u47 47) u111 111),(R u101 (R u99 Z1985 99) 101),(R u101 (R u99 Z1985 99) 101)⟩,(R u57 Z2951 57)⟩,⟨⟨Z680,(R (R Z4816 u8 8) u100 100),Z680,Z680⟩,⟨Z1324,(R (R Z6912 u47 47) u111 111),Z1324,Z1324⟩,⟨(R (R u108 (R Z2274 u100 100) 108) u124 124),(R (R Z7559 u47 47) u111 111),(R (R u108 (R Z2274 u100 100) 108) u124 124),(R (R u108 (R Z2274 u100 100) 108) u124 124)⟩,(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3575,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z815,Z5132,Z815,Z815⟩,⟨Z1535,(R (R Z7082 u21 21) u85 85),Z1535,Z1535⟩,Z2584⟩,⟨⟨Z386,Z3818,Z386,Z386⟩,⟨Z992,Z5431,Z992,Z992⟩,⟨(R Z1734 u38 38),Z7232,(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2829⟩,⟨⟨Z566,Z4490,Z566,Z566⟩,⟨Z1184,Z6782,Z1184,Z1184⟩,⟨(R Z2059 u100 100),(R (R (R (R Z7418 u21 21) u47 47) u85 85) u111 111),(R Z2059 u100 100),(R Z2059 u100 100)⟩,(R u57 Z3106 57)⟩,⟨⟨Z701,(R (R Z4864 u8 8) u100 100),Z701,Z701⟩,⟨(R u27 Z1371 27),Z6938,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2332,(R (R Z7591 u21 21) u85 85),Z2332,Z2332⟩,Z3327⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3633,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R (R Z852 u21 21) u25 25),Z5171,(R (R Z852 u21 21) u25 25),(R (R Z852 u21 21) u25 25)⟩,⟨(R u27 Z1558 27),Z7122,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u116 Z2674 116)⟩,⟨⟨Z404,Z3862,Z404,Z404⟩,⟨(R u116 Z1030 116),Z5492,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R (R Z1842 u35 35) u44 44) u52 52),(R (R Z7294 u21 21) u85 85),(R (R (R Z1842 u35 35) u44 44) u52 52),(R (R (R Z1842 u35 35) u44 44) u52 52)⟩,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z605,(R Z4753 u8 8),Z605,Z605⟩,⟨Z1216,Z6821,Z1216,Z1216⟩,⟨Z2126,(R (R Z7480 u47 47) u111 111),Z2126,Z2126⟩,Z3178⟩,⟨⟨Z717,(R Z4900 u8 8),Z717,Z717⟩,⟨(R u27 Z1403 27),(R (R Z6965 u21 21) u85 85),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2378,Z7646,Z2378,Z2378⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3443,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z772 u111 111),Z5084,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1500,(R (R Z7022 u47 47) u111 111),Z1500,Z1500⟩,⟨Z2511,(R (R Z7760 u47 47) u111 111),Z2511,Z2511⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3710,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z914,(R (R Z5274 u100 100) u124 124),Z914,Z914⟩,⟨Z1608,Z7186,Z1608,Z1608⟩,(R u101 Z2740 101)⟩,⟨⟨Z482,(R (R Z4010 u8 8) u100 100),Z482,Z482⟩,⟨Z1135,(R Z5770 u100 100),Z1135,Z1135⟩,⟨(R u101 Z1934 101),Z7333,(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u57 Z2926 57)⟩,⟨⟨Z668,(R Z4795 u8 8),Z668,Z668⟩,⟨Z1243,Z6895,Z1243,Z1243⟩,⟨Z2168,Z7520,Z2168,Z2168⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3538,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z799 u8 8),Z5106,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1516,Z7056,Z1516,Z1516⟩,(R u116 Z2568 116)⟩,⟨⟨Z334,Z3776,Z334,Z334⟩,⟨(R u27 Z947 27),(R Z5380 u100 100),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1646,(R (R Z7210 u47 47) u111 111),Z1646,Z1646⟩,Z2800⟩,⟨⟨(R u27 Z515 27),Z4174,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1156,Z6745,Z1156,Z1156⟩,⟨(R u101 (R u99 Z1997 99) 101),Z7395,(R u101 (R u99 Z1997 99) 101),(R u101 (R u99 Z1997 99) 101)⟩,(R u57 Z2955 57)⟩,⟨⟨Z684,(R Z4827 u8 8),Z684,Z684⟩,⟨Z1344,Z6918,Z1344,Z1344⟩,⟨(R u37 Z2284 37),(R (R Z7570 u21 21) u85 85),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u128 Z3305 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3591,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z820,Z5137,Z820,Z820⟩,⟨Z1539,Z7089,Z1539,Z1539⟩,Z2592⟩,⟨⟨Z390,Z3825,Z390,Z390⟩,⟨(R Z1011 u52 52),Z5443,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R (R Z1759 u97 97) u100 100),Z7245,(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,Z2850⟩,⟨⟨Z579,Z4539,Z579,Z579⟩,⟨(R Z1197 u85 85),Z6795,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2063 u100 100),(R (R Z7429 u47 47) u111 111),(R Z2063 u100 100),(R Z2063 u100 100)⟩,(R u57 Z3118 57)⟩,⟨⟨Z705,(R Z4872 u8 8),Z705,Z705⟩,⟨(R u91 Z1381 91),(R (R Z6946 u21 21) u85 85),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2342,(R (R Z7606 u21 21) u85 85),Z2342,Z2342⟩,Z3341⟩⟩,⟨⟨⟨Z178,Z3641,Z178,Z178⟩,⟨(R (R Z878 u85 85) u89 89),(R Z5175 u124 124),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u27 Z1565 27),Z7129,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R (R u116 (R Z2694 u100 100) 116) u124 124)⟩,⟨⟨(R u1 Z411 1),Z3868,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u116 Z1035 116),(R Z5522 u100 100),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u37 Z1881 37),Z7304,(R u37 Z1881 37),(R u37 Z1881 37)⟩,Z2889⟩,⟨⟨(R u108 Z609 108),(R Z4757 u8 8),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1225 u8 8),Z6833,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2138 u44 44),(R (R Z7491 u21 21) u85 85),(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u128 Z3186 128)⟩,⟨⟨Z721,Z4948,Z721,Z721⟩,⟨(R u91 Z1423 91),Z6972,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2435,Z7664,Z2435,Z2435⟩,Z3390⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27752 ok27752)
