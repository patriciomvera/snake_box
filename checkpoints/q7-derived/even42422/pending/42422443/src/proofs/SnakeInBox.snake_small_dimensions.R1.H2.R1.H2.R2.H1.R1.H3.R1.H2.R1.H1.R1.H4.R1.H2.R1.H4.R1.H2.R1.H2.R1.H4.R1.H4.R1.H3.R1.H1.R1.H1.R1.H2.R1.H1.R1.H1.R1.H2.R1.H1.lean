import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s33510 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408183) (lf 57349) (lf 57349)) (node (lf 55528357437477) (lf 1144024269602144328) (lf 55528357437477) (lf 55528357437477)) (node (lf 40136939708425) (lf 76974940848136) (lf 40136939708425) (lf 40136939708425)) (node (lf 1099004218327990436) (lf 129753110380576) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 7379454317793297612932) (lf 3342701) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3288702989) (lf 131951596797976) (lf 3288702989) (lf 3288702989)) (node (lf 131955422757064) (lf 129751499767816) (lf 131955422757064) (lf 131955422757064)) (node (lf 69826438291503) (lf 107763951239216) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1253401) (lf 810731505138958360) (lf 1253401) (lf 1253401)) (node (lf 1080969475564880040) (lf 123158187999296) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 16711950489) (lf 84671925010446) (lf 16711950489) (lf 16711950489)) (node (lf 16980549845) (lf 129757136912476) (lf 16980549845) (lf 16980549845))) (node (node (lf 52228882882575) (lf 1144008872681259052) (lf 52228882882575) (lf 52228882882575)) (node (lf 4362592315) (lf 7822284265248361283614) (lf 4362592315) (lf 4362592315)) (node (lf 140202833862875) (lf 8117360110635189665818) (lf 140202833862875) (lf 140202833862875)) (lf 8389402689))) (node (node (node (lf 1335431) (lf 3162439) (lf 1335431) (lf 1335431)) (node (lf 125905692565637) (lf 1080981571400237142) (lf 125905692565637) (lf 125905692565637)) (node (lf 876635) (lf 7231844327605877866504) (lf 876635) (lf 876635)) (node (lf 7449976939) (lf 108862657576996) (lf 7449976939) (lf 7449976939))) (node (node (lf 918828891447050372) (lf 3539321) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1062946280693858444) (lf 136349911810076) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1531287650685304900) (lf 8781343810401557757964) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1144046262788341934) (lf 8707863098672456384560) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1253513) (lf 900805696709787676) (lf 1253513) (lf 1253513)) (node (lf 4362543157) (lf 131955757547606) (lf 4362543157) (lf 4362543157)) (node (lf 8255135771) (lf 8191093037137563779086) (lf 8255135771) (lf 8255135771)) (lf 17114816731)) (node (node (lf 122608365592731) (lf 1035926879670681652) (lf 122608365592731) (lf 122608365592731)) (node (lf 17114325167) (lf 9298023798844391161900) (lf 17114325167) (lf 17114325167)) (node (lf 53332690051105) (lf 8191291202118238208026) (lf 53332690051105) (lf 53332690051105)) (lf 3211529))) (node (node (node (lf 1122437) (lf 3473749) (lf 1122437) (lf 1122437)) (node (lf 15503532199) (lf 1080989264223535204) (lf 15503532199) (lf 15503532199)) (node (lf 14832738501) (lf 120955406614536) (lf 14832738501) (lf 14832738501)) (node (lf 13429788193594314407980) (lf 122057602613296) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1269907) (lf 11543273516) (lf 1269907) (lf 1269907)) (node (lf 131404458745999) (lf 138549740404776) (lf 131404458745999) (lf 131404458745999)) (node (lf 52232641470535) (lf 108861046964236) (lf 52232641470535) (lf 52232641470535)) (node (lf 132507191877809) (lf 8707854102468317904964) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 8043618172539944263818) (lf 954849991749959710) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16711688377) (lf 6346436651858344083484) (lf 16711688377) (lf 16711688377)) (node (lf 53332555767837) (lf 8781532962685419290638) (lf 53332555767837) (lf 53332555767837)) (lf 139104664527069)) (node (node (lf 53328528777241) (lf 1116994971498381370) (lf 53328528777241) (lf 53328528777241)) (node (lf 565315) (lf 8855446067257749012544) (lf 565315) (lf 565315)) (node (lf 123709890896033) (lf 108862389141536) (lf 123709890896033) (lf 123709890896033)) (lf 3391763))) (node (node (node (lf 10134560903) (lf 3342687) (lf 10134560903) (lf 10134560903)) (node (lf 97318121824421) (lf 1117024662070427760) (lf 97318121824421) (lf 97318121824421)) (node (lf 7449731087) (lf 107761266884616) (lf 7449731087) (lf 7449731087)) (node (lf 139104127393965) (lf 122059750096976) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 954862087250788484) (lf 15033983072) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 11216124835161333678124) (lf 102266661453876) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16711868629) (lf 108861046964236) (lf 16711868629) (lf 16711868629)) (node (lf 1859795) (lf 8707863110767084290118) (lf 1859795) (lf 1859795))) (node (node (lf 121506840682651) (lf 963862688562855976) (lf 121506840682651) (lf 121506840682651)) (node (lf 3959857197) (lf 9150449837458353291292) (lf 3959857197) (lf 3959857197)) (node (lf 9298167940976811344076) (lf 8117288053041151606810) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 1148555359906676926)) (node (node (lf 864779649745649816) (lf 1116998270033264704) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 8412670172895966150788) (lf 9372081019704308629600) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 64328745918533) (lf 107762877497376) (lf 64328745918533) (lf 64328745918533)) (lf 3227941)))) (node (node (node (node (lf 286727) (lf 3522871) (lf 286727) (lf 286727)) (node (lf 95119098552483) (lf 1026937272601968724) (lf 95119098552483) (lf 95119098552483)) (node (lf 13490512069) (lf 8707502788712033533960) (lf 13490512069) (lf 13490512069)) (node (lf 61029808136231) (lf 107763145932836) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 122891) (lf 3482023) (lf 122891) (lf 122891)) (node (lf 7315234853) (lf 94568469331996) (lf 7315234853) (lf 7315234853)) (node (lf 6107603027) (lf 78074720927756) (lf 6107603027) (lf 6107603027)) (node (lf 110621361578709332299202606) (lf 8191246178216592326704) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1261038683667218440) (lf 1035911486507892760) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12416622757) (lf 136352327729216) (lf 12416622757) (lf 12416622757)) (node (lf 1117015867253227672) (lf 8191048001141289992206) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16443416757) (lf 130857722298476) (lf 16443416757) (lf 16443416757))) (node (node (lf 88521357615247) (lf 1035935128356700206) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228341791) (lf 8265096200508301541416) (lf 4228341791) (lf 4228341791)) (node (lf 140202833862815) (lf 8781442897289941483546) (lf 140202833862815) (lf 140202833862815)) (lf 7584096321))) (node (node (node (lf 1597579) (lf 3162443) (lf 1597579) (lf 1597579)) (node (lf 8412490009117514285188) (lf 1144031962425442390) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1925325) (lf 8191075019440519381000) (lf 1925325) (lf 1925325)) (node (lf 16040960235) (lf 8191291207615796346916) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961448981879698046982) (lf 3383707) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 61026184060943) (lf 117658348077086) (lf 61026184060943) (lf 61026184060943)) (node (lf 1745107) (lf 7305631306099873546252) (lf 1745107) (lf 1745107)) (node (lf 62129856946257) (lf 8117459212916736180292) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12416458905) (lf 1008892087766876188) (lf 12416458905) (lf 12416458905)) (node (lf 4362543145) (lf 138553498501216) (lf 4362543145) (lf 4362543145)) (node (lf 14832853147) (lf 1163278) (lf 14832853147) (lf 14832853147)) (lf 9372081034554964132026)) (node (node (lf 8191075032088930599054) (lf 1135006071473012788) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362477601) (lf 9298185928430976794668) (lf 4362477601) (lf 4362477601)) (node (lf 6510321745) (lf 8707854079378573721626) (lf 6510321745) (lf 6510321745)) (lf 3195149))) (node (node (node (lf 11074117765) (lf 3424599) (lf 11074117765) (lf 11074117765)) (node (lf 15503581351) (lf 1135032459752079460) (lf 15503581351) (lf 15503581351)) (node (lf 14832738445) (lf 7231916385199915925512) (lf 14832738445) (lf 14832738445)) (node (lf 139104396091627) (lf 114362363281476) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12147957907) (lf 13087703092) (lf 12147957907) (lf 12147957907)) (node (lf 1071961176731410574) (lf 105564659515436) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1540278906820018198) (lf 129751768203276) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 1085498367919390896) (lf 129755526299716) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 18143888236557) (lf 1035914785042776094) (lf 18143888236557) (lf 18143888236557)) (node (lf 9150449853405299277976) (lf 6641602571436743295004) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 12839366271999406669852) (lf 108861181181966) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 139105000063196)) (node (node (lf 10625756967207516225564) (lf 900827140743299136) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1728707) (lf 9298185939426093072448) (lf 1728707) (lf 1728707)) (node (lf 7181475939) (lf 1310752) (lf 7181475939) (lf 7181475939)) (lf 3522841))) (node (node (node (lf 11208351879) (lf 3457381) (lf 11208351879) (lf 11208351879)) (node (lf 97318121808009) (lf 1144046259834699888) (lf 97318121808009) (lf 97318121808009)) (node (lf 62128917192777) (lf 108860778528776) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298240007368015970476) (lf 122060555403356) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5838675991) (lf 15436636262) (lf 5838675991) (lf 5838675991)) (node (lf 132503030849709) (lf 131953475846196) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101255833) (lf 114358605185036) (lf 15101255833) (lf 15101255833)) (node (lf 8121131109) (lf 8781713137456840015942) (lf 8121131109) (lf 8121131109))) (node (node (lf 14832378013) (lf 1135014319756378152) (lf 14832378013) (lf 14832378013)) (node (lf 8389091373) (lf 8855446047466539712540) (lf 8389091373) (lf 8389091373)) (node (lf 9298154428528259072156) (lf 90170288537626) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 8523849793)) (node (node (lf 1008911880453079192) (lf 1144021520621748288) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 98530627489893313900199942) (lf 9298276037806919712880) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13134604253569890156580) (lf 8191246169420499304480) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3457321)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229436579) (lf 1117009268907638868) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027399365) (lf 7231817306008113594376) (lf 14027399365) (lf 14027399365)) (node (lf 131407143526599) (lf 122056797306916) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1269899) (lf 3506547) (lf 1269899) (lf 1269899)) (node (lf 130304007577765) (lf 105563585773596) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430134419) (lf 8781289767206029213708) (lf 14430134419) (lf 14430134419)) (node (lf 140203907735727) (lf 8191291214212866113584) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10268893321) (lf 1116999920173121560) (lf 10268893321) (lf 10268893321)) (node (lf 1396149973103722518) (lf 125357748158536) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 1794139) (lf 87970459942926) (lf 1794139) (lf 1794139)) (lf 16712106168)) (node (node (lf 122606352326807) (lf 864790093830291508) (lf 122606352326807) (lf 122606352326807)) (node (lf 12953575611) (lf 6862999537914772619308) (lf 12953575611) (lf 12953575611)) (node (lf 1144037465621479638) (lf 107762474844186) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3162371))) (node (node (node (lf 7158066364012550996100) (lf 3178833) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 1080987065200279648) (lf 1368103) (lf 1368103)) (node (lf 1925339) (lf 6493992579054663139336) (lf 1925339) (lf 1925339)) (node (lf 16846282987) (lf 8781641061171104284708) (lf 16846282987) (lf 16846282987))) (node (node (lf 86871016292486) (lf 13087473688) (lf 86871016292486) (lf 86871016292486)) (node (lf 11142328850567662002214) (lf 94569274638376) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16443482325) (lf 87970325725196) (lf 16443482325) (lf 16443482325)) (node (lf 62129856716849) (lf 8781541999571487998020) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 85232590831888008332066826) (lf 1116978478823964700) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120639529) (lf 138553901154406) (lf 8120639529) (lf 8120639529)) (node (lf 14698569883) (lf 8117360104038119899150) (lf 14698569883) (lf 14698569883)) (lf 8389615709)) (node (node (lf 8191210140077751713934) (lf 864793392365174842) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691323553) (lf 7084387492795500675124) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101321437) (lf 8781650062872800903194) (lf 15101321437) (lf 15101321437)) (lf 3326221))) (node (node (node (lf 13221798021) (lf 3195229) (lf 13221798021) (lf 13221798021)) (node (lf 22542605918217) (lf 1080990363735162982) (lf 22542605918217) (lf 22542605918217)) (node (lf 6376005711) (lf 8191147077034557440008) (lf 6376005711) (lf 6376005711)) (node (lf 132507057823949) (lf 129755526299716) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12147990681) (lf 13087801408) (lf 12147990681) (lf 12147990681)) (node (lf 62125695688749) (lf 126455380754476) (lf 62125695688749) (lf 62125695688749)) (node (lf 14967038151) (lf 7674638245168773726220) (lf 14967038151) (lf 14967038151)) (node (lf 958547) (lf 8191291226307494019142) (lf 958547) (lf 958547))) (node (node (lf 51129237069837) (lf 1144001176099864606) (lf 51129237069837) (lf 51129237069837)) (node (lf 16778772667) (lf 9150359765465805717532) (lf 16778772667) (lf 16778772667)) (node (lf 139103322218715) (lf 122055320911886) (lf 139103322218715) (lf 139103322218715)) (lf 8523735135)) (node (node (lf 123705863954589) (lf 1008911878976176192) (lf 123705863954589) (lf 123705863954589)) (node (lf 11953940565910847266882) (lf 9298276011418640646208) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15369789603) (lf 7674638256163890004000) (lf 15369789603) (lf 15369789603)) (lf 3440927))) (node (node (node (lf 1122313) (lf 3457383) (lf 1122313) (lf 1122313)) (node (lf 792726454291169416) (lf 1144050657881211000) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1513271053890756686) (lf 114358336749576) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129856929895) (lf 1818718) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10671562903) (lf 16644137080) (lf 10671562903) (lf 10671562903)) (node (lf 106114751766697) (lf 123157785346106) (lf 106114751766697) (lf 106114751766697)) (node (lf 15101239497) (lf 120955675049996) (lf 15101239497) (lf 15101239497)) (node (lf 8389566549) (lf 8781641085360360095824) (lf 8389566549) (lf 8389566549))) (node (node (lf 1302559) (lf 878307491996762156) (lf 1302559) (lf 1302559)) (node (lf 8389140533) (lf 9150666010240467468316) (lf 8389140533) (lf 8389140533)) (node (lf 53332690001951) (lf 114359544709146) (lf 53332690001951) (lf 53332690001951)) (lf 8523751521)) (node (node (lf 15235063971) (lf 1008916280780783688) (lf 15235063971) (lf 15235063971)) (node (lf 127007083520135) (lf 5682227753418909384712) (lf 127007083520135) (lf 127007083520135)) (node (lf 125909316706469) (lf 8191291205416773091360) (lf 125909316706469) (lf 125909316706469)) (lf 3506479)))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 1335429) (lf 1335429)) (node (lf 125906229469349) (lf 1144030866671910996) (lf 125906229469349) (lf 125906229469349)) (node (lf 745551) (lf 84671522357256) (lf 745551) (lf 745551)) (node (lf 127008761233574) (lf 8707655926492527198244) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 1206988891270258698) (lf 3408249) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 129754184655012) (lf 123155772080156) (lf 129754184655012) (lf 129754184655012)) (node (lf 51132995625029) (lf 7674539165976971395084) (lf 51132995625029) (lf 51132995625029)) (node (lf 140203773452463) (lf 120958090969136) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10805780617) (lf 1144021517937393688) (lf 10805780617) (lf 10805780617)) (node (lf 1564839) (lf 123159530176596) (lf 1564839) (lf 1564839)) (node (lf 6241869851) (lf 8191075022739054264334) (lf 6241869851) (lf 6241869851)) (lf 16980599019)) (node (node (lf 87421577519247) (lf 1008905281906409524) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325103) (lf 9297996777246626889772) (lf 12819325103) (lf 12819325103)) (node (lf 1144036915530088606) (lf 8117459189826991996954) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3482023))) (node (node (node (lf 2483134469) (lf 3293521) (lf 2483134469) (lf 2483134469)) (node (lf 6912598055) (lf 1135030260728823904) (lf 6912598055) (lf 6912598055)) (node (lf 14027432133) (lf 96766150443016) (lf 14027432133) (lf 14027432133)) (node (lf 68726792478821) (lf 107763951239216) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1204243) (lf 13087522846) (lf 1204243) (lf 1204243)) (node (lf 105015240155279) (lf 123156577386536) (lf 105015240155279) (lf 105015240155279)) (node (lf 2007253) (lf 90169349013516) (lf 2007253) (lf 2007253)) (node (lf 7583965233) (lf 8707800059272789360708) (lf 7583965233) (lf 7583965233))) (node (node (lf 120407194837147) (lf 783713205909569566) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416622745) (lf 138555109113976) (lf 12416622745) (lf 12416622745)) (node (lf 53332555817045) (lf 8117450176030667472910) (lf 53332555817045) (lf 53332555817045)) (lf 1024093)) (node (node (lf 53328528793629) (lf 1008908580441292858) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115624272032) (lf 9298023806540972556346) (lf 106115624272032) (lf 106115624272032)) (node (lf 15101321377) (lf 90170691190816) (lf 15101321377) (lf 15101321377)) (lf 3260687))) (node (node (node (lf 4764803079) (lf 3162463) (lf 4764803079) (lf 4764803079)) (node (lf 31338833158153) (lf 1135033563021803622) (lf 31338833158153) (lf 31338833158153)) (node (lf 7449731143) (lf 7305793433487435923464) (lf 7449731143) (lf 7449731143)) (node (lf 132507057627309) (lf 1622086) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14295670917) (lf 14228676692) (lf 14295670917) (lf 14295670917)) (node (lf 62126769446957) (lf 139649520484396) (lf 62126769446957) (lf 62126769446957)) (node (lf 122609976533143) (lf 7674728317161321299980) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007267) (lf 120959567364166) (lf 2007267) (lf 2007267))) (node (node (lf 6241394717) (lf 864783496760524840) (lf 6241394717) (lf 6241394717)) (node (lf 4362559541) (lf 9297969746852769595420) (lf 4362559541) (lf 4362559541)) (node (lf 123709890928797) (lf 8781713106670514438158) (lf 123709890928797) (lf 123709890928797)) (lf 140204511707358)) (node (node (lf 106113677893785) (lf 1035933476740448320) (lf 106113677893785) (lf 106113677893785)) (node (lf 8412670172896167502018) (lf 9150666047623862812768) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8634112179769926238370) (lf 7305793446681575456800) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3277089))) (node (node (node (lf 110512261111941) (lf 3195245) (lf 110512261111941) (lf 110512261111941)) (node (lf 1417261) (lf 94568200896536) (lf 1417261) (lf 1417261)) (node (lf 132506252353741) (lf 8707854069482969071624) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826572574767) (lf 1949806) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10671546503) (lf 17046790270) (lf 10671546503) (lf 10671546503)) (node (lf 864788446912544936) (lf 139650460008506) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14295834777) (lf 129751768203276) (lf 14295834777) (lf 14295834777)) (node (lf 16712114405) (lf 129756331606096) (lf 16712114405) (lf 16712114405))) (node (node (lf 52229017165851) (lf 1008900883859898412) (lf 52229017165851) (lf 52229017165851)) (node (lf 8389042221) (lf 9372080982320913285148) (lf 8389042221) (lf 8389042221)) (node (lf 105785658228184424664186958) (lf 129752707727386) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 8389599329)) (node (node (lf 24741763391523) (lf 1117002671837872200) (lf 24741763391523) (lf 24741763391523)) (node (lf 1035937878814244998) (lf 7305541231908302716936) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 134705543946405) (lf 8781641058972081029152) (lf 134705543946405) (lf 134705543946405)) (lf 3326257))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 155653) (lf 155653)) (node (lf 55528894308389) (lf 963886877818667092) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535120453641) (lf 8781280757807751200776) (lf 44535120453641) (lf 44535120453641)) (node (lf 1099008066820014244) (lf 130852622024736) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 900812294652502150) (lf 3285391) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 7315267629) (lf 138548666662936) (lf 7315267629) (lf 7315267629)) (node (lf 131956429430988) (lf 130851011411976) (lf 131956429430988) (lf 131956429430988)) (node (lf 110621361578709332567834702) (lf 8707746005082144538672) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 18143619768329) (lf 864774700667502616) (lf 18143619768329) (lf 18143619768329)) (node (lf 1080969475564863656) (lf 125357211287616) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 16711753881) (lf 6493947546356924235790) (lf 16711753881) (lf 16711753881)) (node (lf 16980549813) (lf 130856648556636) (lf 16980549813) (lf 16980549813))) (node (node (lf 52231030431759) (lf 1144021519279570988) (lf 52231030431759) (lf 52231030431759)) (node (lf 4362592303) (lf 8412580075608140677150) (lf 4362592303) (lf 4362592303)) (node (lf 123710025195679) (lf 8191147086930162090010) (lf 123710025195679) (lf 123710025195679)) (lf 8121098337))) (node (node (node (lf 1597575) (lf 3211591) (lf 1597575) (lf 1597575)) (node (lf 125906229436549) (lf 1117010364661170262) (lf 125906229436549) (lf 125906229436549)) (node (lf 12175328519692063621130) (lf 7305631303900850290696) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 8255283307) (lf 8707755005684329529380) (lf 8255283307) (lf 8255283307))) (node (node (lf 918828892453707914) (lf 3187075) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1433647) (lf 138548935098396) (lf 1433647) (lf 1433647)) (node (lf 1531287651155091524) (lf 87970325725196) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 1144045712696983726) (lf 129754184122416) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1515673) (lf 954848892238331932) (lf 1515673) (lf 1515673)) (node (lf 3825639465) (lf 139652339056726) (lf 3825639465) (lf 3825639465)) (node (lf 14967087323) (lf 90169483231246) (lf 14967087323) (lf 14967087323)) (lf 17114816699)) (node (node (lf 122606218043535) (lf 1080962875944468532) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325151) (lf 9371810775139363586092) (lf 17114325151) (lf 17114325151)) (node (lf 6510338129) (lf 8707800036183045177370) (lf 6510338129) (lf 6510338129)) (lf 3227913))) (node (node (node (lf 11074084997) (lf 3490133) (lf 11074084997) (lf 11074084997)) (node (lf 11745419427) (lf 1080989267981631588) (lf 11745419427) (lf 11745419427)) (node (lf 15906480325) (lf 122054918258696) (lf 15906480325) (lf 15906480325)) (node (lf 13429788191944845590572) (lf 1441840) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1728659) (lf 13087637548) (lf 1728659) (lf 1728659)) (node (lf 855780697969049742) (lf 139649252048936) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 52232641372183) (lf 120955675049996) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507057660081) (lf 8781641078763290329156) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 8043618171440365453450) (lf 963857191004717086) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12416524441) (lf 7822176177757792567324) (lf 12416524441) (lf 12416524441)) (node (lf 68725987057693) (lf 7674737325460087685134) (lf 68725987057693) (lf 68725987057693)) (lf 1139548161054703836)) (node (node (lf 53330676293657) (lf 1144016569262653498) (lf 53330676293657) (lf 53330676293657)) (node (lf 581699) (lf 9150593972437638709312) (lf 581699) (lf 581699)) (node (lf 15101206689) (lf 114359947362336) (lf 15101206689) (lf 15101206689)) (lf 3375385))) (node (node (node (lf 11208302727) (lf 3514795) (lf 11208302727) (lf 11208302727)) (node (lf 92919941079177) (lf 1135039056821846128) (lf 92919941079177) (lf 92919941079177)) (node (lf 1712209) (lf 8707745983091911983112) (lf 1712209) (lf 1712209)) (node (lf 9298240007368016167116) (lf 1704016) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 954862087519223940) (lf 15301959780) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 11216124835161333661736) (lf 105565196386356) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14430150809) (lf 8781541968785162420236) (lf 14430150809) (lf 14430150809)) (node (lf 137455329886418) (lf 8781650087062056714310) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 10537361549) (lf 1008898684836642856) (lf 10537361549) (lf 10537361549)) (node (lf 3959857181) (lf 9298023790048298139676) (lf 3959857181) (lf 3959857181)) (node (lf 8265136760400524181660) (lf 87971265249306) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 8523849849)) (node (node (lf 1008894837821505688) (lf 1135012668542779456) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1630279) (lf 9372026978707803340900) (lf 1630279) (lf 1630279)) (node (lf 59930162274341) (lf 8707745996286051516448) (lf 59930162274341) (lf 59930162274341)) (lf 3309861)))) (node (node (node (node (lf 548871) (lf 3195197) (lf 548871) (lf 548871)) (node (lf 99517145063587) (lf 1080980468130512980) (lf 99517145063587) (lf 99517145063587)) (node (lf 14027399367) (lf 5903651732698609958920) (lf 14027399367) (lf 14027399367)) (node (lf 1612349146651181094) (lf 108862657576996) (lf 1612349146651181094) (lf 1612349146651181094))) (node (node (lf 221195) (lf 3359091) (lf 221195) (lf 221195)) (node (lf 59926403915789) (lf 95667980976156) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430150867) (lf 7231763265011608305676) (lf 14430150867) (lf 14430150867)) (node (lf 140203907735787) (lf 108863462883376) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10330428900450345598984) (lf 1080947482781679640) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16443187381) (lf 138551351017536) (lf 16443187381) (lf 16443187381)) (node (lf 1117010369560772760) (lf 84671925010446) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 2039929)) (node (node (lf 105014166282395) (lf 1080959577409585198) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228243487) (lf 9298113868637915480104) (lf 4228243487) (lf 4228243487)) (node (lf 140202699612375) (lf 7305793443383040573466) (lf 140202699612375) (lf 140202699612375)) (lf 14167666970339759226944))) (node (node (node (lf 1335443) (lf 3195211) (lf 1335443) (lf 1335443)) (node (lf 8412526037914533249156) (lf 1026943869671735392) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1679499) (lf 87970057289736) (lf 1679499) (lf 1679499)) (node (lf 15906726115) (lf 114360215797796) (lf 15906726115) (lf 15906726115))) (node (node (lf 9961593097067773902854) (lf 3211649) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 61026049777679) (lf 123155906297886) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832804051) (lf 7674566187574735667212) (lf 14832804051) (lf 14832804051)) (node (lf 62129856946225) (lf 8191246189211708604484) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12416393353) (lf 1035913685531148316) (lf 12416393353) (lf 12416393353)) (node (lf 4362543129) (lf 139653010145376) (lf 4362543129) (lf 4362543129)) (node (lf 14967070931) (lf 129751902421006) (lf 14967070931) (lf 14967070931)) (lf 2072701)) (node (node (lf 8191210140627843104918) (lf 1135014320561684532) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 532529) (lf 9298276000423524368428) (lf 532529) (lf 532529)) (node (lf 53332555735073) (lf 8781641055673546145818) (lf 53332555735073) (lf 53332555735073)) (lf 3244301))) (node (node (node (lf 13221601413) (lf 3473751) (lf 13221601413) (lf 13221601413)) (node (lf 8486285992611741450374) (lf 1135032463510175844) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15906480269) (lf 7305703361494888349704) (lf 15906480269) (lf 15906480269)) (node (lf 132507057873069) (lf 120959433146436) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12147990675) (lf 12483387450) (lf 12147990675) (lf 12147990675)) (node (lf 1071961176664227982) (lf 109962706092076) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1540282755446259734) (lf 130851279847436) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 1085498367919390896) (lf 130855037943876) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 2214830107) (lf 1080950781316562974) (lf 2214830107) (lf 2214830107)) (node (lf 1531963) (lf 6862963500321660567580) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441861148) (lf 120955809267726) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 1139548161054703836)) (node (node (lf 10625756967207516209176) (lf 954868683447631936) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1859779) (lf 9150666030031676768320) (lf 1859779) (lf 1859779)) (node (lf 7181492323) (lf 129753110380576) (lf 7181492323) (lf 7181492323)) (lf 3162395))) (node (node (node (lf 13355835527) (lf 3539301) (lf 13355835527) (lf 13355835527)) (node (lf 101716168319113) (lf 1135043454868357240) (lf 101716168319113) (lf 101716168319113)) (node (lf 12396716473473078771784) (lf 8707754990291166740488) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 9298226494919463764140) (lf 1802332) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5838659603) (lf 16107044875) (lf 5838659603) (lf 5838659603)) (node (lf 106114751783081) (lf 138550545711156) (lf 106114751783081) (lf 106114751783081)) (node (lf 16711868617) (lf 8707800028486463782924) (lf 16711868617) (lf 16711868617)) (node (lf 8121131093) (lf 8191345275000580702288) (lf 8121131093) (lf 8121131093))) (node (node (lf 121506840682637) (lf 1144006673658003496) (lf 121506840682637) (lf 121506840682637)) (node (lf 8389091357) (lf 9150593952646429409308) (lf 8389091357) (lf 8389091357)) (node (lf 9298167940976408625308) (lf 96767358402586) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 8523817073)) (node (node (lf 1008911880453062808) (lf 954873081494143048) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 98531217785703672605851654) (lf 9372063014101892137072) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13134604257418382180388) (lf 108862389141536) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3506473)))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 1106053) (lf 1106053)) (node (lf 99517413531813) (lf 1135023663659057236) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490495625) (lf 7674539163777948139528) (lf 13490495625) (lf 13490495625)) (node (lf 131407143297191) (lf 1343524) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155085) (lf 3539315) (lf 1155085) (lf 1155085)) (node (lf 130304007577741) (lf 109961632350236) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569875) (lf 5903651734897633214476) (lf 14698569875) (lf 14698569875)) (node (lf 140203773485287) (lf 114361021104176) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1253527) (lf 1134990678310223896) (lf 1253527) (lf 1253527)) (node (lf 1564857) (lf 131954818023496) (lf 1564857) (lf 1564857)) (node (lf 6376104027) (lf 7231844330904412749838) (lf 6376104027) (lf 6376104027)) (lf 8389615723)) (node (node (lf 105014166282383) (lf 900818890849321012) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953575599) (lf 7084360466799689891884) (lf 12953575599) (lf 12953575599)) (node (lf 1008928926708973726) (lf 8707745992987516633114) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3195139))) (node (node (node (lf 872488965) (lf 3211601) (lf 872488965) (lf 872488965)) (node (lf 2751782947) (lf 1080987068958376032) (lf 2751782947) (lf 2751782947)) (node (lf 1794187) (lf 90169080578056) (lf 1794187) (lf 1794187)) (node (lf 1126030764565946594) (lf 122056797306916) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 95667109314694) (lf 10470121500) (lf 95667109314694) (lf 95667109314694)) (node (lf 11142328850567594819598) (lf 95668786282536) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1810645) (lf 8707583855704349605900) (lf 1810645) (lf 1810645)) (node (lf 7584194641) (lf 8117504248913009967172) (lf 7584194641) (lf 7584194641))) (node (node (lf 85232590957989897477251082) (lf 1134992877333479452) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8120639513) (lf 136355548954736) (lf 8120639513) (lf 8120639513)) (node (lf 16846119067) (lf 96766553096206) (lf 16846119067) (lf 16846119067)) (lf 1024117)) (node (node (lf 1318945) (lf 900822189384204346) (lf 1318945) (lf 1318945)) (node (lf 106115288670369) (lf 9297996781644673400884) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025212113) (lf 129752707727386) (lf 123710025212113) (lf 123710025212113)) (lf 3162383))) (node (node (node (lf 1105927) (lf 3277149) (lf 1105927) (lf 1105927)) (node (lf 26940786663433) (lf 1080990367493259366) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449747535) (lf 96766150443016) (lf 7449747535) (lf 7449747535)) (node (lf 132507057823917) (lf 130855037943876) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14295474329) (lf 13422911560) (lf 14295474329) (lf 14295474329)) (node (lf 35737416622121) (lf 131952938975276) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967038103) (lf 8117360102938608271372) (lf 14967038103) (lf 14967038103)) (node (lf 811091) (lf 114362497499206) (lf 811091) (lf 811091))) (node (node (lf 6241361947) (lf 1144021518340046878) (lf 6241361947) (lf 6241361947)) (node (lf 137451705688218) (lf 9371720694350722990108) (lf 137451705688218) (lf 137451705688218)) (node (lf 121510733455517) (lf 8781650056275731136526) (lf 121510733455517) (lf 121510733455517)) (lf 140204578824415)) (node (node (lf 106113677910169) (lf 1008913531800387648) (lf 106113677910169) (lf 106113677910169)) (node (lf 11953868501719538221060) (lf 9372062987713613070400) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15772475619) (lf 8117360113933724549152) (lf 15772475619) (lf 15772475619)) (lf 3490079))) (node (node (node (lf 40134926082057) (lf 3506535) (lf 40134926082057) (lf 40134926082057)) (node (lf 828755251310133384) (lf 1144052853146370172) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1513271053890756680) (lf 8707800026287440527368) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 69826572574827) (lf 129757271130206) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10268893319) (lf 16644595832) (lf 10268893319) (lf 10268893319)) (node (lf 132503030833321) (lf 131953878499386) (lf 132503030833321) (lf 132503030833321)) (node (lf 16711950549) (lf 8781641047976964751372) (lf 16711950549) (lf 16711950549)) (node (lf 7852564565) (lf 122059750096976) (lf 7852564565) (lf 7852564565))) (node (node (lf 18144022454295) (lf 954857688331354156) (lf 18144022454295) (lf 18144022454295)) (node (lf 4362444829) (lf 9372026939125384740892) (lf 4362444829) (lf 4362444829)) (node (lf 69825498701855) (lf 120956614574106) (lf 69825498701855) (lf 69825498701855)) (lf 8523751489)) (node (node (lf 15235080355) (lf 1080973871060746312) (lf 15235080355) (lf 15235080355)) (node (lf 127008023044231) (lf 5903588682303826657288) (lf 127008023044231) (lf 127008023044231)) (node (lf 134706081079493) (lf 114359947362336) (lf 134706081079493) (lf 134706081079493)) (lf 3178801)))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 1597573) (lf 1597573)) (node (lf 125905424130181) (lf 1008923973604081750) (lf 125905424130181) (lf 125905424130181)) (node (lf 876623) (lf 8707556831907562078216) (lf 876623) (lf 876623)) (node (lf 130857387475110) (lf 8117450188125295378468) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 9887652997285959254020) (lf 3449251) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1062946280693858444) (lf 125354795368476) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 64327672045637) (lf 8117261023746805940236) (lf 64327672045637) (lf 64327672045637)) (node (lf 1144046262788374758) (lf 8707854091473201627184) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 12416458905) (lf 711654512359882780) (lf 12416458905) (lf 12416458905)) (node (lf 1564823) (lf 131955623329876) (lf 1564823) (lf 1564823)) (node (lf 8255168603) (lf 87970459942926) (lf 8255168603) (lf 8255168603)) (lf 16980599003)) (node (node (lf 122606218076311) (lf 1008913530995081268) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819325087) (lf 8265006130714777223212) (lf 12819325087) (lf 12819325087)) (node (lf 1843297) (lf 8191246166121964421146) (lf 1843297) (lf 1843297)) (lf 3514795))) (node (node (node (lf 4630618117) (lf 3342673) (lf 4630618117) (lf 4630618117)) (node (lf 11342766243) (lf 1135030264486920288) (lf 11342766243) (lf 11342766243)) (node (lf 14832771277) (lf 107761266884616) (lf 14832771277) (lf 14832771277)) (node (lf 62129722662957) (lf 108863462883376) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1812127763) (lf 11275427880) (lf 1812127763) (lf 1812127763)) (node (lf 131404458762415) (lf 125355600674856) (lf 131404458762415) (lf 131404458762415)) (node (lf 134705007206597) (lf 8707601870102859120652) (lf 134705007206597) (lf 134705007206597)) (node (lf 13577312605488510795824) (lf 8781587035567761784900) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 120409073885339) (lf 810734803673841694) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711622837) (lf 139654620758136) (lf 16711622837) (lf 16711622837)) (node (lf 68725718605909) (lf 8191237152325639897102) (lf 68725718605909) (lf 68725718605909)) (lf 68727329366109)) (node (node (lf 35736342749209) (lf 1035930178205564986) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115624206496) (lf 9371810782835944980538) (lf 106115624206496) (lf 106115624206496)) (node (lf 123710025113761) (lf 90170691190816) (lf 123710025113761) (lf 123710025113761)) (lf 3293455))) (node (node (node (lf 1543626759) (lf 3211615) (lf 1543626759) (lf 1543626759)) (node (lf 31339370061833) (lf 1144040758518464614) (lf 31339370061833) (lf 31339370061833)) (node (lf 5302181903) (lf 7674728314962298044424) (lf 5302181903) (lf 5302181903)) (node (lf 139104127590605) (lf 129755660517446) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 810733705035399300) (lf 14362435670) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 62126769446953) (lf 105564793733166) (lf 62126769446953) (lf 62126769446953)) (node (lf 999917328870719638) (lf 8117450174931155845132) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2007251) (lf 8707854103567829532742) (lf 2007251) (lf 2007251))) (node (node (lf 6241361933) (lf 900812293779554344) (lf 6241361933) (lf 6241361933)) (node (lf 4362559533) (lf 7084387479601361141788) (lf 4362559533) (lf 4362559533)) (node (lf 139103322218701) (lf 87971265249306) (lf 139103322218701) (lf 139103322218701)) (lf 140204511707326)) (node (node (lf 123705863938201) (lf 1080969471201902603) (lf 123705863938201) (lf 123705863938201)) (node (lf 7822338331541218279556) (lf 9298240000213807661152) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 7674728328156437577760) (lf 1876069) (lf 1876069)) (lf 3326241))) (node (node (node (lf 756688309476966532) (lf 3244397) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 3288703013) (lf 105563317338136) (lf 3288703013) (lf 3288703013)) (node (lf 132506252353737) (lf 8781641045777941495816) (lf 132506252353737) (lf 132506252353737)) (node (lf 69826438324327) (lf 7305793455477668479024) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14429708439) (lf 17047249022) (lf 14429708439) (lf 14429708439)) (node (lf 8855301943827497320616) (lf 109964048269376) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16711852185) (lf 130851279847436) (lf 16711852185) (lf 16711852185)) (node (lf 16712114389) (lf 8781713142954398154832) (lf 16712114389) (lf 16712114389))) (node (node (lf 34636831121423) (lf 1026927928967725100) (lf 34636831121423) (lf 34636831121423)) (node (lf 8388976669) (lf 7822203200455068467230) (lf 8388976669) (lf 8388976669)) (node (lf 105784551419033653416149022) (lf 130852219371546) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 8389599297)) (node (node (lf 55528088969251) (lf 1135017066589290568) (lf 55528088969251) (lf 55528088969251)) (node (lf 1035945575395639430) (lf 7674476113383164837896) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1099008066820260036) (lf 122056528871456) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3391797))))) (node (node (node (node (node (lf 90119) (lf 3473719) (lf 90119) (lf 90119)) (node (lf 88255274378863047984037892) (lf 1008922874092453972) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120437257) (lf 7231763262812585050120) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 8781713116566119088160) (lf 1892455) (lf 1892455))) (node (node (lf 900812294652502148) (lf 3309935) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 59926672416781) (lf 86871887822876) (lf 59926672416781) (lf 59926672416781)) (node (lf 131956429430984) (lf 5682236762817187397644) (lf 131956429430984) (lf 131956429430984)) (node (lf 110620845065368920025317422) (lf 8781532981377116962864) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 31338296188937) (lf 900803497686532120) (lf 31338296188937) (lf 31338296188937)) (node (lf 1482805) (lf 126456722931776) (lf 1482805) (lf 1482805)) (node (lf 1117015867253227720) (lf 7231817309306648477710) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16443547861) (lf 129757271130206) (lf 16443547861) (lf 16443547861))) (node (node (lf 86441664369572614550798358) (lf 963865987097739310) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4362592287) (lf 9298023791147809767454) (lf 4362592287) (lf 4362592287)) (node (lf 140202833862871) (lf 96767358402586) (lf 140202833862871) (lf 140202833862871)) (lf 8121098305))) (node (node (node (lf 1204363) (lf 3227975) (lf 1204363) (lf 1204363)) (node (lf 6641602578041397330052) (lf 1135024763170685014) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1679555) (lf 7674566185375712411656) (lf 1679555) (lf 1679555)) (node (lf 7449960547) (lf 8781541981979301953572) (lf 7449960547) (lf 7449960547))) (node (node (lf 7527046286980775231620) (lf 3219847) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941189316623) (lf 139648446742556) (lf 26941189316623) (lf 26941189316623)) (node (lf 14832804051) (lf 6493974566855176880140) (lf 14832804051) (lf 14832804051)) (node (lf 1974385) (lf 130853695766576) (lf 1974385) (lf 1974385))) (node (node (lf 101715631349897) (lf 963856091493089308) (lf 101715631349897) (lf 101715631349897)) (node (lf 3825639449) (lf 131956428636256) (lf 3825639449) (lf 3825639449)) (node (lf 14832853203) (lf 107761669537806) (lf 14832853203) (lf 14832853203)) (lf 16846250171)) (node (node (lf 122608365592719) (lf 1080971125033140276) (lf 122608365592719) (lf 122608365592719)) (node (lf 9371810785588751483038) (lf 9298167914032467279916) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 53332689952801) (lf 8191345245313766752282) (lf 53332689952801) (lf 53332689952801)) (lf 3326217))) (node (node (node (lf 13221568645) (lf 3359063) (lf 13221568645) (lf 13221568645)) (node (lf 15503515811) (lf 1117018061242564708) (lf 15503515811) (lf 15503515811)) (node (lf 13758931085) (lf 1114120) (lf 13758931085) (lf 13758931085)) (node (lf 13429788193594314358828) (lf 129754184122416) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 10403111059) (lf 11678081070) (lf 10403111059) (lf 10403111059)) (node (lf 1071961176731410598) (lf 98967589650476) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1540282755446358086) (lf 122055186694156) (lf 1540282755446358086) (lf 1540282755446358086)) (node (lf 132507124990160) (lf 122058944790596) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 8043618172539877081226) (lf 1008893187278503966) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711622825) (lf 8264898035527627112476) (lf 16711622825) (lf 16711622825)) (node (lf 68725718556701) (lf 8117459183229922230286) (lf 68725718556701) (lf 68725718556701)) (lf 139105000128748)) (node (node (lf 10625612834976808796184) (lf 1144021520219095098) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1614019) (lf 9298167925027583557696) (lf 1614019) (lf 1614019)) (node (lf 1013431976714698912) (lf 120957017227296) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3408153))) (node (node (node (lf 13355786375) (lf 3375461) (lf 13355786375) (lf 13355786375)) (node (lf 97318121824393) (lf 1135039060579942512) (lf 97318121824393) (lf 97318121824393)) (node (lf 53331750412361) (lf 7674737322161552801800) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298240007368016167084) (lf 129756331606096) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 954862087519273092) (lf 15302418532) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 97318524526761) (lf 109963242962996) (lf 97318524526761) (lf 97318524526761)) (node (lf 15101255881) (lf 8117504218126684389388) (lf 15101255881) (lf 15101255881)) (node (lf 2007157) (lf 129755660517446) (lf 2007157) (lf 2007157))) (node (node (lf 14832345243) (lf 1080956278874701864) (lf 14832345243) (lf 14832345243)) (node (lf 8389091381) (lf 9371810766343270563868) (lf 8389091381) (lf 8389091381)) (node (lf 9298167940976811344028) (lf 8707583863400931000346) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 8523849841)) (node (node (lf 8265006124671624773784) (lf 1135014321366990912) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 47834058006599) (lf 9298276031209849946212) (lf 47834058006599) (lf 47834058006599)) (node (lf 64328208785445) (lf 8781532972581023940640) (lf 64328208785445) (lf 64328208785445)) (lf 3375401)))) (node (node (node (node (lf 286739) (lf 3277117) (lf 286739) (lf 286739)) (node (lf 125905424130211) (lf 1080980471888609364) (lf 125905424130211) (lf 125905424130211)) (node (lf 114912455614601) (lf 84671522357256) (lf 114912455614601) (lf 114912455614601)) (node (lf 1612345298024710182) (lf 114360215797796) (lf 1612345298024710182) (lf 1612345298024710182))) (node (node (lf 1155211) (lf 3391859) (lf 1155211) (lf 1155211)) (node (lf 7315234829) (lf 98966515908636) (lf 7315234829) (lf 7315234829)) (node (lf 14698586323) (lf 8117206980551277395980) (lf 14698586323) (lf 14698586323)) (node (lf 140203907735783) (lf 8707755012281399296048) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1261038684137005064) (lf 1080971123154092056) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 16443154597) (lf 139650862661696) (lf 16443154597) (lf 16443154597)) (node (lf 1117015867253129368) (lf 8781343811501069385742) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 206716307144760)) (node (node (lf 122606352326811) (lf 1135002772938129454) (lf 122606352326811) (lf 122606352326811)) (node (lf 8523341871) (lf 9298167911833444024360) (lf 8523341871) (lf 8523341871)) (node (lf 140202699612319) (lf 8117450182627737239578) (lf 140202699612319) (lf 140202699612319)) (lf 14167666968140198969408))) (node (node (node (lf 1597587) (lf 3260747) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 1026943873429831776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1794243) (lf 8707583853505326350344) (lf 1794243) (lf 1794243)) (node (lf 16846266603) (lf 8707800041680603316260) (lf 16846266603) (lf 16846266603))) (node (node (lf 9961593105863866925062) (lf 3309953) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 61027123585039) (lf 131951999451166) (lf 61027123585039) (lf 61027123585039)) (node (lf 14295916741) (lf 8117288045344570212364) (lf 14295916741) (lf 14295916741)) (node (lf 7584211025) (lf 108864805060676) (lf 7584211025) (lf 7584211025))) (node (node (lf 1269787) (lf 1080949679992307723) (lf 1269787) (lf 1269787)) (node (lf 8120705081) (lf 131956697071716) (lf 8120705081) (lf 8120705081)) (node (lf 16846151899) (lf 130851414065166) (lf 16846151899) (lf 16846151899)) (lf 8389615709)) (node (node (lf 8191210140627843104910) (lf 1144013270727770164) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 532513) (lf 9372062976718496792620) (lf 532513) (lf 532513)) (node (lf 6510321697) (lf 122056126218266) (lf 6510321697) (lf 6510321697)) (lf 3260685))) (node (node (node (lf 1351813) (lf 3490135) (lf 1351813) (lf 1351813)) (node (lf 1384489) (lf 1144039659006836836) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898083468) (lf 7674638242969750470664) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127639781) (lf 122058944790596) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 14295474323) (lf 13087752250) (lf 14295474323) (lf 14295474323)) (node (lf 1450033) (lf 123156845821996) (lf 1450033) (lf 1450033)) (node (lf 14967038163) (lf 7231916387398939181068) (lf 14967038163) (lf 14967038163)) (node (lf 132507124760752) (lf 8781713136357328388164) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 51129505521691) (lf 1116979578335592478) (lf 51129505521691) (lf 51129505521691)) (node (lf 138001528610971) (lf 7084324429206577840156) (lf 138001528610971) (lf 138001528610971)) (node (lf 12839492372788973043740) (lf 8707854072781503954958) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 139104597410012)) (node (node (lf 88521357631641) (lf 954870336271843392) (lf 88521357631641) (lf 88521357631641)) (node (lf 1613893) (lf 9298239982621621616704) (lf 1613893) (lf 1613893)) (node (lf 15504023779) (lf 130852622024736) (lf 15504023779) (lf 15504023779)) (lf 3195163))) (node (node (node (lf 13355901063) (lf 3359079) (lf 13355901063) (lf 13355901063)) (node (lf 101716705222793) (lf 1135043458626453624) (lf 101716705222793) (lf 101716705222793)) (node (lf 1513262256791076936) (lf 8117504215927661133832) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 9298240007367613317292) (lf 129757136912476) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5838725143) (lf 16107266160) (lf 5838725143) (lf 5838725143)) (node (lf 132503030849705) (lf 105565599039546) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430052505) (lf 8781587004781436207116) (lf 14430052505) (lf 14430052505)) (node (lf 8121131061) (lf 120960238452816) (lf 8121131061) (lf 8121131061))) (node (node (lf 14832345229) (lf 878300894926897196) (lf 14832345229) (lf 14832345229)) (node (lf 4362510381) (lf 9298167905236374257692) (lf 4362510381) (lf 4362510381)) (node (lf 1826911) (lf 107762474844186) (lf 1826911) (lf 1826911)) (lf 8523817057)) (node (node (lf 1306097770557636643) (lf 963880280748900424) (lf 1306097770557636643) (lf 1306097770557636643)) (node (lf 98531217821735768159698950) (lf 9372081028500401651824) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130307497681093) (lf 8781541979780278698016) (lf 130307497681093) (lf 130307497681093)) (lf 3408175)))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 1138821) (lf 1138821)) (node (lf 95119098552453) (lf 1135023667417153620) (lf 95119098552453) (lf 95119098552453)) (node (lf 14027399305) (lf 8117261021547782684680) (lf 14027399305) (lf 14027399305)) (node (lf 130857387704518) (lf 130852890460196) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 1206980094170578948) (lf 3252619) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 130303739076749) (lf 116558702215196) (lf 130303739076749) (lf 130303739076749)) (node (lf 8043744303020015894674) (lf 84671790792716) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 131407411994799) (lf 8707800048277673082928) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 88520954929289) (lf 1135014318682636312) (lf 88520954929289) (lf 88520954929289)) (node (lf 1515687) (lf 138551887888456) (lf 1515687) (lf 1515687)) (node (lf 6241869907) (lf 7674566188674247294990) (lf 6241869907) (lf 6241869907)) (lf 8389615707)) (node (node (lf 122606352326799) (lf 954862086377865268) (lf 122606352326799) (lf 122606352326799)) (node (lf 12953575583) (lf 9297969755648862617644) (lf 12953575583) (lf 12953575583)) (node (lf 1144037465621479582) (lf 8781532969282489057306) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3252619))) (node (node (node (lf 2483101701) (lf 3244369) (lf 2483101701) (lf 2483101701)) (node (lf 3154452519) (lf 1117015862219309152) (lf 3154452519) (lf 3154452519)) (node (lf 1925259) (lf 8707601867903835865096) (lf 1925259) (lf 1925259)) (node (lf 1941613) (lf 129753378816036) (lf 1941613) (lf 1941613))) (node (node (lf 95668115988618) (lf 13087506460) (lf 95668115988618) (lf 95668115988618)) (node (lf 97318524477583) (lf 105564391079976) (lf 97318524477583) (lf 97318524477583)) (node (lf 16443416773) (lf 8781370831999322030092) (lf 16443416773) (lf 16443416773)) (node (lf 7584194609) (lf 8191291225207982391364) (lf 7584194609) (lf 7584194609))) (node (node (lf 87421711769747) (lf 1144000076588236828) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953526453) (lf 138554572243056) (lf 12953526453) (lf 12953526453)) (node (lf 9224371956933029675162) (lf 8707655914397899292686) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8389501021)) (node (node (lf 18144022470681) (lf 954865384912748602) (lf 18144022470681) (lf 18144022470681)) (node (lf 869299194036617376) (lf 9298023803242437673012) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123710025212065) (lf 130852219371546) (lf 123710025212065) (lf 123710025212065)) (lf 3211535))) (node (node (node (lf 1006706695) (lf 3293533) (lf 1006706695) (lf 1006706695)) (node (lf 31339370061861) (lf 1117019160754192486) (lf 31339370061861) (lf 31339370061861)) (node (lf 5436465167) (lf 8707655911099364409352) (lf 5436465167) (lf 5436465167)) (node (lf 139104396091597) (lf 120959567364166) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14295670937) (lf 13423370312) (lf 14295670937) (lf 14295670937)) (node (lf 62125695688745) (lf 136350985551916) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430036119) (lf 96766418878476) (lf 14430036119) (lf 14430036119)) (node (lf 1666398940121808978) (lf 8707800060372300988486) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 2214830093) (lf 810740301231980584) (lf 2214830093) (lf 2214830093)) (node (lf 16778748058) (lf 6862999529118679597084) (lf 16778748058) (lf 16778748058)) (node (lf 139103053766813) (lf 129751902421006) (lf 139103053766813) (lf 139103053766813)) (lf 140204578824383)) (node (node (lf 123705863954585) (lf 1026926277485690944) (lf 123705863954585) (lf 123705863954585)) (node (lf 11953940559313576148996) (lf 9372081002112122585152) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15504007331) (lf 96767761055776) (lf 15504007331) (lf 15504007331)) (lf 3178785))) (node (node (node (lf 9740205143286557491204) (lf 3539303) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 828759099802173576) (lf 1144052856904466556) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 123709085556937) (lf 8191345235418162102280) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856929839) (lf 130856782774366) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10671546515) (lf 16912572540) (lf 10671546515) (lf 10671546515)) (node (lf 132504104607917) (lf 136351925076026) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101239449) (lf 122055186694156) (lf 15101239449) (lf 15101239449)) (node (lf 7852564533) (lf 8707863116264642429008) (lf 7852564533) (lf 7852564533))) (node (node (lf 18144022454287) (lf 963864887586111532) (lf 18144022454287) (lf 18144022454287)) (node (lf 8389140525) (lf 9298275991627431346204) (lf 8389140525) (lf 8389140525)) (node (lf 52232909938719) (lf 122056126218266) (lf 52232909938719) (lf 52232909938719)) (lf 8523620417)) (node (node (lf 124255955353763) (lf 1080973874818842696) (lf 124255955353763) (lf 124255955353763)) (node (lf 1035945575462789314) (lf 76974940848136) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 134706081079461) (lf 120957017227296) (lf 134706081079461) (lf 134706081079461)) (lf 3211569)))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 1138823) (lf 1138823)) (node (lf 99517413499013) (lf 1026938372113596502) (lf 99517413499013) (lf 99517413499013)) (node (lf 647179) (lf 8781343808202534502408) (lf 647179) (lf 647179)) (node (lf 1071983720075411622) (lf 107763145932836) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 774704907278172292) (lf 3473785) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 129754184654988) (lf 126454307012636) (lf 129754184654988) (lf 129754184654988)) (node (lf 1531274456545771588) (lf 8191048000041778364428) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 1080995317913796782) (lf 8781641067768174051376) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1319065) (lf 756690508633669660) (lf 1319065) (lf 1319065)) (node (lf 1368215) (lf 138552693194836) (lf 1368215) (lf 1368215)) (node (lf 6376087579) (lf 8707583856803861233678) (lf 6376087579) (lf 6376087579)) (lf 16980598971)) (node (node (lf 105014032031887) (lf 1026919680415924276) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325179) (lf 8855301941074556616748) (lf 17114325179) (lf 17114325179)) (node (lf 53332690051153) (lf 108861986488346) (lf 53332690051153) (lf 53332690051153)) (lf 3383707))) (node (node (node (lf 4630814725) (lf 3375445) (lf 4630814725) (lf 4630814725)) (node (lf 11745435815) (lf 1144037459983581280) (lf 11745435815) (lf 11745435815)) (node (lf 15906513101) (lf 108860778528776) (lf 15906513101) (lf 15906513101)) (node (lf 13429788193594314408036) (lf 114361021104176) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1234031379621265427) (lf 13087604776) (lf 1234031379621265427) (lf 1234031379621265427)) (node (lf 131403519221903) (lf 131952670539816) (lf 131403519221903) (lf 131403519221903)) (node (lf 14832804037) (lf 96766418878476) (lf 14832804037) (lf 14832804037)) (node (lf 132507192107217) (lf 8191345268403510935620) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 6862900449933387776138) (lf 864777999202385950) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953526441) (lf 139654889193596) (lf 12953526441) (lf 12953526441)) (node (lf 51133398294557) (lf 107761669537806) (lf 51133398294557) (lf 51133398294557)) (lf 8389501021)) (node (node (lf 53328528793625) (lf 1080966174479351866) (lf 53328528793625) (lf 53328528793625)) (node (lf 869299194036617376) (lf 9298059838636526469184) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15101305041) (lf 96767761055776) (lf 15101305041) (lf 15101305041)) (lf 3326223))) (node (node (node (lf 4764852231) (lf 3277151) (lf 4764852231) (lf 4764852231)) (node (lf 10920724719606218145828) (lf 1144040762276560998) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 7449862223) (lf 8117450172732132589576) (lf 7449862223) (lf 7449862223)) (node (lf 139104127590573) (lf 130855172161606) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 954848893111255172) (lf 14362894422) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 11215908654132681343016) (lf 131953073193006) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 15101255893) (lf 107761535320076) (lf 15101255893) (lf 15101255893)) (node (lf 2056419) (lf 8781641079862801956934) (lf 2056419) (lf 2056419))) (node (node (lf 10805813403) (lf 954855489308098600) (lf 10805813403) (lf 10805813403)) (node (lf 4362559517) (lf 9297996768450533867548) (lf 4362559517) (lf 4362559517)) (node (lf 139103322218653) (lf 7231844337501482516506) (lf 139103322218653) (lf 139103322218653)) (lf 140204511576254)) (node (node (lf 123708011454621) (lf 1080969473014235200) (lf 123708011454621) (lf 123708011454621)) (node (lf 8412634141899923931268) (lf 9372026976508780085344) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 59930162520133) (lf 8117450185926272122912) (lf 59930162520133) (lf 59930162520133)) (lf 3359011))) (node (node (node (lf 900803497552822404) (lf 3260781) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 26941055082509) (lf 109961363914776) (lf 26941055082509) (lf 26941055082509)) (node (lf 1080987069898653896) (lf 122054918258696) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 61030076833839) (lf 8117450194722365145136) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14429642887) (lf 878296495538143256) (lf 14429642887) (lf 14429642887)) (node (lf 1080961229026328744) (lf 116561118134336) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 16711950537) (lf 8781713105571002810380) (lf 16711950537) (lf 16711950537)) (node (lf 16712114357) (lf 122060555403356) (lf 16712114357) (lf 16712114357))) (node (node (lf 52229017165839) (lf 1080958477897957420) (lf 52229017165839) (lf 52229017165839)) (node (lf 11658900736126495326236) (lf 8855220868584682405918) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 105785658228184424664121374) (lf 7231916395095520575514) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 8389533793)) (node (node (lf 55528357404707) (lf 1135017070347386952) (lf 55528357404707) (lf 55528357404707)) (node (lf 1646665) (lf 8117197971152999383048) (lf 1646665) (lf 1646665)) (node (lf 1099008066820260004) (lf 8707863089876363362336) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3473717))))) (node (node (node (node (node (lf 155655) (lf 3506487) (lf 155655) (lf 155655)) (node (lf 88255274414894044026257412) (lf 1008922877850550356) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 114912455614661) (lf 78074452492296) (lf 114912455614661) (lf 114912455614661)) (node (lf 61029808365639) (lf 96768029491236) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 106507) (lf 3375473) (lf 106507) (lf 106507)) (node (lf 3020201997) (lf 92369446043676) (lf 3020201997) (lf 3020201997)) (node (lf 5839167571) (lf 5903597691702104670220) (lf 5839167571) (lf 5839167571)) (node (lf 110621361578709332567638062) (lf 7674737344151785357360) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1261038684137005078) (lf 1008889888743620632) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1387172460663054372) (lf 131954281152576) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 1008923978503880856) (lf 8117261024846317568014) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16443547829) (lf 130856782774366) (lf 16443547829) (lf 16443547829))) (node (node (lf 88521357615255) (lf 1035923581135798318) (lf 88521357615255) (lf 88521357615255)) (node (lf 4228341807) (lf 8855211866882985787432) (lf 4228341807) (lf 4228341807)) (node (lf 123710025162911) (lf 8707655920994969059354) (lf 123710025162911) (lf 123710025162911)) (lf 8120967233))) (node (node (node (lf 1335435) (lf 3342663) (lf 1335435) (lf 1335435)) (node (lf 8412526040113757855906) (lf 1135024766928781398) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1794253) (lf 8117288043145546956808) (lf 1794253) (lf 1794253)) (node (lf 8255299691) (lf 8117504231320823922724) (lf 8255299691) (lf 8255299691))) (node (node (lf 1171471) (lf 3416479) (lf 1171471) (lf 1171471)) (node (lf 34637904994319) (lf 105563719991326) (lf 34637904994319) (lf 34637904994319)) (node (lf 14295916741) (lf 7231844329804901122060) (lf 14295916741) (lf 14295916741)) (node (lf 7584211053) (lf 7674737355146901635140) (lf 7584211053) (lf 7584211053))) (node (node (lf 10805780617) (lf 963877533110681628) (lf 10805780617) (lf 10805780617)) (node (lf 8120639541) (lf 136354475212896) (lf 8120639541) (lf 8120639541)) (node (lf 16846135515) (lf 120955809267726) (lf 16846135515) (lf 16846135515)) (lf 16846119099)) (node (node (lf 7010483411371519295630) (lf 1116991672963498036) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1581121) (lf 9371954890327439704108) (lf 1581121) (lf 1581121)) (node (lf 6510338081) (lf 120956614574106) (lf 6510338081) (lf 6510338081)) (lf 3178765))) (node (node (node (lf 1155205) (lf 3408215) (lf 1155205) (lf 1155205)) (node (lf 11745419399) (lf 1117018065000661092) (lf 11745419399) (lf 11745419399)) (node (lf 15906611405) (lf 130851011411976) (lf 15906611405) (lf 15906611405)) (node (lf 132507057873125) (lf 130853695766576) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 14161240211) (lf 12080734260) (lf 14161240211) (lf 14161240211)) (node (lf 1071953480082833550) (lf 102266124582956) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1540282755446358038) (lf 1146892) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 132507124990128) (lf 8707863109667572662340) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1286173) (lf 1026907585788018718) (lf 1286173) (lf 1286173)) (node (lf 16711622809) (lf 9297915703657241051164) (lf 16711622809) (lf 16711622809)) (node (lf 12839492374438441861204) (lf 8191246159524894654478) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 139105000128732)) (node (node (lf 10625756950164884652056) (lf 900825487919087680) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1630403) (lf 9371954901322555981888) (lf 1630403) (lf 1630403)) (node (lf 6913040483) (lf 122056528871456) (lf 6913040483) (lf 6913040483)) (lf 3490073))) (node (node (node (lf 10134610055) (lf 3391845) (lf 10134610055) (lf 10134610055)) (node (lf 101716705222821) (lf 1144046256076603504) (lf 101716705222821) (lf 101716705222821)) (node (lf 62128917192783) (lf 8117459179931387346952) (lf 62128917192783) (lf 62128917192783)) (node (lf 8855504637150434525356) (lf 130855843250256) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 2080579607) (lf 15436177510) (lf 2080579607) (lf 2080579607)) (node (lf 106114751783085) (lf 123157382692916) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711950551) (lf 8191291194421656813580) (lf 16711950551) (lf 16711950551)) (node (lf 8389599349) (lf 130855172161606) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805813389) (lf 1080971124227833896) (lf 10805813389) (lf 10805813389)) (node (lf 3959791645) (lf 8855337961075482624028) (lf 3959791645) (lf 3959791645)) (node (lf 9298167940976811278492) (lf 8781370839695903424538) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 8523849825)) (node (node (lf 1008911880453079196) (lf 1144019867797536832) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 56630687899719) (lf 9372081021903331885156) (lf 56630687899719) (lf 56630687899719)) (node (lf 13134604257418382426148) (lf 8117459193125526880288) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3408169)))) (node (node (node (node (lf 548883) (lf 3309885) (lf 548883) (lf 548883)) (node (lf 99517413499043) (lf 1117009265149542484) (lf 99517413499043) (lf 99517413499043)) (node (lf 13490512009) (lf 6493947543058389352456) (lf 13490512009) (lf 13490512009)) (node (lf 1612349146650951718) (lf 120957285662756) (lf 1612349146650951718) (lf 1612349146650951718))) (node (node (lf 1171595) (lf 3473779) (lf 1171595) (lf 1171595)) (node (lf 97318390243469) (lf 102265050841116) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698602707) (lf 78074720927756) (lf 14698602707) (lf 14698602707)) (node (lf 132507192058031) (lf 8117504237917893689392) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10805780631) (lf 1116976279800709144) (lf 10805780631) (lf 10805780631)) (node (lf 134152768102564) (lf 123158724870216) (lf 134152768102564) (lf 134152768102564)) (node (lf 1117015867118911640) (lf 6051252710184853962766) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 16712114361)) (node (node (lf 88521357582479) (lf 1144021519413788718) (lf 88521357582479) (lf 88521357582479)) (node (lf 8523341855) (lf 9298275998224501112872) (lf 8523341855) (lf 8523341855)) (node (lf 140202699579551) (lf 8191237158922709663770) (lf 140202699579551) (lf 140202699579551)) (lf 14167657960940944228416))) (node (node (node (lf 1597603) (lf 3342667) (lf 1597603) (lf 1597603)) (node (lf 8412526040113757855876) (lf 1035951068926492768) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1925315) (lf 90169080578056) (lf 1925315) (lf 1925315)) (node (lf 16040943843) (lf 120957285662756) (lf 16040943843) (lf 16040943843))) (node (node (lf 9961593105864873598986) (lf 10201686040) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11142112670088899641358) (lf 139648580960286) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14832804037) (lf 8191075021639542636556) (lf 14832804037) (lf 14832804037)) (node (lf 7584210993) (lf 8707755023276515573828) (lf 7584210993) (lf 7584210993))) (node (node (lf 32437673631771) (lf 1080949681804935196) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825541145) (lf 138553766936676) (lf 3825541145) (lf 3825541145)) (node (lf 14967070875) (lf 7231916388498450808846) (lf 14967070875) (lf 14967070875)) (lf 1024123)) (node (node (lf 8191210140627843072142) (lf 1144021519816441908) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362477601) (lf 9372080991117006307372) (lf 4362477601) (lf 4362477601)) (node (lf 6510223393) (lf 8707863086577828479002) (lf 6510223393) (lf 6510223393)) (lf 3293453))) (node (node (node (lf 1613957) (lf 3178845) (lf 1613957) (lf 1613957)) (node (lf 26940786663461) (lf 1144039662764933220) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465223) (lf 8117360100739585015816) (lf 5436465223) (lf 5436465223)) (node (lf 139104396091621) (lf 1605700) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14295670931) (lf 12886040640) (lf 14295670931) (lf 14295670931)) (node (lf 26941189365801) (lf 125355869110316) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430134471) (lf 7305703363693911605260) (lf 14430134471) (lf 14430134471)) (node (lf 132506990543024) (lf 8117504250012521594950) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 1946378253) (lf 1134993976845107230) (lf 1946378253) (lf 1946378253)) (node (lf 12752216218) (lf 8264916049926136627228) (lf 12752216218) (lf 12752216218)) (node (lf 12839492374438441811996) (lf 8781641049076476379150) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 2089087)) (node (node (lf 106113677910173) (lf 963875882702389312) (lf 106113677910173) (lf 106113677910173)) (node (lf 55531042054213) (lf 9372026958916594040896) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772459235) (lf 7231916398394055458848) (lf 15772459235) (lf 15772459235)) (lf 3277083))) (node (node (node (lf 13356032135) (lf 3408231) (lf 13356032135) (lf 13356032135)) (node (lf 828759099802173604) (lf 1144050654123114616) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1513271052884099144) (lf 8191291192222633558024) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 1957999) (lf 130856648556636) (lf 1957999) (lf 1957999))) (node (node (lf 10268893331) (lf 16107724912) (lf 10268893331) (lf 10268893331)) (node (lf 132504104607919) (lf 109963645616186) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711868569) (lf 8191345237617185357836) (lf 16711868569) (lf 16711868569)) (node (lf 8389566565) (lf 8707854109065387671632) (lf 8389566565) (lf 8389566565))) (node (node (lf 990879889489084556) (lf 864785695783780396) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362510365) (lf 9371954881531346681884) (lf 4362510365) (lf 4362510365)) (node (lf 69825498701911) (lf 108861986488346) (lf 69825498701911) (lf 69825498701911)) (lf 8523817025)) (node (node (lf 11208532131) (lf 1008916277022687304) (lf 11208532131) (lf 11208532131)) (node (lf 127008023060679) (lf 9372081032898448162936) (lf 127008023060679) (lf 127008023060679)) (node (lf 130307497681061) (lf 8117504229121800667168) (lf 130307497681061) (lf 130307497681061)) (lf 3440943)))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 1204357) (lf 1204357)) (node (lf 125905692598437) (lf 1144030862913814612) (lf 125905692598437) (lf 125905692598437)) (node (lf 936859236700815496) (lf 8191047997842755108872) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130857387704486) (lf 7231916400593078714404) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 1206988890263601156) (lf 3375481) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 96768634421388) (lf 117658213859356) (lf 96768634421388) (lf 96768634421388)) (node (lf 1744981) (lf 7305604284502109274124) (lf 1744981) (lf 1744981)) (node (lf 140203773485231) (lf 8191345257408394657840) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10268893321) (lf 1143997877564981272) (lf 10268893321) (lf 10268893321)) (node (lf 1515671) (lf 139651399532616) (lf 1515671) (lf 1515671)) (node (lf 8255152219) (lf 8117288046444081840142) (lf 8255152219) (lf 8255152219)) (lf 17114833147)) (node (node (lf 122608365609119) (lf 963869285632622644) (lf 122608365609119) (lf 122608365609119)) (node (lf 17114341567) (lf 7084387488397454164012) (lf 17114341567) (lf 17114341567)) (node (lf 1144037465621446814) (lf 7674737332057157451802) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3416479))) (node (node (node (lf 4630585349) (lf 3260753) (lf 4630585349) (lf 4630585349)) (node (lf 6912548903) (lf 1117015865977405536) (lf 6912548903) (lf 6912548903)) (node (lf 1053962173263921290) (lf 8781388844198808289288) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 68727060930667) (lf 130852890460196) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 783713206178758790) (lf 10604339230) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131403519221927) (lf 109962437656616) (lf 131403519221927) (lf 131403519221927)) (node (lf 1745093) (lf 8117306059743079727116) (lf 1745093) (lf 1745093)) (node (lf 62129722499121) (lf 114362363281476) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 102815008792731) (lf 756691608145297438) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416622761) (lf 139654083887216) (lf 12416622761) (lf 12416622761)) (node (lf 1810525) (lf 7305793436785970806798) (lf 1810525) (lf 1810525)) (lf 1024109)) (node (node (lf 35736342749213) (lf 963872584167505978) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115624272048) (lf 8265006138411358617658) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101321425) (lf 8781713113267584204826) (lf 15101321425) (lf 15101321425)) (lf 3244303))) (node (node (node (lf 2617319431) (lf 3342685) (lf 2617319431) (lf 2617319431)) (node (lf 26940786647049) (lf 1135033559263707238) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989319) (lf 8781442887394336833544) (lf 6375989319) (lf 6375989319)) (node (lf 139104396091565) (lf 122059079008326) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14295670941) (lf 14228217940) (lf 14295670941) (lf 14295670941)) (node (lf 62125695672361) (lf 138550008840236) (lf 62125695672361) (lf 62125695672361)) (node (lf 122609976631495) (lf 7305793435686459179020) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056437) (lf 8781587036667273412678) (lf 2056437) (lf 2056437))) (node (node (lf 51129505521677) (lf 837761898996252712) (lf 51129505521677) (lf 51129505521677)) (node (lf 137451705688218) (lf 7084360458003596869660) (lf 137451705688218) (lf 137451705688218)) (node (lf 139103322218709) (lf 130851414065166) (lf 139103322218709) (lf 139103322218709)) (lf 140203773386943)) (node (node (lf 123708011454623) (lf 1026927930309902400) (lf 123708011454623) (lf 123708011454623)) (node (lf 11953940565910645915652) (lf 9298167929425630068808) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15772442787) (lf 8707655924293503942688) (lf 15772442787) (lf 15772442787)) (lf 3211553))) (node (node (node (lf 9740205152082650513412) (lf 3178861) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 828759099802157192) (lf 85772107743256) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 132505178579145) (lf 120955406614536) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856897071) (lf 1933420) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14429642899) (lf 16913031292) (lf 14429642899) (lf 14429642899)) (node (lf 132504104607913) (lf 138550948364346) (lf 132504104607913) (lf 132504104607913)) (node (lf 16711852233) (lf 8781650055176219508748) (lf 16711852233) (lf 16711852233)) (node (lf 16980582645) (lf 8781650092559614853200) (lf 16980582645) (lf 16980582645))) (node (node (lf 34636831121435) (lf 963877534184423468) (lf 34636831121435) (lf 34636831121435)) (node (lf 3557138461) (lf 9372062967922403770396) (lf 3557138461) (lf 3557138461)) (node (lf 69825364418591) (lf 1261594) (lf 69825364418591) (lf 69825364418591)) (lf 8389599345)) (node (node (lf 1351717) (lf 1117002668079775816) (lf 1351717) (lf 1351717)) (node (lf 963880284776317062) (lf 7231754255613330292744) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 130307497435301) (lf 8707854082677108604960) (lf 130307497435301) (lf 130307497435301)) (lf 3309873)))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 1080981567642140758) (lf 125906229502117) (lf 125906229502117)) (node (lf 745539) (lf 87970057289736) (lf 745539) (lf 745539)) (node (lf 1925227) (lf 8781532974780047196196) (lf 1925227) (lf 1925227))) (node (node (lf 918820095354028164) (lf 3506553) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 129753983254668) (lf 131951865233436) (lf 129753983254668) (lf 129753983254668)) (node (lf 1531287651155091538) (lf 84671790792716) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 1144046262788374702) (lf 122057602613296) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 12416393353) (lf 864776899690758172) (lf 12416393353) (lf 12416393353)) (node (lf 104465954029718) (lf 123159664394326) (lf 104465954029718) (lf 104465954029718)) (node (lf 6107586587) (lf 8781370833098833657870) (lf 6107586587) (lf 6107586587)) (lf 17114816747)) (node (node (lf 122606218076303) (lf 1026927929504596020) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819226783) (lf 9150449846254446313516) (lf 12819226783) (lf 12819226783)) (node (lf 6510338141) (lf 8117504225823265783834) (lf 6510338141) (lf 6510338141)) (lf 3178761))) (node (node (node (lf 9463472261) (lf 3391829) (lf 9463472261) (lf 9463472261)) (node (lf 11342766215) (lf 1144037463741677664) (lf 11342766215) (lf 11342766215)) (node (lf 14027432077) (lf 114358336749576) (lf 14027432077) (lf 14027432077)) (node (lf 13429734148749317144620) (lf 120958090969136) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1237139) (lf 11543863340) (lf 1237139) (lf 1237139)) (node (lf 131403384938639) (lf 136350717116456) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 107761535320076) (lf 1761367) (lf 1761367)) (node (lf 132507192107185) (lf 120959433146436) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 8043492070650799079562) (lf 900806796221415454) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526425) (lf 7084261378811794538524) (lf 12953526425) (lf 12953526425)) (node (lf 68725987057749) (lf 8707745986390446866446) (lf 68725987057749) (lf 68725987057749)) (lf 139105067180253)) (node (node (lf 35736342732825) (lf 1080971125435793466) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115221553312) (lf 9298122889031309770816) (lf 106115221553312) (lf 106115221553312)) (node (lf 15101304993) (lf 107762877497376) (lf 15101304993) (lf 15101304993)) (lf 3358995))) (node (node (node (lf 9597689991) (lf 3318163) (lf 9597689991) (lf 9597689991)) (node (lf 10920724719606218145800) (lf 1117024658312331376) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 6375989263) (lf 8191237149027105013768) (lf 6375989263) (lf 6375989263)) (node (lf 130307497500845) (lf 120960238452816) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 954862087519273106) (lf 15033524320) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 11216124826914795126824) (lf 138550143057966) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14430150857) (lf 8781532961585907662860) (lf 14430150857) (lf 14430150857)) (node (lf 2056403) (lf 122059079008326) (lf 2056403) (lf 2056403))) (node (node (lf 88521223397517) (lf 954870334661230632) (lf 88521223397517) (lf 88521223397517)) (node (lf 8389140539) (lf 8265006121918684200988) (lf 8389140539) (lf 8389140539)) (node (lf 139103053717661) (lf 7674566195271317061658) (lf 139103053717661) (lf 139103053717661)) (lf 140203706269886)) (node (node (lf 123708011454617) (lf 1080971125838446656) (lf 123708011454617) (lf 123708011454617)) (node (lf 8412670170696942895236) (lf 9298276029010826690656) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 55531981545509) (lf 8191237162221244547104) (lf 55531981545509) (lf 55531981545509)) (lf 3195173))) (node (node (node (lf 900812293645844612) (lf 3309933) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 59926672416805) (lf 123155503644696) (lf 59926672416805) (lf 59926672416805)) (node (lf 123159329734856) (lf 8707863076682223829000) (lf 123159329734856) (lf 123159329734856)) (node (lf 69826438324271) (lf 8191237171017337569328) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7895918115861830975622) (lf 878297595049787416) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1080969475564880044) (lf 117660629778496) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 15101141145) (lf 6051225688587089690638) (lf 15101141145) (lf 15101141145)) (node (lf 16980549861) (lf 8707863122861712195676) (lf 16980549861) (lf 16980549861))) (node (node (lf 52228882915343) (lf 1116987274916986924) (lf 52228882915343) (lf 52228882915343)) (node (lf 11658900736126092673052) (lf 7379562407478526738462) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 105785658228184424395685918) (lf 7674638252865355120666) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 8389533761)) (node (node (lf 29140078370853) (lf 1144024265844047944) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120453701) (lf 8190984947447971807240) (lf 44535120453701) (lf 44535120453701)) (node (lf 1062975421309026468) (lf 8781650066171335786528) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3359031))))))
set_option maxRecDepth 524288 in
private def p33510 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10cc24a8435004e26741a38503120203a44d4871106260d044c88a030f121dd44d189ad0e2e1b8c3ad868d0bb126a636b86f7140626a43be8767134626b41cb875b0eba19bc346856d134226d678c823712270854425c84b10e32224438434782162674014842b002a0f844cc89950866141c4c98347079e1c4437b89a90ac214fc75f43578216265425f842b0052007400a850109fa02041fb83db1202264c039890b134224141ab899c920b1be44d983150e210d5e1e78c6082171bf419d871081df009400a830502161c4437d8fbd004e0c1400a810b0e221be411586fb0dee1b9436b88bb09de0244482891301de284c3b38a17072e0d5c1b289b481df22ec277810b0e221b9437c86f70df6009c18280150456244c482842b00520f8436b84bf004a26ec5248767149a0e5c3ae80ef01c126ee25f820314b626ec28189fb0ece27fc1cb8fae93770c147e049178f3a245a489c42b005200541f08305004a244a482c029085600541f08305004a2414489ca051456080c52d89bb13dd24165178029085600541f083230f02286c5248203120a244c28189fb14b70f3c70e490581d2070c1838905020d290645387c4945f10ac2198561005200541f08305004a272c4e889d513c6080c29f8e1b079e271c4ddc50301c1042e1828025002a0d1c085898789ee0382445c79d11161b5248bc8451e3124267c587c2920b3f0c3e24381862a0c4c3ad86dd0c2d042e1a38341062a0c4c18284ef097e22ec0148027003a005404083f71f8a13cc48280e9121201cc485810b13b226cc115838113a9042e039801d00520fdc18b8315062610cc048808f122e042c2c881b1130e26cc517877514b526ce2e68618930f0c140138015045602440478c07183231f4619817f0406251a48bc42b0052005423e89170f1228bc6348c710c320ffc2e683dd18c1245e1828027002a294430c85cd045629041c0c2031865042e18a83130646024448b8a2f03861e040858a570f861c5c3ce83570eb61ffc4dd869107023eec4c349178d1a186a485c3e718d1242604889c713de1e043ba89fb13fe1c5c1ab83591365241625f801d00520fdc4818913120e24143c487751216245c38b875b0d1a24241f38f9b18d13f1600a8347060a00940704fc3914e1fea7dcc3170626024404781a70b7206c27dbc79d0ffe0c42277c4ef0e220cec1a08fb909c23edc4cb4fb99f721c427e0c025002a03827dfc8a910d9286e50987811395280e4d48781132113be45d84330856007400a86f70df61bf45018995132e26a427584e709de02044c989990ac22404039853f18ed280e37e80150df6009450184ef01c1280e01386fd002a1be411586fb0dee22ec219842b1406287451282031f7e286c2b0853f1c5d3efe37d86fd002a00947dec50101c13ede4e783591f6d3eee11a83109f73009400a833b068e03827dbc313012226dc1ab87230e3a28a43b48a249f6b041c1888f2f0f853ece37b87109f630e5c38b8faf81de1d727d6c93513020d9c4e14fab8e2e1b8a077c4330122023c0148027003a00542c980ef03a6069a7d4c7170e8d3e9e4f087891469183e1f3860e9f4b1e6c3e34fa38b1e06c27d0c7230dc53e7e4ea820112dd3e761b683751351244e48389130f02240a7cdc073115d3e6650e83cf14053e5e09080809f2b381c722828b19793e4e3c08a6a9f2321b445487c29f1f080412e4f8d90da22a43f24f8b915221125fcc7170eb50b265fd8bf707fe2fe2163c2c706320b227c4c5bf023a05a40f54beb83de092a3a6c529027d1d263a686d70e912fa638e83548e971bfc3a586dd0bf9180e380874a8bff09142ea8616877f17fc36c860287770efc18983ba97972f2c5f4876917d53e1e25e85629f0b030409f4f83872e1d727c0c34304e93dfe0248f1c9efb059c7bc4f7b81a63de60468047013d3dde26883f69eeb023414a844b009202827b9c87b1033225440c4f71867a09d47b7c319076d3db6224804702da027a787c04b1e1d0fe61e383f89ed70234025844501412eee5378a350eea27821c1c383070e0e345dd4f69867a0d0c0f44f67851e028213bc2410c3509c6138831504ed03be07880ef0b2610cc0184f65811e02ca7b1c5bb0b2d3d861248f5f8b9a185a7aec03904fa025c7adc2df1eb31ea445287f49eaf023c05880b300fe01f407d839f06863c527aac43f011a0f1c03583f7006211fc04f80b3016203d409a839f0b0e07440d54f1d811a3c723cac0970f561e5440c83d49ea70cd41dc4f518f5a3d3e44188529e9b0f042f183d49e970f042f1803d07a93d2624686e29e8f18a421b4f458d86120a3f1c85f0fc53d0e29586e29e831af431486669e7f0aa479b4f3d8a5e10da3f0c0390fc2025e04380969e7700f412b84011e73016403b4f37811202b279ac4c71e671b5442388a71119208645188209e631aac31f4f2f91521ffa796c26900fd3cae02e80ac9e5310f435e84809e4f0e8c38b8f169e4b1e9c791c8a30f65045608a831e9e43228c3e54f1f90fe217c3d74f1d887e02823f0c2050f5622543f04f1b885211fa78cc487098d3c5e2c4875c9e2b090418f4f13873a3c46391835284371bcc31d8f0a841b083410d80308bd7121c37983cf099217ac42288a910c93c3e22283dc9e1b090430b4f0b8b8e179a10ac5c70c15082610482150061) (ReplayFast.packedGroup 6 0x24041dc8397072a1664277895b12c2255c4b58937025e15dc6c78d9b0802305a277c025002a043427a80e3067e1c0c18781f707720e4c1ca839706320eec1668901005213fc274801d07ee03bc277853711ae0cc4375870d113222743cb8799107e1fa424f825d090e08d44c244ef866210cc2cc84350e921d1c2e282910dba1b0c7d6869f0ed61874505898b1296287c52886eb0d0203b42bb89b6870b043427a8433085615a446b80ef021a22ec19884e90dd613bc1c2877b0a8a3f1c4e7438594ae1bac1988a2513c61dbc3868a73112e3f3c4c6879d129e1ffc0768385062113be077810d117613a44b284ef14e71bac1988a73145215147e3c4870e1a127c44c8faf914e20fa4b2c10d09ea048400a842b005213fc1ed84e9003a0fdc1cb8fcd1f9e024447a88b7119615140978965182924be2438a6307ce24ac6cc891b01da3c642b68577126a1c5c3ac8f830d1a247c3c2892e9b33024404781a901e216240d38935072a1dbc48f4d1581da05fc78c4ca99a2a0ffc6894a638122023c26484c501da15b40d4891a932f32a465383ff195525960488d8d1b321004469496392661dec48f410d92c6043447c47899f5e0422086c0ef021a13be3b188f4821b22bc2778fe506ae009400a810d01b50d5e2ae81dd1fd504360868fe512c613bc0778025002a1e240ee80dd09e20d5c4cb807311751e260868fe512c613bc0778025002a3f8406e849709e20d5c4b28073132d043607783331fca13bc01280150f1204347f080db01ba042419a84dd07720e547e3410d836604323c4c0ef06661f1c3cd889f0f1224ee375870c8f1313bc49d878914c63f862ae8fea8f1324ec4b280ef1fca258c277801d002a155c27880811fd63f843b587889fc3155c1998fe71fc2299a7f3c5571fd613747f38fe89fd70244046816e9fd31f1c3cd889f0f861e7442283330122023c50f870d01d21b44263856d0aee06a44a54fe7804a00541ab80da92cb3f944b184ef01de02440468025002a25ac4ae876b0aae25941ab816f01b524ee2778fe503ae258c077893b1fce285c3b58a0a9fcf1f1c3cd889f0f861e74422833309ba3f1c38686d113e6299c50f8fe9129527ce3b588f8932f27fc3b589f292771f1c3cd889f0f861e7442283331fce1c340eb81dd004a005436886ed01ba13741ab8fc71276265c7f4c577098d3f9e50b8fe706ae1bb44d647898f1224d27f3c7c70f36227c3864fe5919e258c0778fe38ede23e27f0c4f109ba12dc4ff8a2900e603a408487c70f36227c38686e913de29327efc091011a009400a8fd782de0372531c025002a03724b1c4ef004a00545318fd712c6298a7eec78511d93f6e49e878512953f6632787489faf15742ab80dc9fab04bc0db8d62936f08dc38688970f3a1ffc422886d0622182c36984c7136e0e244a14fc19152225a531cfc11fa9295e52b877b0eee277252bca630f0a278a4c6c08f046208dc11a8a57131a1a341d082ca84bf0cc412f4fd581de3f4e47a877b119d3f4644487e89f833f047e888be9427284c3bb8a0a9fa30e5c7e688f506d2232a7e7c091011e16240d44fcd81223c427e5c9330eee24ba7e4c3110ffe1e7444b870c9f870cd41db4fc181de0e5c7e08335076e0bd47e14fc781d2039c4a14fc19f86023417a8fc105393f16376870c9f8723d43bb88ec9f830234013801505ea194c1158296947b28e451e876b14623eee32b87489f3f1c043a3496f93ce1e1c51e44ef89de25bc0774a399f3e28f43b18a389f3f1de43b68a729c3b023c1778e1c9c37009c00e868d0d22092a515ca2b14621de45314a2b8eee1e0c51c492992521db449a496f91be1de43b6896e94370d9c49a496f91f223d44b1c025002a1c5c3a387010e0603824a2c667120f1bfc3a3490394621dac51e44ef81de1c2c219842b004a005425985630ac214240b480e10e0625bc277833507720e5c46f876d11f113be13c8027002a3e8c48387830f0e27744ac890313ce1c5c2778745127a193c0de82291f3e36e2483cfa304f2009c00a8963120e274451e87850e2e13bc5188745128a193c0dd8229145608046dc496f885610cc2b0870314363e8c4b7897913a228f43c287171c3628c250dc3bb066a0ee41cb88df13031e0c3b68a6705ea26024b7c08d004e00543c38a1b12de1c0c37f874104560a7a7d7cfa5113d3e8e3b6876f13a1387634882c692030244480425f84be1c343f488891139286e50d87830eda1e1c4f3896f13ba1c5c70dc6570e89296e3fd8a498f2e22643864a2f943628e43bd89d094371de43c389e2940b0e8c0d341ad804a005425980e2835306a418d81ac94071ea44fdc8a50fad27be37f864f0bf61b743a144ef874613ba4ddca3508660cd41dc8397072a29bc2ca894d0ae606f46e349a98e061d1a4d0c7031f51264e2de8562921717342fd490187220d3a3c4c091011a3064600815118ed13be048808f01f63e8a1abc3350e12009c00a835681df03bc4784357861e12cc3a4864f0cae08a21a3c07b082d03be45d8029003a005427784bf01de042c1a384f709f61bec27983f7132624040408711133201cc18a8341121626444d087890eea186c4d1868d13590d1e08580ef09de22ec1ab8999068e1be438883411322280c3c48775134626b4327899d8e2e1d121a3c10b1332265425f8029004a)) (q (ReplayFast.packedGroup 6 0x1c5c1cb8f830b720ee2307c0ef025e0cf40868357086a10ac0488029004a007400a895d0ffe1c0c3078be9061e037410984ff09d2077c33383f707760ee43a28261072a1b7430c8fad0ed626123ffc3570ffd24c64f988f08c1f1bfc19e8219061d04be498810d01de009400a895d13c21dac4f387171e4e24f409786d90dca1c0438189cb13220c9c38688970f3a2114307875d12b60c6430c83e3129a273c27480e0929b03b424384c88c1f15b42c28921139d04be793893d0c1e26c438b842b012200a400a894d138e25fc3ae895b063226341ee8fa913aa15742ab891f139604bc1e78d9092ff16c43a3494d89e213fc4a64931821a03bc3c2897f0c1e25744e0893109e213fc4a6870306b2269a4a6c025002a3ea42ae80dc9263257438b89310b7e16e43ae83a3129a262c3a3498d805200742e689b30dc6133c1fb498b93ee10ac048808f0052005438086ff141e0f6c52283cf1b2234f40bf8ec49263183c4e08fcf129a02447f08fd51261261600e83f90122023c4fb8a55144625341f38deb1b3a05d46a4495b8e2e10d44ad49818b0a1d7418d84da92ff1dcc3c280ef12ba29ba4bec23d05d60b0a4bcc01d002a25d6093807c92e710ac4b7c41508fd25ae268859292cb137c23f49638dc6193c2ec496189da11fa497c4a50dc524a637f864f0e85243e1ca83bc9207047406d47fb87421a4411e82ca821b0434085890301de24bc481810d01de0cdc381830f042602445f484330ff60bdc1dd83b7023a0c6c1ca85951252035c0b4890f12af1b7c3a349299f5a25844ab89290eda0d9c4bc496193821db44dc495792fe0d9c498490f85ee143c28484db081e3dc2481c0ef021a0cdc381830f0432084c21a84330856199c3a4874509661c5c2b1890301a205a408589571376243a086c0ef021a25761a28fb292b71d7448082c987421a72086c8f101de04344ab833d12060e5c1db82f10591255e4ab8a3114be1e1c4ee49579f4e255c3c189d0859304340488be912b6270416489a692b7256c3c189a3137a0d844be495b937226641b0897892af1e143c38a3092970c641898274821b0434077892f923a23c449788de923b0cf41cb82f7076d043608680ef004e00543fd833d05ee0eec1db83190ffe07642878f7104de1054367864f0cae08b23ffc025002a038a3fdc91d177504360778027002a1c04086855f0e8e1d2438b87ff0ff6247419e89030c9e195c17b822d076e246e18c826e9207240c3c1876d14cd1ffe0d680ee8ff702445f48a351382269c537877114be195c164c36112fd043638080ef021a23c40d6c3450e210436380809117d203bc0128015021a036c0d684e3023a3ec41dd87ff05ee3eb43b5876d1461043648e8717035a1d1a077c0ef021a24bc164410d81de0b243b6891b0ff604340488957129603445f483bb1386286c4c049598dd63c643868fc11089255e19f8955872e0ee24a7c6bf0e85252e0488be90eda0cfc1dd83b9072e26b44e18361130124de7ec8228926709741888f2f0fc90b2616488de925f1e1c467492181da3c6248ecfa312dd246e08e810c8fff09e44c08a3c8ff70b2408680ef145e28e419f839702260c7c16480ef145628e40868a2f072e1ffc0e98e1d0866009c00e87fa8fff043407782c9022628bc5158a39072e387419f84330122023c013801d034e0c7c3fdc24b1c361d7c3ad85930dba134430a4681885600a400a84e309da0f6a277c5cd0c290b2608680ef09de0b22307c39d1f9913be0ed84e909ea034427786eb0dda2652277c4ef0c1e25744b0848714920244046883f093e14dc0b7460f89de231c3078091011a05bc29b855d0d021fa652d83068d0307dc0ff82031f8e02345128975143a1ddc14f8653143d183e048808d0e1a22643cb87fb060e07dc0ff820302de25cc504855d053e194c50944ef86620c9c4aa42c9821a13a427a80ef05922474491892506621bac38688970f3a2114277856d0b723c646cc80ed123513be08684f50592248c2748925090e03bc375891d066213fc490870d112e1e74422811d125e298c4998fcb12c60f9c3b1892b126a1a341c2c3970ebd0b2608684e909fe13d407782c90b7207540ef8fd3070a22ec45b88db119e235c469833101da121c3b786eb11f21c3448088970d1a1e74473884507ce13221c2cfdd119d0b2608684e909fe13d40778025002a0e14277812101c61c0c30782c90d0216f43ff87e892031c5c3ac47ff8e0606dc3cc88f90aee37ea3f4c9cf0ede28a43ccc7170eb23ca43a146818b8a14dc0db88db002a10ac01483db11ae234c30ec0ed0122023c3758487093e20f43ce8845099232a468a8d5d07fe357a164c029003a0fdc2b685b711b60b2445d41b7836e233a164c015085600a41ed88d30592235a307c10d01de13d427f84e902420054215802907b6183c2db8681116e16243cc861d139e1dbc5144799942e1dbc4e54681926e25642c4876f12d518762b6801d00520fdc45b8589059227fc3b789c685930cc424386eb01220234386889711321e743cb8845107e1314250840107fe0b2460981491849183e048808f035224dc4a0893f128624f47ed83310dd61dbc3868951112e1c5c3ce875d0eb221b41d0866f0d1a24e44a482350c1d13be086833f070a13d400a842b005213fc1ed84e9003a0fdc21980910242) (ReplayFast.packedGroup 6 0x2662233c0950f4e1ea445188a50f961e84098800700ed11964c284a50b5226b4233846508a611542cd8427084a26f44d889a2937b261425289ad00d610944dd4985894a11042d484511df912962d489ad130a1144229845508c616bc762859b137a12940358d24937b109c2688593137a06546ee8449194d26f669c8449191512962cd8093089a129421384d10b26065469e44a5884e10946898de509a2164c2c883fb034606943a986110c260c7c25286e309621c3c0918508894b109c21284a5018612524ddc4091eed26c626884090b220fd43468b12935b16a44d88985089e114423384530836166c213842b135a3abc7558eb11d5216bc2248dd919ae06542ca85930eae134c058805f00d2316418f8129137639ec1d981e8937700cc14280970f5e217c43f87370c8126e60198076936f10ac05849b1889e115469b84410b5235124d6c441089e3b623e7c8830f9d269e0ca818d1a0d268e6a084411a9d26664c68096932f12dc06e49958e7a0a340ad89918c823c7c04c498d9e3e19024c2c4470886113c22884550b36109c4c685a91a723aa42d789851bb926362d48ebc9317217c3fb498589a206542c941db8076076a25ec04f088212f41ed497f831e064c18f497d846e08524bcc5ab08e5258e78f863e92a3217c43f494f888a02924a4c4310b25251e345843692870c3c1a7804d041e03040184941808a104c1ef493f868a09d249eca5713c229ac3bf8a5e8f671ecc451879e8f331e645178f93146924e665281511ba524d6048808f12570c5c18981b091e33f4c47849258b6a159a417c82f0845248e2628832921f00ec47cc09711cf11b446dc7b1102220ea46bc5bf0acd234e1cd834e8f4722543d148af91e21de446f486d8586092434d4845914a21e240bc6fb03591fee1cb83bc8f3b055c6c0479b862e0c4c0d34799945e27823cbc51d02fe04c2372c1dd077518760ea80968c1f1ed4262c8a5102d076e0ed809486af12cc2b141db87a607563d88811103d06de41288950f6d04be090807c821b06dc46980ef021a04bc30781d503b616e42df895d06ae256c48086bf0e910d5e3078029004a10cc08684e5092a04bc07781d50b8616e42df8027002a1b34367864f0cae0d5c38b868d0eba1b941898319045a09ba1abc1d5021a03bc307879703b70d5c49841d5836e04bc08681d508f6234a0eac0ef025e1e6407781b70c1e257408681d50ada076c26289c713ee27ac3b7832d13fe16144f680ed12b113162d884c483b716c40ed84c589fe3f7a0edc9c713ee24fc3b78f2713fd075608685c50aba06dc3078025002a234c27f80dc836f183c097810d01de10ac048808f005200541fe83db03aa16fc2d8855d03521e640db84c503b622da262c10d03aa157404885bf011e16c40d480ef025e16f43cc81b70c1e14dc26241b7916606dc45b44c58122023c0d48015085600a41fe83db004a18744a083cf128e131418280e28c3b235c4ae88f1002a10ac01483fd07b6009406e80e30c3a13a41828f99098b193c1df8219118d076e2628dde83ab03bc4ae88f101de04bc08681d506660cb40ed8799119d076e46781df115d0756307810d004a00540ea84e903b60d5c06e41db821a0754274860f1fbe04340ea812f01de076c3cbc95d12b5076e2dc83fd003a1c5c3ae890106260c6418d868d07f2136c36d88f912f209d20eac60f01de04bc4ae81d50366076c3cb895b0f330bdc1dd479787fa007401483f7004a10cc24a80150e2e1e6407186e5886a00a4013870312c61d0a0edc1d503663faa0eac3fd0c1e03bc4ae850b021a024404681d503b605ba262c091011e344c0bf8d5c83ab03bc307812f12ba0ff4285810d03aa0bdc0ef83ba83ab0ff400e802907ee183c077895d0a16005421583db021a1b944e7891f13961bac3cb89d90e1a0f9c44f879b109a121c048808f129a131449e856d03aa06a23cbc091011a09044d988e713a91b961fe801d00520fdc30780ef025e2574285801508560f6c0868091011e02343b786e5112e22643ce8797108a21b441f88db0ff6285c514893512a21bac24381d5035215b42db84a1093e048426289970802054460547fb87fa007401483f7004a10cc24a808f0e2e1fec79387991272250c48789490e860f9c11c86ff0c1a171c4a348db908a0ff400e802907ee236c4918925126a25343cc83e712551b964a787170e1a1b9437486eb0e86193c504494f9276285a46dc015085600a41fe83db0122023446d8a1713de2934473c3cf1d7e36440a88cdc91b721141fe801d00520fdc3cc88d711b6239c1f3894c921f1c5c00a8029086a009c012864f0bb21b8c38180e291c73a4c74583ff1d011e6634682768c1f03bc097895d021a10d4014801d0e0213d42ab84f109ba0fdc3cc81b30b86183c47888db115e238c19980e90dd21c3444f87c78f361f1c08348f98e2e253c4804799821a13c42ab870101de04bc4ae890f0b8a1e644be85c50f32257447888f90ede0eec467490f821a155c3808fa901de04bc08684dd12ba10cc2cc8fb9121e25f617b895b919e3f8c478490f91e223e43b7890f119d23b612086188c1f193c3a186cf0d8a1c5c176860f0d4504be09788ec9263009400a811d01b904be086812f09e61c042ab8fa912611ffe1c9897c8c1f09044d9412f81de04bc19e810d0c1e))) (q (q (ReplayFast.packedGroup 6 0x16ec21d852314b6120c2ca87cb07422fe205dc0bb1cb2115c7828e5908ae02ec4b28dfb059a0f92505c05f1413010403d4965984a0b344b2816d13b90d4e1cd835292cb396405d896508ae3c124b2ce59017625941d482cd050629124b2c4571bf502ee6128e5908b2116c05d85b712c9277621f808d14112596166896513ba282c68d81591a95282e0a3808f141e282c4fbc9f702aa052c0ac8c9a941f14bc0cf808f028216545158a0e93ef27dc0ad8153192527de656814f1ac127760a389dd146a27dc68f81591a9d27de046843f033e27da51aca35029605646d54a359bf2054c6b349dd93ba37e40ad8cb493bb05540ac8cf292cb051c21d85230ace158c4ee87010e8a1d4c4b2859093bb148c0a389dd02aa052c51a8c911a1a0234060874d028606845124a358a46023c7b6808f132a32824eec5231a3e023c4ee8f6d196927760478147029e359c4cac19f1f0925c620d84190e7a277205dc0bb059a0eec4b8899507521d2458589c18e7239b24cac2cd017625c41f2c74907760ea41f249918e7a2c2a4b8c0bb0e9238041d582cd07760f92406c6dd0c62186435147f7887e120a05dced701751fd65868b010eda2c223e5c0b50d221652159c5ad0a9502ee05d8133059a0acc1dd83a9059a2902159c0bb1b9504ce1408cc8817704cc05d82b28b0f16b45e242b387520a0c16683bb0e921cdc15943e58e6e2c2a05dc2831cb2116c20d83e5184a16cc291843b02660ea414180bb059a023c1dd8a350b0e0a745cd8971086e251c3188ba30e8a1bdc3b68b9e8b0f148c75843e58e6e190443f885f0f5e2704647413382660a0c16683bb0e921cdc1d582b3853a2e82099c2830176309472c845b083a106c09982b302e216cc21d82830836067c1f287370c8211fc20a8bf3142e302a1f2c2830e6e271c65141338b66148c141845b083a106c2ca81330567264464341338876023c16683bb05060eac14e8971128e2e7205dcc251cb211643fb80bb1e12116c22c8133059a37341d483e51b9a05c415987ca87cb161c1dd87490e6e2f345df847b07ca2ef23e5c43f1b6d0ace63d83a90506106c320887910fa229444187d70fea20340e28e3105c60df408282b2826705c40998e051ab233f40cf8a5e826705c420e841b05063cbc099819f132a3242099c3a90506107420d841902de04cc39e864110ee21e443e887f11462294441885f0f961f5c40688530f5e0dfc2a689c1060a125c65081310172335c06f413399e604cc6d54f2f82e2106c68f8cb51bf2067c39e8d67142e190205dce59184a1fdc05d8ed7811a3db26dbc47f082a320a05dc45908b6355c2d9852302e2116422d819f0176381467e8a5f826636da05dc43b0506116420d8eb10e561904797887710f221f465a8ca11146229444183a90f961fd44068e3101760b8a3fbcc251cb2116422d8a5f0fee355c0468459016202d400982a31e123c7413c8c7b0836190443c88a50fea380c718c3a905c131ee39e8f028fef297c72c845908b6107420d87f7192235644cac9951a9d1fde72c84591e12297c72c84590fee0a0c7c947f78506272c0478459059a107420d873d1bf233cc63d83a901321ebc42f887f0fee18fc17082e30bb60a8c1268257016e29247184a5f984a396476b8a5f08b2116c6ab4a5f811a148c2d98595087611fc05a8a5f07422fe42b04ed79cb211647848e5908b20a0c76b8f9399f63cbe20d864110fe217c3d789c09daf30942d9852308761cac758c4b30ac138763a985909c37049c0f44d9982ce351608e81e29a8304a40f447f990221fe268ac1e703c60cfc1db49918e6e2642645c01319150d5e2d8835693bb2774320488d911a1b521c3c04702c6030407142b3870e08d408182b299af04040e24ca9804208a2645c02104491f4e43187d28647052c64c40bb846a116422d841d08320df41bf8323070e04c405d82b293d721e445289ea9383107404c413382960ea420e8419050227043d787a70f52217c45188a50fee1f2c3eb82e105c604c409981c5046a0e1c05d832f0565309672c844f1cc5296e2e0843b0a46296c2b04c178ea61b8a5ddcb0708f62bea539c54914df279c4194a6b90f222944194a67812206344de484991362122531c23d0589297e26f859294b7148c2d981950b26137c51849258a46249252bc05f007e01fa3edc8110fb52956318862f0dc5294604780b4949b0ea40e44a498026008414e8228948b0eec520c29d159128f651c8ed708ba3b4251cc45308a23b8a41fca41107d28d614e8b9c933b148c4ce8594946310ec2e0847e945f040406e4a2b8eae1652514c39b144b1c741a84a2387961b8a50fc03f013d202e452880a943b0cfc1da4a1b8b3e152a50bc41d083221dc43f88a310be1f2c3d781310006026a509c30901c1283e3918350941710fc504c09f0146012414c49ff80be3d924fbc0b10026027a3d8c8110f6127ce0808074938310744e049ed88a23b7a3ecc8830fb127ae3fa82e093cf229442842b39006226c3f782b29007200c18849e382520c7a4f0c08f1362004c05849dd90fa3d3c2a549d98a4616524e1c08d138527560ac854a93a302444e7c0c10e99272e04789c2938f00cc25249c380be02c24e0c155013126f6060852f027d26c6224808f02d6027a4d6c033012d268e23982e3130b262c41c44a58836) (ReplayFast.packedGroup 6 0x3c8c05547cf8f9e1ee405548d7944a235a7e0c7350d6a19127dcc01f00f93ec638285fc9f5b104c1ed4fa78e6a1ad43204fa389c60fda7ccc4d107e9343668683d49f270374383821f06720c3a7c6c40107a53e1e09380829f0b1114025809e9ee7015479f4f6d90b221ba7b3c15d1bf10fb625f83ec9ec707bc0184f57809e0f82797c6410842152a795c15d141d17e62f885f90dc53c3e0c088089def1be42e685fc9a2b013468a4e1d9e421464098800f0fb93816021826900f537e6060813e990f0ec46434db780660252504c1191411324e220804f192536ae15e8f649a8301540554c7b990e01ea4f1c2851359043e08789e294b70af45284a4180aa3cda51cc06b016d283e06080dc938f149429385f10dc524ce2ca88ad8e460e741a848a9855235823cbc17f0f2e229e00380aa914b00ac06d48a38c420aa4343489b84ca09b418f489580d602c2449c3b31a81224602a87a71e463cda447c0331265223602f8f5683b7021c0ed479580761e52444c44f14b521a62278a4090cf0f0463d479781161e5a431c08d1ecd0f4e1e083d287af0f041eb43d187820f421eac3c107a90fb61e183ec87d70f0c1f54131811604c2057c089015d02a604480a88157022405543e987860fa204ac0870129026604380988137021c04d481382ba283a408c9c7089e28e23e4c8130f91200e44d88028f7b20443de4801914a2002008c8a500211f7e45287de909b218c426484390c6210a42fc88910d12166453888c8f27229c3c9482d914e219a0f6c8a903d902f645480bc9057217c456480f90be203a412c89510491f7645187dc8f23228c3c848299146216236ac8930da9201e44886d4900b223c36a4423905a108a400c82b08451f7641484228623201c18847c1900a0c423dfc801062107b63ee81ec817b1efc05e47938f8202f2008c79300211e463c880109b4b024404781a89acf057c04f8427027d358622d80891e55357e02283dc92830f144a049738b8625ca4a7c08d129d1d36048874c828302440a0413d812204f20a1c09102850516048814487f70f1c1fd43f5878e0fd205bc08f016d04fe048813e892b0f2424a40a3811a028a052c08d01490276046809c87b70f141ed43f7878e0fda2ecc3cb0bb10f661e283d887c30f141f043df878a0f7a1eec3c507b902c604780b081430234050409f811a027a25dc3c5097512f61e284bc9ab30f147874883892e158a42ec88310b9353e309824a9a3f019408c8041081e01f268ac31f02360c2406d4d0d898a1e8225dc051088212ec2fc83e099e716fc65a49cf8a4e273a66bc3c7081212f265ac4411f0d283e0478a0e99430ad418f488590be221264dc44119270f1425783e099231d443434c8d808a11041e284af08260f6a5cec1191739321e1d98bbe990b013411440ad80ba02241e187a10f6a208c03a8077015602b41f480e9071608d44994c7b80760a2c2f18794984b02243d087b500ea02ac080817103c52efe0308bbe98170ec415d830094b7021c52d4bbf80c60c7a5cecb9d01b92ef63108686926726e403a832f12652e7600f807a94cf3e3412e4a5f9ee618fa50fc08d089205ac50f4a4587fe00ec522846e94b700cc52d47a590221e9252dca41148b20cc3d480949483100c23740858b4611c2041c0830026021251ec6ff0e8928ae1e28441095e01441ed4a178e7a152a117c0591371089e1178019044d02ce0478069057e02ca4fdc33701b527760cc831e939f149437149c7947a115c22c8ef6937b1f540e440b5816a398a4d3c16f15110c8e4d381550645269e655814f1abd20261888813101102d605a844f0d6e396a3e6c8a50f99265601580e090a327ec4284991878a10e41ed4961811e14bc4ca49258f421ea645287a8842f085c138487f875e264243cc3c9086d10762db847c81770f1402883dc816b396405a80bb08ae116c6a840bb984a0b3420e814713ba10740a380b50176309472c845908b621e443f892502b6054c5338c84924b051c646814f134e341c455c091137921fe2dd843b0a4628c449285630e02137c70e874490f3051c648814f02b634346a78091031a273a20ecc2501761074429c43f1ef91e2e429888310351c2e2918562883b02d472c845b1aaa396422d8459184a02ec05a8d57083a05c40c68c890506106c39b8641142e342a20ec5bb059a10740f18d150eae28ac7b1842712c1107622d841d08b6323a20ec2830b76107420d81690e6e19044e3887f10be1ebc04d803b148225bc20d82830e6e190443e888310a621e445288ab0b76106421384390b2a34e43a7854d02320eac3c584970e1610542874a4187ca301251aca3519de054c64e4a35829e056c6d24a0f8312273a05ace59016a115c73849eb8e421d72233c73d0c810f9621c841108fd04ce0198466816b309405d808f059a16ec0ca89cb016a02c41518013004204cc21f8f1d090611fc13c83e505821a4414c8f6309da07a41d383b71ee20cd411585db1cee106c4f5863e87cb309405d85bb026610fc24182cd0d8d04ce61280bb059a0f9414e8a35141e04cc5694a358b76023c0ca80b5058202c4009801f0f961a442138f6308fe137c08e81e91f860382507c28315a525967ac82e087cb396422c8f09184a02ec1f281951396396422c82831e061cf467d89c7188d0f960478195016a)) (q (ReplayFast.packedGroup 6 0x45161ff846ca28710ec2e08482a28307741dc513f80d63d9289ece010e6a37d289dc9470eb544e620d883508dd44de35b8868a26b115423790f71e6d44ce3148668a2631c5c3ae506f887a11f250dc51314353e4e044817f0a3a3e4c0554f4d8f561ea440c8f4d20de0f52897c523086d44b601c912b8516025a894c0010129449e35f869ca24b16742355123a1da21a2890c28f0149447e0ab90eb21e1447630f872b0cd1446e2b1856b0a221cac3ee88770c81218e0248862a233182c36984c6929325242c883a30eb541be02c87a1104601d403b83eb065e41ba88bc7a3145d44567b6897c9e6b01642898f34a14b42946fc47e784ba1f9c2f3511380b200dc1e087a1104620cc03a83e908da040c2d281c1012a076c3d5884710321bcc1ea5111832a07a2887c5230b2520b621886668fcf20b43f3510d808e05b4052510b8a5e44260b18df8a20f441446d90f0a20b00cc881c157012944063df846ca1ff3f1c3cf442388463d3c2a3418d82ba06346fc50fd832a02c287dcfc7106143e62d5817508aa43cc23650f78f7a20ea87ac7dd106143ce4188f231a8143c62d5846c8f7f1e9441d401180221e4c3df50ef944a0512876c8251069409e31486bf057a02cc8138666a1d7236c04a50e994de153a873cf1f012d439646d8096a1c7146440050e1832a296a3f9cf230fe5437e22f817d015d437679190c0a1b7007c04050d98a5e06ba86bc4c507a54356314869e9f271ef4417460f8c1e0f523f1c04b1f25081605f831e80130f5440e881f0fc61e94102800900ed434e1a88725086d4346395866aa19f048450550cd8062032c11650cb849a0bf2864cca10347068c05850c7803e0382862c52d0a56426a861c03d0bc60f5a860c05d08b602aa517c03707a628bc03a4f358a2e145401b840107d201d40748f34945f125c5174f3587a60f541f483eb0936171c79a50bf821614221abc52302da0d5a7c9c0c1070e3e4c4a7508f896e423a85ec9c3073e27fa85dc1a5138542e62bd84bf07ed42de15480aea16b050c514813ea15f42bc1e950b380ca0fe444683f6a16301941e3840f1eed3cfe2308f3ea15f1e2c7f450ad89a2185c1fd50ab9052213a854c52309a216c41fd86930b21429e24b83d2873b1c8c1ce875aa14b0e6c0a150a3833e270a850c2930141427e0b881c6a0c305f42d09060a13b14cc298909b8bda17cc37150999fd2417484bc7bd10ad425634288850f75424e0ba8d40a12312bc847c40907b5423612285d503e9422e24b881907a5047e02f8ca11136047a840c5b10ac1047e08f8a0a9e631884798412b808a0f142218d5f07b617b47f5908118f5045e0958117063d401e7f59006a1131bfc2fe508788ba1f72650c0b119423d9215fc2bf05820c7a842c05f1c09420e0d181a5063d32861cf8ca09e5b010c02f8f2c9fd316847f450818a6610da83fc16520fb03040a1507b8a461582103c7a10f5236da006c0b9001a038c1828206a0f30844018507782f214740984a138246284a83ac06700d20c7a827c443209d27760ce89dc900f210c4035073890e171c24f85e720e3217c420506f846e299c4be4847890e131c24f8faf108d17c664985f10976273c22083c50966023c2d884370ac21c642fc80c320b141b6027906b888612dc1ed47cf8a3205d43e78130a0d300841154a5594aa3cf2833c12302260c7a832c04d061d418e1e38f46a0c341740e387d90f713e5e0208f96941f0594507505f80de0c7a82ec45f02fa02aa82dc0c1008212cc09080dca0b3133424a505780ba116c0ba814920ab02ac7928094a0a718a479ec0911e7941462b48a290285413e2fb8feea09b015403a5033a0660252825c59f0a8d412601f809ea08f112c14a80490149411613e8096a08740c46b050418122030406d820b006140fe06d870901b90d4e38e8352a07b06544e5503b816640e64bf89caa06f049c7025035812e40ce0ea83d4a0631ed43d48096a05f18b431586e2a05b036c06e8709061d40ae1f582a30c0a1a72814c3c5088610da813c9b30d3940961268076932f013c4cb40bb888602ea811c4cf01861252805c02b045102ee2fb80ba836f09f412b900b045d03961f581b71ac1037e072801701bd408613e8257203f26b449289b88fc300243f05011888e17d42f79010a03b1cfc371501b8a621b8a80cc5c7046e182c379886f105a179a80bc4470cc621e63a0873f139e21e4371501583123d9a809c04d045200ac06e5011939e159c2b1873f125d403e1cc8a249fdf18a41488feea01b09f479d900b924a26b2804c4c50f463f7e7ef89ac993701442fb8c9aa00f0f14246c3dd07b610dc2f685f3091a401629686e2a0073c946b05001913601ea08ac29102293ffe3da87a901313ff61498f6a9ff701442fb83e08ec30e7439187609ff3179c402c85f10091f0643887c09fef25fc0588a5100ce0ae418f4ff58162019c18f4ff3896e0f827f8c6291fdf1afc3334f7388c23dca7f6c6a50ccd3fae316862b18f7129c25a86e2822b010c35f826905fa302c18182b7022a31ea7f4c5130a910456092811489b3136407f4fe7903e3f963d880949fc71e9c04a4fe189aa03fa7efc03b080208bc7eec20107a93f6e0f782ca9fb3011425b8fac9fab208c7e9c7a901293f3e024828f01393f362048d589f9703d407c80309f8f) (q (ReplayFast.packedGroup 6 0x49fe19a927d8e060c3a688c08f1a2149ee07881a6a4f309a411449b7812226da895c3a10ebd430e1cc869e9f8f3f1c6db4007829a001a343c4610d0d075601d912b03aa430a103c03300aa081c03b52778bb640ca93ac395077149ce19d86fd061d40ae22d902aa4e310d421582910cd11fbe40187ef056126de1cc834e91bf238446f803082bf06240af8d67013e007c4db526f881612128b7c39f22dd49b60018130a4d712cc283412f808204ba7acc2e31eb2026291ed23d0af521863de8860a4d30d0c18f526782ae0262194c2df06520b82932c27b1c61411601c9044a4c71354309831ea4c3058c7bc525f84f6484a92ecf7305521fca8dac45f23691fce3f982dea4b716ac2385259885e1a8a92bc5af16bd495634786c8a47301642019238a4a701ac44a83f702e212fc2bd52518b8611fa927c5bb08fd48e691c88688d1301ac41c8689110a108434146878d0e3cda926c4d123d1492e25f83faa49329bc2a551e5948208d402a80ab006601d4073838b23c9491e15e913ea1eb43d423552458242020a87fd0ff00e932a60098ca88d0f1eec4428686a48700842ff83f8a48311648fd523f881a01941fc523d90c21ef4055523b88aa015423792398f7e01da91bc40310d21efc1175235807e3c72919cf5b013102a62788082800f05d40e487d70faa1f3479180af015210640038130a46303140c3813ea45f0564526522d817e0444070522b9ea20262914c5f50bde1b8a344c83910622214414857d0af205c425f80b707f60a8c3028688a44f1674912c45108e11196237846508e5444e2279112905b109c4165223808a0f7a910c73d0c4226321c4c3891011487e11b860ca43b00ac0f78d148c1b171c306417b82f6350290dc06b0c220fe290cc4530d5211c28c3c45b230d386e2e18e1aa42f114c2374ff98c42189c7fc52158c52111c89789eb086d40ae02e8f23104240ac79b521387520b8a908c43f10c5483e2db847ea41b14640a681309f5b00fc2228faca41705642d08513142d4826535863ea40f00dc20283d2a40b27fc85e916e9edb00ec1e946238b8e188c7b68214a173144c4148f230b4241740be80532171461e4108f2300ba459c05584bf230d480e21d85bd08f9480622384310c9215a28ffc5bd23fb102c23f51fb80b20faa8fcc5b308fd47de14280969107051c44144a5850a12927f2c54b1fca215a24ac0c7092945e60ca889493770f1c4dd4f77912a3d94268917907f51b4603584a3878e3dda24ec4a30da212728fac325020d47ce21f9048a0bf01b482f506581be030437e833b20ca03728f8c44507b547be18e8274a3db1e5c3d348a191421c328f5cef907fe3b928f4c5230b21479e202805508aa1e9c3d58f230f463cdc05580772362039c1c5823523cb0cbc7da51e3829e1e5a8f0c04b07c1477e02a84552203440403a51dd882a476e090850e8a0b102c28251d980b2100403a51d788b20fa28eac02b003203824cac04d132a08b2282c4d10a09474e243849e906f20dc23648e791ce02528e8c3c7086d3f261298fc8a39f015422a8d410f6646c28e6c14922a5472e03583f6a393101464051c7867e0ee28e2c20104060dfa8e1c40907b14706202846ca0d3004c83451bf88a61ac423751bd809a0384015822aa18f0104863807aa3770d6c57151b988b6459a8dbc45508d946d60bf8d40a35711240b580a29f2b0e8c3af4d239a4634f42f18d5497272b342348aca969717e45a54b4d95d22c1c1ac8af2969701441f0437786e60ddc1b38bb096932d2c1b18b4906b22d321b1cb4b06ba0d8c5c94c9580aa43fc03b4b97851a39da5c8cc95051a35e25a5cb4b17220dbc5cb4cbd85020a347224cbb9f2a46ac65d4b99851a32f25cad1b517422e541ac8b98a36b46d45cb8365172546d61af8371172146ce07881b09a1b00dc68691b1880a00dc03a51af8076025a8d6c4551e6d46ae1428e188f2f3c84791845f0f2d40ce01d903281ef03dc01851a98c220fea70cc281050e386265dc28304f632ea8d3c0f50061469665c85e319f1468e22a846ea343248c237519f807618741e9519d889e11ba625c05d00aa312a8cdc05500ed46660a78098a32f013406d479587821e528cacf231ac10816026820501b9464e00b801301fd46463d38096a31f136c1f7850ea31b188422987dca3171adc2384fc780aa3f1c3d3457f82e212fc2bf5189850a1aac320518782e2164a8c2c8a70261460e0cf80b0a303144c2288800a2ff13841fb517d8f561ea440c883307a611b424b859b0ac945ee22a8d408ad701741f545658aca109c2b55179849245de1cf82c4a2eb05241428098a2b71ea4791915b012945ce21f8480a2e300ec881516f80fa01fc11e8116a2db00fc850516b8ea215f24c6c98d013545a60cb81911135459e02e83e8970b0eac5c2478b8f1615328b2c19703d1400608c804107620ecc8168bbf017e40028b1c1890161458646d8470a2bf00cc02a8a41015626e403a838b01ce0b3c11a888ea2bb0ffc878515b800202aa8acc05907d1455e49183d2a2ab05448a9c03b0129428622590a08cdb042c11246658cca10a433651518d1e092430b4f8380e6097a2c2c7170b0a3e0a8a7c23d04dd453629781408e3700c4121831e8e331c6438d8436a0d7013c204906aa297004c010822ca2930b048a3c19314a1) (ReplayFast.packedGroup 6 0x37229b8d2051ad54dbe2f1935e9d13113c2288e8893db27b4721536d8c42391a85dc003241927b685d936d089e27b29b6c6b708de20e44c589ff054638c29b5c5ab1df942ee86780b50d6e11bc41984c51e9642ec709536988a6113c774498588de261416f50bba176068c13553678082044405f80dca6cb0c640d5426b84d6098c18f53638c4248129b0c0f1063d38c61418e30a27305e45264a5f9e9600f42f1827f103244e452f535f8c42297a9aeccc7081e22329adc6a91d494d663588f08a6af0e641625341808609ac9a0535580560892526c14b14994d4e0d282c1858228e2233c28308cd4d461e7854ca69b14649a6534f80d610141fe9321190230ac62986b724491f7e151913e801b1f343ef800d20ed41462599050a69b05342a4534b81e203143a65349875e169c0e453478116146492d9345a31a20c29a1c5290ad14d0618482248af705e428e857aa63303040b180dca40b022c98c51778a5e4a62859c5e304fe18fa65cc89522ee44fa09ac13500611a5634a83fd197233a44468df39da610046384cb987fa10141ff8c6919c2223602f803f24091a561fe806b07ee0fe434a8cb919d222340fb8271079a0efc77c8e9318e2178c12b8aba99730ff42028c4500d60fe41fb888d198d1a5685983fd00d60fe489f8895073e0924162869507ee03ec6748cb91be542ce1fe9317197301ac1fc83f7216622340218cb8a67f058c9465317880a31126f9c171011e4c5c77981ab25d237cc77c8e931dda4cf60ac85a12416214452652e988924ba283fc52920fd4cee2d69079875a0722111c22320f1402e00b900aa673099c1848226a04b014c8128ca8a66f05540ad8deea66b4a640b753318076054499893339ea2026a998c51902a2152a997c3c7082e2352996c427086219a27fbcff7044e452c130826726523fd27fbc3091fee328618e806919414cae15c8a50a64f01ac44a818f194148062238665240219aa46bd16f1dce058620793268283062429481610e9a050400f932911ad4c9e0939326a6530ae40c980b6a64f01e40414a0b8232282a992c03b2647439423751a78b12163c28441a380ce068a03cd13f0572225402f826d234e01e41fc83f701f63c528d3c26d227e0ae415a8895078e45bc02f90b325ee0fec2ff91a6a643128c63e4fe982ae3fa298fc4470cc610c42b0531d88b2456298dd2e525354c6628e87dca62f0ff463884010da23b4a76ec453089e3b7298ac121141609b402f90c8a627152c2a78419079e11b2988c5ab0b4a39a207ac0f501e2465a987c0b103323282986c3ff08dd4c2e1ff919ca61309ac03d530787fa494280dc53320354c1602f8974a44b1694912492387a6248c2395303884e10c4335530187fa128a97fd1610129133e26786e2a5fb0654528430f8e0e0c3a97dc6d70dba180297cd2f707f53fd64bf8ff4a5ef03ec18f52f585fa0bfc19e82729923117464851a780be023c44d8079234d4bce01d83ff25ca4672978c3d512464ada910c4152589410614692209f27117c7c947cf829a1f3a446c03f1119387602690408f97023c3e54377811638721b1c37706c54576227915c9a1b101468647e38fc64782451c6ab1145459e22d91668a0b16dc2825199851a46628a0c3352281453e1a2914e89b301b426c52ab88724aaa916c041245915ae22d856a9f8b0c9c7e250598a5641621abc44906ad423e027908e94bf297c1ea510d889244328f8c04b23e1478622291e0a5df1be40d652ed96762c343bd8b3ca5d74b9423752e98a524742973cc8703d54b9649183d4a0b7059482d52e38a2615ea33fc67f0af919e633c857ca5c305c46a252df8b3e45aa6a2c5c31a894b763ae869ea5b705740c5928d0722079296cc10f01b54b5e02081191e550b26164869aa4f3010c93c45b58b6a158a96ac40f1f2d4b4e2d4847091073db4441915283b70f040ed52d1888a218a4a7c04b129d27460b289d0a59f01648d852cd889e100c8fd52cb88764b262de847ea103148c84051ff887647fa963c5b309054b1621e86c3090125d60208974a5871b0494843ed8c0a0fb42c952c1a4b6236c93352bf80be25d295ec119141609ac81d52bb87fe3d2a7a2c43d1e894ae679291b4984b015461245518aa210da95bc4510b3a11b294dc45125354ad602a905ca567144c2a54f558b7a120a511c3c91445090e21f80a1081601ac89f8f55112a12041fc8243073e0ba434782c4a0a311240b680c10a52414488452b182c628be0608a2ea1a3152c30f90d0a55f0a54335496182c62582904d20910d14ab642f85e8a557101c24052a980d626ea953c4530d5211ba865c2a321954a963608480a5470f0c28984570fb93c5e34e86a1074618c478b4ff3809e3fca0c6c52f03194a86294816119e520de2a484511e9e20da803d00707b54a7e22f90b89ff7110c7fd509188824242879c45521e643c294ec815103e206479187a5106a3cdc03b82d508dd4a6e2d2846ca2cf10048b3523d82fa117c2d0851324794a660608144a52f1344283529588aa43c2949c45f01554a462e18484a10f144c843516f80be36aa4e5c05f139645bc4ff528f88960292946c0c102793d8e1e3806f1ec51a5e34b8436a517024404689f6a51315c44905287847219dc10a528580e209ca436c435011e21b4163528381f606c2940c5c30905))))) (q (q (q (ReplayFast.packedGroup 6 0x3b7609084b30a1d3a2605a83ff1cb1391622993249c2343948ce4e07906620d48049018816b02d47214843a46e4b34967832f046e097424f88430fd5360e2278f4c88e7134488740b5824a39dc35b803b23ee1ea44198473050a11bc25287af131602d489f82a30f020b826bcc4d107f61a642c84cb9866a0c7a61cc4ed07f526d62d78472924701ac1fc913f049232e240ec043257d057e6bc815e8d2b11749024125824a398a0f3c4b9061a0382092c695198e079c09246398c421a120f3c40507fa079c01f8c4483cf4afc62241258d2a331c0f3812489871aa49b741e7808e130c40e863903ce11440af83c126da248c9ad903a9363059c04e41e782be130c40e86391246391c3548453136211ac2cd8e41032a43f497e8069058a0e4c0b381e693630f04418935d1b0606542dc8d988987207452f86b70c720f0461c856d08a211bc41884c3009235e485444c3806e1adc228846f106613141ea85dd106220a442281b30782057c4d88e070b3a26d4261862108cd130e2618e5c9c0f39bc31092051ae530e640e8a5f1872004c02490fd1c2130e640e86390782057c4d88c391c0e3c1c8df883126ba35d2703ce89103930e635b8e69032a45e42dc90fd25fa3b74029806908de0b1441a83930f4607a408091b0903b207475149f3897e05c4971481d8c724d6440e8d790c72004c87e8f05187227ca6bcc01322c530e640e8049053246aa40ec63902be26c440e935913e711442378831105239b42ce89f3136b01ac4da49f38a2635e472d808b1ff126d644a913f197205c4124924b25c5207631c80371ce64d640ca91790b7243f497e936900a601a4162846f072620d40f487a313e518e60238c39103a26d435980b3229226c40af86391d3126d63598e0700d6014c33789b51c75381e0af80b3229243f474f89230d6618e62ce8451078240ec2358833098a18e40878ff51e96125c9d28e06924726c474c481d987220740249050903b30e452f86b7016645243378037036640e4744881d003e019c0358923256e20cc26283d50bba130c70581671a29130e95b8831104211442619158924719bc7228ede903b297c35b80b3229219bc01b81b3016205c440e84510b3a144c95b8923106620c424b84c510520f5497185dd098604740b380df274e382c1848ff489874adc41a87a31062208401b9239259a4b3c261825b04a63e44305481d9d12297c05991491fea043c71986b72752207440c8951106a11bc20d8466a753481c24b93a49c8b01647224e898d6e06542dc90fd00a63a242d484729d1300dc41a87a31d1140e64d88e6a9c8b1adc4dac037089e21a44198831106a131441087a3240e26d41ea4c39808e391435c8c389d1301d4080816703c530e6337803718723a2481c8f0508a216742899125124620c441a849710521e8c9d480b102e24b8c9d38e5aa753007c02980750202059c06e53a7897e02c40b8857d1eca494c1fd868f164a075c27e8b070ede2cca9d2c16726e30c2406f5039a2f2396a744c9b11e0130e601b923910d2095c80c4a1f94d611aa092c695198e049461c8695198e04947519039207a00fc50f815f257e103c744935b07824db474c8e9f207744949b88830a07340ec62942638166452419a8ff4824b39dc622805f024e00fc03d903b007e057c50f903d00be1adc1e08e711cd644944198831098a3d2c854812504c640e29cdd35d1aed40ee02f8127007e01ec95f903b067a0cdc0b3939aa74705a406e53a18e7a054c2a5539f92fa3e467c88106a73b01644dac037136a01da439d1d310e625f278cc0e91e3126d68ac83eb259e03a44da4ff988a200dc1e0846f247220cc4188257098a20044109019240e0f542e491590de613047fc46258c4a3fe2892c45122494c262688596824b010c0929308a73707ac27880dea73329ac322539787260eda9cad27d01bd4e4e1c982c48d2b1a5473153918782208479a87dca71f188422c87dca71b188422c8800a273213449049ed80ea01dc080824d237924b625491388f1f1ad42d6878e8d2b27b434a892d198d4e2e8d08f4aa71320cc4bc4a6792fa08dc0828a66925b24b472153878e4a0d529bdc1790a3a15f29b1c61307f5406602c844f006e20cc4188835098a20843d1920707aa47ec80c8076925b24b46e45139818641623c7c3af0e6a1e3a854ce111c2a35a42289362a0a3297c709492d9cee1adc854892d270e46fc4bc8e6e925b42a449691bf1cf1276e0f885d8925b42a473b8c4510661314903849710761f6c41a87a3108a20c435b83c1125a0d5c8288e75227235ea496c621221a05b413c86410e564dec288918d0d960eec002892d13b606fc8d850a99cee42a435b938912f239aa9c4d0a9270f1adc41989e7108a39ac2d58f2ea153112435b808f270e4a6c23780b500d639c41e390a8a70f20ec3ed835720a239c46bb91398b4a44e29c2c25326e94d76045935c98531674614538380d613441fd5381890e201c8e9537f8c421902797c2830e7a05647974639884213144f383d10c72151a9bec7530e514dee224816d0ad142a6854912ea0fb00ac116489d82c641f2438c8711139297e35b8a5ea6f30c248de4873908621ca9bbc6f326eb3c2c10a8fbf10c94dce213859093db27b4731535d8a3246324f6c69526ba331c4f68e769b77178c6dd49ed93da) (ReplayFast.packedGroup 6 0x20c441a84c510421e8c1ea83d30bc21224421803b010e0f0422993c1254e441c4198839106220d43d484c5110a1e8c6db83d507a605242f08489017a015c1578faf093d02f603b80750206127c41e8faf017a0abc1198790855f1aa4229862110de1fb430686390d060e341574be3a7523d320dac455106620c441a87a91e461e8c6db8d41036a41324dac6b31369183e01d84550c1e224404b41ed8e9e1fd43b78775164d058629a8436810b05840f683fd2586021473c4963988a235e2008e58810b02140b081ed07fa28c473584230d8b38cc73841ed810a05840f682bd01664524360913f25fa4f0c214869d0d3e18642e0c6dd0eb907b60f68e788a37057468a41ed851a07b4042816100761884353851b227e29440c4873720824e9c6ce8da708b2170228dc03b26be176c353808502c218d415c851b0ebe3fdc17491430e921cdc8208bed0ea23bf228dc2b9056a258c1338ff483db4dbc73c803b278a4d7a0b0ce63010a18d41e686b303da0ff41ff931700be40f48b781611e5a235c99486c51dbe0efc28d8be283db0a343598085218e0af489f92fd03da4c942278edea18f3914359808503da38cc7834e458d663912845c73726fd38ce87e85b925fa01a415c810f1fea0ecc8884e2f910a20e49534963a1fa06542dd92fd0346004c010806919520ae4115831f05ce0ce40f441ed88a24c92042ce2f0e6a07b41fe8963274a02142e184850d821a94146803b1c66320c3108423131a31f471bc1511c6d38ce14689ad0f5e25447178735010a07b41fe85c3090a1b04146908a9c5f39ac0f683fd146202124b1c08503da0ff42e184850d821a941468e3303da0ff414680850b8612143608a310d4a00ec4b181271f0e0bdc0f5814701361ebc4a88f031c5e18842f1863e92c707b41fe828d010a170c24286c114621a9463b8f0312c638ba71bc18d183138ce39a8e370c4238cc87386449c6f1cd49d74e338bc638da4b1c9ad0c42258a619c45f0fb9108e22e8422810b02147314b2d821608aa042c1ed080a02141fe93b2810b02147314acf8e922cba042c28d03da0ff431a83cd07fe10141df80850a3631a409386b3159e020c1798b2c810b0a3401d90c7012e1ea441987af12a211540f68405010a178c35987370c89021661990b10d66021471950c783da0ffc1fe8d49218e492a9e4d0650a1d258e2f1896297c71d443af8be2a7674e9462244238e6a188404383c10b3e144c843842310ee4cc61e793c8a3271b7c3a150c780ca25d2605d3a31cc521ee8c9809483db4db41468d290e6e1e542ed803b276621ec0f6814701361eac40c83d3092e4cc4622811904d240dc863806300c2302a998c03b028e026c3d5881907a6125c3d1863502d21d240ae805513da0c14085803b01361ebc4078e6b1aee0dfc9988787167107b601d93b310f601340fb81ed188a04641349037003e018c030919718170c24731831f0d82302a0f6c5dd059a00ec04383c100aa26b49d5919f0f4e1eac08084970f46037403b80b9065e1e44119825d03da1f92853c269195240da43dc737007621ec0a3809b0f5e2544845d37f1cf121ee01d804d1cf24dfc853887b04d2422c5ce50a780764ecc310846126fe1a9c440898d0f6226b49e38c710b83170421d90a6a797321c70253c98c421a9c31e50ff80aa43fa9e3c15b18ed4f162f18e12a7871b0494053c1810e4d169a292a6a77f00ac00c80e2a77b166c8db53bb884e12029cac11d02d212cc9ca8e88a14f00ec04383c10d4e1884320898d10f6051c40c90a7223534560608d14a7731a9c8204f4d80763d329dbc523230d4ed60b48b9ca7671acc9d153b18b7612129d7c03b133138d60608e34a75b0c2482f537f8d4e4dfa9afc6a726bd3d3622d8f4ca75726b4492904ca753464c4d653a78e6e053c4c650358bb640d228dc5e30a3638861ff8e20a74b09a47c353a388aa4c8a9b7c28b1c254db64338e12a327118402a87a70f563c8c3d180ab1e6e464c03a50e78076439a9b4d05f24c70fdc93183f8a69f417c25153499ec60c7a9a1c831106a3c8c3d1915ea5670dc4562524b880a301a8e4c6210d5219028d8c6210d5218fa8d5d01b0289468624b9157a2ae11ba452c11d114941060ad90408c1f015401d8455226a290431d860ea1af125c86b519381ce0e2c447c2ab111d360e01d8d82a21f1ea42628882a1cb109424150a9824612e428745618ac224be258892ea0f7055c1595051829205e49a442b38e6a0aca4e5c04113953ac621d85bd1d6140ee0b29342a07310ec2d9907aa0331aa422991a0a0131aa422993229ff316849594fd1908204147e8825c9d1316fc259856483cb04742df81690aca079493f80de9c6b047425993a294271004117481d809a284a28dc5e31c5502d605a8e6289a7189c28d87dc824b134c8c940b59c8602d435b8e76816b049405a83ff080a0ff401d8e89103a38d47fc91f70f5220cc1fe806b094631f422880849ff30ff41ff881d239138d609280b5080a0ff41ff8e8918d2207601d881d024e020c1268ff9227e0a8c7ae8e35050a3d6e7ad91f69ff3093402f803b1dca0a148fb87af13160b7c1518f649d13049405a803b1cee47dc3d488331d124d3c7fc463988a618e27fcce89016a3e461ff840518d13a266e48125007639dc8fb87a91066489474490b11ce1)) (q (ReplayFast.packedGroup 6 0x40b203cd22100f2282c136805f206e4e54961903d1ce24a5c735411f8db6255a03cc07926de485a03cca7d023e09e46e489ff05720ad403c936f00be45bc2078121219e09b41768a7f037e02c40b892f7262a397c0ab82790076204473085a1215e171424b85090386257433241bfa6de27fc15c8dc9023e048403c90cf05da09e453f82eb081e00ec8b79315102217142d78b01037e11b253fc26d096629fc916889a834700ec3d484c5012a0f541e981472401047e4ff8d8303460ae408f4d839b9201e49b7916f081e204473185af121d29fe187927d0cc929f68428d8313fd239e15a8116900f201c8ae41c38bb64bbc1ea8509102a12fc41492e2837f29fc41981bf1fa501e6982936f13fe4c5c03c8dc905d60ae415a803b1cc6045c72c844f14fa2bec0df81c311cd4c5e4ff82b9056a4c5a9b7c3fd13952e4e5c98ad2a59316b477546338e8a1b643195161a2c2025a68bc15b02aa345a255c4ab018603726d4c14f02b636a286cc40b0a5e3f6c25181a120bd402e906900a910743640a145b388764b242d987a7102a220a906c26704c20c7a453c175114e48326fbc15502b637da9afc43b0a52264e2598992a667168c6fd52018bb6125c9005317822e020a8a2c44f22894b5638d8247063d492e2e18f44a2730a1c61742cb862a0b2a81ac4470cca4cb492585669c0f113c8e0844f0076021c4198831106a1ea426287a31fbe381c1ea83d3272202a637984990c49020601d80a9242e34a489c903524420202605c41524051036032840d12e9212e0a8879681034b540408e630076025c3d488330382212c94a92b71bd642c46fd484b9bea3b6494d884a81034b546058e63233e125c02084550382243c2cd931f0e82048404085af1bd50206032840f01024b9e0d6850ea5ab347c73181c11cb144e6694921701524b54622803b275626b43d387ab233e3c8c41087a322721b0c21e92e700aa3964205847d0b6e372482e8e70a5cf1b0c2e1926f1cb14b5669480a9188a3fc47314c0b80761a9460552c98b664eda89cc03b23360cbc02a845b22ce47ec8608d6101d208dc1c58fb50622417489c42cb86260b2a7dac32f00aa290405582351f6931d62d485a318e94b1e80081ea8b6b148c0b485b4a52f00ec0ad933324f11f263e48106a4f31ce450d52778b724a5a8ced19d089e4b349ce86712721479e0cd831e9aa7114c6a9500182324f2c80041c18076025c3d5881907aa1ea441987a710423c8c8cf93a3038246da8afcf2310420702853c04127693fc64d6803b0c1e479a7edc5b712d53ed60738e3587163ed243dc83f020d02a613c8b97258621ec13480a91c6a1b0c21e830305fa0e4c93b92791fe23f6a71ad2c310f634a40548279007640cc04a85db0f52429c4198e631b9216bc8db40a9828e055413480a91b9121ee9618b97050e00ec1668d291c6a10f48af8c4510f640cc73c85db1fdd457e361815502b637248a18e6a9c6b34a4143915f02aa38d28afc03b012a1e9c3d58f230f4631148af8e629c6b4b0c0a7815b1b9201346bb8e351cd54b0e1438e12a5131ce42a7524b828e49da385c5b30e1549160a48da8a1ff03040ae80da9acb37dc0a88d64973b05d4906484ba1623bf20e0c233109502a608c804100f64b9c08c804101522e720dcc1b9038243fa8afc45522bd432e8d186a52195485e02b8e76a197466c8658a40a2d73c8c52051118d5a485a81dc4610a3a05fc8b542af88761054964405780ae40ec15790c784d22f8a157c2af02aa431a873c17d2181431e01d828d01361eac40c93c507a940ee73182af051a00ec04b87a9106626d27fbc2691e9b019496a484b8ad646e48608d610472085442592889e5b0e5c34f4e45873606ba6c1c2b513db0ae408b42b7856e27b268ac41509012f8e20a92449453105490749ed85760c7a447d295100f236c8b8438d8d4a1a0a119cd610cee15aa02bc057188905ee2db8484826b274483f8a292075015e02b817b26da00ec1c680970f561e8c8cf84970f2a176c09a8807137227b4119824d061239e436082bd016636ac528830100ce0e5418f480780b23962119c03b012e467c3ca85e10bba1e9c3d587a3103204d4157862100ea040c1198e58826b0abc026808f010a024c1e3806b112a36ac0aa840b23fe490c549813502dd1416205920282f700ec1c68097059a14140bd8d291e9a39620bdc8670076025c40387ab10321e8c3d38f230f2a17742f0919f059a223c02a93ab08c2040c0bd488f8c42208401d888f1a91201e04282cd0076346c5f18dea8a0b015c20585052406102c31a87490e6e2c52282c057071a4db4157803b012e1eac3d1919f092e1e542ed87a71e461ebc4a882cd0d82345402a93ab20ba27b40858505100e3c1a68ad08b1aad223e02c8233263a03a403a484381d2211a403c10300aa1eac3d187a71e46219c230817b82f6223c79b42339042021c1e08459271e4c7411993910912474c26988068fdb10ec963468388763d5202bce63188a0b3401d838d1c8a025c6c180570d0644fc72c4683871a00ec1578d290c1f025c3d488330f4e3c8c22a93ab0c1b35040de91b6871b18d45cb42af810a372202bc085059a0a8c3078dc91a520af402b8e7884672084043862108b24c749c88846817b20843d3405790ce00ec1e084530d524f0495391071066) (ReplayFast.packedGroup 6 0x42e685c923d0f4e44a2a22c445211d50462279411115117e649685f8a88703040b1852f02e204faa20c40f025d43ee22a805521f64702072c69f0d360a8c30280e48017117c0448f230fba002c82e543f81063ee4816821301b550f605991491fe918e63548638a71f0f0c9c7543b88161b421bbc15108c205d41bb87a72206000400187cea8731d5c1d883a483830ffc0e04e1180760ffc70854379eea4f72453c833114e20c2a1ac1f128031844a0051b1a7e246c2a19c7d10309413623787bf209950c60b38fcea85f4dbc05a50279b5601ac8134fdd806e1e8c40c8fdd23354f4612b93d0a203113c2019100a85b12143298d58a8570b2416154298d360b244f551898c424622a13c40120554ffe14586a70c424ffaa0dc04f2835494621c9250a16f118485b474d8d1e3d82062c06d018a0fdc07d874c9f73005c7dc5425a30e1e9aa11c69128430e843ad4e19851a3862a0fc021003201faa0ed3fb05894c161c9839f03d12fbe5f68bcb17a32fb45f74bcd97a22f2c5f68bcc97a31dac3b9876517a12fbe3bf8bee97db1e143b78bec979b1dac3b18bcc97db1dec5f64e1b882a4c142e18415024e020c24282ed047a386c1614fe780763f9c1eb4e1b87260e7c70d47f38fe63cdaa0dc411283549462089250a83712dc4c850998a5205942b14fe99fd2055c84c885700021ec488154199f1205a49f4927f1d11505e2ed91e09f63426c6ac4d5f8c223ec22fec0451abe0f6c38285cf0bf95056367869c891b0f14009801d0919453699a914ca82714bc04891d0a8231ac4791883124b5229e3e68f23114d04ae048812aa81f00ec1e080870a321f743d393f4a81b004c0378f5f07b9502e31086ab08cd50264dd80132121501e0cf8594a22b047493b4f2f8b561adc92d883313ce21147974fa7850a499c3d787ad12a23d3c7d3842120f52dce205848096e31af42414b698066026a2eac2450baa1862450c17521810e26073838911412d6e2e3911496932dcc5b8876d16d10d8e5a4836316b62d541ad8b5696b70db41b08b5a81e703c407980b0a80b1d8c585540383da2caaa00c62b0bb145fe27b917ea7ff1cd44cc53fd878a110489753fb9eca0e7c05853f98b0210da9fbc16720914fd60a88094a197053c140809a8c1f00cc20190cb04f2183a9f9c5b724dd4fc6201844f220d44860249120a52701549495123a2464b329f7c429084e4fb61cb83910e514fae03583f8a7d305a408e93e4a7cf115452053e58966037a03cc07901014f8e2258f7ca7c310148df90f71ee54f7e3148447225d4f7608b80b4a7b72bc4573836516514f660359300a7af106492d517d807640cc04b814722f94f5609c816e9fe310147f84a5f87fe297a9e9c03f01414f4635b9238a79f2b8c576836516154f3625b91f0a7973c948a9515b9066456c41853c187fe0202865c4550066100c0da90cb08da06e46db463793ce115404485ab029a146492d88010c6e152a9dbc45502ea350479188310f6a279c02a80890b56053428c87cf24b6152c00786371001437686e87a6a76b012c84850cb806611543d387ab0f523c8c3d1883321954ece2028080a75f1ea426287a51fbd4ea62239062a74f14740bc85a508a205246db87a70f5a1ea441487d9106615f40e4877324494e9602390a0a24f0af43149126a7372d8c1b28b5aa7232bc4573835916014dfe06e833901c541de0a49076987330e41fc518d800a002c8c6536f880a015a9aec7a722e14c7e035826104ce4c7a83bcf210d2a003c83b4d8382b2360a98fd0830161222e1468642907b222c41e84a0a62f014484853158ba6185a8e4d1c912a220e4434525388b23722910c033201138869ae883088b31164710427784ee13bc2ff822888b3488402390a108b211147b58ff304f2176c7318e77245b1884916445988b2393a910ce632442331a922c28b201148d6060816ea45b1aa4904522182aa1ab4444521782923632900c101141d3f462fb84431fe5116690080472142398c22c8e77080239b667b8e1288b3016420080371cc6116416692011dae011c8508e6d21e220d43d18077259e04144188821259a181c3048833098a0f5490386f3078607dc7e7816327361f9a736cfd11cd9480601b84012402398a7e8c40119ee3f42900ccc7100e444c3d4815501293f4601b84010d524a9c91c8833106220d426288210f46481c1ea92cd1fa24c7229dc53b239146c601b8401012e1ea4889516f892e47c285ec59509ba1662266c5b1099a25227e8d2cf0de618247e891d2a15f031c82c50858e56153a075c0eb108d40f62ed931e86970d2c0a250378b5e1ab4238501988063ada7e9c4bf263938ae0cf91769c43045c62242b38a3205341594d838e7a153a535c04508264afa4ffc3fd24a525ee209812e856b16bc238411792f627fc02f82b505720114209811692f701e47274117822e01f24b6c96d040625ea52bc2871c1127b653591b091cf3884715407980f227b4709908513fe42f44734a0b9e9e482a4f6c9ed22de39e24f6c079007e017c50583fd00fe099403e89ed13fd282e03c8a0b246a27fc172841514ad282e5058cf71cc5282e5058e7699ef40647a544c3807a130a53fc4210af901e603c8cc694fb114c2288cf6941701e48b68cc692af052c6584079a6de015c03c8e768387055c92241bf81e2))) (q (q (ReplayFast.packedGroup 6 0x4a7c3d3482f8c4211844175495a0561e9a0bdc41502f5524e2dd84828c73181431c54918a2616747f24d159e4a4a4a5f7c43f1a292f565e68bef17a9523e0eb80b0a91b00cc4cc4891912226b2a45c2c514a1522616292fca5c71684971548788164faa992c40727d524960198925012d485e4d68f1f1e611fce15484610fe524964928a12a2d3101491d504da71e1e9a7dbc8fb1d071dbc4794d6595d60d6457b4d5b8b1e0e8c07d875d0dbe136a5f6c405006e015422a863b08de44d42a2923b106208d41978f2317da02ac3f28d0d8716039c7db4cdb880a15125c6c0551a192e2e2d485ad1bb52e262c589ea8c3b2c9c594876316550f5e01d861d07ad2de65b787fb16ef1a8c3634b758e52288a48dc2f712360ef244bc76315850cc644b833096df0e4c17783bc86630cc43864b6d998638fc13e8e0e96d705446ad4b239646336a5a3c2d71d312d161428e3e807f00fc04e41c3838635925a1c40100ad151622a904c8a8702d4741453f968a15142a1853f16852d165c58b8d0a822d1a2a2c545168910ce219842d00611c6e1c9871a92df10f44b74b23a42e37722b9c57322d110d621584350cd52c7e202932496332c7c58c8b6f16d52c7e5bc8b6d0eda2dd258ecaa3154a1d8c5504b198ef21d9c5bb4aaf9bba16947594aa98896198a2b1c42b0866158a2b9c14716322c722a2cb890a8a2e322b8c4270b2915be58f8571155e15bc55445718ae215cc591548581620b0aa41c3950355091e1c9824719712dbe3b18b6ea6c701bc9b15481876232e2a3fc081198d51f608b8c8f00f234f2a3dcc9f02a633c26aec155029e3572a3cc1ef045151de566836715e151d60a7815b1b4d51ce9618cdca8e32a24547836915450dee1bd8af706ce2b5a1bdc37b06d62b1a8d2d1a519b92c7e5958b1f0aee2aaa4abd47112ae327aa38c14f02aa358aa37cd91029e3372a36c7390e6e3b025a4cb4928da1df43b28b6ea8db2dd43c18b6ca7570a3472851e9a756358c0a98df4a03337cc8f490191d5950fe4b18080a75705640a58da6a62b0f14943c64f0bf549a61cb8cb89107069c441813ca423020469e51e99be631828f2c03327552c662a285431631476e3a88be0a2df01a40585169963a2a6429f8a94963b2a8c58e85411651256619889588cef19dc9ba423f84460c3a11dc23f0475449e1fe916ea1d300dc22f8207012a1eac3d187a71e4647924fdc0831f7227eca1f41b5806606d2818c631086d19e60be851308aa16ac3da883310b602bc33c925a9ef71cd450d49ed93da4a9a7a3c03b206241722d9c5230b6519c633891fa9b7718a405982bd224e26cc528869f1e4e198a072c05d08b6039231bc45502ea1f3c055800f0f6a3c8c41886369b5b05f485b40f380be02cc03e807f27f603cc934423b847600c22e8c5d10061321e38f8758891b26ec204848d00de4c547cc4a83896e476a502c6bd20dd27061ff80569323023c7a3489b88221202443c5ab21d243c2370c5b10a461344251896b23d201b450241259f0e45a47c3812703d2321c1d8807d024a226a35dc55d0e91175e70982f39d32095c63b424184821cdc02390a11dae270412042e58dc21b7429a41f59b7638020b0c02f03ea1b8436e85d702c109ce0be81751b5909061208ed7008e42843a4424184822ce40238f1d05e62cd41728ac105e209ca172c2f3166a090459c8047087e027c85092111c260b943b58783167a2ca41cb91411ef62baa172c2f304820b9459c42f38482264459c42e5966a09ce3c28b0a8483011c21f8f1d214248449398aeb048251b456082f30901080e1018e12848348440238f1d21420b34429846328de2b0417982e505e213dc59a8adf16160904598867715062cbc8f092871f7e221c35d83ad1b763782120c34504821054139546fa4e62baca36ce131ef7080c5978a83a8360efa4c8c0471e3a0bd4585899108f61e1c5944991808e3c741748adf087e027c1798ac1046a428490882cd162a384ca368aeb0dda080c7c18b2f15060efc7bd8990a8db035c0688b1d15061bac7c1546b85323c72a34c17f1929519621f8a28a1a714bc884889d0342434a453c455114e4a528afc1db206629143d4915f28c9519e86090f72289519641991448b6b12cc2da54638a5e24ce49991769fab00cc7ea856aa8c318a4814545f8d3e1a6c1248618a22f131488b545d897e42e622f81572171515e94f87a7220941fe0b494569c8b011c12140c593a241fc0b280c51c89516e0a487970f4e4732a2cc05d2899515e08e93e90b7e3e240f1833528ab0e541db54538a5e25aaa28c6a52055513e21c8411241d440602c910096e310f45b8515fa2be1e9a258c4b12101508e9fa815123d93e3e2c985970a5a508a5f6c235059e3e3a5e7c337063d2ec61bc836917612ece1ad837506da2eca5e5cbcd17962fb45e7544da53643dc82e5225a0ba43dc9124f39806a095c79c535b84ae384a5e6c74f179942a638790a883cf01340f341e5896607929acc6b726b13e4635b935a9be73e446f952e981224ba23f1c1630fc5228e23088a2a86b17bca1a51f986821c42852c0c121493a2621d91f88c4705a474440ad88b602b22f0c5e10c4504ce04581328d1311743445113900e444a866c04d2199512e38f8436a89310445155447a4de1a342c8526b8b7a49aa894ca0322a5) (ReplayFast.packedGroup 6 0x27224cdc99b11ed080e0858a4b271e00bc00d83cf142a1bec0d6822b040526fe5008a4f079e28624cdd4e1137e266a3f8c7f129b1266e3c0810b06e2266a4dfc9bf06ea29d24dfd4e10efe0f2c1e4939b09e62834a788a430df23e841af89bea9e31dfc9c783cf09fa27d253ad4e109fa2354279938f118623641e788e50fe3194ca7847d38fa61fc24f4ca43079e28324e9ca7513d227943b389d2a9eb1bdca6f54f3875e3782a78c3cb078a53c29f6c02f00364fb411654f18df217eaa77c6f70e2e1d0a51bc01b005a036c07181df09f628daa76c42f1e5b0e4c796527582c605941dc927507224cd2a75c4250036027aa74c4250036028417a83baa9cf0e4c16154e5803600b406d84f501c518561e583c70c29523e76486b31d6d34969d58cbe840725a452582031355267e011948e92db2844506876b143107fe4b681ff0402267a53acd2514ea1dd451d4d258f021da451f480d9a4a203471c54e387560eb46e754d9a5de5362a70c77b11e5185634686149edf0c547b754df8e2e288aa6ec42f0f120cf45b786a2a9b7105c27f807aa9b30f2c1e2802f003619b437c8600a7db4bbc112538f878a393a759c17120a92e2e5c58eb30b5e3772536c42f085a0d049f683b894c34e3c4774a3794c228dc51d8777146529865308a650f0629b2530c77d0ef22982a03c9f113fa1df44fa539d823a03829cdd39b0ee61dfc53a539b94d21da4532538f91e61ddc47b537382fa41529b0c02f0036008c01688dea6bf14649c7532f8d624c8a119cf23104208ca986c05d1e8d4b9e00d90a1077544de212801b01413c3e129825b006e4a741e983d500ba115435b9137224644d4418883512fa0a9c79188210f464e7443a8f0f1a814a26358930ca47f34343f2825ca2bf0ffc22d808722be454a908c3c5078e406499751f5850a470e79289ac8a9b0a3439e809b1ea2153289dc6ff0bf540c6047852d20614316020816301390876107821d00612d769cd835906e22d72144c2891c2517f621485fca12b110425791c2a0eb1adc9ad9238a0b3024429493a889570474259816909553d6e2898f5a9f3f19e44d9869a9eb7167c7f24f598a5a48a2497c92f20b113be30c867909dd3c6e9088d329e1b431422183dc8ba30f2c2e847f38d560a143f982a900023d6a70dc485090613ac9b9434386864d8249dc55f1f3d1e2619e82f70ff50cce1998789127524262979406907f0e541c98a508943121c484883f0941356e1c982eb077919de11c867697d703a48fa455d8aba3eea301c55f0c0527ee02089fa977f0cf417883b6943b076450e4ba3867a0bc41da484d8df247e2265c6fb23f10c46188884d09952e7ea25913a816f41d405b4b778eb61b5c8fc46798d36092434f4675888617dc33343db88860f6a2eac5d50c320f2c01846738a26115404485ab0cf2460433a8673015e21842be4245863e48345f582450449129635b87350b521292518c5ad2511264e0b2935e92e710ec4c9496f9ee60aa423090948f671ecc8cd4817875205547ac480d8552394a2cac40d0b86049c406841501063da42ca8972901b170c20a81270106205c2e18415090a3c6c09380831c3603ec40686db0db225bc5bb8d1f14612dde2e18415090a049c04181250d82136c786923e9463136c476858f16ed25d64298cc692e72efc4ba480d81f6170c20a8485024e020c7dc8e1b12e606b4287848b12de347c518847f1ab6136c212843f024a065c020812f04d608ec5df86c7067a20343a182a119762e7c5d145958b861b8418d81e9072e205c2ca86db09164b9a2cac59509b5205e28388170a191b86213847e8da31b4437054d781021b0c1fe9290a9ab48a40618902a6c308f49b054d3807647da2b4c5270e3215a28b0c45522c1129625288da97b32f645ed877b1781534622885a311b747dc46d918aa99f47dc7928f3ea03b1afc8994bad862e0c4c0d74bab8c9a196c21b4b9f97562e843b18b9e97571dbc3b48baa97472ebc5d1877b175912ae4e78447095640742b450c5a18a5182a66c335067a08aa31ec4210c79412e28987352095002620280370011532e12b8035295153262259260a98f113c20190f0a077169c81d471388720f6236ac6ef0e26172436a5023a86a408c37154c588aa02ac87b9294a23b279c400911d0a95530e149928e9867144c61954c18b3a144c87a54bf8b6e3d12092c5b90249507e20983c50bfa3cf241bc59d0a2620da798c269283e020c068822490ef0a14798887711023c8c3d88f3f000247da9c4c7a9271152f613e890ea977059429489d1214a06ba92ec57d05461d3c34f427f84fe095c92e41b7880606da94ec05508aa00dc202929ca97303040b18047222d467620292b710424672a5bc52b086d52d620280551fba1edc8d6519180764642a59d3fb03553d0621e8f40a96301bc30983f8a95f104c44654ad94e611aaa55d1bf26ea4b328c8d02b232152a602a919b0f663cfa92ec6ab24b9529e14589aca94b06ac1d186a10ba71a7c2e986189b771b0c21e8f45057a44fc6dd4c33811230ca2adca87153e0b6c54845518ab61542a51c39713d552860269272a6c30e7c9b0549f990a49caa4ec52d0b2115662ac85c481fb04dc46940f781fa03da484c0e9021113260748487099224240845417892e505aa4dc4010101526620091faa92f)) (q (ReplayFast.packedGroup 6 0x8c01684e9072210bc35d92e7005245048e383b901c20cf403d84f1258a4842217c55f11c10e4627483ba805310bc2168425079600a41c8839510f24cd22afc8710e3a13a40e985850abe05bc21692750eda0d04479487183a60bac47d87171276236238ec4e903a63b5c2c2870129d23ea447d85d58ee223ba2c2c2eb11b113a627481d3028e0bac46c890d11de1dc449d871711f513a60e982eb11b224ec06b855f0e3a23247dd88cd06c2230a175c2eb03a60f2c017801b0792008c01685d50e2e13a42c288df10e223bc3c186e3117b1bdc47948718cde074c38b83cb07921a3437188e90dfe1bdc38188e511e623244be88711f8916160e985d51e4e22e42c288dd01da0e5c898856d0e2e0bac1e583c90dc61bdc4ac88f28bab074c47d88bd11de1dac2ea48bd83a60f2c1e288bd0dfe4a1a45ec497117a23849c782eb049a0f1400d8023078e0f9c23d94da8997132c9c748bd83a61db42eac4f511e50bae24b81d3117a0bac27488fb0baa23bc0e9876b12ba23ca2eac1d309d223ec17b895d11fe4e3c47983e70eda238423d86cc85d722f40e983cb078e0bac476895d29ba23cc48e88fb24b21db43ff899f11c10bae45e85d529da0bac19e81d3085e0f2c01183c722620ef487e87ff11cd0bae21783cb078e0bdc17588e691ff193c36348f7a6b23e4475145d5885e006c0148023005a0f1c33c85d50d3515de2bb8a3491cf23b434e48d5862e47ba458c23d1ec91fee21283c707fa12046f9436b8a4a0daa3f8c43112911e262009112868f021c1a34779806e4762375c6eb23a51c2e1e494b68e130e5c1db46fd88964aba37dc41315050cc623183308dcf0dd45d843278ee60c9a36fc03b07a918561a087fa88e716c423945e188761c2a281c047263113d637b91f889d30e5c5fc441988323cd2269c3ff1c0d02b601980ac899b096c7e444c98d524d1a1c4c6210bc10dae36f84cc8257104c0954347889e2912198c635285d0c9e3528bd0864b50b47b542f188a640da12fc0392489092e22e84d284070f0c9c641ff82b24cea0e9c8f703fe074c017801b004600b4479877911bd074e12584ff040623ec264825f03a6092c3c4847b078a006c01183c7068d092e125825f83fe2982125c1ff0992074c101938f085e0f2c1e3824b067a0bdc3c488ed1ab60ef45388a5d131e0e541c883250dce08e44a989c504be26fc38489af064e0e24281425f85ee0cf448d85f516f1092e0ff84c903a60bc445e88d50c2a0e5c9c7802f00461bec19f84e916de1fec12582cd063e03c447986e709ea0dac12f8f8b0661097e12f840111ba22e44a688d88df7185447986e70df608d41dd82cd1f0622c237dc6e707760b3417788ff131208dc7c1450389ea2462265c7f109fa0f9a0ffc1ff09e613241a081d304064e3c53683b9072e288c37c84fd137d0f9e47288d5079e23620ffc1ff03a613241a0820312aa25a20ffc4c903a6080c00d802d03fe0f9c18284cb162e140c4c344cb86821fec3c488d5072e0f1400d8023078e140c03d91f9082e1b5c360875a87cf13241a084cb0406042c4d741ff89920d041fe81ff09961fc426481d304064e3c217842d137e26bc37d83e716e9132e26481d312a907fe1fe84c90682074c3f88203271e07fc24b8955137d07fe26481d30406132c18283fd0fe20d049c7802f00360f1c36b86fb137e0e5c3fd87890eb60bd4360822b12be07fc47344cba3f213221b5c235046e26220efc17f1ac5074e264836b03be074a178c20311f5077e0ee84f3005a006c0ef80dc83a70dac10181d3072e0e4419289c50dfa0d944d741d383a60dac1a083b683a74e3c1e2801b00460f1c0e984cb226e53ac0b590a105e20764872807b122a105ca0344cb8406074c4b483b106d62ddc0e9836b085e10941e384cb05ce1a74482866306d60f1c0e9842f09960b9c34e8905005e0bc400d8b2d053d132e4b384ca92d329a43be8a3e92cf0dac08593ec922b1ce439b8c7908023b6a265c36b24e624540ec84cb13bd24560e9836b24e628da0e9c3b106d60d04101802f0036008c01687f105ea0bbc17b8229293e074c48a81cf12ce1854125831f01fe1384070496793060de44d74915803600b481641d386d61fc401782f505ee527c0e981d906d6006c01681e309f6038a264c99b11a10dae4cd88d111e61de4101802f0036008c01688df0ef224340a3842d005a075c09f88fb06d61324466490da6c2077445a44f787223f0a264c3971e21080e10188f70ec623ca1f3c33507220ee2192c42f085a0e445ba42038e9e272410184f709e6274c48684c913564e3c1e384e709fa140451389fd122a0f3c1928a4b25de24144b483e714b1243627989d689931d9410184f709e6274c9c783c7134a139c27e8501144227d448689e9064a4bbc482896714a60f9e03983e70991274e50a8765141913de27b87650ece28ca27bca650ee228ea101c01b005a13dc3f889d3040627f24e9c7f113921d3c3b389d313ca28b24e9c01b005a274c27bc50309ee27324e9c7671392274c4f884cb140d27c64e4874f13cb13cc4eb850109e6277e00d802d01c1274e3b3938f079e274c4f849d7885e10b400d802d0a021bf451187290722450406e49d3892e006c0168501139b042c07049c98e9e266c9c789e513a61d9427989df139a1fc427e89d7079e) (q (ReplayFast.packedGroup 6 0xea492f9265245e072c12a824f1a1a039c3e18108924337248ae88350f463cec72148478116438a312c6251001177e42385de81d703ac3c848479d321ac478145dfa61620d43d189211c1e310498588350f46113c1ff9157092e1de42ef81010a05177e1ff844f25d6177c98588350f4620c441091570de60f0c79d91590ef23a746c080e901161fec423492199a632dc79d8bfc923b104c022891c90931acc2d492fe855b1884354805d0112113c1e192a7116a44d4a60883310620ab41018f2310421454860884907d1247625b81211282020c7dc821901c1246e20981211f72265a10ec7190a69006e00d821c9233006c818491780362eaa2b4c01b0ad1245600d8b9e8aa3006c2a8491380363f2a488c01b25a903de00d80f68e37006c38d490d8036434a11dc01b047508fe00d823e920b006c4c849038036414a47fc01b27f123f600d93de8447006c111469780361a5a47dc01b24291c6600d871891e7006c89748ef80364332476c01b14a923a600d8f3c91cf006c70e48e58036251a106c01b041910de00d84368413006c1044031803600c2470c4130175237e1d188dd8b1a155a46cc6b72645234622788d104f238448cf890f22fa1a9424b859b207923460d1883326164514352859b2069233626286de919320b485a48c3852e199a45ec3ff00f11e2e4fb89a687a31e2c1e848b9851e431245ace21254d21f622a887c913f248415289128ebb0a542fb875c913b43dc95b48998e7216a492491b690fb22a487b928890eb006c4e1844b132204e482448718e4e0d52413c5130b3a152a401c72b155119f641193af104d0aae0448035089e100c1e1883310623c8c41082331ac24304966915924720aac33e82ad01da0964400908710e11f46044844f078620cc4188835098a3c8c41087a31ac24b3420c867d0fb9172e044803500b2113c20183c3106620c441a8f2310421e8c6b090c1259a456403b8239071603b412c880310121f4443a860b0b9620048c08519030921c64018519286515168918239080648e42a2832f247d21ae84180b6909303b40c287d11092131a432c44f08064bac8ab930b224648e42e386f3106a08dc3d187e7065e1de23fdc24b27011fbe975937722ad1f3e9cf92ea8f93094ca55479d84ae2ada3aed1e1092e112c4a7866b028e42122f3c037089e100c985923925d6455c8918831106a1bcc2e388210f46179c8ac877910d603a419787c88e3b113c201930b25d6455c8918831106a1bcc2e3823710421e8c2f39375263a1de443280e9122d1c3622894688e07056c50b46eb8e7a19044b88a1e8d77039c1c587ee8ce71b6c29a466d82ba4a3231cc17f08be054482a454796fe2e0c1e78b8088e305b4886808d0a5203c207cc7350d6603e424b86390c82106c210847114de151a31cc87d12a23d3c41c93d70a8d03e635991f123c20ff42ed9399136903c600d80c1008e227409f90a5035e2eb407880f9207e250c06d45d58ed21dbc59c45858c421aac4b7457780ba116c3e7800320ad06fe5d681bf035d157e87582f08abb2bc457c876d15e90c3e19b8219061d155e00d89eb28961d7227dc4031e7113e60a48fff1141139e27381490f39139e49c8d62899701ac89f82a30c720fea1fac439080e0fdca0683f4885f4d6c74f442d8816472a212d35b1d0102f696680bd13590fae07184f901b50f9e0ab9372879748940be867287931674a3343c7889e451487683ea878b3b947008d551e0a516477c4391806e336a11ec23d0d390cb674c86ab1e050bae60d8c79185a229c60441d39e1e48e2017c2a9005b00ec821402980ba0a147a3401b8052006c017802d11b2074c38094df1f6e0e42017c4f3099500b624b938f005a006c017850105d60f9a017c02d003600bc273832d05d6125c1c8938f11ca26fc1e7876f13f10cb600d81d307920f1c38b898085d70e4474181d30dfe10ba017c02d092e00a400d84cb0a1500b61c8801b09fa139427f802d06560cb4488402d83a600bc01686ff11c900b61c8802903a60f2c1e2802d0ede4a1c523402d83a6537c0168a4e805f074c01788f305d61094a6f42eb87221dbc47d402f91e61bcc1c880290036074c3868899113e3ebc7d2836d075a0dbc01789270aba25da017c02903a61bac5f585371f7623f2016c02903a60f2c98a40298052074c46888ef005a1e14a7a88f2805b00a446888ef0ee623ea00dc02900362342011c14f1ac5006e017801b004600b446f81d305d61e1c45e44258e0623221c8c02911a10bae01488d103a61dd421740298722157c19a83b70722074c2af83350e1223ec17588d901aa13ec01488b5084a006c04f842d07920f1c18d8395214a42f40f188b909b6155c2bb88dc8abf00a427d801b005a240a27dc3bb0723074c2c2870129be23ec1c8855f05ee0bd40e98585003600a4017802d0eda23cc27d866d24fe036a1c8c39111c1157e2af83910baa23822afc1d30b0a1c04217d4df11f50e4617588d9085e0e449c781d300461c04a6f84f1025e1fec500442f8052074c017801b05ea0bdc2c2855729ca24dc93f43918e9e0e443b5842e89d313cc7de442f85d6008c21784e912da13c409744e989ea074a217c01b00520bac016842f1422140406e442fa71e13cc27887fb13f10e469c782eb00462834278812f0ff627d2014c1d30036) (ReplayFast.packedGroup 6 0x3afc8b6887d1d31093e2b681f71b92100c02c875d0b56093c31387bf1a7d1d762b6875d03ee3afc356871c8ebb07dc6e48f030b56093c7654277807a09dc663844f0786372473585ab129a1d74968894f0d52188490c88331142460431a84631015253e6e48e6b129a1d74475d2d1089e3cbc75248a1a5a23cbc74f475d8c6a16ac1e18463129e1d74354862124a6486445088331c9a4604405c6c911d51d764058635089e118c05a875c929f18d423194c71066279c4a788a1241639324a7d4c7106a1e8c41888211066131431a85ab03ee394c49cc463127202d24a6cf751ced252601b931a899300dc201844f247208dc3f744a79eea3c0213bc03d198e372423182770c6a129c22284c9129202d44a6494988c6494c405c117188d1326253844504ee18d40fb8dc908c6202c2d594c7106620c441a84c510421e8c26480b5114224e2264c44f07863b2c26489611b21202e78188a11d7d129e13b86351b92118c2538949129a253c43180a7089e3cbc4058c52929f52bc63b494d889e0f0c7658ebf18c213248518d909293218c7c888691066279c4228949129a16ac7f985db0c7b1cf431e879c929b3e447818e990c423fcc2ed82832411252643184630c6a129c75f84630c6a129c22783c312c21d742648f2f1af91d767978e84894f218c05a4277929237242538277096a3dd4a578c80896b3dd476444a7889611147644277811e393c13b94c71066279c73b85ab1ff63fac3ae427780923c0414a8ffb0bee09dc2538feb096a276c80284369293372423194370ada07dc4a685ab129125362318c771e061c7492986b11d31252623194370ada07dc622824fa28a20d43d18831104220cc26283ff006e03e438e920707aa126c1274947811e12bc220908127fa18bc8448c929287111c47e810d210124e61668730926f33746468c00807b00f46634927816a355238ec0370e3a48e22a2c87d07fe33dc01b8544924300d49e8403d9dae00f2450d2530169227e358825724bd22363b48b3690eb0a4c88648739c9e210e6468c44907b320c6468eca825700d402c8403089e0f1c8a28833106220d409584c510421e8c98d920722b201dc2f288729013301c6468d3c89631d04258436b86d640ba084d02f086d03e602c8403089e00dc8a283c7106620c42628821240e0f541f486f320e500f60848cc71b9203e47358e77007a20f440484450f86507c73848099b9220246bb483d9cee372473580f91016113c797480b9a52045c721403d9cee39ac6e48e13007a393a404c5ab114e449c450909726991efe45394c502e21efa401c44f07fe4e2a07cce6b1c2603e4622403da78a00f207ccdc9298e20cc2628e772576393c2d58f6b04f203e23f1c3cd278a0efc20b8b108f87439c84b920a8f7f364c8858ec68f3b1cf44ea473187fe016401b9101259a01dc53383d48a8b017495386a9106244d479185452181074e01b86b703a51b5600b90da821304249d28cc682ef051c24b83fd02ed00f61ff915d007a4b92313cd3d21f253246c845df914e532460c44198e3209520b9c44b0526409a095c03707fe113c4198831106a131441087a3240e0f548ac92cf0bca210a084c1090256331c0b9844b1fb2393a0b9cdc91c2605cc0468e6b08321444a3044198b56113c9e684b707fa1f8c87891e91066279c2ef41739d023afc0b98c6084ab3d0c21b41778e56221a095c109089e37240bb825519f633546788cdd0d6216ac022841324b60f6c419849713ce4d340958c9e84ab37247358e431cf250447278413111a34a20bbce1302ee300466a817319e105de709844f078639ac2d5817718a63a947408403298e00d441988312202279c4108101259a456430384b70a0605646c28519108e4d342a586270de2121c41e41779c2631140b9d4c70f7e13ea084cdc9021205cc6638e13007a18a41ff844b02ee39ac2d5915d1066279c26283d50bb60954554417787fe1a949858833106220ec4f38f230fb610642d5844b011a18a439c81768833112c74c85af0832352c02e944d11423bf44818da68833270c43a8171149a369a12ac72b011a05de0ac854b0a2210da0b9c10907fe0f34231817319aa384c6008271082e1e720b9c1730cde0ffc1e68dc908c6384c20b81771d32314c2d5915d00b205644198831106a0f1c4f384c510421e8c1ea83d3083201dc2f284990a961cc45ad41779c26112c33783ff04aa16ac8ae8833106a279c26287a307aa0f4c79d8177180e056448285110bbf1ce42a5425584e20ffc2eb8ab6846b140c1c3833924f904260848173807a384a084c1091b92384c7358e79198e0ffc8ae8833098a0f4c24c849707aa04842818e4322ba20ec3ed8839131620cc40585ab089e0f0c43e86b123d208d40b98d0a846b433c126925e82ef457441888211e460ffc02e944d298a35842b5889f237105ce1d4922f24be4994423817702e6095411a91c510121b52084c109006e00f4617410987fe18d46e485df0b5645744198831106a131441087a307aa0f4c2ed849b02121f0c4908c530d4a125c8ae883b0fb620cc4f385ab089e0f0c3588c0302b20ea40e581010a06307428c88470a96187c40147c3849e30c43588c36849f0ffc02c9101259a01dc08285c7046e4dd435887e6821337242ef8e131242457441d87db1072262c62985ab02b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf601e8e78856b16ac0ab92fe807b00f472740f38d660ad201ec731007a384c07987e31c8503ce7218e13208a1eb47a7852109f6011420985fd1b921bec209804501e51bee6aa8d4b07b616ac0ab84970a924d342888d0b012251822fec41314d641b46aa45219c2600e422784630c6a236c31b859b07fa13ec2fe85211b9216ac6a5805f096e1bec7cb92231dee453ca0a45218a4213ee27d8e128fff1ae496947d182a221223dfc44f080600cc31b403d9c261efc01e87d11d021f8e0db88728fa300f470987bf00ba323413887e30fa2314c75184030ffe3a7c401c0ef11f91ffea2694191b911f8e3df8c8d1c2600f4227912d0f5220cc3f18c5308061acc23747e39c261f4664684fb836e311201ece130f7e00fc1f1803d126e335466e84fb006a41d425792a10f3e33e44a18c9f1e4646d467a47bf9cd61efc72147cf82b649e23dfc7311c261d7613e80390d7216a48b04731807e331a37ec2d520051bbe0198403089e48dc434932310620b3c8ca46778b5211b2101c2031b9118de14288d884ef09dc6a6462787fe393a2fcc5130b3a492491345e7a57e34a22a1c5431a6915166948e7921c239c22a0c5ab1b9114865358d2888cf0b548cd433388ce352a156cfbf1f1644620f2d35b1b0900fe76b803e823316d407cc1e512564e5201fc09307c6011c01f83fd01f2059c156811913f60272156c3fd08c60f8c9e6901883a7124c219403f81260f8c07c803f1efa111472741778c521afc815403f9cd600fc231817703a64f74694403f88c605dc0e993dd00e2024c1f180f902ce4fdc08c803f08520ab4709943113f60ccc2cd8d9903d605c41ca90c10f6e3c8c41288310ad64c2c30286a511ee1a7416187ff00c62822199c46328ce14840b886c911ee366454084f109fa039c58d833316650ab69fb84290232059c15685410b364b1a2a0c11928ce05c480081e0855b150475182ad2576200c75294511029150643e8a5f1e1216a4290c44f08c611b441886cf2055074e0bb809307c6112c9fb80f882ef024c1f180f902ee17e423183e31e02074ca1887e283a705dc2fc8f0118ee06cc1e68463016a15140e98d4a840b4dc410243c98216142a0bbc1670bf2118c1e683e3082e011c0bb94310fc62a4c0a98db30182057c0c68d671aaa3c140b883c882ef06cc2fc83cd08c602d42a08d55180e34cc35b81770a4115060b381b30bf2118c1e683e3082e113c1e18089188a00dc31386c911ee2d9c985923b22464bac8ab853d046e12642a090f507121f442f346279c8619bc0d986b90a4117e61f1809327c603e22f3c037106620c42e584c51e4620842f3920707aa35842b5849b0ced17a6918851a8a43113c23788311042456489188350f4600dc967923901d2096c3e7451f8a5a10da233c11718810ab60d982ac8407166c612417781260f8c07c8167008e118c3548467014e057c05a809d04f248b48e486ef0e7a1aa4891860708064a9c419846302ee39f40458921040617a428f85211009119e20192a7106a1e8c41984c500b2024c1f180f902ce06cc02383c30a8a22d415684671a0628bc697446788064a9c41988450c421aa423345458806113c95388311042456441a87a31066131435485451a6234e401b83d307aa4b3c91c86f323a603a412d887a8a8b100c95388311e463dcc2a28e7c85f3030445691aa849f0e8c86a40f9807a093c663844f1b92012473585ab0c4e17e414780f91f9e051c431842905f243c41fe8f3085f309a4418883b1e461f6c6b082a305f20e9c0e581011c0a00840308063195208944d992690d4503e67358dc901f2189c02e8637188a35dc20190f3289a05c48858e708c4f39ac6e485f90c4e19d608b8d288c4f4b4416685ab0cde07dc2278463203243c44198831106a131441087a3188a1cc472745f99b9239ac07c844f1e5e390a253c0b51a510f162fc8ff283a7392c71f81d3188105de68380b51b1903e66e484a701f2113c0bb8e7681f3372407c84a70b56029c2318f751d920ffc1e29467114e05c48858db2896b14b4318843682ef18a482385f701763fec0bb86fc81f303e4694417389364e1207ccdc901f216ac22781731cee11143148905052a411c05d8ffb0cea14440a383fd092e1a94a5641739b9203e42318173286e12d20b9cdc90b5619bc0fb844f08c640648788833106220d426288210f46189c0b98ec912723202313cf7508c602d476440f981f211140468f010c52411c2fb8ffb0dfa0bae38c893a81f33c04225829527a607dc63b8ebf0b5e03e213bc0b51d81093e01e8277049e0bac66345df869a1b8a175cdc905d639ac2d588eb0d52486441989e7108a18f4a0b8d8285d734a4044805d1cd616ac31b82eb243220cc41882031e4614448608171221235da175c5ab00ba3b2c3ae8db507fe519ca26817111563c1a127c03d04ee331c6e4824f094e0bac7848d5528224b4475142eb889e411c2fb80bb1ff6051c1fe8497110e1cac7f586fc849f118c1278f751d920ffc1e2424f9b92093c31385df1e123b241758d5507fe50444538ea3117236ca2efcdc9208e1d742ef916d0f7e34f4a088e808f7f45b482383ff1a52504445381631b09177e6e48463180e40642ef475d9d96355c1ff88a702c636d2175c5ab1812318ca3383ff02e2442c1754627849e352c7808f0318ee) (ReplayFast.packedGroup 6 0x1e4201844f1b6e1ea4419867680f30ccc031c731089e0ffc01d807900c609dc31b833102b634c213bc06300f21cc423182ab02b609da155c731007a07dc15583470d4a0f2c1ed8d3102aa053c6e48d81202a20b413c804513590f6e398803d03ee0a042fe42ab82b61cc2031c0790e62018c9e340798e620ffc22780790e62454c031803d03ee07f41558c7683fb07f4178c06318890aae15582f0879701641ff87310bb61b7c40f87b10f4a26b45a389b8868f0164398803b07fe021c01e81f7089e0f0c237915725e6448c41886f30992171c410871d0ff6475a199c06318c10bc62fe804485571cc48a987ab0f460d1c1ff803d03ee01644dc82d7008907f61ff873122a61e9c3d488330f5620643d1903303b6021c8ce4063807a2474398806303fa270472741fd83fa247401e41fd9c9e018c398844f07fe00ec31b8e4282ef113c1ff80798c6a118c01d80b50c6e3c6a031ce7702ee1cc401e803f089e07f413480631936147c6e4807907fe11640aa905b1b2205d48ad82f080c700f403c83fd01760ffc0fe829104d205dc398803f0786116475f805d02423e1c7cb86d51b92008403180611952079c2bb83cb26820c7c2f78d911d8a06848d5892d0bbd01e601e88e103fa01e472741fd866600f41558c9b08c60f8c4718333007a0aac64d81771d021cc4227803b03fa053c0aa8dc90d5a46841f44333866600f41558c9b007e0f6c1ff905b28dd0f6e0bb803d0556326c2698e4e866705dc15581fd007a326c72742ab8666189c15583db0e6215260ad8e4a87b71cc41ed817709a71cc4227803b05024cba155c1771c9e1cc48af834722a61ac43d48e991a6620cc8ae92b700be372487e8e9e80f301e439841fd8e621ab41a34177807a247439881fd022e05dc9e08ec882ef00f447084d302ee3b2c45e873082ef00f4134803f02ee147c155895682ef00f439881150a921cc445e81768a93045c68b451f8966429a269c73109a6457c72744d3807e116608b947d07fe34f20bbc03d022a372435f829108b205dc75f445984d2010c1f183fd1f2e0084031806119524d0411289b3056e0bec93486a082ef4a540bb883083fb07f473b833391c200f2158d41d1ec907f672782b103fa390a158c2b108c60ccc1ff8731007a111c46884591a663a9404792bd120a18a46e483bb0aa215541d6815524ad116639886b9050238421f4d2d71ad50ac672782b10e62457c0fe83db82b63a620fec731007600f40fb81fc85630ac46e48e791a524af401e4333924e3b22158ce4f0e62201c73542ad925e1b8a155c629088e097e0488529086d08ce63d8753293907f635c85e681cb1d4c07241f98a324e820c2c62d0a3d04ae13c911c824f0ac43e981848233111c2599099023104962ed86de81d71264312403d807a1cc2022c3ff089e1e9c3d588210f4620648fd8a13259e3db436f8237065e171c37987e6807b384c01e804507fe020401d8087089e118c1e18127100e11640928059236219f43c4812b07d21ea426285a51eda1b7c7ef85e503fa03ac3cf41279b92049402283ff007a0204a0c8e6b138238cc738859d09a5049601e804507fe01e46224045808a384a083c403089e1ea441985af08d903ce12e82ad0fc90116143825f007a393c08380f30c1e049462280450072025c3d48833089e43c41fe81570f5a3d3c09383db092e28c2093c5cb1ced049612f8e6a81e700f40838039024a025c3d48833089e43c41fe93f101e61fbc25b812681e700e404b87a91066113c0794127822e01141ed8d54824b113c19984030df5041e6e48039007a113c7358233024a041c6228403055619da083cdc9020e1f3c7384107807237247358125010e113c1e1859d0fc64fd4622840300b2440495b8831106a20843d19159137203a4260825903f2041c3c887930f89049620981251ce2049c3e48094824f113c3e48126846700f47358dc9059a19d411985491889172e01c85ca8a9300e404b844f082604943e48e71024f104c7c381270a911f260a3891a8a931ea441992270a26167420987ad1e9e1e9c41494910a921d9424b8579128212fc977850a8ceb00e404b803d1cd6372422786750f921f8e3d48833256e0ff420187e30fdf41b464047e38f5220cc35992268f931f2420185a911f11f3e7198d288f93301c7198c7c8d771eb47a787ce8467100c11945cb8b521acc8b043ed87da1a72155c2ab0b95097e01e94191b92097c307887284bf506401e825f1c9e1aec14384031b9200e422786fb8b5e23e235dc44108c62024929883d120a149c292909b1925097e01e94191c9e372401c8463191a12bc12f8d551902494c784804f128e3c142d293a7220248046d9425fa832372489687a91066393c439840304be4a6c73c8d29128e39c2119c05d0072113c04b932323ca407c3d3823304b209447918d610d7643020dbc3c3036d00f601e8e428ce316fc587403d807e00f466345fda35e1ea441987ab0f461e9c41083ff233e1e54379844f007618dc3e48a12807b00f470945e787fe113c98588311e4620846b0856b054a1fba01ec44f007a0ffc01d852184fa1ae499144fb8c52230a01ec03d1c8506de3ee88210ce100f672787311c2606dc01e884304fa113c01c932f07fa1ac482287a71e4622a40db8c450a4213ec6e44521a58239aa27dc0450bcd)) (q (ReplayFast.packedGroup 6 0x111c48285250a4e00d499186a509f6176c84d85cb04ae3a0227dc44709f5189614384510b46243a305c1270156023c47e842f0c15183e84d90948c17023c47e85f99d3e411413e87af13161ae41d582e28157491c0559059258626b43d38f231a5246d46bb40aba48e39c49d980aa8b971f8480f438b91fa0094314844721aa1a743a9861109620ab2128c8fd004e009431484470cc61d0439f9401055902ae96189ad0f4e3c8c2e5845500aa02ac0b88472824f384c0938e6a8267491c9d94127824e150c6224127824e16742288cc7026611b412885f90c1641ac1c5460b9a6641143d488330ffd17e601c8405238223e441a827d1fba34ca128d3b320d6393a0dac4512206055c9d3911f0f4e52441fe929f0e5634f46858443020e198a093c5a90266150c0da8cc708da0944138866f024e182c2e582590eba3a7a093c1b3079a10142fc840508aa52f409345f99e36354412b85b9157109466638133036a0944305854308da0964138842f0bf1182e69e838b8eba3a02128c2511baa346c13e8ff084a310141e6888f0be21ae478d41b58b5211b40998cc7036a09442028e4f04b239c2128c1b3059a19bc04085cb024f00e422a805523be46dc4198831106a1ea479187a327ea02ac79b919b01ce0e2c1288126836b11b46638133036a101430582a30b96115452087b50f5244146e4460b88da331c01c8133036a1014305906b0d7e34f47628de100aa055c82a817102ea0f1c6c841b59a5237240da91b68c1711542e5cd3d04b23542099ccc708da04cc30585430072491c289859d08a2314c822827d0f4e172c47c460b88da331c923913f0546390c12b86b91eb904ce2a18c4508da331c92381331ce118062c783fa826722540b8806b23064f647218d7704ae054428c81328bfb12fc2bc45f98b8a2ae224cc181002109664dd84090026007478641fb8e7217e20c1c05507cd06060bf859d21f5004620283c1006a0154044859d256e43ec41988350302060c26287a3240e0f548cd849904b209440fd80108be34e248b845e7a96602c22f2c3fd256d177e4ff92b68b9720a44ff45518fae1f543e68f232309103e20783f68a8711b428fc0652881145684683fa89b314bc2b888ad2299086e10d8535091e4d8a269ceed252e3bca264c19109b1131e6c28e9f0977054424fd1ed22a9124e0ad92fe8913347c236c0a11cb111662ce851314e6489a227c45108aa351a1ffc2bb07620bfa1f4c01d11f908ee11d826e87b7198438c89a88797199441690ee878f14bc86a88ad25310d1e2d3907883bf05f40ef4333a9461a7a198c5ad0e5a152a178c2f11ead05ce0ed8207206605cc7ea432f89720c2c07042f18e3231ea12ac4b504a90aae1d785ad039109769fa91031ac5080e97d8202843714d40b084930061080e17285350db618020fec0c3018214d20e0c091018200c20dcd42b0d3906de55481778e3219cc3a341078122427421b40f3875a0eac6e840e9809a038491a8204817b1ce456040a1807a398a022c04518e1018e2258047014101169ad8e92807f0c644d982c8807b00f401f873105e2113c20180bd00c636dc019804508da06e46e48177036d02f601f873105e2041c0198403007a113c0db81771b9202f40e0922111f2355c2d285f11e0d02f601e803f0e620bc408387bf036e05dc6e4803300b2100c0fb844f0cde07044d6901f017a23e43d387ab046e169441087a322b201d419780e901e50706398828d020d06de0db8e6a820f00fc398803d038205dc6e48155007a00fc0e081771b920bc439881071b6d05de0b481768383070478081b78e62056c0fe82f10d7206da0fec73105e2056c44441c1807e3f4401e41778976324c4e38cf280f3054460c403f807e393a031c73100b2100c01e81f7089e1e9c3d587a91e461e8c4198d61137211bc16a80ac808b1cc44d68403007a07dc2279342807f1cc41788403007a07dc01f87bf00f21cc401f89c102ed00fe17884030e6200fc05380810e6200fc8af814705e200cc201844f008a20cc3c4820322890116178803f008a1cc43d481fd197a46ba022c731006600f40fb86ef10c900fe17884030e6200f40fb844f03820b3401f87a110461e2450992cf22b247ec197823701d2097201fc2f103820b340228731006600f40fb886500c600fc3d491af03fa4f040aa814f1b92204c5c841fd85e2100c39884c50dbe176c7b686f30f5246bc13c86a500b2018c29b8087007a07dc22783c3088e20b4333910f0c3e166c40083c70912086c838849e83830bc40fe81c105e2018c29b834704ef1ae43568e4683fb100c398803d03ee113c3d088230f12284c967915923f603a4197823703fa097612e87c70fd507f62278731080620cc23787a1142600f40fb82d70bf9070639884630f5246bc0e082810a85070617884030e62131436f85db0f5246bc13c80630a6e111c3148fed068d018e0318e6a80f307040568bed1199018e398806303fa056c20187311b6e22240db86fd040d018e03c8ebf0e6207f403182cd02b606de398803300b2100c043803d03ee113c6db88890f4e1eac3d488210f4620cc8ac91fb137201d495b8237065e03a412e87e51f7e3e2c26386d30a2a06dc30541fd866601e603c8e6a808b1cc401e81f7008a454a03cc73102b607f2031c0630e6215240318ebf0e62) (ReplayFast.packedGroup 6 0x384127849709e220dc11a8aaf0b4a076c656424f8436002402680e1092e13c411a8b8b0b52076c677423595ce2b341bc836116522894578421b95962b941bc8361162a2894577421781820134148816b01c6036c1f584e307ee0084036920d0449080e86a839705f507ee9d6822283e71afc15d90d5072e0bfa0f2c6bf03260aec1274193a5ee417c1fb416b8182024418683092036429485a905f04461992004ce6301423964709854300123112055c4df07f500260558009011a112c83185250a4e05ac1fe84051f62393a0b5c0ab001200d40b5819304ae18a4974808d11fa34a46bb870d1ce1064e0f2862925d2023447e8d331b0a3a7c0bf8193276a3a020c9c5a321f505ae055808d0896418c004854303ca09c4292852702d60ff42028fb1084a07ea0b5c0ab0012150c0f2827102d6390c12b827b156105ae055808d0012150c0f2827111fa09e4721825703e62784a1e816b032602cc47d8ac30b7e043c35c8ab903d62af43b3876d0682195c5c741f39ce237242d283ad0d72268a0f2c08d0896418c47e86290d7e0a4c80e88790c2250a20dbc72706a100260048e1283030154a264009801211b2096ca6f104d02f645690c306a1028e03580a28013150c0048c4481474fac27283fa8023065c3ab85968013060412c80ab0012018c32b83d90022028c055808d0896418c2a18511001206dc13886a5006a393c202923b017a352a004c0ab011a112c83180110c520f6405181810a5612d4288854309a209c49b181b90c221b8c25c81f3036e00242ed8aa90dee04b42dc811d0a1106de9ad85d703ca10940a98d33080a2262004c2790012393a0c0d06b014600441ec854303021a9410185d703ca054c0db4203806a393c202923b1a510606051801107b202ac2a18047011a112c831862904e2080c5548719043601bc0dc83f103f64d6c2eb81e5085e10940c08d3283f72adc0b0c4051c9d028e83580a30a860f64055808d0896418c13893e3077605849a989190a564e0c30986110d1e21ac371830b02461c3c1a4416181564f8c023808d089600440b041b78bae07ec217416180d602cc44a85e702c2244a051c0ab27c600441ec808d0896418c2a18629014624640db81f38cce241c99641b784e204b49ad8e42825b09e41dd812d0bb60024a718ab4825b2aa43a386f7157a2ad43c28abe8147023422590630c52006610181b68023006405580111ed6194c7e64011803202ac046844b20c60f642a180a31c9e14bc0968011020f011c0b1928e8023101413886a5006a195c00882f303e5004600882570179028e055808d0896418c10b806b0a4214cc29781fd008e40fc219908d187100660558019070e08d4055808d0896418c00c85db07b2094408381470a86406c2e6838b0cba028a1c5c44b011a418c297862904e204b4334827907d206e421293632962139426f853f1c9508d60558019070e085e055806b011a112c831901b243646a426f84ed0a0500661288019020d07ce91d8d4a803318a40558aa9028e0234225801920c5041e31480ab011a112c831852f025a0f64288854303e6199c99685db0dfe1cac80d85cd0d3a0a8c10b810707160fa4a5a827b1a61085e035921b2352137c11a41f38156023422590630a5e0f642a18279042e07cc2ed812d1c9e0fa6004935b0022175a0f9c217015618a4046844b20c60f6455481f307d2406a008cd3300223a7a0f9c6110bb207cc0dc42178156023422590630c52148410b865d003300641f4c7010469006680d86110bb2006404f42178156023422590630a42057c13c86290a5e0f642a18aa90bb6085c1f48ebf0a5e057c2ed83e909f6406c1c3c7070e0a0e1a290c139112913ee035921b2352137c27284250a7d0fa601a840500124d6c217931b1ba90f66055808d0c521afc225829320c64cb438c894487a316ac61441078c52041c80d85cd0d3a0a8c69e845500aa3cdc3da89e71d8a209c75f438b880a1cac1e8849704690df680d906286972b14563835915910bc622182f10cc5094620484430c52024408390290cc60f741ec80130e020fe4308901a815702ac73141ff8e7207fc1d6817106960df2055c0ab1c25049e0be8155068d02ae2a180a1015631a42a180ab1802049c82c80ab0a8613ec1f48251071512f61fe84bc871700e4629827d07150946047825107fa049c2238629243621e49f584fb052e172c33443e98a86094409380ab07d113ee1288039024e41640558543248e13ec89c838a89f7150c1f4c3fd18fa0fa49904251824e02ac2a184fb04a2148463e88fd050e0a5c45f452180724164143838b812e14843d3425189f600e409380ab0a861afc0408251227231f482c80970f4e41ac1c54521980e478c60c438b980a478c60842518c5223f42918251071600944db8c3b0be617b4156873f26f913ee09380ab0a86023c92388fd18fa114401c852118a502ae663846d024e150c05584fb0bf24164138860b07fa101430793a9003a22ec1fb82571f361a04740460f8c4e183c8da87b50f52411425e8e808c1f1494293860f1b21189e29285270c1e34f2312c0552041182e1438451006a168c47c45f9824e02ac2a18271100610bc2fc44fb811e049c22386290156182c27d83fd24364fac20289050a4a149c2e590172136393a2e5c68f227d13ee2288625050e))) (q (q (ReplayFast.packedGroup 6 0x419c064816f0122002407780c1009a3d8c07480f301ff24fc834917e81e70024064816f01de030402680911ec603fc16190d50c5206e407480f311aa06bc3a985890b1e080c10483f10a1903ce004816f026e03bc048813920c618a48148147044e19841dd84970692064c18f83fd0336035407993ce81ff18a400480c902de030402680911ec603a409c9029026e03bca1a806b1c5645fc4ee800901d2125c0b780c10122051c25480ff04120cf433282110ab206ec08880d4837703cc5648ae306c22bb2088c23508d207b459b40ff87760d22064c51f019103b6a3a947a81ab03540ed8ec5106e3afa06accf5106e33c2067ce9919aa3a042638d328193033c3148217001203fc184830d01de50d406a81110186032437181e101da4fbc331411181fe18a4067821701de035408881bb043304740f041bb8636091c15d41118c520024184830d0376006c21581110cc506ee0048309061a18a43328111823a03b60f08fa90489035607780cf129618a410b82c9001203fc18694350142035406080c3019227dc3718a77150a1d5434f83931522156c0dd8dd481ab22540fb8635022a27dc4598a9b150e2a14088801b07e20fcc5498a9701da17ac54a80d514ee01cc622411193ee2a7c3c582d71b9236140ba8d32819f002407f862901de07940678f4d0612417c026820b04d6084c0888667085602fc4898fe083cb18a4a1a84431ff60bc433184ad042221b434f40cf819e002407f830901de04740f280bf063e4d8ca5883b709ca07aa0f2c0ef01fe002418480cf0c5204740b5905f009a037424b8219006222cc0f28230843300241848219023a009c0f7820f07960b0c33290d51e4e1c240f54231809a08a40e0827928de467ca3d42198c52002410c80bf063e0afc309869c8433023c0268f6312fe0f2a0b5c8d5043209d2067c00901fe0c24077943503ee18d4337816b017e0304067831f13ee2a54118861315364ddc54e416b86120ed482f804d060e009c10783cb0cca05ac3c5835313ee2a3c190c35b15210c1e0e0803113ee22ca179d39705770e5c86a4245a72e1a7a11fc8a5045503fe07f831306320024077851f0419085e1d1839f0d3d0836026827520d208ac01593bf042e036a07fc009009a03fc116802b03de083207fc0ff0012013408e919701be007c015822b177e07ac11ec4dd09e20fda10ccf15047908463808faa81ff00241088ba30432019413580bf09aa044407a80fe8433002402680ef03ee18d410c89f72516030406d8f631f01086654f8a8d15362a4437a8321060e1ff442f8f0b153a184c49f878515410846004804d045600ac0f78386841b01341c340ef81de398a101c665127626520f9c5db1fce331a09fcce50b3e339a08ad01b027d03be31486bf00120a440f981150bea03bc026820d0196035c108821901a20c24101905f047e10cc93890230e2e042c33c831f1fc213540e88508841b00240f986bf05220ffc00480ef009a07cc14883d9041a0ecc0e781d920be3f8415b8244841b002414886bf07b20454181820d021a49c20b0c4a9245103be004804d022a07cc0b082110522086410183d90612417c077803083cb417c1fe9262836b009c112416180121afc148804d02c20aec86a875529a9058602683d901b60faca58810e822b07cc0da86bf00120a447f7866508562fa408a804d267207941ec8f6302c20c7a0f2c2bb032e50e20b0c10f099104ce0b08c44822b1afc004829103e60ffc08a800905224ce40268fef085607cc1ec905f1ec623bc18f810f1fc21afc08781470522413c0e881cf03ca0c0c1fe820b23aa125c11a85a30b5233bc0ed8ebc822b00241489339009a06d435f866517d23fbc215924705e604cc1ec811507963d8c51a91b303ca081427885a328ed04ce35f82bb1342435208ac009209e0a4499c804d036a3fbc21581f3022a491c1ec83cb1ec646cc0f2820509e22a6463a85a31c9e04cc67a42f3809a41f41bc42518d360fbc2cc41f3836a002492381f3069e05bc4fb86bf05220bcc1ec83d100120a4435f81f307b2220c07a821904a10f66026801f005602fc906822506120c7c15b8d4e87a322cc1e5820d06120c0c19f919685e7002402681f3036a05bc35f82911fde4ce4215905f07a23d8c01883cb063e0bcc07a43d1817e402a1e5c04d1ec60f2a0f9c009052207ca1e5c31f20be135483380fe86f301348cb914b01c6085e27183eb07ed06d60da818d001206d41bc80910d7e01340608f63042e07ec00486bf012206d41bc80c1009a3d8c10b820d0522089401083ca849f093c5ca86e7176a0d845dc43cb818214bc18182fd238e03846bc83a789e2128a1c5c091018201347b1816b070f419c06d421781820a4499c821686f31afc15d81a1078d085e8f383ca836b085c0da4327979a2f545e583270eee2f4a185c3f10a1d0836133905f04190bee7f0831e842f1afc0048291286a03040ae821705f60aec0c585f505f2435217dc8c90cc906d60048ff70369080e35f82bb0405093e1d38bb3172906d60da8009009a1afc14881f305f6002414881f318fa171411a83d10b4a309a0dac009012201340608f63248e18a435f8291209e50d40f98217028e06d412782fb8612417c0e082f3841609467a98302836b101466e8ebf1bc23b1401981b4849f0024026821b20ce) (ReplayFast.packedGroup 6 0x417c06e90630952406c29a875504050826061800901ea083c085804d03820734346820381da2c720f2cac1112e2afa0e6c3fb09ca0fe20dcc36906ea2eda0c8c8d3032e06440a1831f0dc6135c9b1413f8746155a09dc4d70a560fec346859881eb147c07a41158b4616a467782811d2d03d606980ef001203d409d894b20d204540ec91bd22fe0024077813b1296030c11380d301ea04541cb86e50cae06e42688010822b03bc09d80091296030c069804d01ea08ac113865902ba009c8318871022904ee06980f502ba03bc00480c3069e04ec09f8f71023a07a408a914b047a26520a1c52d26f904fe09d80d301ea002402680ef0186089c11590690cb2195c015802703de418c08791bd027e1b941db834102864c240dcc22704f2187483581b90b4616a477e41438d1a2e241fd413f83d213cc1a482fa8277034c07a815d0012030c07781d1039e073409d88d5027e06c40a1893f09a24d8a0a1c04d0286452c1168995004e0794104865505d507963468600828718a432c8657041216343cc91d0827f03d406981cd039e074400480c301de01ac7b280b30d1e1a4449f813f0156265209fc657041104ee0e681cf03a200240268227045641a48de86590cae009c83188dd22fe082207ac0ef0012013406980f5129608fa07ac0f501de002402680d3027608ac7b882188277013401581ef25b103d6061800901de03d44a5839b072a089c08ac657022103d600480f501de013406980c3243a08b411586590cae3dc408a81ad023a12e406f4115801203d40798115036223c4831858d0b06082208ac06b227e1a3c1a183fb01be13740f540f3809a02440608f630a35034e28f80c3001203bca1a80d3061a0c24079801d00de09d4654865920be418c80d887102de04fc1cf811481e7034c004830d01de50d40798143022a05bc06580d7203646ac1a69022822b0eec08a813a828703bc079894b0186034c004830d286a18a41d1839b073e04fc0b793d501ae02448e886550e52408a09fc3bb027e27dc5488a8715160eb41698dd4827f030480d814281e7030c0698009061203bc026943501e604fc0b780cb01a202447b182fa827f0eec09f928d027727dc54883ad1b9103ce0858009061203bc02680f302de032c06b80d101223d8c97b831f0a12066c2e240f380120c2407983bb286a04ec1a781a713ee02fc5488a8f1166006c1ad878a82770c2418683bb009a0244060901b1ec642d40a1831f115a066c2e2820881e744fc059868f25f1034e07780c3001250d4079894b0276007c00e914b00de19640699062827703bc079894b001201341dd94350c5204ec0f2816f012203047b18f81127e03a410185c503ce0be48d58a25041307b49764203874e136447441e5877604fc94689f715222a341ac8a8e827f0d441a786d7022b030408a413b81de03cc46a894b0012013406183bb0c5204ec0d781a7012203044748f630caa3e0447380fd022104ee077894b001244fc059868f06864fac1fd84df01d103ce004804d01de030c1dd82270456196432b802b004e07bc83180f3027e05bc09d8110827f0c4c106800881e7418c004943501a7419c0f39197203605ba061c51f0185033e2d18ec4819303241b091ba81932b841b68aec8187032431480ef001250d40618313042e0b04069830d0196035c0688ffb01e605bc179810b027e256c19383db105a06ec067825124ed033e1d580ce83772c1c584876b161904fe3148009061a1d547d48663084e408a079c21723560d3405e40d381de030c314821712960c4c00480c9009a41a4115802b01e60bcc9ce80d3047a07a2079c0ef018618a410b894b019205bc0049435009a08ac01382f1044e09e409f869f07260e648bb80f2827f22b41cb875701e706e42e2939101ab16bc99940c3801203bc06486290186035418683090196417c0798fa901ff19e4a42869e81e7198c332842b00350356314800901de01340dd80c901e605741a781e5023a030c07f80cd112a0b0c86a80d50ea624ec331842712d6077408840d5892e0d3c0a3813f026603520ddc31503de05ac115413380da3f8206ac31f1ed2089c13c81b90266035209fc1dd037502ae03580ab27d503fe004804d019203cc0ae834f01de18a408e80c301c246f44ca801f004a05ac19e83151ed2521486a81110cc223fc89840c3801203bc064862901860c2406b80d101fe05bc0e8813f217e4bdc941858f0cf104fe0598ff481ff0024184905f01ae032c186804d012204e47b1801b13ba199416190230e2e4352061c0f3023a03bc00480c3027e13849b180fe827f030c07980c9039e05741a780ef0c5204fc0ca82030cf20b0c34f42038ea624ec088413f8192030c066800901de079407981cf03a205741a781470c52080c46a816b036224d40358209042238f411a813f05020d2a108c49704220ff406a4211972608d410d846915e60d84574420380120134a1a822b069207bc4bf82c30952435410881108187002407780c901e60574026862901c246f405f80c302d60c541a28203058606c48d390d48407073c0e891790406463c2844203869e18a434d81bba26204420dccce909a63ada088d3cf1aca0d7c1b88ae081e7002406480ef01e622540b780c1009a02447b182c321aa0f1c45689eb266903ce00480c902de030402680911ec6)) (q (ReplayFast.packedGroup 6 0x8ae5958b270ed62c92112c5170661088e20289488443024c273421f82ba49d20fac453265d035637681f4802f005c06a421b888e12c2108c08d087e239434888df14a1083e2238878841301347eb420384b212320fec6e9099907ee2e684ee83eb04143f441f38502205a0f6c5b71c350776044882e83b3024448641b583ea37820d8c44f1da2117c6a14193922606c20b5c15b02a6325a0b0c15b1fc9050e36c86dd0e8d03de5d38b9b0ed22e92077ce3b0502330206ac49100350026004846c803703dc26d4015821647e412740098036005422384b10036005447e800901aa009482c94350c520ab40a188d308e5035600d801511fa009400494350e821cfc15640158012006c00a80ef0776111c31486bf05223fbc79685f50772099c06a40ef802a006c82c8447001250d431480ef10f2369445b88cf075a34446b1817f1b8d03be004801b286a03bc4e7830d003641640778871022103be82c93a911ea233c1b8835f118e232c0858f1312b5005600d80150e82188a00ac009286a005206ad435066a273c07793a8802b273c9d480150955034e06a80d3259237c208ac1151a76377c0ba8d8e822b077c68981791a0903fe10b87570b3103be02681b481db14ac7ac40e38fea07b4a0187871675034e2d3859f1bdd030e08581ad044d009e5998b370ec62cd200ec7830ee22cea00dc0091eea147c077801d01a60eec7b8801b109a193c3288653001218a406186e503220764013830901ae0edc9cb83970d46038c185822281c722fc72188bb059e2312013c009009a0894070802702c2418c3938721043615741b0836915d5030e7b880c309ee0deca3840c383ae030a069c01b003a193c069810b11e20074085801b001250d42fa8651041e193c329906310e2082410180e316160d6c57b40e386d20dd457640d3801250d400d85f5003a1944107864f0ca618a4127819310e247447ce88ce8187013407183eb232e52c47c0822500423e8a00ec0ef003a034c3148f2d143a03fc00d8009009a05ac06180ed044a009c0fe40c38012007407f862901de034c0b581911e5a006c899842b03f6002400e80ff0c5203bc069804d02d606447968a1d028e006c2fb80e1092e0584108816f018607740a193db043604540f98e4884372b5c5628365158d08460ae83ba8323032c0eb4177960e2bcc1af8b3481a703fc00e86290012006c2fa943501a6064432d820f018605dc46588cf06b622fa0bbc0090c5250d400d85f50cb6083c48b841902ed064606b80cb01a200241848629003644cc215822320be0b241f883f30791034e07f80090c52006c2fa943501a6196c10780c30321034e07f801d0c52093c069815d0185034e07f824f226610ac99680ef0012013400e862902de030409b889501a507f6004804d0c5217d4a1a865b122e106438c81fd02c2038207fc01d0c52002400d85f501de50d410f82210cbe1974107816f018608440e78f2d112a086c831825501fe3cb47b182c30665086e46588c706ca23d207fc01f03fa1c8407f4219960e223459a41d7802e4d5200ec0ef0012075c00e80ed8c523cb418483b6803b002400d801d01da08645f4821b04560dcc1b38aec84572b1c1ae8ac884372a3c1908a888433006c004801d01da18a4061837b151e2a441af8aa283af00740778009009a18a40eb816b044a00ac01093bf07d63e8c8cb416b92960cf40b541d78012006c00e80ed0c52030c1b140ed8bea50d480d90a5071500760049435003617d4314865f041e03bc1088f6f01da418c12a801d066601aca7340ed81da22ca00ec009003617d410891f901de3dbc10f865d286a18a432f820f0186007483182550666528c1c9948503ae03b45a442118c520024a1a801b0bea197c10780c30cba087c088401d877627dc00e420f81220df2106cb5316a21db45a7420395921dec56b41bb8376080c3c287731675082e16c836d15d1080e599876f166d064e56492b315ad0646064834a827752c40c940f596ca2d8c3b18b6081a73d8c0a288ad017a1a7c1a682c2818722b4861834e80f72f6403d8bdf0f0a2f1203dc77f0efa1ddc5e1401d96ba2d545ac835f16ad006e069811d018603d4085800901de006c32b865513521c5c38c8027190a147c7b8895a803703d4085800906120c34069804d01de50d4314813b0196035c0ae807b003a006c33593030a1206441db93ef20450646a1e81e903224a0c1d181ea8037002402680f50276032c03d801d01ae034c08583090c52006c82f930504160e5c101420ba60a07a41d1820386161a8a00dc10b003622bc47a407b80ca01ec1058213086a00c200ec0d30b72034c09d80ef03ba002407a80d702ba030c085830903ee18d4101801d00de09d4654865920be418c0f58871041219bc348868d0eaa14d4247820d165e2cc456f86e904724dd2106c77b0e5e1ccc39c8b0315fa2c1457f85c72701082657a8b3906be2c22101c10b039a1a340f5d2ed0baa5014584413b8a3e03bc06180d3001203d418481eb0276080a0f5c1e328aa07aa09dc309061a0134a1a818d0276007c00e806f01ba09d4654865920c612d47a4413ba86a18a40c881e1027613dc0a186e28407002407a830901de080c104806f04ea32a2104c1cd0c2609d411e90128407002406180f502160c24186804d286a1964104801f003a) (q (ReplayFast.packedGroup 6 0x8cc18383dd1bfe08ac95b84031ac50f7602a8405114e4a54a2684031b610c1e02a809f080a0c1c6e4944d114e53246ba4307860e015420283dd114e4a54a268daf080720cca5c883487e3011c95843dd860e10146fe92b707ba20c2119c09f046a39ac1f483f1080a08cca6483ff9b92229c6bb423384663804885817121e50fc620283071c064edc87994431b690fa619893e31ced0cc619894311c250cc622a8037080a178c35992ea860f11540448037080a0f0435483f1254d08d604f840508c608d40048cc726de020415e83e9060e0ffc2018419220a0cc47824419880a118c004808126de100c15e8dfd0662103e6fb9152880700f46e48ee108a2441a1ffc463046a027c0048cc7007a4dbc7728463013e08d466383e9080a00240408307057a4dbc01b8a3902e2067c0e1825d20661eb43d487d91e9e20cc6e585ab0be207243bf931287d34dbc1f44235813e331c73582351cf10fe635682511b8d0fde0ad9152846b114c01b86ad04690fce04f840528fd0fc6975915710664d145f688450a750fae9b78cc687d3118c0048f0087bf11247be43d9808e26c204fc09f1c9d0d761ae8eaa813f027c1ec43dd9e46372c95a8e7287b339ac66b83208303323c67a818119610616223808f0a46061421b85b109a21fc21e3c5b124990e1e18e936486f3472c1fe8e2f099505de352846302ee33d21a8c1df252508f60ae811d0cda078c0f084f721fe037c009823c82a705640a98d6285e7102449142cb88120f72115c89d2369027e04f8e4283a31ea43e690bb2205027e04f8c44819b0b2c488409f9c9e027c06641978b3a0bca07fc3510e4a08aa04fc32103a203fc3548453013e10246ac85db1b9216ac92d883313ce211431e409f8d52012c222866f013e051c204819723e2125c22c8e70846738044538db283a307446638033078d065e20489bb09a216e47cc801300de3d7c30b83dd0dba109c4b58591032e1d6a0e8c32120d639da07fcffd1ced033672780ff070e0de406681d11c0644149548f070f5220cc3d38829046503362048cfb27d601ac047844500964b448f8809f211a03321bcc379070f03fc92383208663167422887a70f5220a441985e5066107460e88e78846711442ce85130bbd074618381d125a2331a0e8c463060e08cc52d90e12292491c00480a7011e14dc6638f6b1f0a09e40a381d1039e0f442a2859d1cb2100c22285570e7a2f141c3877317c10f4622287190c061d2c8f0430794b606248709247060e00cc01e8edf1b3a11443e84307807a491c23183ea81ff393c07f8e788467118c0b0c0091ced03fe11980ff00660c1c01e846300120f44782859d0a2605821e8c10f1dc90c1e1838e710b3a144c1014307807a043c72c423387a2331a101c28d060d043e20494b10b7213447cc80110c22043c119927681ff0f441f883d907d203fc22a803d07be060c88383fd040641b477442039e12110c10143df807a338c8358cfc81ff118c00485ab00aa115401e83f30066060c0ab910720aa4bfc1fe817102ea1a94772800929620fbc782908f0a5e013c25b9177125a13447cc842901fe0f7c2cc861120ce3e8437c850a87e7118c0048cf887e30f446948cc71b9200cc22a815710910fbe0048db287d7002477243e99c060f6e23180091c01080e78482031e0d0f662318d57001235521e8d44506410f2e03584d509a2179a1e4cead26023b12005c513001508a6923913f263e4e0c2ff8f6104510f1e354904087731aaca0582a911021fe471840cd819a00c21dac7370e723a6a1b8c45106e10e9e0048ee6873f0a141eb439b850a016c04b438f9e4a42da141c283197a33221c5c6cf00121b32095c12b0f690e1e37589710842492423543858e922f6a1bec5a323150dee1548e6e86f300f47734375a1623a3202dc7af00b61e9a1b9c5190a26366a1b8c4551aa50db60ad814f1b190da686e809880cb01942074365806a32521b1c40518490d8695c89e280b7262c4428f2300b50d7e6ae809886bb34dc1ac8d8a86b7357465342f18a3a05fc1784359a3c61e9c8cc4353806e45a20d7cdf9214a4d9c0d7434f924a0b5616a802c8697143c1a5850c85d70f041758f72869b0f041758dac8697122c00d434788be060a19ac15d03c5060e0198182866700f46604331a39627cc51c4329a14a17a2096c12d22490c8601e8e58863709c4558430b84e22af2183c15b24561c0a006c14b00190bee0be933c85f3144c82640178056005a179d36b1bf508de0b180c1222d016e14286ab0c420aa423088770fe63cfc45188a9216e0ca43428237243e016c1c787c085e342dc175c7bd03b905de0bb82468587055416142d988c2424a160c03705810b0e01d855e8583101497542bfa0a2280c8e642bb82fa0d1a156c7a922e109de64387590e4210da135c00919950946035875108a2168c41882510d1220a41518605147215fc1fd4267824e05548944259829e36da12ac0091ce9094603586ad0b4611743a8883910621a2444288290c0a32441fd84210bf9091e0048e78848b0a044b291ae847f2f741c28bc082ef1d443568009166e1d841c2890102ed08e668a89ac823316fc08c41618e72058211ac5a9092508c60ad87391eb508b613b8e6281871bdc061410d821a10da115c1b7069e024421b401d84560074599876d166d) (ReplayFast.packedGroup 6 0xf423183a681174f8c0bb40638336018c00293e11a51018e002806302ee022c13c910c811710140a940638116059c051827901d6018c0c240a381d600149f0827900c63222045c19b025a001435884530582176c099904702ce028c9f1806b011e09e408388ef03e207bc20286b1006e114c8ab82c1237e20c40358463001242b40454133800a059c051827b1c1d04b605180eb1985028e0bb81cd208e051c00286b108a60b042ed804902ce10149f1844b006e455c24b806b011e09e408388ef03e201ac0f78463001242b4015881d237e20ec3ed88330d62114c0478279059a0f040f085ab075248bc1ee81cb02e235d40808a39025a04cc9ab871b037217fc05141e18782358c6e3859d07b907360028167080a46fc0bb93e30896114c35882c10bb620cc13c8047020e4a3c0a38279078209ec6dc8d690b560f720b3c19b000a4f8469481670337118c123418588c609aa0bbc0eb198d022e1e08dc51ae639a4988808a82cf101400280eb198e054e35884531eea44fc9ad82a3130903ae00280eb007a118c0048e5d007a0b3401b840503ea024c07740eb800a118c00480eb02a6066a075c005050205dc075800508c600240c286b9163e11440b3417782a60012075c00508c600240bb80eb0337066c69681a3806e101422a81a323460d4c41882cf22d5068e16882d70f6629020cdc405135a00dc3d38f230f561e8c0cd93a308ce4f9a0cdc4630012355a075d3e11a4e10148df88330f5236dc3588453058200dc8ab81f504fa021c22986f3078214f40754177800a00dc20284630012066c0a9828102ee3c1a0cdc463000a0b3403580091eed05de22888f90b3a3c0a0b3c46304a9054e01b8405050207d20a0c153184e052c60a409d808e02340b19261013a109c078408b8de620a4229808b0d2a092c2e48176800b0014721411b8442454a055c15b21d100160028ed70155034e10d902e815702ac002809f08c6046c004816701a6050440885af238220cc3d481a306650506069816708c600240a082c30b5e066c8e088330f52068e0aa915283371144783414181a6059c2318009028233ea0bbd3810af50506231800914fa16bc8e0817704a233d2069c16708c6002420283cd01a63724663803d082e050477185a30ce1050620284630012204422386ad08de2c7c41982790f52068c8a9873f02820d541b38aee832f0ae48a340d388c600240698e0302ce034c20283f92221034e069941882cf111c2318009011e148c21b821b06d5046e04f83eb1ced034e259806b264e4ca40b4811b062a0812055cd2907e6001443a805501560fcc002809f080a034ca268f05221a0a3c11940d387e600141ef8dc8815700141ab83f2800b001411a93a51ced001601e80050156491c72c40ab813e08d400280d302ce39ac04680ab00923f3c147819702c600f472e806b112a0f2c2f383fb0bfe244a0cbc037080a0f0422988b50d524a9c1608833106a176c4f387a3204a058c058803d1ac6179c2d580fb06f20dcc3ce40ab813e08d400280d302ce10147368197033601ac987806b008e058c060937f03824234055419b807a37247718e250bc6088a0cbc03d011a011c72e806b112a179c07d85151225059e0698235000a027c0b38961033601241478197007a08a4773419b880a066c6bd84050336384c7a5881b1e9e07e42d58dcc83370f0445a8cf71ad1059e0028235013e10140b3828f1cde065e01b840508a61aa495382c1106a176c3d19339204a43220b3ce6d1cdd034e11a9431013e08d40028e3301a600dc20283d904f24f1497889ed1e0d034e202815f078239a46d3808b0a3a4d1473740059a5239ac0028235013e065c02a84630012101402380d302ce07344539295289a066c6d741cd808e01542028dfd04564adc6b1819b906608dc41a416788c6101414983db114e0fba069c047006e118c00484052862059c06983d3092e066c08e80dd01be007c05f87490ae6166c0e690fb0c2605c4a4081e08337101401b80d307a6125c01e8e2309323b842dc87490ae5065e04f8e6b046a1014198819b07fe058c1499121084e37e40b8819721f5066e709819b1b910a4e22a8037080a442c0b891cf1a8204043da90d70a0508ce709819b88aa10142f18f4b171a205440c8f23106a1832069c455006e101440c84c5106a4ef41b140059cd608d404f82330336355c1b880050526112c01b840508c6011c9f194c92986051c1f48833098a0f5406985db060e34021f4d2b721e23462002c37108060fa46958037080a0f0445a86a9254e455c41989e7000a34249058d62800b1014953883b0fb620d43d18833098a125c41886210782058c1f88503224200148c68101084e421c29c853d1bf2427c68c43e9880a0fa48788833106220d426287a31a5610141e088b519ee18846908cff210e00141f84403880a50c47368d2a8337066c6ab4307878247041ee88328337066c149844b060e011ca6494c3028e114c01b84050782346c2d590f1106613141ea85db1a160f764f3851921a2211a0cdc3cd07ba176c691828f26723554023803d011a10141e088b51a92342c88580c1033606849a443dd88a600dc20283dd25d50fa668e8cf71a1d0c1e202830687bb1aa46aa430787824f8c1ec9431031a09e469584c3116a33fa119ce6b046a027c202805507d2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c0a21ac489026509562448254871f00dc02a80770f421ea414089ac843b461c2189426842f02441ee8916837f087421b40bd8c52002421e8091086e14cc1c781ff0182058c05e81be815f117c0ff8f23105202bc2be82a30e9e43520dfd33f042e06fa219c091251605bc48f4283859a0a0a217d3c51d890fc66208c4318762fd44c983f0884b0bec662414d82ea0534159885105551066555847b1559101627c82288807052410d4283853a0a0c5644209a18207e2072c63101c902e605c820887ff00cc82b4367860e00ec1b343fb875e001a1fcced702a50fce0a6815705ad08860ba822087e3516c60643ef8126055c59143eb82aa0a341f4c73713190f7e0be8368872708a4a2d81ca819b0bf4181839301990f762988533245220b21edc2a91c810d561aa830687a302341e8406380e2018a078c16301e100e601c93fe85070b3414143d9886250a21e4c31519410cc61989132875714c424a4017804a005a1d4cdbb00110e9e7a08008872b0cc44824391940a00221c7c33112050df65b8800886f33ca400441ff8d7a00220acc15903fd03c604880f086e71884665432982ba0ca21b8c28d13590dbe38c874286d70a14165436782660e6c169436382e227440ef425b83be096a1aac2d3010a094a1a9d35b29510ce60e6808505950cce146809a866310f400442dd875209ec16e422182fa0882022c17d02ea3272002c00500890c8e00283228643001499b431b800a3bea188c00519d90c2e0028cea860f00145fd42f3800a32aa16bc00519310b4e0028c7285a3001471642cf800a3b52165c0051cc90b0e0028ef48583001474a42b5800a3a3a153c00519c90a4e0028eee84d70014775425b800a37c212ac00518dd094e0028c5a84a3001475c4249800a3a9a123c0051d6909160028dda846f001475d4235800a3bc2119c0051d2108ae0028dee845300146b84223800a368a110c0051b41086e0028d9e8417001460941f9800a365a0fbc0051afd07d60028c3e83c7001471e41e1800a397a0e6c0051c91072e0028e60837b001473141b9800a370a0d1c0051ccd066e0028ed0832700146324185800a3b4a0c0c0051d9d05de0028e8682a700146364133800a3132096c0051c51043e0028e0c81fb001471340fb800a3362073c00519a103560028ce8819f0eac66640bb8b72459204fc3a10ae100f6264831e800b0c8428f8c45000a00f406a8ead000a027c07380bb01fa00cc14280d50d6e34f48b080cf000a027c05d80fd13c61e9c79180e701aa34f48bd8171006611cc08740e78176001404f80fd0066035407394d11d89039e07d80bb000a027c07e803301aa039c087c4a51d7d03ee00280d51d9603f40198005013e02ec14280d502ee4022073d13f27061a641e340d58642039c002809f017618d40a98e6b01f603f405d8005013e278c3d4883301aa1adc913810e81f7118c002809f017618d435b80fb025a001404f80bb0d6e03f4142803313c64c8c3d787a908362544419863f08ca176c0998051059504b625e812c826702ec002809f0d6e4d6c70987df1eb904b605d8005013e03f401992a9094a534477e40fd81ce331a06ac13300a2424406a80fd01ce001404f80bb1b92060441987a913c6331a07ec0d51b9203f40738005013e02ec35b8cf1050a00cc991845125523bf207ec0e7000a027c05d86b712f220cc3d49105198d035609981f701ce001404f80bb0d6e18d423180d501ce03f40198cc681fb34a47358dc908aa039c002809f01761adc15a8cc681f70b3436482c7025903561fe82cd00d6225489f91cb27d64fec12480fb25ee495415182cd01fa2af45e78f81127e0cf45748a8116662c1c06a836f041648cc65840fd80e62a0419f8339160e2ba41b78b4d01fa2a7a099c0e7000a027c05d86350265043e0878e708303001404f80bb0d6e11bc4bc84551a95039e190944501cd05de0358005013e00f405d83c908a61adc128837c817702ec19041678a5e10da05dc0bb20d6059a05dc0bb1901059e05d80051875054e98b8132817702ec73b412d82a62b7205dc005013e0b34096846300120b1c073840901764d6c1388ab302a734a41548e78825b04b473b4133859a32ec14d935b063504b6002809f059a039c231800905e5039e0028e4e80c70b349ad830a800b31140318005025a059c0a98ed70266118c16680b5080a06040998037080a4a741ea805508aa33e435b913506a60e4423782a705a620e4418882b1e4635040b880e70b6207f44ec8dc90e9e06f43c64153800a018c0b3812d02ee015435c8153244a39c20bbc037080a4a741ea805508aa118c166803d0ada1ae41a9839108de094c12d8839106220ac79191ad1a820a9c073831103fa06140bb8dc90f1e39520c2c03d08c6396c0bbc4d107162c820b3c005025a1ae40d9815387221154202846f10623c8c6a080e700aa46b41a9825b04a638d2099c1a31fe104b60318463000a0b34253402b8b7e05a47c484b3023a5064026893101ba078c507802b072a064a075c3a90489028e8e68175071d022e294809102ca030402690a51ec64dfc507934b063d018e62281771dae018c00281770116028c225803d080a114c35891bf058220cc2ed80eb208e0a540a38e55025a041c6b7412d878215041ee40eb9b9210148df8839131600f444f8e0a8147) (ReplayFast.packedGroup 6 0x30cc30f8468833737ac76f8ed905f63a2a0b7c03b08b6017408a8df722a61e9c1f681599e023c141f38e00822b0a3408a91af07da1e9a08ac03b021f00a46e4805d08b60f9c73840299d323bf40148df4820f1a0c006818520b6043a030c00d014e01840838ead00c204540ac85c3090610a424283fd014e003408393ab18c252544d641598672003208ac00d00c2165419c4107810a02041fe929123d501860068061020e04540ac816f03061e9c1f68eac8307392c6df9105187505be0308107022a0564756800d012634944c983ed0f4e0d7a0acc00d014e060a08ac10700c205ec0e64107801a029c0408963014e00340308107010205ec8f5828d030a00ec190809b0f5a1f643d7880f021e06e40f080c10a5e0562087c03b0372415c114410781020ff42d884b308de406402081211dba042c7dc80e080c3003408a8061020e00340878de11d8a0174006905d0f6a1ea461d91051c95041e053943e80c304540068093008204840838415218e4eec5f1812f1f7209b4030902d056e0a7c0b7821f05fd041e1908107048a09441248247051a0f7a083c321020e029c01d808123d60a3404d81b10f5a37240cd8a0b030106c601d805d039606e41f381e0822b003405381b103b211bc4c9811503f20d7475741f9812643043da87a91a4a0d7a0ecc0a72032041c0408245048e094c0aa83631f8d06c60498c0b20b6088419181b104a20924146836883630884053803b010247ac19987a71e4643046e4819b28b607e20c1c41720320204a478b128297024c59183ef16d5046e01d91f7023505066f18ec71d82060c631410f9bb23aac754834718b1041e053845b0361039628684b912164d3c1a28a4880ef05a425985e08033170c0b493e9096610ec311830d0ac615a43a2400d801a25d40de400d9c9e0034252800d003201dc0de85b706ae39dc1dd874901ca39ac43f8dc881cb0ed471f8dd50e920eec1d68586817b02f40de40dd887e076205ed465188902769e2825a80ef0064658807719f101ee2db845480ef0eec1d6829d05062e6456440198032011612081bc8033003402280d5003232c436093f30d8233841f6884f020e33c200cc00d01aa011400c8cb119f201ec03b8ce080f714bc2db892d0816027203bc5b70d8202f429780c1006e015407283ed043a1e7c40a810100ee3d2c1ea83d319e2093470985db092e46f42d6804d103a037408589a9043e01ea05ec52f0b6e24b41fe840119c2027626890d91f3216448548611182d011600680d50d821fb200cc00d01aa1b040bd8c00801b029c0068045017a3b5c7ba8629001210f4046843703fe0062022c00d001210f40ff809d014e05040d48b731962002421e81ff0c52011445b843707b218140874141813a0034004843d03fe18a4048843716e60f643028cb1021f33d422f92b50f6e2094a4c8ce0801b372404e800d1ce24ad43dc87d91aee052c15d400d813a331c00680a708e239c40be92b50f6a1ee43ec810f1e0216849178ea2821f0504735400d8482043c0e5824105964ad43da89e70482003490581e0821f0904053847103964ad43da82cb02820782006d2b50f6a09040238037096605b48868279051e043c2f1800d045105064f3920a820f327c1598cf8813b027400481ff04ca2fbc60f80091dae029c05e81ff17de05046218629001210f4046843705ca18a4004843d086e14440ff83d9075a02bc205846a817b011c08382950179099604e8c011946002420a92c503fe302c05383bb075a09940d4804513ee05bc59f4265801207fc314843d082a4b141d68c0b077610cc21b83d90a220e442cd8121008203042998273028e02bc67787390a96215440783f104f20dfc18280e1097224ec132901a87e307fc1d38907066102be1c8859b02fa02bc4de42738a66030481f901b0e8e09962e68662813b06f413282410776029c04e81a91b920eb41398aa684cb0fc41328bf51946332467a8cf1084a05f422f920b109e3c8c41492e3097e01948608cce84cb06f460086c1082a04849528083025e10a4132826d04d2018418f82b71e5a0a7c17f423b866e08ea1f8ced7014e129c4c981a90b7a10ec1f886830d4a118c5ff8bf308fe077c2d3841888c7029c0d485bd09661054020812123ba042c07083bb0daa257497784a91966118c6b18caf02fe1cdc5c244a9808a0eb42a343f1894e14dc3608c0b07e22fca253ced701a91296236800887bb0a441ee44998d060022092d191205609e440a8125074d11b62db837c88d7517c30c83190aad0fb623683ed086211aa24acebd256a3772249c4011dc9115620584d108a912463608484843b10043bc821d0f3d123628c907a88df1b0404083fd2405119e2338e8888db16dc8c383fd07d911ae1fe902a879f412c1e78fc088d3117c0be85a10a26497486f446787fa16ca1f6c5b7083a109c21483ec88cb16546fa43ed80ba116c7918821218235840b882a307d9118e2ca8ca484b70efc002827115750886110825a88b33a7c6ea945b1b0911567cc86e1288d0ca621f82618b8647f2066c0c102ba02443618291009a0f74194923104c20332229c6dd0e2e517a228c14328bd00fe7cf803f0aad0b260ff86290d360b24898444fa70e21c421b444988b60f0c04487dd0c3e40aa221c6db2325108639e828d066626343d684211e9e)) (q (ReplayFast.packedGroup 6 0x4da418b80f318620754050c4971e56037ca50850e8117003401d801b002e029c004808b00aa028401580ad05860b041498639044608f40b8818b030e08e4079827d05a102b60e5800d0116028400d80a70056005c05680b900aa00ec31c8228817309ac15a8361043502b611e81710316061c14689ad04721ebc3d3823312a23c8c07986b51a8204b420d90b28143003400483390035022e004801b002e003404980a7011610d412a848905a600aca6981530f4e212c105823d0316061c079809c8117347c1aa401b802e006c045807b0399022e00680a10036005c04580b9015a102c8ff8379018a3b1c22f8140818b003400d808b002e028405c80ad23fe102c1bc80ef018a377c7d38e7e818b003400d808b002e028405c80ad23fe102c1bc80c501df39f424a91f51d8102e61298c491842102c8ff837918ba3e9c631408b80363b1400680b9002e006c04580ad08160316a2b8de08173022c00d8017001a02b436085051c9502b6122824702fa117c095408b801a028400d801704a6308462f840b0d8205f42828c5d02ae16847f490b9253e1f5442781c9038e01b67fc832b0de2128200dc0a1002e0034036840b00f6006c8ff8379011602b4782808b28ae372a056c05500763bfc22f8158811731e46168c7f292e045200dc06d002e003404580ad1b92102c8ff80b922e21e9c7d3801a817301545a28f471df902b603680170142022c8ff8c1f002e102c0068c4122e21e9c94f8fa718a1022e6e4801700da102c053800d08de022c05694571ce102b677e817d051a08e2045c00d00da1b041e080a1011645c43d381b118f9022e006806d014e11bc0508c7680db058400680a1014e005c036808b07fa02049b6804d015a031408d81e10f4e078c790828503ea08a48f281010372024c0ab81db092e02e45ce40c589a212cc2d883c708e61d5c93d81a70a1202fc4e6408b80da0034045803b03c209743d68f4f04520acc0dc40ad872606e2045c1b9001a01b400b86d1072501b600680a1014e005c045806d07fa02040f081e31f4e06e2036c009001a024c05380170142022c22694b1015a14bc26894131f32128c349801300da16640d0892d018223b418f9067065d02b60dc800d014e005c050808b03c245c43d3929f0395022e00484b3015a0ff4040808b013902b60b28529214a274425994b1018a04ec83383c7234e0cec9f240a18a3e005a014c1ff1d91006e6ea929f1d3d005e7278e590036028400b800d0052063405381ff0d8200642ca866f015a3a8c07c8f01190203bc6d940ad831a1a94006866f00760764016828523ee10043d787ad18ee306403c89511e9e1cd428c81f88053029c0ff86c100321654337802901f206cc7808f0501563202014c5950d4a00ec0ec802d050a47dc20087af0f5a31f463b89511e9e0f3a00bc01b01421b0400686a50cde005c0148467015a043a07cc401190102b607c802d10ce37546298e99055a02b207cc4011856314c7d38c7680530034360803b03fe1a943378107033600a407c802d08023e9c61541078d8207fc35289930b7a10ec23f83fd020e00ec70090571b65044e6c38dd728b63a82083c66f005a116200bc01b0142003400b8107021f07fc73b4107801a07fc36080a7020e390c7358fa71b91041e2db84150966416c81c8edd1f661bdc3cd899c802f005c0ff86c100ba116c01d810f02b1005e20a8121008212cc2de8edd24d6042c00b80e081df40340a88172805b116c01d83c101120a148fb919f0f2a00b43d386f30bba0a9441091b90ad6121c10a838910de26643ee871510b102be50781132975018607683a68037393c09280af00c218a4004843d001a024c083811d0b863d141c883fd003601dc08c804d01de46bc8cf87ab092e206436f85db0cc6114c0a189a90e8e517c07086f7004a14242c5843682333a2c63486251c25006e0308009020e170c08e8125001a18a4053801b07220ff40498ed902d205ac08c8ede82d3002421e862901224b6c01f855708a2198a08cc009087a18a48a990330f5a176c7a786630e56286a00dc5c3023a05a49f484b30c4624c44b9810b041e0464292850903e2013400d410780c20024236812500c20034057849906f20ff40bd81071dbd05ee6118de7015637a2083c3c1020e05f422f8c67025705547e3412580c2003409283fd06f104963148124815f0184004843d082a10749628c0b0b2a00340bd812b1cf63aa46ec8eab02ae0ebc28980ae825700242ca8dc9001a0024605843d082a10740bf83910b3639340ab805d08b60f0c044817d0a264174095836882ff01740048595001a3af46ee905d0f721f64093417b8012165420a843d083a39c41338dc8822b45c46e4410783624d7207cc05d08b6375474c83e71d3d01867278061001a041c08a817b02fe39da00cc5c3096601dc21d8019213203e20bfc17f1cb107e69a88fc082ff170c0ec94d30f4e3c8c41083ed218205fc22491b90aea39c20bfc17107fa100423e8c7d084e05fc7b38c1883b3314c2008867015a1ea41b84115801a05ec34181151dca00340cd83ed0f4e103a0cdc05d08b600ec0ac4115822a07620bdc00d082e40645898185059607d40f1838f050a0b52083c10702df16542444107801a018408381bd02de3b940b7817b033507666f58ed91f4e3a2a0d8c8291e46) (q (ReplayFast.packedGroup 6 0x496a248e38823700cc8658e3e823346d43da87a90231045621e86670bb61b7c1fe847c821f311408791b50f6a1ea408a8119829e454a08acc45021e00cca1181bd0036029c08a941b1bc246d43dc885d20750456a0d802b1d7d043e0de941b021e3b140de80a7010a535c782410f988a006c12c87a71e460b646e340fd850e053c5b440e78a264b7a056cc810736314a00dc00301fa394c001801b1e06000c0d180031e0e000c4c980a7005635eca2d8dcc8037000c0d18003021e006c6bd40ab82ba351200dc01b000603f408780ad0156039c02a845f00660f9c6e683f702ba0452073c05508be00cc1f3851301ce3b346ca811d0232387c0268f2b092e056c2a6411982ba529c08ac7a71e464b8494940ab8156006c056800300aa117c01983e71c0610f413040ab80063b9c00d8055015a117c01983e7021e03f400181150232100402a845f00660f9c0554119814e039c6ca80cd1d0a20341408890822b3b2c70a80a7201a526c752410f8036000c01980550c723c1a083c03327ea1eac3d187a71e46116c3bc85771f6a284a07ec0032836068a07cd10300161e9a079c40b087a11fa077c0031bd9039e0068de481cb254444540cb945210743618c6a801720a47918461001503162088e88803300640c2400b8b42144c0be800b0cfe437a05cc00306363dcc15482d321be358416190b1059d02be0018e78815b000c78340a187820772048c0031e05022e0428f0880f710f4907407980063b2a032c4010b65013e02a91c31e7d00f605380811c8500a600181a28037000c6414019a79622a200bcf6f2725004635582e10ed22ef2001c00d0006001692881bc80070034008944f0372005c00c800500120044006801b0006088c16082cf02ea0524a04829303a21f5c15540038052013c0014029803600a2001c0050036005c00c8011001a07dc0bb940900060ad200dc0090596005c00d8019000a00f41428404807b07dc1ff81328053004401e800c802f06e400482cb000a00a47d38016805300a40f0401b8372002416580170036013e7d38004802f00640f1400580220034a2781b9001200440068005002e01ec0c284091f3247c46af8d58802f01e400c8009002e0c2c073814d05ad001603c801900ca002400b8537001a116c06a804f1f0a0ff403d8271000a0f44560873d04460b4c168817506c901ee0468011001a111425a83c480f3024400c80090022003406a84451ed623a425a862f053231ec8578b4a80cb003420980d5009f4f34006401780220034a27801703c100f60c2940903c1000e28c81570b5a1cd483d8fe5109e000c7908b9c8053003422084af026900660068011037a10e420886c10839005e0048011001a1104257908101aa02348f084b514790046006941b0372072c00c8093001200340be8011002e0c8c00482cb08be0d647e3820a802f12dc02780a7015e0c840be845f002e0d1c28985a104060b4a00bcfc702a5004600c8093001a323401e801700220fcc2014017801a32340048223052615dc01482ce80230034646807102fa0f3400885a11fd200a403287a70faa213c12e81c703923fe4000832b0e76005a032cf2310960822008c17d043614743cb80110f4e06048ba912d1e9a0ad413480fc807b00347ec8427096e250420981210032013c00480a7018206bc0708147061e3e5c029905d0f6a1ea404c828d059500a6006841328ba019200dc00d191a078200cc00d094e12dc06a84451f5a423c0dc81e103960024165920b109e3c8c95a87c30325005e250923c802343043da87cd20ae0524936400d802e003403d803c801b004400d8017001a029c01e840b0b860e4400c807900aa00cc04580291d8e3b0423e845f0c72109c6c98f67013b05c40ad8fc681170044762808b001a01e40198055014e006c01e85c3002e102c1c884910032004404e86391b21027673e83611b19022e03c801b007a170c0068011023a4b6c1b887a71e463b1494981710cda06dc7b34079803600f400b840d002230ea01ec1cd0023005c03c807b00120b2c0068017003601e4004808b0b72134400893632162063408e8093010a027483f81e103c6534c11487ab02a2206405083fd0dbe076c10385db092e09348de820501960c2401e40a189a216e408e91151f320394251408ba16207d203cc00d0036005c053808b0816170c1c8801900f2028405680b900aa00ec6d986391e0902e6053840b0b860e4400c8f00815b39c40068079015a005c00d808b014e102c2e183910032028402a803b0c7235da056c00d002e006c04580a70816170c1c8801900f2028405694d30f4e3c8c77e91b51ae502b600680170036022c053840b0b860e44248801900f202846c083591d2d028620585c309220e44206811d0126057496d9369062e03cc1508e192792125c1eb93c51e0209c47098ea302b6095c5a04079814e006c04580170816170c1c88019081a003405080ad18fe31e460d8079093d02b600680170036022c056840d18f902b6050840d0816170c24880a70722006405c80ad29a61e9c4258c0c8173103462040ad98a2303c25d8c4e8143029c20585c30722124400c840d023a4b6c050936918fe31e462a831701e630d435d9044814302b42e1811d25b605742059369062e03cc9e280a1073d02b62e1811d25b605742058491081a) (ReplayFast.packedGroup 6 0x1cac4b98147051a00b431080990f5e25441c686408073002c0fa802d0072002c00d80010c4200cc0e685b10966148c2208c93196a42042ed81470e56025407287ae8073002c00d8001005e013c0298df30071014e2d884b30a461344251896b078e141c03783a320cd013e1fe803980ae078a017c02f005a11841548285112221dc2ed82cd0016006c00085230126324c01c836704a500e614289731d62051c39580991e3e4622017c001005a002c00d801105a601dc06289931b92318c0518c1a8023013c0164001805a000402a80330022533c780800b003600b4000801100660154a678f730f6a1ea488293f51c0206346d94011805e390a000c039005a002ca0d805300b6000401d8f3f18c61ed43dd884513162214008405b805e00b400580ac80a7002c0178c528073002c0fa402f9cd6002c01781f5005a00e4310800b00a6016c1bb8c0c80b700e4a0d800b00b60214630405b805a00e43108053283611840058d63281e3082029c05328360f8c00580a7287e30ea029c00b0036016c0298e3700b9016ea0d803b001630ea029c05b0016006c2db802d08c2102c251945300a63aca02ec157183d016e0058c3c8073002c640402f80720b2c01c802d08c2002c00d80a70b6e506c017811d031a36a47e3817103d20ecc1d88ec901020ff49a78492805f00e4019802d005e09743d38f231b660b64700403980664ee4016402f8016006c2db802d08c20274a31402d800600b4773800b0052006c2db840b09a23e643708fdb0b220e8c1c0934e805b00a4a0d80290016006c2db802f007200cc82b845b00aa029c016949b1b2a264c2978ec302ae41540b88932805b00e402e805b005a3b2a02dc0290016006c2db802f007200cc82b8d891d0a264c297840100b63a7202ec029283600bc01c800b003600a402e806d220a1e9c2bb85b71d9a365403d852f07fa461a036d41b125a3b34761843d0966148c069810d2071017601c80290016006c03285b71e0600bc01c803320ae1004005801b22e21e9c8c3852f1b69016ea129170805f00bc01cc00b190500be0178097005100be005801b005216dc701802f1e8a022a017c02f1c06002c00d80290b6e03cc005801b0052102c251806f1f3216dc268811d0a1a3d7c88a8497127e00e478481d51c2500e6268811d0a1a128c0859068805f00bc773800b003639bc0838d7b031a380a016c401005a0a141a7402f8052002c00d806500ee03ba005c1bd055e147c017800b2836165420a8003025e014c7658ee71c0600ec22d81570aee0f9c03c9054805f0244005ce6b001600bc514843d218e384c01c8e76805f39c402d859500ba03e4000802e80bb147c6f5405b8b2a01746e4802f88c205f482e802590c2039a00cd0ab01cd002e28f800a801b0094063901b0211002e02d8019087a10540b7800b00da00341548281235e00bc3d38dc11e4603ac6d686a5083a395a006c281235e1e9c79183cd001a39746e6930d09f2430403cce7501fa35ea036c01900160f340068e4702de002c01d84611b7a38ec82b815500ba35ac82a817102fa01e4720401982de002c0f1801902aa372200cc3cd001a00640d1405b81560a3405c805b02de01b4005803b1bae033482d8e9b01f245c475087a721623c8c74690c101fb05c403c40cd82de02e46eb800b0076361c089905706e902e614080ab80b61054036800b1c860aa48d787af0f4e262c7918f3f00a63e5c12686af05bd016e0b7806d0016372405581e3235e1e9c791805b017102ae1b581e280f316dca31406d80160f340068e78801701b4a0d8e8100da10540558f9700a6165403c8f3f0f6a1eec422898b110a002c2db80111ca241bc35282811e7e1eec4c582a929e60b82008c2a908c20a1400891888017002c72640ab8156394407e86a51d02093403681f3019903f6036843d082a002c20e8e4c8157093403c87f31c7101e60018079046e25ec0208121082612dc00f808312820c3c0704097a836394a005c00b00db07340908041123a3f644bd8413096e10ac00f808304760382005c00300e2165407e809702fa506c74280ab02ae3fa42d080f9001600043ea884f247a418403681c88157506c04b817d08be02ac28e81490aa2049a07ec0fd019b165406640fd80f236b43da87a90502055404c4079a83601e2066d41b1b7d025ea0d8dce8037025c622801b051a26b43d789512115025e04b8c450066029c066802b1e0208c478240cd812e03f46d98c45012e06f40198055003611844c98158812f06f4a0d8096815735f44c98e7c812f025c0878e42812f025c0de80a729ae31147388dc9068e06f404b80ab132639aa055c1bd01fa311400d846101561b0c08a80cd1ae9045605394d6819b01540498d6303be0d447a38fc70f6a09e40a389f7098a25cc2de8431022902ae08780fd1ad5025e07e8d6d188a00cc00d8461019a025c3d38f231a8205c40de8993188a02ac08d40cd988a00cc00d84610cde029c08c80950f4e3c8c520880d037a264c622801b0cde029c52b80cd0237393472583471b7d04660de89930a91043e622804f003503f66228033003603f47b98f25219503f607e814f021e06f4622801b08c2506c73f91530f4e3c8c1ed8a4081fb006c62281bd021e04648da87b50f5200cca11811b01fa013e140804e81fb03f4092941b1c2d)))) (q (q (ReplayFast.packedGroup 6 0x10da003c0ff033a0e645284005800238cc0de92fd0b7600140ca8009013e001a004c005032a45bca444005800a027400480a0813b027421390fd0026007c0ca85bb090611fc97e8f8f09da137c052409da1fa004c00f8195013a028c2dd943d025202960f4826301c102762dc81950b26137c04e80a3872a028687080b5039902760ca87cb276100ae015838b170d02668fe874d09ba1c4a048c31d00ce0ac2045ce2b073a2422044c1a526550206023824128d5013e3ad81a5009d01ee5958b1708f62cda03cd2671ea23fe2037c12326f101b621c889a80ab03dc5d08775175d014e1d08556809f0e84528404b8562019c0d5948a80770004225815f000e14d201cd35b05bd00be22e85130e6a1d442bc885b13ce2114998904a805b023c479400f801e107c0984001800234a2015c22d00120b2c35a81e28037007c00980da802319bc1d787510b4e08fa003c195292616ec92792fd22de3e3c162939309da02ea001c43d09050006045805300560b34000803b0006001c196802f005a01547818f3f1dfa18842c2801b05d61edc2db86050e9e144441280110b22013c76c402d800e014c0168c76805f001c029808b00023bf4a278ebe805b014c00381e1005e014c000800728ca3bf2015c02b000239c2015c04b06ae00ba014c081086d00060018007000200e47374001800200ac4298029005a0b342b6803b0006001c053816d221a12cc4c985bd013a0d8c13c83510352159428887b50e56211405786ab055209fc2c282eb0c8a171c1638b7b093a1bcc956884080570004001800700723b5c11a4001805a15b40038001014e01b4153802b014501b6014802d007601b400180010132264c67d807b193d01b60368039805200b401d86210d561d4400d402d800200e406a8039005a0004a0d8cbe80db000c00083112836337a016c0390006000467d803b078200a402a86211f2600e4003800119e200b401c80011326327a016c02d007306f4a0d82411c7206f4429803906c600a494987bd013a1444120800301423a9201cc1bd0482506c429843f0052015422f856d0076000c0038089014e3a7473e8dd30c420f0495a87b51f2620046c08511014900a6014800703c23b5c01c4029807200a422f803b0006022421f941b048201b40b68993221a16f425991f304f2315c6078c490c420f047c9911b18961a94282406d8072090401480071d3100e6003800119e200b4a0d845f0ada00ec00180010112029c4c982af17ee300c5f883c10c4200ac28e8bf31002216c81d4029800e0004014941b00720a9c6468306807312dca0d80071f5a0fe2014c03b0006000401480390132264c0368bf718062fc41e082f080db000c0008ccb0b2a024201cc0290076000c003800106220a9c18380fb20b605bc16b806f05e500a6003803907f2001c0b7802902fa0d8c11540298052416c036402982de15b405381a9059a00ec0018635014e1b2c1638079005100e600380391d7e05b48f98c608073000c00380391e0600e4001816d23e6311a01cc03b078210fc22f80890c421aac01c816d221a16f42598279223500e64298007007237d2050c0a10075028e00082f3000600e41884091800200e4658407b8a3a0baa037c51d06990196218862b0c5a19242b0403b8076014e76b802e8077022c003805308ca00ec0038c7680a700ec0038c770366000c73b802f000e029c8b682c7075a0eec56d837b1c7d00ee001803b009700bc0458007048238fa01dc065009600e401d404b80760194025805305523dcc3dd898b00f5014e01d806f1cee00bc045800700a63a62037ce770116012c00383fd29963a64a5f8efc80cb001c048800700de37d473b8065011501be00380711cee00bc045804b299637142e1832900de258c75f409d82da25ca04cc0070002330a046ccdd0802338201ccdad055200e2045c02d000e3b5c0f0406d800e0782025ce13129a00ba01dc0071e0500e635787b910ba1eec44284610ea2169c0be8a7f192100963a885a7178d001e0de802f048200940de85b71c8602bc01d88a90f6e20943d187b5098a0264017809d0146012c0038037080200e48b3877929520d4c1e985db097e04041268295044e125c85f404b887e012a003c0af055201b40d994f31b2216b4003403b9cb206f401285b7015e390c154806d000600bc21f808d09a2022c01d8d76804b0094738404b8822012a04cc0991ced0296023816301e20292051c1bd01ba00ba04ec0bd005d026603680af0772390a04bc5b70d8e1fda012c06d02fa02bc2308e43004a42da045c1670a5e02063f880770b2101ee12b82dc80f30aa43558b7c80ef14b438f843680df1044192406d805e06f44298dc880cb492c721405d985637ac02dc4011bc1014e3619172809702340259006809f12fc8b3403d8a6e1a9c2d68384807716b41fd403988020f52017c001198d00b600080d48037015415486868023102c7cc40018002002e0de941b1c9d0006000800b003606f400883fd00f5004601e801100163112000c02d059600b401780010016006c053843b018a16d44c9803918aa30b46318c1b010200ec1fe90570da2032a01cc001014e002c00d802f005a264c21d85b50b62013c032803923fa3a32027c0010016006c01680c51d9100e604083fd0da2124a016c0010072002c00d85231d62) (ReplayFast.packedGroup 6 0x1e9c76583fd005e024c04380071d9236449af801a80d700bc0048e01005e0024013856d01123c22033c001004e00bc0de94bf0b6e50ec033806b001201e47848001011e045c622802f080215b4044843b0a46443c01488231fa502260008117188a00bc20080090066001c0e1809503b640cc3d387ab0f5a1bcc41087a31e9e490498e8f010ef2171c2438f19044a3cca03cc02f001252fc700406b804e06f46f08001005e52fc7648117188a1a940198ecb0c420faa033cead1dca00bc00380571b3a37ac1fe80671d121eb476c8f4f0919019e8e6802e804f06f400082bd075200bc04981170d820f24013829f25e9015617482e7014501160cb8000807b000436082bd1b564524a1e806707664f0c21f80cc804f00046d58067057a001c01b83c9004e0284044886b08524834062403780020f2c21640198002001c00c402f808a331a013c0010792001c15e8dab14a2019ca5240199eca0c0452880672905005644a80008013000408b8b431889001e0de808f002a036c00480c70032001c2db85bd09fa11ec23a80d50e92155c01386a71e05001e047801908220ff4120801501b6002405e802f08ee001c3a487190c66097a017c683003733c402b8ebe800f000405e808b018e1d7c00c824101b61a9423b800714a2062400d8cb119f633d439b85a723b5006e20883fd002a036c02b8ebf0002036c1468117188a00cc294825f0ace187c0a383e8800f000400c8477000e0bbc17480bd0116031c3af824f0216038a00cc00101b6005412092cb018e006407280090e9200bc05e875f090a0f24833831f215200dc08591f9007a3d94528801b026e044201ec73705d201541468cc2806f000400c83c9018e0c7c24280e50a1a143c24584db00d644fc92182ef05da070406c8348806b0bd401e402f818e036c00a92cb01ca00243a480d50ebe3bf4781873700f100561208001005e005421684dd00320f24063831f248e44fca4385c30a6e039406d80090132185c7b086d90dba1d0c060881d0e6a0a7c14480371751005600080dd006a0cec387802f0a0213cc06385370b8600241e487490182419407480e1002602c409b829f002901e63a88b3c806b506c01a406d8c4239e201ac02f00da14dc07280c701aa1d7c2e1859b01b60064004808d006a1d240f540379c264f148d2842f036a00dc1458078806b00043528117188a0bdc17a803d1c264f148d28035006e1082046c0db0a6e1cd403680190012031c04682f705ea00f41df8ace811b14dc017806d01ca031c06a875f011a27bc0f5408d81b61cd407280c7005e03543af808d17922f9c3b78be4811b023c29b802f00da11e423d80dd01ca0064004844306de136c38081230a1501b6063802f0a6e039406a875f01ba166c06d8019001201b40468735159e14dc3a480270c761a9c7658cfb252e3c1a046c5370e921d7c1938001011e01b41df920d0bb60f2465c833f011a0b9c0eb8c8b03ce01342e885fa811b000439a8f6505fa007c13c80e7011a125c40e408d811a153a073c147232d02360008117188a215442b89510f62190c046837281bb000400c80c707920c7a046c03302b6026a01ec00107920bbc65c8c8b1ec900be000803d0a6e039406380bd0ebe0f9406d801900120f2418f80dd011a521c216840b227e454425f82e905de1b6436e874301ce32c467a8cfb19ba1cd42d3802f17ad039e5cb873500a9023600080190792031c06d83e5063e037429b80bd01ca045c62280eb011a021c07384011dce108c76f40eb800200641e480c701b60f9418f80dd0a6e039405e875f001203ac6588cf519f61cd42d387510e922f82075c0010a6e045c043805701cf060c7628ead05f23b2a01ec00100320f24063831f01ba02f424283fd07ca036c004873501ce015c05d803d1d95039e39a8cb1007a33ea05ec0010d82491c05e40e58002067c71585b71212294439182bd2841037600081890b86224a06dc0091ced02f600084830852031c1e482bd0d3e02f45288619033e170206ac00107921b0492382bd14a23c5c30c86dd0c5e4b72045c0010b6e022a069c4fd064d033618082ff241a0a7a01bcde102ae337200cc00100ce06640584009800203340cc8171297e031c9628f450d8610f41d483c9022e31145b985bd09e2104427f80d301b632e406a80090c3e393c1208037003233d201bc037010e4b0c04d87a71cb239ac9518e70801300040668f45258a13c427f83c9018e10f40cc80db1972002409c80de803333c467d87390031036e000808f297e10f41d48f4504ee1b0c06592c48033117400c8a1a81ab051c06f40d380020a447a292c509ca13c41d580cd03321b0c21e80c707920f749068009060618b465c9229044d033600094bf018e10f4058801f000e04f40a285290a6600040588013003e4b147a286c3087a13c427f84fd01c226a48a080a2819713f40dd40c780020ae40ce8a50818b00041e482bd1b561b0405e8301002600844d994cc817b000415e86c10d3902ee6f080571c0102e61578c44815f1b0424140ad800a3722047c08f000102ae1429216814f05e407340a5a0ee3f8a051c327127a155a050c3c90d820af42418a511e2e16242e94099a55644fc21c83f5080e0264992409f95a22b64460867b210d02761dd8b00807f023c01f83d90c22133c2164009811e)) (q (ReplayFast.packedGroup 6 0x8e05481ff005a111c0de80fb004601d405881bd0046506c03285291dae04141ad40b19dae331c0aa81bd004600b4a0d8ec50046019c1d781b30b4e022c5af4075a8362a9476287511d95008e0de80491dae331c223810f0152019429486a500d60a04058935b00ae01d40f98023168102c60de80490161030e73a8dcd057e35ea058ced7198e0a04054901103fe00b4223806501f614a425985650cae030c4ab820c80cb02a40328447012500b60548447005a16c403240ada6b60792054c1bd088e3d5202dc06900b2452c654833700b5023e007868b00590226071808880f7038c0584049820a001e73581b30b86001c937807b011e026a003c0070b860df40248e76800f170c003811d0079001e02481b3000e01ec784400781e201ac0248005015a36cc7828ee5092611740038cc702a24034a0790330152076a056c1b300f5012631a8007198e39ac00285c301e201ac4f187ad1e9e047401e8e71009235da03dc0ad00f6170c1be8e7880f70454089807a822b10f49834113887a1a94940407b887a003c738875100f6167c0828e6a80c301840664111804e016a040c1bd000f214c21f8081000e010a038c1bd00e209e40238f1c80e32e5c663404380b20434084804300e2014a087c10908fd029e19b82132509023e053868f011d024618a83130121043602c804480ff03bc019407180fe0d0c03e405b80e2016a02bc07100ad01f603e8c4480ff01fc622408381063112084c415188903ce0908c4481e305bc622404180823112021c0431889016602c8c44806f00dc24140c18cba085a032c42900c901de0608076809f013c07d40d38502019a062c27b00cd012e326804a80fb016403e407f80b201fa05fc0c5037902ee42981bc816b0e5c058c33d0111018e5158062815f102c05a4077803e02fc078404f80ee013a055c5810b1202c402a403d807a0cd2042cf9522560152033c0852836019a04fc1ff0661027662281bd082a02ea04bc1a301560b2a02ec0b3039901260a88f7a806f034c2404007812e0424079808b1eea3b5c3a48007013a3722003c097021203cc04580a100e23dd476b8749000e027c0f540079dae16dc084847b01163dd40248749015e506c01b8501000d00de0388037227a017458a410981163dd476b87490fee45cc2db84fd001e0c9a04bcf751dae1d2404b800f0116026c3fb80d322e502761d68b0d16161d9c04e404b8b9e44ea003c00f03d50006003804b0001013e0278000813b001c04e4107800e0ac4000408fa90e000201fc03f000100ee003803a805b00b4000402b800e00aa014c08f005101de0478076812f001c04b4105800e41fa00bc007002d03fe047844e81fb023c0df40cf800e033a07dc08f04ed03e6047834a81e7084400040f18bce0002077c00714c503ae0038f6e81d3023c48b40e7811e2452072c0071f8502de05b800081c720fc00040dd811e1c2a06dc0070c2903660038b6c81ab458c00040cd872a0002063d16f000103167228000817b4fec00040bb9396000205ac00712460002059c001000e02d2058c08f0d2d02be1218000814f44fc00040a5811e1c62051d149000102860598000813f001c49f409b800e1b1a034c069000102660038e9e812b001c1c54093811e10da048c007058902360038d6a8117001c1dd4089800e0ef2043c007076d02160038e8080f3001c14e4075800e0a5a036c0071c8d01ae0038e4280cf001c0f1405f800e09ba02dc00704e9016602f800080af001c1384031811e00c202aca510001014e0588000808b3d94000403d8312000201bc3ad006b29ec57d8073156900ce000800728f232a4158402f8002001c0484027800201a4458401b800e0c5418c83bc801f023c000813f00a62942004c29b000f00240de924b005e2e5c00081bd00124944022802f000e009c042800f0036063c1b691431f12506417b80348037003c0a380091a8a06f2007c001006e00240178027010a06f4925803d079249442e18045022e3114019800701361e9c7658d9108ba18847fa801b1e42003c902403780021b140044027801206f49258e76803705c4449401988ba1d442d3937a801306f4a0d802f0032002496583fd0176006473b8001022e3114017800925960ff42de843b015e006c019800700ae3b2c0368ec51b22052405240098012006401780bb000e002401b8dc10002045c622805b0013006400d8007006e00bc049800713ee009c3d387ab0f5a1e8c40c8f4f00ce0164035800900aa3b7a035cf050b423c02033cec51d923dec75f4059805e016478280091dbd0166000802f1052208408b8c450066001c02a80090802115c8ac822f1f1a3c046d9903323f6130424d937b044a1d445ad40559dca3dec76c40198036001c01b8f45258a16f427e8e5900020ea473c808f00020ea436192c5087a09dc73883fd0792186c31a8dc90002115c08b8c4500b20f0c0178093000e27dc01980270f4e1eac3d6882110521e8c40c8f4f23f64c7403a822f0c12181c082824d003201546c880a71d7d015600082b9005e021c1668f6d0dbe092c37987e7270208047fc809f0e560152013c001005e024c00389f7022e454c0c1401ba89e06f40008067005e52fc2db943b090a0ff400d8ead00ae3b9200dc0010b6e121401387ed297e045c622802f0066001c035814b012a) (q (ReplayFast.packedGroup 6 0x1c0628e08800b00040018279000a01c404f805b008a02f4026807e801300040018279037a01c421e809f003a024404481ea800b000c13c81bd000201c421e809f0bea0074006800500260114083809101d61c44004400d837a000c038843d003a000413c809f004e06b4083805902220cf40f54005837a0004001827900e2027c21e8005020e322c085800d01c60392006c1bd003a002600081ea800b002c0de800300e210f42f785f500d20c540f7804500621c440068005000e06f40018071087a00740008279013e3dfca0d819128de005c06980cf01e900162fa83150e2206f4063843d003a000400d8387064e03b432380928003000c13c81bd001201c400080690142009c00781ef000a00ca007c04d0011001621e80a5009a48a40e980e88003002c0de800300e210f4052827900120044494941b00961bfc00e80052452030400780dd0002038c0244011874e016c083400f887a0e9c0ff80cd00c218a401f4009813a00146e4800b001206f4035800301b216b4007805726b616dc55c400f837a000c038843d003a09e400781ff0c520b241d38b7303f5003e0058003001203642d6806b075e06f4002941b28e6022c0de800300e210f400e8b01009202bc35288d71775002600581bd000601c421e80a5000a09e478e8013011626a4022900f0191001600181bd0016170c003800504f2506c08f8749087a0df494080a50c9e19244d4809301fa00ec06a914b28e5000e0de80110012170c02080030016003c0de80e301ca00242e1811d007a02ec00380052836021ca3783411632073c00a8053003e004c01080e101f2137c2b78ec4801f00240de85c300860042004c011037a003c21e801d0116002432b80488013022c0de800f087a0074004803708f600a2007c08100a9002600881bd001210fc05f9173241e3de400780d101ae00641bc864b0216024c017850b091e136a00cc0810011003e00581bd001210fc23f920f001e01dc00891731f76022c02384e903d5002600581bd002201440278019001214040148fbb090900260de8051009e006402e80770022008c2408485087a13cc012800901c100960de802500d6004401c802b004e029a01cc00b0e91008e0de802500d60144027801900ba00443528023006a0ebc658805f005213cc08581bd00ee009403580df01c2051c009804d16d201143d782a3131600e202fc00b1f7501760058011037a16dc0f68fbb005100660de80110032017a028c1bd0022014402e805f801e10f403c405d80a206f400cc01900ab01e4008405180160044028808b1f7606ea004c04d0011014604581ea804b0424012402d8212020a015c02b0059013e1a08088809306f424180cb0901010e001802900830014007843d087e01e2016c21915820b6c585402b84321dfc3b28b0c8007002c7dd80030e9100a60148b0d16161d9c580402980522cf43c08b2a80531da43ba8b28804b03cc020807c8047009c1a281110086017a008c1bd004a2b640088ac90ee61da43ba876f15a62b5c5668ad512ba140423d80228023009456c8011037a022403d833f0682008c56a876b0eda2b4c23d8acc804b06f4012801d803a003a012c011037a0094569847700522b2405a8089067e008a014c00b037a00945698479159a10f43c387810051009600581bd087a009456487850efe00a656a94ef15ad009600881bd01b602d4044833f15aa008c3c184751599008e53c8ab1159601cc041401d809e02ac3ab848301ce1a442c68054803310f402780ab06f9004600581bd28360014003801115b2021400780a3087a44c4a368ad680231d3c02485c30379002e03580110016110400c400b8016017200cc0190022129c00580b3010200b401581cd00a212bc1f085db012d004600e802d087603ec2de800b00c6008c0148065075e00440458024802300440318029001601c48d787af12a200748458e7280cb00440058063004601c48d787af12a200a48458dca8053002c0168f090016018c011802d1c0600a4395801d005a3c1c00580630046169c03240298022002c0388063235e1ebc4a88023005210ec00e802d0c82187c12f80c280cb0074016843b01f616f400580710102022c03c80f680c7506c0168e532836002c76480110052002c03880190c421cdca464011a836002c0408cbf002200a6016800b005100460058023010232c42de801d005a026c67a801119f5007600e802d001601ac014c6b50d5e3c2200ec00b005a026c00e87ed00b90076005802d013616c42918019079a110403380630052013c275801c805b06f40058081005901265668ad90eda1dd43b38ad5159213d456b402d801601e4082808b00e216f421d806b0906023c5668ad90eea0a0a015c00b00e200649ad8057001200aa011c0490165006605c81bc801702a400585bd0129002e00581bd009237240de800b00923b5c66380650046154c2aa8147015207fc016844701f6043c29485250a4e1a948a987af0f4e1eb44c588290fb201b400c80752452022c1d680ff05c60b841c1824d054601bc0468171038a04040398103237a40cc0fe810b161102361d280b680eb008c05481bd00161a940ff8ed7198e00b40328529088e043c2aa814722a61ebc4c587a71052149c292806d26b6484a036c279260648a4709827d0033023403680190131) (ReplayFast.packedGroup 2 0x6f40018279000201c421e809f0016016408680bd01de00140168501021d00160de8003000a001c00580090219002e03581bd000601c421e801d00020014003800b00f6013c056400b80d606f40018071087a0074000800503d600a427e850100ae4d6c01a8ac10ed22b0a003c00b2836)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33510 : (runProg 6 (evenMask 217) (s33510,get4 s33510 0) p33510).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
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
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h38 h52 h72 h74 h85 h94 h103 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6433 u21 21) u52 52) u85 85) u116 116)
  have u89 := (R (R (R (R Z6434 u21 21) u52 52) u85 85) u116 116)
  have u59 := (R (R (R (R Z6435 u21 21) u52 52) u85 85) u116 116)
  have u123 := (R (R (R (R Z6436 u21 21) u52 52) u85 85) u116 116)
  have u30 := (R (R (R (R (R Z7584 u21 21) u52 52) u85 85) u94 94) u116 116)
  have u64 := (R (R (R (R (R Z7629 u21 21) u52 52) u85 85) u116 116) u128 128)
  have good : Claims4 f s33510 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3574,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z896,Z4588,Z896,Z896⟩,⟨Z1822,(R (R Z6727 u52 52) u116 116),Z1822,Z1822⟩,⟨(R Z2591 u116 116),(R (R Z7483 u52 52) u116 116),(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨Z191,Z3817,Z191,Z191⟩,⟨(R u30 Z1109 30),(R (R Z4747 u8 8) u72 72),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R (R Z2060 u72 72) u103 103),(R (R Z6878 u52 52) u116 116),(R (R Z2060 u72 72) u103 103),(R (R Z2060 u72 72) u103 103)⟩,⟨Z2824,(R (R Z7648 u52 52) u116 116),Z2824,Z2824⟩⟩,⟨⟨Z565,Z4070,Z565,Z565⟩,⟨(R Z1252 u72 72),(R (R Z4852 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u108 Z2268 108),(R (R Z7055 u21 21) u85 85),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2978 121),(R (R Z7837 u52 52) u116 116),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z742,Z4366,Z742,Z742⟩,⟨(R u27 Z1554 27),Z5259,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2411,Z7337,Z2411,Z2411⟩,(R u64 Z3280 64)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3642,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z928,Z4636,Z928,Z928⟩,⟨(R u37 Z1885 37),Z6783,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 Z2703 37),(R (R Z7535 u52 52) u116 116),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z296 u72 72),Z3864,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1147 u94 94),(R (R Z4765 u8 8) u72 72),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R (R Z2141 u10 10) u44 44),Z6930,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R Z2857 u103 103),Z7679,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z4150,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u27 Z1395 27),(R (R Z4879 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2296 37),Z7090,(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u121 Z3143 121)⟩,⟨⟨Z766,Z4450,Z766,Z766⟩,⟨(R u91 Z1597 91),Z5462,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2439,Z7372,Z2439,Z2439⟩,Z3352⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3712,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u91 Z971 91),Z4678,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1936 101),(R (R Z6812 u21 21) u85 85),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2777 u38 38),(R (R Z7573 u21 21) u85 85),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z3991 u8 8) u72 72),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1194,(R (R Z4797 u8 8) u72 72),Z1194,Z1194⟩,⟨Z2181,(R (R Z6962 u21 21) u85 85),Z2181,Z2181⟩,⟨Z2895,Z7756,Z2895,Z2895⟩⟩,⟨⟨Z668,Z4218,Z668,Z668⟩,⟨(R u91 Z1427 91),Z5073,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2342,Z7135,Z2342,Z2342⟩,Z3201⟩,⟨⟨Z790,Z4502,Z790,Z790⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5734,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2476,(R (R Z7414 u21 21) u85 85),Z2476,Z2476⟩,Z3403⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3757,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1016,Z4712,Z1016,Z1016⟩,⟨(R u37 Z1974 37),(R (R Z6844 u52 52) u116 116),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2799,(R (R Z7607 u21 21) u85 85),Z2799,Z2799⟩⟩,⟨⟨(R u74 Z509 74),(R (R Z4024 u8 8) u72 72),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R Z1225 u8 8),(R (R Z4826 u8 8) u72 72),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u108 Z2252 108),(R (R Z7005 u52 52) u116 116),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2942 121),Z7788,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z701,Z4282,Z701,Z701⟩,⟨(R u30 Z1505 30),Z5145,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2376,Z7301,Z2376,Z2376⟩,(R Z3263 u123 123)⟩,⟨⟨(R Z824 u72 72),Z4542,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1763,Z5852,Z1763,Z1763⟩,⟨Z2558,(R (R Z7449 u52 52) u116 116),Z2558,Z2558⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3579,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z910,Z4598,Z910,Z910⟩,⟨(R u108 Z1846 108),Z6745,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2613,(R (R Z7491 u21 21) u85 85),Z2613,Z2613⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3830,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u30 Z1113 30),(R (R Z4753 u8 8) u72 72),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u57 Z2070 57),(R (R Z6888 u21 21) u85 85),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2831,Z7655,Z2831,Z2831⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4102,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u74 Z1347 74),(R (R Z4856 u8 8) u72 72),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u108 Z2272 108),Z7063,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z2982 121),(R (R Z7849 u52 52) u116 116),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z752,Z4404,Z752,Z752⟩,⟨(R u27 Z1565 27),Z5383,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2418,Z7341,Z2418,Z2418⟩,(R u64 Z3284 64)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3661,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z932,Z4646,Z932,Z932⟩,⟨(R u101 Z1892 101),Z6788,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 Z2729 101),Z7541,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z321 u8 8),Z3881,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1158,(R (R Z4776 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u108 (R u74 Z2147 74) 108),Z6937,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨Z2862,Z7735,Z2862,Z2862⟩⟩,⟨⟨(R u108 Z610 108),Z4162,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1399 27),(R (R Z4887 u8 8) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2311 101),(R (R (R (R Z7103 u21 21) u52 52) u85 85) u116 116),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3155⟩,⟨⟨Z772,Z4462,Z772,Z772⟩,⟨(R u30 Z1620 30),Z5497,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u64 Z2449 64),Z7385,(R u64 Z2449 64),(R u64 Z2449 64)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3719,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z980 91),Z4686,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1940 101),Z6819,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2781,(R (R Z7589 u21 21) u85 85),Z2781,Z2781⟩⟩,⟨⟨(R u74 Z488 74),(R (R Z4000 u8 8) u72 72),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R Z1198 u85 85),(R (R Z4802 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R Z2194 u44 44) u59 59),(R (R Z6968 u21 21) u85 85),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨(R Z2908 u116 116),(R (R Z7763 u52 52) u116 116),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z673,Z4234,Z673,Z673⟩,⟨Z1446,Z5089,Z1446,Z1446⟩,⟨(R Z2351 u38 38),(R (R Z7141 u52 52) u116 116),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨(R Z801 u8 8),Z4516,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5741,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u57 Z2493 57),(R (R (R (R Z7419 u21 21) u52 52) u85 85) u116 116),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3780,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1027,Z4720,Z1027,Z1027⟩,⟨Z2028,(R (R Z6852 u52 52) u116 116),Z2028,Z2028⟩,⟨Z2803,(R (R Z7618 u21 21) u85 85),Z2803,Z2803⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4032 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1231,(R (R Z4834 u8 8) u72 72),Z1231,Z1231⟩,⟨(R u108 Z2256 108),(R (R Z7012 u52 52) u116 116),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z2948 57),Z7794,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u74 Z710 74),Z4308,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u30 Z1509 30),Z5174,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2380,(R (R Z7307 u21 21) u85 85),Z2380,Z2380⟩,(R u64 Z3268 64)⟩,⟨⟨(R Z828 u72 72),Z4552,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1787,Z5869,Z1787,Z1787⟩,⟨(R Z2565 u52 52),Z7456,(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z918,Z4612,Z918,Z918⟩,⟨(R u108 Z1855 108),Z6769,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2632,(R (R Z7496 u21 21) u85 85),Z2632,Z2632⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3840,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1134,(R (R Z4757 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u121 Z2106 121),Z6899,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2841,Z7662,Z2841,Z2841⟩⟩,⟨⟨(R u74 Z593 74),Z4112,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z4862 u8 8) u72 72),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2276,(R (R Z7069 u21 21) u85 85),Z2276,Z2276⟩,(R (R (R Z3100 u116 116) u123 123) u128 128)⟩,⟨⟨Z757,Z4426,Z757,Z757⟩,⟨(R u91 Z1580 91),Z5431,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2429 u103 103),(R (R Z7358 u52 52) u116 116),(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3689,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z936,Z4658,Z936,Z936⟩,⟨(R u101 Z1901 101),Z6794,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2740 101),Z7555,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z3976 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1170 u21 21),(R (R Z4784 u8 8) u72 72),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u108 Z2155 108),(R (R Z6942 u52 52) u116 116),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z2869,Z7739,Z2869,Z2869⟩⟩,⟨⟨Z640,Z4178,Z640,Z640⟩,⟨(R u27 Z1403 27),(R (R Z4896 u8 8) u72 72),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2320 101),Z7112,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u30 Z3168 30)⟩,⟨⟨Z776,Z4470,Z776,Z776⟩,⟨Z1640,Z5587,Z1640,Z1640⟩,⟨(R u108 Z2462 108),Z7390,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3743,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z992,Z4694,Z992,Z992⟩,⟨(R u37 Z1960 37),Z6824,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2791,(R (R Z7594 u21 21) u85 85),Z2791,Z2791⟩⟩,⟨⟨(R u74 Z497 74),(R (R Z4008 u8 8) u72 72),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1205,(R (R Z4808 u8 8) u72 72),Z1205,Z1205⟩,⟨(R u108 Z2201 108),Z6974,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2917 57),Z7771,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z680,Z4250,Z680,Z680⟩,⟨(R (R (R Z1495 u85 85) u89 89) u94 94),Z5099,(R (R (R Z1495 u85 85) u89 89) u94 94),(R (R (R Z1495 u85 85) u89 89) u94 94)⟩,⟨Z2358,(R (R Z7163 u52 52) u116 116),Z2358,Z2358⟩,(R u64 Z3219 64)⟩,⟨⟨Z807,Z4526,Z807,Z807⟩,⟨(R Z1733 u38 38),Z5750,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u121 Z2523 121),Z7426,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3463⟩⟩,⟨⟨⟨Z141,Z3789,Z141,Z141⟩,⟨(R Z1038 u116 116),Z4728,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z6859 u52 52) u116 116),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2807,(R (R (R (R Z7623 u21 21) u52 52) u85 85) u116 116),Z2807,Z2807⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4038 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1238,(R (R Z4842 u8 8) u72 72),Z1238,Z1238⟩,⟨(R u108 Z2260 108),(R (R Z7023 u52 52) u116 116),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z2952 57),Z7806,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z724,Z4328,Z724,Z724⟩,⟨(R u30 Z1513 30),Z5187,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2389,(R (R Z7324 u21 21) u85 85),Z2389,Z2389⟩,(R u64 Z3272 64)⟩,⟨⟨(R u65 Z866 65),Z4564,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1801,Z6715,Z1801,Z1801⟩,⟨Z2577,Z7463,Z2577,Z2577⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z924,Z4620,Z924,Z924⟩,⟨(R u37 Z1879 37),(R (R Z6775 u52 52) u116 116),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2644 u116 116) u123 123),Z7509,(R (R Z2644 u116 116) u123 123),(R (R Z2644 u116 116) u123 123)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3859,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R (R Z1143 u85 85) u94 94),(R (R Z4761 u8 8) u72 72),(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨Z2122,Z6924,Z2122,Z2122⟩,⟨Z2850,(R (R Z7674 u52 52) u116 116),Z2850,Z2850⟩⟩,⟨⟨(R u74 Z602 74),Z4120,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1387 91),(R (R Z4869 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2285 37),Z7077,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3136 121)⟩,⟨⟨Z761,Z4442,Z761,Z761⟩,⟨(R u91 Z1590 91),Z5452,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2434 u103 103),Z7364,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3694,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u27 Z954 27),Z4666,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1932 101),(R (R Z6806 u21 21) u85 85),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2758,(R (R Z7568 u21 21) u85 85),Z2758,Z2758⟩⟩,⟨⟨Z406,(R (R Z3984 u8 8) u72 72),Z406,Z406⟩,⟨Z1182,(R (R Z4792 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u108 (R u74 Z2159 74) 108),(R (R Z6955 u52 52) u116 116),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u64 Z2879 64),Z7745,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z648,Z4198,Z648,Z648⟩,⟨(R u91 Z1423 91),(R (R Z4901 u8 8) u72 72),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2330,Z7131,Z2330,Z2330⟩,(R u64 (R u30 Z3174 30) 64)⟩,⟨⟨Z781,Z4486,Z781,Z781⟩,⟨(R (R Z1655 u94 94) u128 128),Z5661,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u108 Z2468 108),(R (R Z7398 u21 21) u85 85),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3386⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3750,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1003,Z4704,Z1003,Z1003⟩,⟨(R u37 Z1970 37),Z6839,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2795,(R (R (R (R Z7601 u21 21) u52 52) u85 85) u116 116),Z2795,Z2795⟩⟩,⟨⟨(R u74 Z505 74),(R (R Z4016 u8 8) u72 72),(R u74 Z505 74),(R u74 Z505 74)⟩,⟨Z1216,(R (R Z4812 u8 8) u72 72),Z1216,Z1216⟩,⟨Z2214,Z6993,Z2214,Z2214⟩,⟨(R u121 Z2932 121),(R (R Z7783 u52 52) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u30 Z687 30),Z4270,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u30 Z1501 30),Z5125,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2368,Z7170,Z2368,Z2368⟩,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z815,Z4534,Z815,Z815⟩,⟨Z1759,Z5847,Z1759,Z1759⟩,⟨Z2537,Z7444,Z2537,Z2537⟩,Z3472⟩⟩,⟨⟨⟨Z183,Z3811,Z183,Z183⟩,⟨Z1095,(R (R Z4736 u8 8) u72 72),Z1095,Z1095⟩,⟨Z2051,Z6871,Z2051,Z2051⟩,⟨Z2815,(R (R (R (R Z7628 u21 21) u52 52) u85 85) u116 116),Z2815,Z2815⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4046 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1248 u72 72),(R (R Z4848 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u108 Z2264 108),(R (R Z7031 u52 52) u116 116),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2974 121),(R (R Z7812 u52 52) u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z728,Z4342,Z728,Z728⟩,⟨(R u30 Z1518 30),Z5192,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2403,(R (R Z7329 u21 21) u85 85),Z2403,Z2403⟩,(R u64 Z3276 64)⟩,⟨⟨Z884,Z4580,Z884,Z884⟩,⟨(R Z1814 u103 103),Z6722,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2587,Z7477,Z2587,Z2587⟩,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z898,Z4590,Z898,Z898⟩,⟨Z1825,Z6729,Z1825,Z1825⟩,⟨(R Z2593 u116 116),(R (R Z7484 u52 52) u116 116),(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨(R Z192 u72 72),Z3823,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u30 Z1110 30),(R (R Z4749 u8 8) u72 72),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R (R Z2061 u72 72) u103 103),(R (R Z6879 u52 52) u116 116),(R (R Z2061 u72 72) u103 103),(R (R Z2061 u72 72) u103 103)⟩,⟨Z2827,Z7649,Z2827,Z2827⟩⟩,⟨⟨Z570,Z4078,Z570,Z570⟩,⟨(R Z1253 u72 72),(R (R Z4853 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u108 Z2269 108),Z7056,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z2979 121),(R (R Z7838 u52 52) u116 116),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z744,Z4368,Z744,Z744⟩,⟨(R u27 Z1558 27),Z5262,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2412,Z7338,Z2412,Z2412⟩,(R u64 Z3281 64)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3644,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z929,Z4638,Z929,Z929⟩,⟨(R (R u37 Z1888 37) u38 38),Z6784,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u37 Z2708 37),Z7536,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z297 u72 72),Z3866,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1148,(R (R Z4766 u8 8) u72 72),Z1148,Z1148⟩,⟨(R (R Z2143 u10 10) u44 44),(R (R Z6933 u21 21) u85 85),(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R Z2858 u103 103),(R (R Z7682 u52 52) u116 116),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z4154,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u27 Z1396 27),(R (R Z4882 u8 8) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2304 101),(R (R Z7091 u52 52) u116 116),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3144 121)⟩,⟨⟨Z768,Z4454,Z768,Z768⟩,⟨(R u91 Z1598 91),Z5463,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u64 Z2443 64),Z7374,(R u64 Z2443 64),(R u64 Z2443 64)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3713,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z973 91),Z4680,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1937 101),(R (R Z6813 u21 21) u85 85),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2778 u38 38),(R (R (R (R Z7574 u21 21) u52 52) u85 85) u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z3992 u8 8) u72 72),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R Z1195 u85 85),(R (R Z4798 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2188,(R (R Z6965 u21 21) u85 85),Z2188,Z2188⟩,⟨Z2901,Z7757,Z2901,Z2901⟩⟩,⟨⟨Z669,Z4222,Z669,Z669⟩,⟨(R u91 Z1428 91),Z5079,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2345,Z7137,Z2345,Z2345⟩,(R Z3205 u128 128)⟩,⟨⟨Z796,Z4510,Z796,Z796⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5735,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u108 Z2479 108),(R (R Z7415 u21 21) u85 85),(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1018,Z4714,Z1018,Z1018⟩,⟨Z2011,Z6845,Z2011,Z2011⟩,⟨Z2800,(R (R (R (R Z7608 u21 21) u52 52) u85 85) u116 116),Z2800,Z2800⟩⟩,⟨⟨(R u74 Z510 74),(R (R Z4026 u8 8) u72 72),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R Z1227 u8 8),(R (R Z4827 u8 8) u72 72),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u108 Z2253 108),Z7007,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),Z7789,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨(R u74 Z702 74),Z4286,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u30 Z1506 30),Z5146,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2377,(R (R Z7303 u52 52) u116 116),Z2377,Z2377⟩,(R u64 Z3265 64)⟩,⟨⟨(R Z825 u72 72),Z4546,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1765,Z5859,Z1765,Z1765⟩,⟨Z2560,Z7450,Z2560,Z2560⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3599,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z911,Z4606,Z911,Z911⟩,⟨(R u108 Z1849 108),Z6764,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R Z2616 u52 52) u59 59),(R (R Z7492 u21 21) u85 85),(R (R Z2616 u52 52) u59 59),(R (R Z2616 u52 52) u59 59)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3833,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1114,(R (R Z4754 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u121 Z2093 121),Z6891,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2834,(R (R Z7656 u52 52) u116 116),Z2834,Z2834⟩⟩,⟨⟨(R Z590 u44 44),Z4106,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u74 Z1349 74),(R (R Z4857 u8 8) u72 72),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u108 Z2273 108),(R (R Z7064 u52 52) u116 116),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3052⟩,⟨⟨Z753,Z4406,Z753,Z753⟩,⟨(R u27 Z1570 27),Z5388,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2420,Z7353,Z2420,Z2420⟩,(R u64 Z3286 64)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3663,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z933,Z4650,Z933,Z933⟩,⟨(R u101 Z1893 101),(R (R Z6789 u52 52) u116 116),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u101 Z2732 101),(R (R Z7542 u52 52) u116 116),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z322 u8 8),Z3888,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1167,(R (R Z4777 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u74 Z2150 74),Z6938,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨Z2863,Z7736,Z2863,Z2863⟩⟩,⟨⟨(R u108 Z611 108),Z4170,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1400 27),(R (R Z4888 u8 8) u72 72),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2313 101),(R (R Z7104 u21 21) u85 85),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3158⟩,⟨⟨Z773,Z4464,Z773,Z773⟩,⟨(R u64 (R u30 Z1621 30) 64),Z5506,(R u64 (R u30 Z1621 30) 64),(R u64 (R u30 Z1621 30) 64)⟩,⟨Z2450,Z7386,Z2450,Z2450⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3721,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z985,Z4688,Z985,Z985⟩,⟨(R u101 Z1941 101),Z6820,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2783,(R (R Z7591 u21 21) u85 85),Z2783,Z2783⟩⟩,⟨⟨(R u74 Z491 74),(R (R Z4002 u8 8) u72 72),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R Z1200 u85 85),(R (R Z4803 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R Z2195 u44 44) u59 59),(R (R Z6969 u21 21) u85 85),(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,⟨(R Z2909 u128 128),(R (R Z7764 u52 52) u116 116),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u30 Z674 30),Z4238,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨Z1447,Z5090,Z1447,Z1447⟩,⟨(R Z2353 u38 38),(R (R Z7159 u52 52) u116 116),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R Z3209 u94 94)⟩,⟨⟨(R Z803 u8 8),Z4518,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5747,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u57 Z2499 57),(R (R Z7420 u21 21) u85 85),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3783,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1029,Z4722,Z1029,Z1029⟩,⟨(R Z2032 u38 38),Z6853,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨Z2804,(R (R (R (R Z7619 u21 21) u52 52) u85 85) u116 116),Z2804,Z2804⟩⟩,⟨⟨(R u27 Z528 27),(R (R Z4033 u8 8) u72 72),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1232,(R (R Z4836 u8 8) u72 72),Z1232,Z1232⟩,⟨(R u108 Z2257 108),Z7013,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z2949 57),Z7803,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z712,Z4310,Z712,Z712⟩,⟨(R u30 Z1510 30),Z5175,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2381,(R (R Z7320 u21 21) u85 85),Z2381,Z2381⟩,(R u64 Z3269 64)⟩,⟨⟨(R Z829 u72 72),Z4554,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1788,Z5870,Z1788,Z1788⟩,⟨(R Z2567 u52 52),(R (R Z7457 u52 52) u116 116),(R Z2567 u52 52),(R Z2567 u52 52)⟩,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z920,Z4614,Z920,Z920⟩,⟨(R u108 Z1859 108),Z6771,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2639,(R (R (R (R Z7497 u21 21) u52 52) u85 85) u116 116),Z2639,Z2639⟩⟩,⟨⟨Z247,Z3841,Z247,Z247⟩,⟨Z1137,(R (R Z4758 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u121 Z2109 121),Z6917,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2843,(R (R Z7663 u52 52) u116 116),Z2843,Z2843⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z4114,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u91 Z1379 91),(R (R Z4864 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2278 37),Z7072,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 Z3110 57)⟩,⟨⟨Z758,Z4430,Z758,Z758⟩,⟨(R u91 Z1584 91),Z5432,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2430 u103 103),Z7359,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3690,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u27 Z938 27),Z4660,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u101 Z1902 101),(R (R Z6802 u52 52) u116 116),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2748 u85 85),(R (R Z7557 u52 52) u116 116),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z3978 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1174 u21 21),(R (R Z4785 u8 8) u72 72),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u108 (R u74 Z2156 74) 108),Z6943,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R u64 Z2873 64),Z7742,(R u64 Z2873 64),(R u64 Z2873 64)⟩⟩,⟨⟨Z642,Z4182,Z642,Z642⟩,⟨(R u27 Z1404 27),(R (R Z4898 u8 8) u72 72),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2322 101),(R (R Z7114 u52 52) u116 116),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u64 (R u30 Z3171 30) 64)⟩,⟨⟨Z777,Z4474,Z777,Z777⟩,⟨Z1649,Z5596,Z1649,Z1649⟩,⟨Z2463,(R (R Z7392 u52 52) u116 116),Z2463,Z2463⟩,Z3382⟩⟩,⟨⟨⟨Z88,Z3746,Z88,Z88⟩,⟨Z995,Z4696,Z995,Z995⟩,⟨(R u37 Z1961 37),(R (R Z6825 u52 52) u116 116),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2792,(R (R Z7595 u21 21) u85 85),Z2792,Z2792⟩⟩,⟨⟨(R u74 Z498 74),(R (R Z4010 u8 8) u72 72),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1206,(R (R Z4809 u8 8) u72 72),Z1206,Z1206⟩,⟨(R u108 Z2203 108),Z6976,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2926 57),(R (R Z7772 u52 52) u116 116),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u30 Z681 30),Z4252,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R (R Z1496 u89 89) u94 94),Z5101,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨Z2362,Z7165,Z2362,Z2362⟩,Z3251⟩,⟨⟨Z809,Z4528,Z809,Z809⟩,⟨(R Z1734 u38 38),Z5751,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2525 121),Z7428,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3465⟩⟩,⟨⟨⟨Z161,Z3791,Z161,Z161⟩,⟨(R Z1039 u116 116),Z4730,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R (R Z2037 u8 8) u38 38),Z6860,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨Z2808,(R (R Z7624 u21 21) u85 85),Z2808,Z2808⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4040 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1240,(R (R Z4845 u8 8) u72 72),Z1240,Z1240⟩,⟨(R u108 Z2261 108),Z7025,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z2954 57),(R (R Z7808 u52 52) u116 116),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z725,Z4334,Z725,Z725⟩,⟨(R u30 Z1514 30),Z5189,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2392,(R (R Z7326 u21 21) u85 85),Z2392,Z2392⟩,(R u64 Z3273 64)⟩,⟨⟨(R u65 Z872 65),Z4574,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1811,Z6716,Z1811,Z1811⟩,⟨Z2584,(R (R Z7464 u52 52) u116 116),Z2584,Z2584⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z925,Z4622,Z925,Z925⟩,⟨(R u37 Z1880 37),Z6776,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2645 u116 116) u123 123),Z7525,(R (R Z2645 u116 116) u123 123),(R (R Z2645 u116 116) u123 123)⟩⟩,⟨⟨(R Z272 u38 38),Z3861,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1144 u85 85),(R (R Z4762 u8 8) u72 72),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2134,Z6926,Z2134,Z2134⟩,⟨(R Z2853 u103 103),Z7675,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R u74 Z603 74),Z4122,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1388 91),(R (R Z4872 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2290 37),(R (R Z7078 u52 52) u116 116),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u121 Z3137 121)⟩,⟨⟨Z763,Z4444,Z763,Z763⟩,⟨(R u91 Z1591 91),Z5457,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2435,Z7365,Z2435,Z2435⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3696,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z964 91),Z4668,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1933 101),(R (R Z6808 u21 21) u85 85),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2766,(R (R Z7569 u21 21) u85 85),Z2766,Z2766⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z3986 u8 8) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1183,(R (R Z4793 u8 8) u72 72),Z1183,Z1183⟩,⟨Z2160,Z6956,Z2160,Z2160⟩,⟨(R Z2882 u52 52),Z7746,(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨Z654,Z4202,Z654,Z654⟩,⟨(R u91 Z1424 91),(R (R Z4902 u8 8) u72 72),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2335,Z7132,Z2335,Z2335⟩,Z3175⟩,⟨⟨Z783,Z4494,Z783,Z783⟩,⟨(R (R Z1656 u94 94) u128 128),Z5662,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2470,(R (R Z7407 u52 52) u116 116),Z2470,Z2470⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3752,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1006,Z4706,Z1006,Z1006⟩,⟨(R u37 Z1971 37),Z6840,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2796,(R (R Z7602 u21 21) u85 85),Z2796,Z2796⟩⟩,⟨⟨(R u74 Z506 74),(R (R Z4018 u8 8) u72 72),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1219,(R (R Z4815 u8 8) u72 72),Z1219,Z1219⟩,⟨(R Z2222 u123 123),Z6995,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u121 Z2933 121),Z7784,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u30 Z691 30),Z4274,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u30 Z1502 30),Z5127,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2369,(R (R Z7294 u21 21) u85 85),Z2369,Z2369⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z816,Z4537,Z816,Z816⟩,⟨Z1760,Z5848,Z1760,Z1760⟩,⟨Z2541,Z7445,Z2541,Z2541⟩,Z3475⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3813,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u30 Z1106 30),(R (R Z4740 u8 8) u72 72),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z2054,Z6872,Z2054,Z2054⟩,⟨Z2817,Z7643,Z2817,Z2817⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4048 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1249,(R (R Z4849 u8 8) u72 72),Z1249,Z1249⟩,⟨(R u108 Z2265 108),(R (R Z7032 u52 52) u116 116),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2975 121),Z7815,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z732,Z4348,Z732,Z732⟩,⟨(R u30 Z1520 30),Z5226,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2404,(R (R Z7330 u21 21) u85 85),Z2404,Z2404⟩,(R u64 Z3277 64)⟩,⟨⟨Z887,Z4582,Z887,Z887⟩,⟨(R Z1817 u103 103),Z6723,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2588 u116 116),(R (R Z7479 u52 52) u116 116),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3577,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z906,Z4594,Z906,Z906⟩,⟨Z1831,Z6738,Z1831,Z1831⟩,⟨Z2594,Z7486,Z2594,Z2594⟩⟩,⟨⟨(R Z193 u72 72),Z3824,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1111,(R (R Z4751 u8 8) u72 72),Z1111,Z1111⟩,⟨(R (R Z2062 u72 72) u103 103),Z6885,(R (R Z2062 u72 72) u103 103),(R (R Z2062 u72 72) u103 103)⟩,⟨Z2829,Z7650,Z2829,Z2829⟩⟩,⟨⟨Z582,Z4082,Z582,Z582⟩,⟨Z1307,(R (R Z4854 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u108 Z2270 108),Z7058,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z2980 121),(R (R Z7843 u52 52) u116 116),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z747,Z4390,Z747,Z747⟩,⟨(R u27 Z1559 27),Z5266,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2414,(R (R Z7339 u52 52) u116 116),Z2414,Z2414⟩,(R u64 Z3282 64)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3645,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z930,Z4642,Z930,Z930⟩,⟨(R u101 Z1890 101),Z6785,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u37 Z2712 37),Z7537,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z298,Z3868,Z298,Z298⟩,⟨Z1154,(R (R Z4767 u8 8) u72 72),Z1154,Z1154⟩,⟨(R u108 Z2144 108),Z6934,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2859,(R (R Z7683 u52 52) u116 116),Z2859,Z2859⟩⟩,⟨⟨Z608,Z4158,Z608,Z608⟩,⟨(R u27 Z1397 27),(R (R Z4885 u8 8) u72 72),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2307 101),(R (R Z7097 u21 21) u85 85),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3149 121)⟩,⟨⟨Z770,Z4456,Z770,Z770⟩,⟨Z1603,Z5492,Z1603,Z1603⟩,⟨Z2444,Z7383,Z2444,Z2444⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z977 91),Z4682,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1938 101),(R (R (R (R Z6814 u21 21) u52 52) u85 85) u116 116),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R Z2779 u38 38),(R (R Z7575 u21 21) u85 85),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z3994 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1196 u85 85),(R (R Z4800 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R Z2191 u44 44) u59 59),(R (R Z6966 u21 21) u85 85),(R (R Z2191 u44 44) u59 59),(R (R Z2191 u44 44) u59 59)⟩,⟨(R (R Z2906 u116 116) u128 128),(R (R Z7759 u52 52) u116 116),(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩⟩,⟨⟨Z670,Z4226,Z670,Z670⟩,⟨(R u91 Z1429 91),Z5081,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2348,Z7139,Z2348,Z2348⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨(R Z798 u8 8),Z4512,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5736,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2485 u128 128),(R (R Z7417 u21 21) u85 85),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3775,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1021,Z4716,Z1021,Z1021⟩,⟨Z2016,Z6848,Z2016,Z2016⟩,⟨Z2801,(R (R Z7609 u21 21) u85 85),Z2801,Z2801⟩⟩,⟨⟨(R u74 Z511 74),(R (R Z4028 u8 8) u72 72),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1228,(R (R Z4828 u8 8) u72 72),Z1228,Z1228⟩,⟨(R u108 Z2254 108),Z7010,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z2946,(R (R Z7791 u52 52) u116 116),Z2946,Z2946⟩⟩,⟨⟨(R u74 Z704 74),Z4298,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u30 Z1507 30),Z5147,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2378,Z7304,Z2378,Z2378⟩,(R u64 Z3266 64)⟩,⟨⟨Z826,Z4548,Z826,Z826⟩,⟨Z1770,Z5860,Z1770,Z1770⟩,⟨Z2561,Z7451,Z2561,Z2561⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3602,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z913,Z4608,Z913,Z913⟩,⟨Z1851,(R (R Z6766 u21 21) u85 85),Z1851,Z1851⟩,⟨(R (R Z2618 u52 52) u59 59),(R (R Z7493 u21 21) u85 85),(R (R Z2618 u52 52) u59 59),(R (R Z2618 u52 52) u59 59)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3835,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u30 Z1115 30),(R (R Z4755 u8 8) u72 72),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u121 Z2096 121),Z6895,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2837,Z7657,Z2837,Z2837⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z4108,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u74 Z1353 74),(R (R Z4858 u8 8) u72 72),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u108 Z2274 108),Z7066,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R (R (R Z3076 u44 44) u52 52) u59 59)⟩,⟨⟨Z754,Z4414,Z754,Z754⟩,⟨(R u27 Z1571 27),Z5401,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2424,Z7356,Z2424,Z2424⟩,(R u64 Z3289 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3666,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z934,Z4652,Z934,Z934⟩,⟨(R u101 Z1898 101),Z6790,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2734 101),Z7543,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z323 u8 8),Z3891,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1168,(R (R Z4780 u8 8) u72 72),Z1168,Z1168⟩,⟨(R u74 Z2152 74),Z6940,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u64 Z2867 64),(R (R Z7737 u52 52) u116 116),(R u64 Z2867 64),(R u64 Z2867 64)⟩⟩,⟨⟨Z618,Z4173,Z618,Z618⟩,⟨(R u27 Z1401 27),(R (R Z4890 u8 8) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2316 101),(R (R Z7105 u21 21) u85 85),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u64 Z3161 64)⟩,⟨⟨Z774,Z4466,Z774,Z774⟩,⟨(R u64 (R u30 Z1622 30) 64),Z5507,(R u64 (R u30 Z1622 30) 64),(R u64 (R u30 Z1622 30) 64)⟩,⟨(R u64 Z2451 64),(R (R Z7388 u52 52) u116 116),(R u64 Z2451 64),(R u64 Z2451 64)⟩,Z3376⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3722,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z989,Z4690,Z989,Z989⟩,⟨Z1957,Z6821,Z1957,Z1957⟩,⟨Z2784,(R (R Z7592 u21 21) u85 85),Z2784,Z2784⟩⟩,⟨⟨(R u74 Z492 74),(R (R Z4004 u8 8) u72 72),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1201,(R (R Z4806 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u108 Z2197 108),Z6972,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R (R Z2910 u116 116) u128 128),Z7766,(R (R Z2910 u116 116) u128 128),(R (R Z2910 u116 116) u128 128)⟩⟩,⟨⟨Z675,Z4242,Z675,Z675⟩,⟨Z1489,Z5091,Z1489,Z1489⟩,⟨(R Z2354 u38 38),Z7160,(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R (R Z3210 u94 94) u128 128)⟩,⟨⟨Z804,Z4520,Z804,Z804⟩,⟨Z1712,Z5748,Z1712,Z1712⟩,⟨(R u121 Z2516 121),(R (R Z7421 u21 21) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3784,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1032,Z4724,Z1032,Z1032⟩,⟨(R (R Z2033 u8 8) u38 38),Z6857,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2805,(R (R Z7620 u21 21) u85 85),Z2805,Z2805⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4034 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1234,(R (R Z4838 u8 8) u72 72),Z1234,Z1234⟩,⟨(R u108 Z2258 108),Z7014,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z2950 57),(R (R Z7804 u52 52) u116 116),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u74 Z715 74),Z4320,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u30 Z1511 30),Z5176,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2382,(R (R Z7322 u21 21) u85 85),Z2382,Z2382⟩,(R u64 Z3270 64)⟩,⟨⟨(R (R Z852 u21 21) u25 25),Z4558,(R (R Z852 u21 21) u25 25),(R (R Z852 u21 21) u25 25)⟩,⟨Z1791,Z5871,Z1791,Z1791⟩,⟨Z2573,Z7459,Z2573,Z2573⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z921,Z4616,Z921,Z921⟩,⟨(R u108 Z1862 108),Z6773,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R Z2641 u116 116) u123 123),(R (R Z7499 u21 21) u85 85),(R (R Z2641 u116 116) u123 123),(R (R Z2641 u116 116) u123 123)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3854,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1140,(R (R Z4759 u8 8) u72 72),Z1140,Z1140⟩,⟨Z2112,(R (R Z6919 u21 21) u85 85),Z2112,Z2112⟩,⟨Z2845,Z7664,Z2845,Z2845⟩⟩,⟨⟨Z596,Z4116,Z596,Z596⟩,⟨(R u91 Z1380 91),(R (R Z4866 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2281 37),Z7074,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u57 Z3111 57)⟩,⟨⟨Z759,Z4434,Z759,Z759⟩,⟨(R u91 Z1585 91),Z5441,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2432 u103 103),Z7360,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3691,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u27 Z941 27),Z4662,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1903 101),Z6803,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2753,(R (R Z7561 u52 52) u116 116),Z2753,Z2753⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z3980 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1180,(R (R Z4788 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u108 Z2157 108),Z6944,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u64 Z2874 64),Z7743,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨Z645,Z4186,Z645,Z645⟩,⟨(R u91 Z1421 91),(R (R Z4899 u8 8) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2325,Z7115,Z2325,Z2325⟩,(R u64 Z3172 64)⟩,⟨⟨Z778,Z4478,Z778,Z778⟩,⟨(R Z1653 u94 94),Z5606,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2465,(R (R Z7393 u52 52) u116 116),Z2465,Z2465⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3747,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1000,Z4698,Z1000,Z1000⟩,⟨(R u37 Z1962 37),Z6826,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2793,(R (R Z7599 u21 21) u85 85),Z2793,Z2793⟩⟩,⟨⟨(R u74 Z501 74),(R (R Z4012 u8 8) u72 72),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1208,(R (R Z4810 u8 8) u72 72),Z1208,Z1208⟩,⟨(R u108 Z2205 108),(R (R Z6978 u52 52) u116 116),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z7773,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨(R u30 Z685 30),Z4262,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R (R (R Z1498 u85 85) u89 89) u94 94),Z5115,(R (R (R Z1498 u85 85) u89 89) u94 94),(R (R (R Z1498 u85 85) u89 89) u94 94)⟩,⟨Z2365,(R (R Z7167 u52 52) u116 116),Z2365,Z2365⟩,Z3252⟩,⟨⟨Z810,Z4530,Z810,Z810⟩,⟨(R Z1735 u38 38),Z5752,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2529 121),(R (R Z7430 u52 52) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3469⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3792,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1040 u116 116),Z4732,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z2048,Z6869,Z2048,Z2048⟩,⟨Z2810,(R (R Z7625 u21 21) u85 85),Z2810,Z2810⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4042 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1242,(R (R Z4846 u8 8) u72 72),Z1242,Z1242⟩,⟨(R u108 Z2262 108),(R (R Z7027 u52 52) u116 116),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z2955 57),Z7809,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z726,Z4338,Z726,Z726⟩,⟨(R u30 Z1515 30),Z5190,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2395,(R (R Z7327 u21 21) u85 85),Z2395,Z2395⟩,(R u64 Z3274 64)⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z4576,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R Z1812 u103 103),(R (R Z6718 u21 21) u85 85),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2585,(R (R Z7475 u52 52) u116 116),Z2585,Z2585⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z926,Z4626,Z926,Z926⟩,⟨(R u37 Z1881 37),Z6777,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2646 u123 123),(R (R Z7527 u52 52) u116 116),(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨(R Z294 u72 72),Z3862,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R Z1145 u85 85) u94 94),(R (R Z4763 u8 8) u72 72),(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R (R Z2139 u10 10) u44 44),Z6927,(R (R Z2139 u10 10) u44 44),(R (R Z2139 u10 10) u44 44)⟩,⟨(R Z2855 u103 103),Z7676,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z4126,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u91 Z1390 91),(R (R Z4874 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2291 37),Z7079,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3138 121)⟩,⟨⟨Z764,Z4446,Z764,Z764⟩,⟨(R u91 Z1592 91),Z5460,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2437,(R (R Z7366 u52 52) u116 116),Z2437,Z2437⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3707,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z967 91),Z4670,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1934 101),(R (R Z6809 u21 21) u85 85),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R Z2774 u38 38),(R (R Z7570 u21 21) u85 85),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R (R Z429 u10 10) u25 25),(R (R Z3988 u8 8) u72 72),(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,⟨Z1184,(R (R Z4795 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u74 Z2161 74),(R (R Z6959 u21 21) u85 85),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨Z2888,Z7754,Z2888,Z2888⟩⟩,⟨⟨Z665,Z4210,Z665,Z665⟩,⟨(R u91 Z1425 91),(R (R Z4903 u8 8) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2336,(R (R Z7133 u52 52) u116 116),Z2336,Z2336⟩,(R u30 Z3178 30)⟩,⟨⟨Z784,Z4498,Z784,Z784⟩,⟨(R Z1657 u128 128),Z5715,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u108 Z2472 108),(R (R Z7411 u21 21) u85 85),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3754,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1011 u52 52),Z4708,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u37 Z1972 37),Z6842,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2797,(R (R Z7603 u21 21) u85 85),Z2797,Z2797⟩⟩,⟨⟨(R u74 Z507 74),(R (R Z4020 u8 8) u72 72),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R Z1222 u8 8),(R (R Z4822 u8 8) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2250 108),(R (R Z6997 u52 52) u116 116),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2939 121),Z7785,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u74 Z698 74),Z4278,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u30 Z1503 30),Z5136,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2371,Z7297,Z2371,Z2371⟩,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z819,Z4538,Z819,Z819⟩,⟨Z1761,Z5849,Z1761,Z1761⟩,⟨Z2547,Z7447,Z2547,Z2547⟩,Z3477⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3814,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1107,(R (R Z4741 u8 8) u72 72),Z1107,Z1107⟩,⟨(R Z2058 u103 103),(R (R Z6874 u52 52) u116 116),(R Z2058 u103 103),(R Z2058 u103 103)⟩,⟨Z2819,Z7646,Z2819,Z2819⟩⟩,⟨⟨(R u91 Z558 91),Z4064,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1250 u72 72),(R (R Z4850 u8 8) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u108 Z2266 108),Z7034,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2976 121),(R (R Z7833 u52 52) u116 116),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z733,Z4354,Z733,Z733⟩,⟨(R u30 Z1524 30),Z5231,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2406,Z7333,Z2406,Z2406⟩,(R u64 Z3278 64)⟩,⟨⟨Z890,Z4584,Z890,Z890⟩,⟨Z1818,Z6725,Z1818,Z1818⟩,⟨(R Z2589 u116 116),Z7480,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3578,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z908,Z4596,Z908,Z908⟩,⟨Z1845,(R (R Z6744 u52 52) u116 116),Z1845,Z1845⟩,⟨Z2606,(R (R Z7489 u21 21) u85 85),Z2606,Z2606⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3826,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u30 Z1112 30),(R (R Z4752 u8 8) u72 72),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u57 Z2067 57),Z6886,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2830,Z7652,Z2830,Z2830⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4094,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R (R Z1331 u10 10) u25 25),(R (R Z4855 u8 8) u72 72),(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨(R u108 Z2271 108),Z7062,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z2981 121),(R (R Z7844 u52 52) u116 116),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z751,Z4402,Z751,Z751⟩,⟨(R u27 Z1564 27),Z5323,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2415,Z7340,Z2415,Z2415⟩,(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3651,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z931,Z4644,Z931,Z931⟩,⟨(R u101 Z1891 101),Z6787,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u37 Z2714 37),Z7540,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z300,Z3875,Z300,Z300⟩,⟨Z1156,(R (R Z4773 u8 8) u72 72),Z1156,Z1156⟩,⟨(R u108 Z2145 108),Z6936,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u64 Z2861 64),Z7733,(R u64 Z2861 64),(R u64 Z2861 64)⟩⟩,⟨⟨(R u108 Z609 108),Z4160,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1398 27),(R (R Z4886 u8 8) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2310 101),(R (R Z7101 u21 21) u85 85),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3150 121)⟩,⟨⟨Z771,Z4458,Z771,Z771⟩,⟨Z1606,Z5493,Z1606,Z1606⟩,⟨(R u64 Z2445 64),(R (R Z7384 u52 52) u116 116),(R u64 Z2445 64),(R u64 Z2445 64)⟩,Z3372⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3718,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u91 Z979 91),Z4684,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1939 101),(R (R Z6816 u21 21) u85 85),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2780,(R (R Z7576 u21 21) u85 85),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z3998 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1197 u85 85),(R (R Z4801 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R (R (R Z6967 u21 21) u52 52) u85 85) u116 116),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨(R (R Z2907 u116 116) u128 128),Z7760,(R (R Z2907 u116 116) u128 128),(R (R Z2907 u116 116) u128 128)⟩⟩,⟨⟨Z671,Z4230,Z671,Z671⟩,⟨(R u91 Z1430 91),Z5086,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2350 u38 38),Z7140,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R Z799 u8 8),Z4514,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5737,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u57 Z2490 57),(R (R Z7418 u21 21) u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3776,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1026,Z4718,Z1026,Z1026⟩,⟨Z2019,Z6850,Z2019,Z2019⟩,⟨Z2802,(R (R Z7610 u21 21) u85 85),Z2802,Z2802⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4030 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1229,(R (R Z4831 u8 8) u72 72),Z1229,Z1229⟩,⟨(R u108 Z2255 108),Z7011,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z2947 57),(R (R Z7792 u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z708 74),Z4300,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u30 Z1508 30),Z5153,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2379,Z7305,Z2379,Z2379⟩,(R u64 Z3267 64)⟩,⟨⟨(R Z827 u72 72),Z4550,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1773,Z5862,Z1773,Z1773⟩,⟨(R Z2563 u52 52),Z7455,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3603,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z914,Z4610,Z914,Z914⟩,⟨(R u108 Z1853 108),Z6767,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2619 u52 52) u59 59),(R (R Z7495 u21 21) u85 85),(R (R Z2619 u52 52) u59 59),(R (R Z2619 u52 52) u59 59)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3839,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1133,(R (R Z4756 u8 8) u72 72),Z1133,Z1133⟩,⟨(R u121 Z2102 121),(R (R Z6897 u52 52) u116 116),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2839,Z7661,Z2839,Z2839⟩⟩,⟨⟨(R u74 Z592 74),Z4110,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R (R Z1355 u89 89) u94 94),(R (R Z4861 u8 8) u72 72),(R (R Z1355 u89 89) u94 94),(R (R Z1355 u89 89) u94 94)⟩,⟨(R u108 Z2275 108),Z7068,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u108 Z3094 108)⟩,⟨⟨Z755,Z4420,Z755,Z755⟩,⟨(R u27 Z1572 27),Z5415,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2427,Z7357,Z2427,Z2427⟩,(R u64 Z3290 64)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3670,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z935,Z4654,Z935,Z935⟩,⟨(R u101 Z1899 101),(R (R Z6793 u21 21) u85 85),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2738 101),(R (R Z7553 u52 52) u116 116),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z324 u8 8),(R (R Z3974 u8 8) u72 72),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1169 u21 21),(R (R Z4783 u8 8) u72 72),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u108 Z2154 108),Z6941,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u64 Z2868 64),Z7738,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨Z621,Z4174,Z621,Z621⟩,⟨(R u27 Z1402 27),(R (R Z4892 u8 8) u72 72),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2317 101),Z7108,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u64 (R u30 Z3162 30) 64)⟩,⟨⟨Z775,Z4468,Z775,Z775⟩,⟨(R u64 Z1626 64),Z5508,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u64 Z2455 64),Z7389,(R u64 Z2455 64),(R u64 Z2455 64)⟩,Z3378⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3742,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z990,Z4692,Z990,Z990⟩,⟨(R u37 Z1959 37),Z6823,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2790,(R (R (R (R Z7593 u21 21) u52 52) u85 85) u116 116),Z2790,Z2790⟩⟩,⟨⟨(R u74 Z495 74),(R (R Z4006 u8 8) u72 72),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1202,(R (R Z4807 u8 8) u72 72),Z1202,Z1202⟩,⟨(R u108 Z2198 108),Z6973,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R (R Z2911 u116 116) u128 128),Z7770,(R (R Z2911 u116 116) u128 128),(R (R Z2911 u116 116) u128 128)⟩⟩,⟨⟨(R u30 Z679 30),Z4246,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R (R (R Z1494 u85 85) u89 89) u94 94),Z5095,(R (R (R Z1494 u85 85) u89 89) u94 94),(R (R (R Z1494 u85 85) u89 89) u94 94)⟩,⟨(R Z2355 u38 38),Z7161,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3211⟩,⟨⟨Z806,Z4522,Z806,Z806⟩,⟨Z1726,Z5749,Z1726,Z1726⟩,⟨(R u121 Z2519 121),Z7424,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3786,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1037 u116 116),Z4726,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R Z2034 u8 8) u38 38),Z6858,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨Z2806,(R (R Z7621 u21 21) u85 85),Z2806,Z2806⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4036 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1236,(R (R Z4839 u8 8) u72 72),Z1236,Z1236⟩,⟨(R u108 Z2259 108),Z7022,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z2951 57),Z7805,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z721 u94 94),Z4326,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u30 Z1512 30),Z5177,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2388,(R (R Z7323 u21 21) u85 85),Z2388,Z2388⟩,(R u64 Z3271 64)⟩,⟨⟨(R u65 Z859 65),Z4562,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1799,Z5872,Z1799,Z1799⟩,⟨Z2574,Z7462,Z2574,Z2574⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z922,Z4618,Z922,Z922⟩,⟨(R Z1867 u116 116),Z6774,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R Z2642 u116 116) u123 123),Z7502,(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3858,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R (R Z1142 u85 85) u94 94),(R (R Z4760 u8 8) u72 72),(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨Z2117,Z6923,Z2117,Z2117⟩,⟨Z2847,Z7673,Z2847,Z2847⟩⟩,⟨⟨(R u108 Z600 108),Z4118,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1381 91),(R (R Z4867 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2284 37),Z7076,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 Z3132 121)⟩,⟨⟨Z760,Z4438,Z760,Z760⟩,⟨(R u91 Z1586 91),Z5443,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2433 u103 103),Z7362,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3331⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3692,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u27 Z945 27),Z4664,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R u101 Z1904 101) u103 103),Z6804,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨Z2755,(R (R Z7562 u52 52) u116 116),Z2755,Z2755⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z3982 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1181,(R (R Z4789 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u108 (R u74 Z2158 74) 108),Z6953,(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨Z2875,(R (R Z7744 u52 52) u116 116),Z2875,Z2875⟩⟩,⟨⟨Z647,Z4190,Z647,Z647⟩,⟨(R u91 Z1422 91),(R (R Z4900 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2329,Z7128,Z2329,Z2329⟩,(R u64 (R u30 Z3173 30) 64)⟩,⟨⟨Z780,Z4482,Z780,Z780⟩,⟨(R (R Z1654 u94 94) u128 128),Z5656,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u108 Z2466 108),Z7395,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3749,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1001,Z4702,Z1001,Z1001⟩,⟨(R u37 Z1969 37),Z6827,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2794,(R (R Z7600 u21 21) u85 85),Z2794,Z2794⟩⟩,⟨⟨(R u74 Z504 74),(R (R Z4014 u8 8) u72 72),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1214,(R (R Z4811 u8 8) u72 72),Z1214,Z1214⟩,⟨Z2207,Z6992,Z2207,Z2207⟩,⟨(R u121 Z2931 121),Z7774,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z686,Z4266,Z686,Z686⟩,⟨(R (R Z1499 u85 85) u89 89),Z5116,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2367,(R (R Z7168 u52 52) u116 116),Z2367,Z2367⟩,Z3257⟩,⟨⟨Z813,Z4532,Z813,Z813⟩,⟨(R Z1737 u38 38),Z5772,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u121 Z2532 121),Z7431,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3470⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3810,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1041 u116 116),(R (R Z4733 u8 8) u72 72),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z2049,(R (R Z6870 u52 52) u116 116),Z2049,Z2049⟩,⟨Z2813,(R (R (R (R Z7627 u21 21) u52 52) u85 85) u116 116),Z2813,Z2813⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4044 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1245,(R (R Z4847 u8 8) u72 72),Z1245,Z1245⟩,⟨(R u108 Z2263 108),Z7029,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2973 121),Z7810,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z727,Z4340,Z727,Z727⟩,⟨(R u30 Z1517 30),Z5191,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2401,(R (R (R (R Z7328 u21 21) u52 52) u85 85) u116 116),Z2401,Z2401⟩,(R u64 Z3275 64)⟩,⟨⟨Z883,Z4578,Z883,Z883⟩,⟨(R Z1813 u103 103),Z6721,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2586,Z7476,Z2586,Z2586⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z927,Z4634,Z927,Z927⟩,⟨(R u37 Z1882 37),(R (R Z6780 u21 21) u85 85),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2700,Z7529,Z2700,Z2700⟩⟩,⟨⟨(R Z295 u72 72),Z3863,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R Z1146 u85 85) u94 94),(R (R Z4764 u8 8) u72 72),(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R (R Z2140 u10 10) u44 44),(R (R Z6928 u52 52) u116 116),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R Z2856 u103 103),(R (R Z7678 u52 52) u116 116),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R u74 Z605 74),Z4146,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z4876 u8 8) u72 72),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u37 Z2294 37),Z7080,(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u121 Z3142 121)⟩,⟨⟨Z765,Z4448,Z765,Z765⟩,⟨(R u91 Z1596 91),Z5461,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u64 Z2438 64),Z7371,(R u64 Z2438 64),(R u64 Z2438 64)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3708,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z970 91),Z4672,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1935 101),(R (R Z6810 u21 21) u85 85),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R Z2776 u38 38),(R (R Z7572 u21 21) u85 85),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z3990 u8 8) u72 72),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1193,(R (R Z4796 u8 8) u72 72),Z1193,Z1193⟩,⟨Z2170,(R (R Z6961 u21 21) u85 85),Z2170,Z2170⟩,⟨Z2889,(R (R Z7755 u52 52) u116 116),Z2889,Z2889⟩⟩,⟨⟨Z666,Z4214,Z666,Z666⟩,⟨(R u91 Z1426 91),Z5062,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2341,Z7134,Z2341,Z2341⟩,Z3192⟩,⟨⟨Z789,Z4500,Z789,Z789⟩,⟨(R (R Z1658 u94 94) u128 128),Z5730,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u108 Z2474 108),(R (R Z7413 u21 21) u85 85),(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3401⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1014 u52 52),Z4710,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 Z1973 37),Z6843,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2798,(R (R Z7606 u21 21) u85 85),Z2798,Z2798⟩⟩,⟨⟨(R u74 Z508 74),(R (R Z4022 u8 8) u72 72),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R Z1224 u8 8),(R (R Z4824 u8 8) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u108 Z2251 108),Z6999,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2940 121),(R (R Z7787 u52 52) u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z699,Z4280,Z699,Z699⟩,⟨(R u30 Z1504 30),Z5141,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2374,Z7299,Z2374,Z2374⟩,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z822,Z4540,Z822,Z822⟩,⟨Z1762,Z5850,Z1762,Z1762⟩,⟨Z2551,Z7448,Z2551,Z2551⟩,Z3489⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3816,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1108,(R (R Z4744 u8 8) u72 72),Z1108,Z1108⟩,⟨(R (R Z2059 u72 72) u103 103),Z6875,(R (R Z2059 u72 72) u103 103),(R (R Z2059 u72 72) u103 103)⟩,⟨Z2821,Z7647,Z2821,Z2821⟩⟩,⟨⟨Z560,Z4068,Z560,Z560⟩,⟨(R Z1251 u72 72),(R (R Z4851 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u108 Z2267 108),Z7054,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2977 121),Z7834,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z739,Z4358,Z739,Z739⟩,⟨(R u30 Z1526 30),Z5258,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2407,Z7335,Z2407,Z2407⟩,(R u64 Z3279 64)⟩,⟨⟨Z894,Z4586,Z894,Z894⟩,⟨Z1819,Z6726,Z1819,Z1819⟩,⟨(R Z2590 u116 116),Z7481,(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3572⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33510 ok33510)
