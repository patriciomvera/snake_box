import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s41021 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 115457138711701987074490430) (lf 8707755003485306273824) (lf 57349)) (node (lf 1351717) (lf 954870334661230632) (lf 1351717) (lf 1351717)) (node (lf 11585104751533025091634) (lf 8265006121918684200988) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 141302345474209) (lf 6051162634893771505672) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 7379454317793297612932) (lf 3211529) (lf 130853293113386) (lf 7379454317793297612932)) (node (lf 128104447402121) (lf 963886881576763476) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115288670369) (lf 9298167911833444024360) (lf 106115288670369) (lf 106115288670369)) (node (lf 62129454227497) (lf 8781587002582412951560) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10268893319) (lf 3359035) (lf 140751448047696) (lf 10268893319)) (node (lf 792728653582860428) (lf 94569274638376) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698602707) (lf 8486529196882861523002) (lf 14698602707) (lf 14698602707)) (node (lf 139654017663150) (lf 127552744914956) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 121506840682637) (lf 3252619) (lf 121506840682637) (lf 121506840682637)) (node (lf 417827) (lf 136353804124246) (lf 417827) (lf 417827)) (node (lf 8389369941) (lf 1112518859862933518) (lf 8389369941) (lf 8389369941)) (node (lf 16443547829) (lf 7674611227969055965204) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1597603) (lf 70927023841401) (lf 6494019616045590200356) (lf 1597603)) (node (lf 99517413531813) (lf 107213927350316) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738221977645) (lf 1035913683719208988) (lf 35738221977645) (lf 35738221977645)) (node (lf 64328745918501) (lf 8117233999950018412552) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 1215997190170861574) (lf 3178773) (lf 11811651632) (lf 1215997190170861574)) (node (lf 8560118009301034107016) (lf 125357412712548) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1468220762355195910) (lf 9297969755648862617644) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 136904835899561) (lf 639588116927201292) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10268893333) (lf 3227975) (lf 8117504250012521594950) (lf 10268893333)) (node (lf 97318524510351) (lf 105564659515436) (lf 97318524510351) (lf 97318524510351)) (node (lf 12618104422856248672278) (lf 9372081002112122585152) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 70926084186193) (lf 9445723834631716569100) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 105014166282383) (lf 3359103) (lf 105014166282383) (lf 105014166282383)) (node (lf 1098979476296319140) (lf 17046683760) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 69825498701911) (lf 12013928496) (lf 69825498701911) (lf 69825498701911)) (node (lf 13872528070710259417144) (lf 127553281785876) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 1105927) (lf 70926621089889) (lf 120957285662756) (lf 1105927)) (node (lf 1368103) (lf 1008913530995081268) (lf 1368103) (lf 1368103)) (node (lf 4362592287) (lf 783713204097630238) (lf 4362592287) (lf 4362592287)) (node (lf 1892455) (lf 93467615510536) (lf 1892455) (lf 1892455))) (node (node (lf 29138736029715) (lf 3293473) (lf 8191345257408394657840) (lf 29138736029715)) (node (lf 1417261) (lf 94568200896536) (lf 1417261) (lf 1417261)) (node (lf 128107132035271) (lf 1026915280557473836) (lf 128107132035271) (lf 128107132035271)) (node (lf 15772442795) (lf 87970325725196) (lf 15772442795) (lf 15772442795))) (node (node (lf 12550660253) (lf 3162463) (lf 8707863116264642429008) (lf 12550660253)) (node (lf 8781442908838841073806) (lf 102266661453876) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15101255833) (lf 9150621013826612281444) (lf 15101255833) (lf 15101255833)) (node (lf 2056437) (lf 7674638246268285353998) (lf 2056437) (lf 2056437))) (node (node (lf 53328528793625) (lf 13423370312) (lf 53328528793625) (lf 53328528793625)) (node (lf 1466519) (lf 8265006119719660945432) (lf 1466519) (lf 1466519)) (node (lf 1144037465621446814) (lf 15570722920) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 16980598971) (lf 8560289130689348747284) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13356032135) (lf 141303956119745) (lf 96768432144426) (lf 13356032135)) (node (lf 26940786663433) (lf 1144021520219095098) (lf 26940786663433) (lf 26940786663433)) (node (lf 17114325151) (lf 8264952085320225423400) (lf 17114325151) (lf 17114325151)) (node (lf 9076843046387410583718) (lf 108860778528776) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 117108525703317) (lf 3326251) (lf 1044943972181000252) (lf 117108525703317)) (node (lf 59926672416781) (lf 123155772080156) (lf 59926672416781) (lf 59926672416781)) (node (lf 663565) (lf 8265006135112823734324) (lf 663565) (lf 663565)) (node (lf 1135037413930598572) (lf 792710504258076684) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 33537319477261) (lf 3424615) (lf 9445804943405474496604) (lf 33537319477261)) (node (lf 91882494649641645491191848) (lf 125357211287616) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1117010369560772760) (lf 135799081762828) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 8121131093) (lf 8781695092272004923406) (lf 8121131093) (lf 8121131093))) (node (node (lf 123708011454617) (lf 1116999920173121560) (lf 123708011454617) (lf 123708011454617)) (node (lf 8120639513) (lf 6641602571436743295004) (lf 8120639513) (lf 8120639513)) (node (lf 12987084341976316379168) (lf 1071971072536854608) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 141304224768221) (lf 8560081971703559094304) (lf 141304224768221) (lf 141304224768221))))) (node (node (node (node (lf 286727) (lf 141304358887647) (lf 8707800039481580060704) (lf 286727)) (node (lf 55528894341157) (lf 107213658914856) (lf 55528894341157) (lf 55528894341157)) (node (lf 16845856939) (lf 900805694897848348) (lf 16845856939) (lf 16845856939)) (node (lf 141302345375905) (lf 76974940848136) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 3020136461) (lf 3326217) (lf 8781541985277836836906) (lf 3020136461)) (node (lf 101716168319113) (lf 1117009268907638868) (lf 101716168319113) (lf 101716168319113)) (node (lf 869299194036617376) (lf 9150611973642008690728) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 66528037642313) (lf 8707854069482969071624) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10671546503) (lf 3178813) (lf 130856648556636) (lf 10671546503)) (node (lf 1062946280693858444) (lf 105564391079976) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12544308438262509879316) (lf 900825486107148352) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 70926084202605) (lf 7674737324360576057356) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 18144022421519) (lf 3449251) (lf 18144022421519) (lf 18144022421519)) (node (lf 1466531) (lf 15033303136) (lf 1466531) (lf 1466531)) (node (lf 123709890977949) (lf 12013797408) (lf 123709890977949) (lf 123709890977949)) (node (lf 1040503) (lf 96766955749396) (lf 1040503) (lf 1040503)))) (node (node (node (lf 1409359877) (lf 70927023808625) (lf 8707628904894762926116) (lf 1409359877)) (node (lf 125906229469349) (lf 878300895061114926) (lf 125906229469349) (lf 125906229469349)) (node (lf 68723839311901) (lf 1144000075715706908) (lf 68723839311901) (lf 68723839311901)) (node (lf 13134604257418583777316) (lf 87970057289736) (lf 13134604257418583777316) (lf 13134604257418583777316))) (node (node (lf 11678236815) (lf 3293461) (lf 120958090969136) (lf 11678236815)) (node (lf 1342097980676988962) (lf 126456924340326) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 127007083520135) (lf 9298023798844391161900) (lf 127007083520135) (lf 127007083520135)) (node (lf 1117020816129425576) (lf 5903624713299868942348) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 88520954912905) (lf 3211601) (lf 8560280150977884684358) (lf 88520954912905)) (node (lf 105015240155279) (lf 11543642156) (lf 105015240155279) (lf 105015240155279)) (node (lf 14967038103) (lf 1026930673720262728) (lf 14967038103) (lf 14967038103)) (node (lf 70926084153393) (lf 8117234003248553295886) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 14966579351) (lf 3539327) (lf 14966579351) (lf 14966579351)) (node (lf 516153) (lf 6346382606463792283672) (lf 516153) (lf 516153)) (node (lf 1576329145255452758) (lf 2023484) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 16712114361) (lf 8117459186528457113620) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 4764803079) (lf 116061638510497148659695712) (lf 130852890460196) (lf 4764803079)) (node (lf 11342766243) (lf 1116999922052169780) (lf 11342766243) (lf 11342766243)) (node (lf 8523341883) (lf 1008893185466564638) (lf 8523341883) (lf 8523341883)) (node (lf 108203214782563847118798886) (lf 8707628889501600137224) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 46731190542357) (lf 3227941) (lf 8707863098672456384560) (lf 46731190542357)) (node (lf 59926672416811) (lf 138548666662936) (lf 59926672416811) (lf 59926672416811)) (node (lf 128106595147913) (lf 9150620983040286703660) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129722662957) (lf 9445453618654073847820) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 12550660243) (lf 3318163) (lf 9445777915210640457808) (lf 12550660243)) (node (lf 1450033) (lf 12080513076) (lf 1450033) (lf 1450033)) (node (lf 15101239497) (lf 9298276031209849946212) (lf 15101239497) (lf 15101239497)) (node (lf 2056439) (lf 1044913185855340558) (lf 2056439) (lf 2056439))) (node (node (lf 10625612834976808796184) (lf 15302418532) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1368215) (lf 9297870667660967264284) (lf 1368215) (lf 1368215)) (node (lf 70925010329693) (lf 15838666860) (lf 70925010329693) (lf 70925010329693)) (node (lf 16846250171) (lf 90170691190816) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 9740061028098481635332) (lf 1157564759124213952) (lf 8707655929791062081578) (lf 9740061028098481635332)) (node (lf 31338833158153) (lf 1008913531800387648) (lf 31338833158153) (lf 31338833158153)) (node (lf 35738221944865) (lf 8265006128515753967656) (lf 35738221944865) (lf 35738221944865)) (node (lf 62129454243941) (lf 127552476479496) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 6641530511650192507012) (lf 3244337) (lf 114362497499206) (lf 6641530511650192507012)) (node (lf 59927477723149) (lf 136349911810076) (lf 59927477723149) (lf 59927477723149)) (node (lf 1712209) (lf 8486511179185817124916) (lf 1712209) (lf 1712209)) (node (lf 62129856897071) (lf 8560081960708442816524) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 51129237020685) (lf 3342701) (lf 9445804944504986124382) (lf 51129237020685)) (node (lf 11216124835161333661736) (lf 138551351017536) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14832853203) (lf 16577036300) (lf 14832853203) (lf 14832853203)) (node (lf 8389566517) (lf 87970862596116) (lf 8389566517) (lf 8389566517))) (node (node (lf 1008911880453079196) (lf 107212853608476) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 16711622837) (lf 774704905331245084) (lf 16711622837) (lf 16711622837)) (node (lf 123710025212065) (lf 1112516666074136668) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304224653533) (lf 999887084515196960) (lf 141304224653533) (lf 141304224653533))))) (node (node (node (node (lf 1204357) (lf 140204578824383) (lf 8560280130087163756576) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 878297596391964716) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 35738222026781) (lf 8412724189696705167388) (lf 35738222026781) (lf 35738222026781)) (node (lf 15772459235) (lf 8707493781512778776584) (lf 15772459235) (lf 15772459235))) (node (node (lf 10470137988) (lf 3260685) (lf 8560280135584721895466) (lf 10470137988)) (node (lf 128105521225897) (lf 1117010368419266646) (lf 128105521225897) (lf 128105521225897)) (node (lf 9445602264933327044768) (lf 9371981909726180720680) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 108807456308923179341512744) (lf 8707863076682223829000) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1253401) (lf 3326269) (lf 130856782774366) (lf 1253401)) (node (lf 61026184060967) (lf 126455112319016) (lf 61026184060967) (lf 61026184060967)) (node (lf 121510330785941) (lf 9150593972437638709312) (lf 121510330785941) (lf 121510330785941)) (node (lf 62129856913489) (lf 8117504218126684389388) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 52228882882575) (lf 3187075) (lf 52228882882575) (lf 52228882882575)) (node (lf 33538661720085) (lf 126459138850916) (lf 33538661720085) (lf 33538661720085)) (node (lf 139103322218653) (lf 1112510064977739808) (lf 139103322218653) (lf 139103322218653)) (node (lf 2089207) (lf 8707655917696434176020) (lf 2089207) (lf 2089207)))) (node (node (node (lf 2483200005) (lf 70927023743041) (lf 7674638258362913259556) (lf 2483200005)) (node (lf 125905692565637) (lf 1026927929101942830) (lf 125905692565637) (lf 125905692565637)) (node (lf 68723570745373) (lf 7084306415907579953182) (lf 68723570745373) (lf 68723570745373)) (node (lf 134706081112293) (lf 8707583853505326350344) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 5570207763) (lf 3490073) (lf 130853695766576) (lf 5570207763)) (node (lf 102816082665643) (lf 136352529055856) (lf 102816082665643) (lf 102816082665643)) (node (lf 8486466154191170060422) (lf 9371900847131911159852) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117020815994978472) (lf 7305577262904345001996) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 10268876937) (lf 3391829) (lf 8707863110767084290118) (lf 10268876937)) (node (lf 131403384971431) (lf 98967723868206) (lf 131403384971431) (lf 131403384971431)) (node (lf 122609976533143) (lf 1135017065582559304) (lf 122609976533143) (lf 122609976533143)) (node (lf 111225898279995991999184944) (lf 738668408241160206) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 122606218043535) (lf 13087506460) (lf 122606218043535) (lf 122606218043535)) (node (lf 93696104730989123072213014) (lf 7379454317788934766616) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202833862875) (lf 13959299123) (lf 140202833862875) (lf 140202833862875)) (node (lf 9445854497302812360888) (lf 8191291198819703324692) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 9597689991) (lf 141304359002337) (lf 8191345250811324891172) (lf 9597689991)) (node (lf 11745419427) (lf 900827140340645946) (lf 11745419427) (lf 11745419427)) (node (lf 12953575599) (lf 6641602578033813061672) (lf 12953575599) (lf 12953575599)) (node (lf 131407277777095) (lf 7674638242969750470664) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 83418980732527781374738436) (lf 3375401) (lf 13959299132) (lf 83418980732527781374738436)) (node (lf 33538124898317) (lf 94568469331996) (lf 33538124898317) (lf 33538124898317)) (node (lf 15638012041) (lf 9372062976718496792620) (lf 15638012041) (lf 15638012041)) (node (lf 13429788193594314358828) (lf 8117306059743079727116) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 119857371906194) (lf 3490145) (lf 8707863122861712195676) (lf 119857371906194)) (node (lf 35737416622121) (lf 123157785346106) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295834777) (lf 1144050653250650224) (lf 14295834777) (lf 14295834777)) (node (lf 2056403) (lf 122055320911886) (lf 2056403) (lf 2056403))) (node (node (lf 10625756967207516225560) (lf 16913031292) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4362543157) (lf 6862945485923151052828) (lf 4362543157) (lf 4362543157)) (node (lf 70925010329633) (lf 16577839214) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926889492573) (lf 7305676353091263610912) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 9740205152083657170950) (lf 3195139) (lf 1062942977796046890) (lf 9740205152083657170950)) (node (lf 89464347826477860678582308) (lf 1116999922857476160) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 70922862469153) (lf 8412616109902717845544) (lf 70922862469153) (lf 70922862469153)) (node (lf 66528037642343) (lf 8117459179931387346952) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7822230220957683957892) (lf 3424565) (lf 129755660517446) (lf 7822230220957683957892)) (node (lf 130304007577771) (lf 95668115193886) (lf 130304007577771) (lf 130304007577771)) (node (lf 15034097864) (lf 9371981916323250487348) (lf 15034097864) (lf 15034097864)) (node (lf 1648379043718676526) (lf 891789696731414540) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 10805813397) (lf 3260783) (lf 10805813397) (lf 10805813397)) (node (lf 106114751766697) (lf 13422690376) (lf 106114751766697) (lf 106114751766697)) (node (lf 16846151899) (lf 1112516660705427468) (lf 16846151899) (lf 16846151899)) (node (lf 16980582645) (lf 9445453623052120358932) (lf 16980582645) (lf 16980582645))) (node (node (lf 2885984291) (lf 878296495940796446) (lf 2885984291) (lf 2885984291)) (node (lf 12416524441) (lf 810733702350274588) (lf 12416524441) (lf 12416524441)) (node (lf 141302345490641) (lf 1112518865902731368) (lf 141302345490641) (lf 141302345490641)) (node (lf 1153060609606975708) (lf 120957017227296) (lf 1153060609606975708) (lf 1153060609606975708))))) (node (node (node (node (lf 1335431) (lf 9445881521099733975230) (lf 8560289137286418513952) (lf 1335431)) (node (lf 99517145063587) (lf 900827139401121836) (lf 99517145063587) (lf 99517145063587)) (node (lf 68723570860085) (lf 9371954881531346681884) (lf 68723570860085) (lf 68723570860085)) (node (lf 8634112179769926238370) (lf 8559928836122088685576) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1171471) (lf 3244303) (lf 8781650071668893925418) (lf 1171471)) (node (lf 8560118009301034123428) (lf 1117015865977405536) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1859779) (lf 6862999537914772619308) (lf 1859779) (lf 1859779)) (node (lf 128108608659625) (lf 8781695088973470040072) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 10330428900450345598996) (lf 3522881) (lf 140753058660456) (lf 10330428900450345598996)) (node (lf 61026049777679) (lf 139649252048936) (lf 61026049777679) (lf 61026049777679)) (node (lf 134705007206549) (lf 1135012667536048192) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129856716849) (lf 8191345237617185357836) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12819112095) (lf 3416479) (lf 12819112095) (lf 12819112095)) (node (lf 93091568007182266614972436) (lf 15435956326) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1135030266232520860) (lf 16577232932) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 13872528070710259515496) (lf 108861583835156) (lf 13872528070710259515496) (lf 13872528070710259515496)))) (node (node (node (lf 10000375941) (lf 70926889590849) (lf 891802890870947876) (lf 10000375941)) (node (lf 8412490009117514285188) (lf 1144021519413788718) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 95509714816837451367415836) (lf 7895981169550786134046) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1062977070778040484) (lf 8117306057544056471560) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1237139) (lf 3178785) (lf 8117504237917893689392) (lf 1237139)) (node (lf 1053937981860438178) (lf 1144050657881211000) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 44535120453641) (lf 1008900882047959084) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726059) (lf 8559955859918876213260) (lf 15906726059) (lf 15906726059))) (node (node (lf 12416458905) (lf 3473751) (lf 8781713137456840015942) (lf 12416458905)) (node (lf 131403384938639) (lf 123156980039726) (lf 131403384938639) (lf 131403384938639)) (node (lf 16711868629) (lf 1135030259722092640) (lf 16711868629) (lf 16711868629)) (node (lf 1007715) (lf 93468018163726) (lf 1007715) (lf 1007715))) (node (node (lf 18144022470681) (lf 13087653934) (lf 18144022470681) (lf 18144022470681)) (node (lf 1515671) (lf 9297933715856727310360) (lf 1515671) (lf 1515671)) (node (lf 140202699579551) (lf 14765416540) (lf 140202699579551) (lf 140202699579551)) (node (lf 8523833403) (lf 8560280123490093989908) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 10134610055) (lf 141304358772929) (lf 8707863092075386617892) (lf 10134610055)) (node (lf 15503515783) (lf 1035935129162006586) (lf 15503515783) (lf 15503515783)) (node (lf 12819325087) (lf 9371720700947792756776) (lf 12819325087) (lf 12819325087)) (node (lf 131407143526567) (lf 891787497708158984) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 99516071190675) (lf 3195179) (lf 15838576700) (lf 99516071190675)) (node (lf 26941055082509) (lf 105563585773596) (lf 26941055082509) (lf 26941055082509)) (node (lf 1925339) (lf 7084387492795500675124) (lf 1925339) (lf 1925339)) (node (lf 139104127590573) (lf 93467883945996) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1286173) (lf 3457381) (lf 8781695135152958406748) (lf 1286173)) (node (lf 62125695672361) (lf 138550948364346) (lf 62125695672361) (lf 62125695672361)) (node (lf 16711950489) (lf 1112497968739041288) (lf 16711950489) (lf 16711950489)) (node (lf 9224480056518695862450) (lf 140747018862606) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 106113677910169) (lf 878297595049787416) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362543129) (lf 8486258964412544385052) (lf 4362543129) (lf 4362543129)) (node (lf 70925010214945) (lf 1112510067527876678) (lf 70925010214945) (lf 70925010214945)) (node (lf 114852675792889672658419804) (lf 9445498665645463912480) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 110512261243017) (lf 3514795) (lf 120957688315946) (lf 110512261243017)) (node (lf 92919941079177) (lf 1008916280780783688) (lf 92919941079177) (lf 92919941079177)) (node (lf 96718788228420168508112928) (lf 8265096200508301541416) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 66527500754985) (lf 8781541966586139164680) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5838725143) (lf 3359031) (lf 122059750096976) (lf 5838725143)) (node (lf 97318390243469) (lf 10604118046) (lf 97318390243469) (lf 97318390243469)) (node (lf 15034097864) (lf 900822187572265018) (lf 15034097864) (lf 15034097864)) (node (lf 140203773485231) (lf 108861046964236) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14832345237) (lf 3441009) (lf 14832345237) (lf 14832345237)) (node (lf 105564995961000) (lf 123159530176596) (lf 105564995961000) (lf 105564995961000)) (node (lf 1810525) (lf 135799215980558) (lf 1810525) (lf 1810525)) (node (lf 16980549861) (lf 8191093040436098662420) (lf 16980549861) (lf 16980549861))) (node (node (lf 11476983971) (lf 1116999920575774750) (lf 11476983971) (lf 11476983971)) (node (lf 1531963) (lf 9150422815860589019164) (lf 1531963) (lf 1531963)) (node (lf 17248821469) (lf 1153057309863182440) (lf 17248821469) (lf 17248821469)) (node (lf 2089087) (lf 130852622024736) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 155653) (lf 141304358985967) (lf 8117504229121800667168) (lf 155653)) (node (lf 29140078370853) (lf 1008913530189774888) (lf 29140078370853) (lf 29140078370853)) (node (lf 11585104751532957909034) (lf 864776897878818844) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 17248821457) (lf 6272523563778688778248) (lf 17248821457) (lf 17248821457))) (node (node (lf 900812294652502150) (lf 3227913) (lf 140748897910826) (lf 900812294652502150)) (node (lf 101716705222821) (lf 1008922877850550356) (lf 101716705222821) (lf 101716705222821)) (node (lf 141300197695665) (lf 9371954888128416448552) (lf 141300197695665) (lf 141300197695665)) (node (lf 66527500738633) (lf 9445669789237164769288) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14429659287) (lf 3391803) (lf 122060555403356) (lf 14429659287)) (node (lf 1062946280693907620) (lf 95668786282536) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8043744303020015894674) (lf 9150611983537613340730) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139654017630382) (lf 129751768203276) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 121506572181645) (lf 3375481) (lf 121506572181645) (lf 121506572181645)) (node (lf 417811) (lf 139652339056726) (lf 417811) (lf 417811)) (node (lf 68725718556701) (lf 12013699092) (lf 68725718556701) (lf 68725718556701)) (node (lf 16443416757) (lf 8117333085738890510356) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 873787397950718084) (lf 70927023841393) (lf 93469494558756) (lf 873787397950718084)) (node (lf 95119098552453) (lf 1116999921515298860) (lf 95119098552453) (lf 95119098552453)) (node (lf 35738221977629) (lf 9150620974244193681436) (lf 35738221977629) (lf 35738221977629)) (node (lf 13134604257418583777378) (lf 8191020976244990836744) (lf 13134604257418583777378) (lf 13134604257418583777378))) (node (node (lf 95668115988614) (lf 3195157) (lf 1062946276330930224) (lf 95668115988614)) (node (lf 1400875) (lf 1117018065000661092) (lf 1400875) (lf 1400875)) (node (lf 1468229558448218118) (lf 7084387488397454164012) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 128108474212521) (lf 78074720927756) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 88520954929289) (lf 3293511) (lf 8560226107782356140102) (lf 88520954929289)) (node (lf 131403519221931) (lf 109962706092076) (lf 131403519221931) (lf 131403519221931)) (node (lf 14967038163) (lf 954873079682203720) (lf 14967038163) (lf 14967038163)) (node (lf 70926084186161) (lf 8560289126291302236172) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 122606352326799) (lf 3383707) (lf 122606352326799) (lf 122606352326799)) (node (lf 1098979476296319124) (lf 138555109113976) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332690001951) (lf 16577331248) (lf 53332690001951) (lf 53332690001951)) (node (lf 141303956283625) (lf 129752305074196) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 1006706695) (lf 70926621089857) (lf 122056797306916) (lf 1006706695)) (node (lf 3154452519) (lf 1026927929504596020) (lf 3154452519) (lf 3154452519)) (node (lf 8523358271) (lf 864777997390446622) (lf 8523358271) (lf 8523358271)) (node (lf 61029942616135) (lf 7305676339897124077576) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 46730922074131) (lf 3326241) (lf 8560280138883256778800) (lf 46730922074131)) (node (lf 26941055131685) (lf 105563317338136) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455614601) (lf 9150611975841031946284) (lf 114912455614601) (lf 114912455614601)) (node (lf 16846250155) (lf 7305631306099873546252) (lf 16846250155) (lf 16846250155))) (node (node (lf 14698143901) (lf 3211615) (lf 8781650092559614853200) (lf 14698143901)) (node (lf 8781505959783715651726) (lf 105565196386356) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16711868617) (lf 9298194966416557129828) (lf 16711868617) (lf 16711868617)) (node (lf 2007267) (lf 9529950222) (lf 2007267) (lf 2007267))) (node (node (lf 53330676293663) (lf 14228676692) (lf 53330676293663) (lf 53330676293663)) (node (lf 1564839) (lf 1143997876692451352) (lf 1564839) (lf 1564839)) (node (lf 1144036915530088606) (lf 16577790056) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 17114816747) (lf 8707863083279293595668) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 7305658333200028598407) (lf 1157564759124410592) (lf 7305703380186586021930) (lf 7305658333200028598407)) (node (lf 31339370061861) (lf 900827140743299136) (lf 31339370061861) (lf 31339370061861)) (node (lf 1581121) (lf 810740299420041256) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266164902) (lf 114358336749576) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 99516071190661) (lf 3457325) (lf 1044956066809086012) (lf 99516071190661)) (node (lf 33538124849165) (lf 125354795368476) (lf 33538124849165) (lf 33538124849165)) (node (lf 893021) (lf 864790092018352180) (lf 893021) (lf 893021)) (node (lf 138554371768492) (lf 96766418878476) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 51129505521677) (lf 3539303) (lf 9445777922907221852254) (lf 51129505521677)) (node (lf 11216124826914795126824) (lf 126456722931776) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1117015867253129368) (lf 9395658764) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 8121131061) (lf 9445777878926756741134) (lf 8121131061) (lf 8121131061))) (node (node (lf 864779649745649816) (lf 1135014318682636312) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12953526453) (lf 7084324429206577840156) (lf 12953526453) (lf 12953526453)) (node (lf 15101321437) (lf 1153035862406725683) (lf 15101321437) (lf 15101321437)) (node (lf 139105067180253) (lf 8707655924293503942688) (lf 139105067180253) (lf 139105067180253))))) (node (node (node (node (lf 286739) (lf 141304358887615) (lf 8781587015776552484896) (lf 286739)) (node (lf 88253503491431971867082756) (lf 1116999921246863400) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1126004372998078634) (lf 9150485866255372320796) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9445746397716005126304) (lf 7305541231908302716936) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1206988891270258692) (lf 3178765) (lf 8191291210914331230250) (lf 1206988891270258692)) (node (lf 128105521160357) (lf 1135023667417153620) (lf 128105521160357) (lf 128105521160357)) (node (lf 1153027620231119024) (lf 1035920280788975656) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 66528037642281) (lf 8781641045777941495816) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14429708439) (lf 3195197) (lf 140752253354076) (lf 14429708439)) (node (lf 1433647) (lf 109962437656616) (lf 1433647) (lf 1433647)) (node (lf 1531287650685304852) (lf 9371900858127027437632) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 62129856946257) (lf 8117459182130410602508) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 52229017165847) (lf 3473785) (lf 52229017165847) (lf 52229017165847)) (node (lf 1466515) (lf 136354475212896) (lf 1466515) (lf 1466515)) (node (lf 139103053766813) (lf 16577200160) (lf 139103053766813) (lf 139103053766813)) (node (lf 974951) (lf 8117360107336654782484) (lf 974951) (lf 974951)))) (node (node (node (lf 2483101701) (lf 70927023808609) (lf 792723698397610020) (lf 2483101701)) (node (lf 125905424130181) (lf 878307492130979886) (lf 125905424130181) (lf 125905424130181)) (node (lf 33538661785629) (lf 9298275991627431346204) (lf 33538661785629) (lf 33538661785629)) (node (lf 130307766132963) (lf 7305631303900850290696) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 95668115988614) (lf 3227927) (lf 122057602613296) (lf 95668115988614)) (node (lf 1342104577880981547) (lf 1117019164512288870) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1035945575462789314) (lf 8412616112101741101100) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1049465172316979368) (lf 6493920523659648335884) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 101715631349909) (lf 3244369) (lf 8707854103567829532742) (lf 101715631349909)) (node (lf 131404458762415) (lf 136350985551916) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430036119) (lf 9150611991234194735176) (lf 14430036119) (lf 14430036119)) (node (lf 62129454063665) (lf 8559955861018387841038) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12819095695) (lf 3178881) (lf 12819095695) (lf 12819095695)) (node (lf 466983) (lf 6641530511643681980440) (lf 466983) (lf 466983)) (node (lf 1576312652513853470) (lf 135804450734140) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 17249018089) (lf 8191246162823429537812) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 1543626759) (lf 116061638510497148122693696) (lf 140748495257636) (lf 1543626759)) (node (lf 11745435815) (lf 1135014320561684532) (lf 11745435815) (lf 11745435815)) (node (lf 4228243487) (lf 9371954882630858309662) (lf 4228243487) (lf 4228243487)) (node (lf 108203214782563847118569510) (lf 8781415865796572561416) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 46732801155093) (lf 3260709) (lf 8781650074967428808752) (lf 46732801155093)) (node (lf 33538124898341) (lf 139648178307096) (lf 33538124898341) (lf 33538124898341)) (node (lf 15638077641) (lf 1116987273641852972) (lf 15638077641) (lf 15638077641)) (node (lf 8389533805) (lf 6272631652368769122316) (lf 8389533805) (lf 8389533805))) (node (node (lf 14698373279) (lf 3342687) (lf 8781713142954398154832) (lf 14698373279)) (node (lf 26941189365801) (lf 138550545711156) (lf 26941189365801) (lf 26941189365801)) (node (lf 16711950549) (lf 1117019159479058534) (lf 16711950549) (lf 16711950549)) (node (lf 2023651) (lf 108861181181966) (lf 2023651) (lf 2023651))) (node (node (lf 10625756950164884652056) (lf 15436636262) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 2023591) (lf 9371657643955939688476) (lf 2023591) (lf 2023591)) (node (lf 53332690051105) (lf 16577822828) (lf 53332690051105) (lf 53332690051105)) (node (lf 16846119099) (lf 7674584212968361459744) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 9740205143286557491204) (lf 1157564758855778496) (lf 11408998442) (lf 9740205143286557491204)) (node (lf 57727112224777) (lf 1026927930309902400) (lf 57727112224777) (lf 57727112224777)) (node (lf 70922862567473) (lf 864783494948585512) (lf 70922862567473) (lf 70922862567473)) (node (lf 66527500755045) (lf 129751499767816) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7822122132367603810436) (lf 3309873) (lf 120959567364166) (lf 7822122132367603810436)) (node (lf 90673421238059478307651596) (lf 138548935098396) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7584096337) (lf 1008905280094470196) (lf 7584096337) (lf 7584096337)) (node (lf 69826572574767) (lf 8707655913298387664908) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 51131384569877) (lf 3162479) (lf 9445795942803289505896) (lf 51131384569877)) (node (lf 97318524526761) (lf 139650862661696) (lf 97318524526761) (lf 97318524526761)) (node (lf 16846135515) (lf 936847138179645452) (lf 16846135515) (lf 16846135515)) (node (lf 7852564565) (lf 7674566191972782178324) (lf 7852564565) (lf 7852564565))) (node (node (lf 1008911880453079192) (lf 1116999920441557020) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12953526441) (lf 9297933718055750565916) (lf 12953526441) (lf 12953526441)) (node (lf 15101321425) (lf 1062970466325332060) (lf 15101321425) (lf 15101321425)) (node (lf 139104664527069) (lf 1044923081459990560) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 1335429) (lf 140203773386943) (lf 8707854082677108604960) (lf 1335429)) (node (lf 88255274414894044026257412) (lf 878300894926897196) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 68723839311931) (lf 1008892085954936860) (lf 68723839311931) (lf 68723839311931)) (node (lf 15369789603) (lf 9445363544462503018504) (lf 15369789603) (lf 15369789603))) (node (node (lf 11543879812) (lf 3293453) (lf 8707854088174666743850) (lf 11543879812)) (node (lf 128104984289417) (lf 1135024766928781398) (lf 128104984289417) (lf 128104984289417)) (node (lf 1153027619828400288) (lf 1116985074618597416) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 108807751488355205487591464) (lf 8781650052977196253192) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 18143619768341) (lf 3350935) (lf 140752387571806) (lf 18143619768341)) (node (lf 61026184060943) (lf 11275206696) (lf 61026184060943) (lf 61026184060943)) (node (lf 16443482325) (lf 9298167925027583557696) (lf 16443482325) (lf 16443482325)) (node (lf 62129856913457) (lf 8560226075896518934540) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 86441664369572614550765582) (lf 3219847) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 93089501971846011145191444) (lf 15301738596) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 139103053717661) (lf 1112511164489383968) (lf 139103053717661) (lf 139103053717661)) (node (lf 2023655) (lf 9932603412) (lf 2023655) (lf 2023655)))) (node (node (node (lf 9463472261) (lf 70927023611969) (lf 8117360116132747804708) (lf 9463472261)) (node (lf 125906229436549) (lf 107214061568046) (lf 125906229436549) (lf 125906229436549)) (node (lf 95507501207548606221221916) (lf 7379454321087469649950) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 130307766132901) (lf 738665109706276872) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 10134659219) (lf 3522841) (lf 140749300564016) (lf 10134659219)) (node (lf 129205167038635) (lf 138551552344176) (lf 129205167038635) (lf 129205167038635)) (node (lf 1035945575395639430) (lf 8265105209906579554348) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040960235) (lf 7674512144379207122956) (lf 16040960235) (lf 16040960235))) (node (node (lf 12416393365) (lf 3490133) (lf 9445732873716808532038) (lf 12416393365)) (node (lf 105015105904783) (lf 102266258800686) (lf 105015105904783) (lf 105015105904783)) (node (lf 9076798001593970114710) (lf 1144024264971518024) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 111225898279994892218925104) (lf 90169483231246) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 122608365592719) (lf 13087522846) (lf 122608365592719) (lf 122608365592719)) (node (lf 1515699) (lf 6641602569237720039448) (lf 1515699) (lf 1515699)) (node (lf 140202833862871) (lf 13960110160) (lf 140202833862871) (lf 140202833862871)) (node (lf 2056315) (lf 8781587009179482718228) (lf 2056315) (lf 2056315)))) (node (node (node (lf 10134560903) (lf 141304359002305) (lf 8707854084876131860516) (lf 10134560903)) (node (lf 15503515811) (lf 954870335869190202) (lf 15503515811) (lf 15503515811)) (node (lf 12953575583) (lf 8486276985408123666472) (lf 12953575583) (lf 12953575583)) (node (lf 131407277777063) (lf 8117360100739585015816) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 83418980840616371656237074) (lf 3424553) (lf 14764703804) (lf 83418980840616371656237074)) (node (lf 59927477723179) (lf 95667980976156) (lf 59927477723179) (lf 59927477723179)) (node (lf 1044949476249747592) (lf 8265006131814288850990) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104127639781) (lf 8707601870102859120652) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 119859250970780) (lf 3514795) (lf 8781650099156684619868) (lf 119859250970780)) (node (lf 62125695688745) (lf 126456320278586) (lf 62125695688745) (lf 62125695688745)) (node (lf 16711852185) (lf 1144052852273938544) (lf 16711852185) (lf 16711852185)) (node (lf 2056371) (lf 127552879132686) (lf 2056371) (lf 2056371))) (node (node (lf 10625756967207516209176) (lf 17047249022) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 3825639449) (lf 7379454319987958022172) (lf 3825639449) (lf 3825639449)) (node (lf 70925010313297) (lf 17181335680) (lf 70925010313297) (lf 70925010313297)) (node (lf 70926889492541) (lf 7674611234566125731872) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 9740205152083657170948) (lf 3219847) (lf 1071950177185005610) (lf 9740205152083657170948)) (node (lf 89464347826474012186542088) (lf 1135014321366990912) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 96718788228421268288241712) (lf 8486403086197690269736) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 62129454243913) (lf 8191246156226359771144) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7822230220957885309060) (lf 3473717) (lf 130855172161606) (lf 7822230220957885309060)) (node (lf 95119232770189) (lf 105563719991326) (lf 95119232770189) (lf 95119232770189)) (node (lf 15034097864) (lf 1144013269855240244) (lf 15034097864) (lf 15034097864)) (node (lf 1648386740367253550) (lf 990868890009960460) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 10805813389) (lf 3285391) (lf 10805813389) (lf 10805813389)) (node (lf 864788446912544936) (lf 136352864600136) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1827035) (lf 1062947927746248716) (lf 1827035) (lf 1827035)) (node (lf 16712114405) (lf 90169885884436) (lf 16712114405) (lf 16712114405))) (node (node (lf 11208532131) (lf 878307491057238046) (lf 11208532131) (lf 11208532131)) (node (lf 16711622825) (lf 9297969746852769595420) (lf 16711622825) (lf 16711622825)) (node (lf 123710025113761) (lf 1071984266676387944) (lf 123710025113761) (lf 123710025113761)) (node (lf 1153060609606910172) (lf 122056528871456) (lf 1153060609606910172) (lf 1153060609606910172))))) (node (node (node (node (lf 1597575) (lf 9445881518900173848766) (lf 9445732852826087604256) (lf 1597575)) (node (lf 125905424130211) (lf 1008913530458210348) (lf 125905424130211) (lf 125905424130211)) (node (lf 33539064438813) (lf 8486529180390187106332) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876069) (lf 6051198663690790535176) (lf 1876069) (lf 1876069))) (node (node (lf 148436083138566) (lf 3260687) (lf 8781695107665167712298) (lf 148436083138566)) (node (lf 8560081976655523119240) (lf 1135030264486920288) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1630279) (lf 7084360466799689891884) (lf 1630279) (lf 1630279)) (node (lf 136904835915945) (lf 9445777875628221857800) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10330428896601853558792) (lf 3547567) (lf 130857722298476) (lf 10330428896601853558792)) (node (lf 61027123585039) (lf 95669054717996) (lf 61027123585039) (lf 61027123585039)) (node (lf 1098999269653364884) (lf 1144019866925006912) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 70926084186217) (lf 8560280119092047478796) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14966595743) (lf 3441021) (lf 14966595743) (lf 14966595743)) (node (lf 101716973625493) (lf 136354877866086) (lf 101716973625493) (lf 101716973625493)) (node (lf 1135028616763703452) (lf 98417699684394) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 113643749955258445950943288) (lf 114359142055956) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 11074117765) (lf 70926889525345) (lf 1062939679261163556) (lf 11074117765)) (node (lf 8412526037914533249156) (lf 878304193998700596) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 95509714830349899516968988) (lf 8264916051025648255006) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1099005867797004452) (lf 8191093033839028895752) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 1728659) (lf 3211553) (lf 8191291214212866113584) (lf 1728659)) (node (lf 1053944579064430763) (lf 1144052856904466556) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 57729259986953) (lf 9298167914032467279916) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943843) (lf 8707529812508821061644) (lf 16040943843) (lf 16040943843))) (node (node (lf 12416393353) (lf 3539287) (lf 9445804931310846591046) (lf 12416393353)) (node (lf 131404458745999) (lf 126455514972206) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430150809) (lf 1144037459111051360) (lf 14430150809) (lf 14430150809)) (node (lf 1007699) (lf 7674611224670521081870) (lf 1007699) (lf 1007699))) (node (node (lf 35736342749213) (lf 13087703092) (lf 35736342749213) (lf 35736342749213)) (node (lf 2023609) (lf 9371720692151699734552) (lf 2023609) (lf 2023609)) (node (lf 1144037465621479638) (lf 16577691740) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 17114833147) (lf 8707854076080038838292) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 11208351879) (lf 141304224751841) (lf 8781650068370359042084) (lf 11208351879)) (node (lf 8486285992611741450374) (lf 107214866874426) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17114325179) (lf 8264925063722461151272) (lf 17114325179) (lf 17114325179)) (node (lf 131407143297191) (lf 990866690986704904) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 99516339626131) (lf 3244331) (lf 15972810812) (lf 99516339626131)) (node (lf 59926672416805) (lf 109961632350236) (lf 59926672416805) (lf 59926672416805)) (node (lf 15705260226) (lf 9297996781644673400884) (lf 15705260226) (lf 15705260226)) (node (lf 138554371817700) (lf 8117333081340843999244) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 18143888187405) (lf 3539301) (lf 9445777921807710224476) (lf 18143888187405)) (node (lf 62126769446957) (lf 109964048269376) (lf 62126769446957) (lf 62126769446957)) (node (lf 16711753881) (lf 1112511162878771208) (lf 16711753881) (lf 16711753881)) (node (lf 2007157) (lf 8781587005880947834894) (lf 2007157) (lf 2007157))) (node (node (lf 123708011454623) (lf 878307490654584856) (lf 123708011454623) (lf 123708011454623)) (node (lf 8120705081) (lf 756690506821730332) (lf 8120705081) (lf 8120705081)) (node (lf 12987084341976450695248) (lf 1112516664597741638) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 114852675792889672658419772) (lf 96767761055776) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 756688309476966532) (lf 3547567) (lf 122057199960106) (lf 756688309476966532)) (node (lf 128104447402149) (lf 109964249923656) (lf 128104447402149) (lf 128104447402149)) (node (lf 106115691323553) (lf 954855487496159272) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731273269289) (lf 8117504215927661133832) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 84023517438318590189256710) (lf 3408183) (lf 127557308317776) (lf 84023517438318590189256710)) (node (lf 130304007577765) (lf 136350046027806) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839167571) (lf 8412670162993851039802) (lf 5839167571) (lf 5839167571)) (node (lf 140203773452463) (lf 114358605185036) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14832345229) (lf 3457393) (lf 14832345229) (lf 14832345229)) (node (lf 105564995944616) (lf 14227996756) (lf 105564995944616) (lf 105564995944616)) (node (lf 68725987057749) (lf 12013649934) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980549845) (lf 8781388850795878055956) (lf 16980549845) (lf 16980549845))) (node (node (lf 15235080355) (lf 878297596123529256) (lf 15235080355) (lf 15235080355)) (node (lf 34638710399019) (lf 9297996768450533867548) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101304993) (lf 1112519965682810988) (lf 15101304993) (lf 15101304993)) (node (lf 70927023726687) (lf 140748226822176) (lf 70927023726687) (lf 70927023726687)))))) (node (node (node (node (node (lf 286725) (lf 141304358985951) (lf 8191291205416773091360) (lf 286725)) (node (lf 55528357437477) (lf 1026927928699289640) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819325099) (lf 9298023790048298139676) (lf 12819325099) (lf 12819325099)) (node (lf 15101206689) (lf 6493884492663606050824) (lf 15101206689) (lf 15101206689))) (node (node (lf 900812294652502148) (lf 3260681) (lf 8117459198623085019178) (lf 900812294652502148)) (node (lf 97318121808009) (lf 1035944475614822484) (lf 97318121808009) (lf 97318121808009)) (node (lf 141300197695649) (lf 8486529186987256873000) (lf 141300197695649) (lf 141300197695649)) (node (lf 66527500738601) (lf 8191345235418162102280) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10671546515) (lf 3440955) (lf 127558113624156) (lf 10671546515)) (node (lf 8707655931444491223180) (lf 98967321215016) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1744981) (lf 9298194943326812946490) (lf 1744981) (lf 1744981)) (node (lf 1144045712696983726) (lf 130851279847436) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 990879889489035404) (lf 3408249) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1482931) (lf 125359358771296) (lf 1482931) (lf 1482931)) (node (lf 12839492374438441811996) (lf 16577101844) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9298276040562678857908) (lf 8191120062033862934548) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 1089541) (lf 70927023841377) (lf 7305676355290286866468) (lf 1089541)) (node (lf 125905692598437) (lf 1135014320024813612) (lf 125905692598437) (lf 125905692598437)) (node (lf 68723839311925) (lf 1116978477548830748) (lf 68723839311925) (lf 68723839311925)) (node (lf 107598678076773038304280612) (lf 9445399573259522048008) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 10604372102) (lf 3227925) (lf 108863462883376) (lf 10604372102)) (node (lf 32438747504683) (lf 1135032463510175844) (lf 32438747504683) (lf 32438747504683)) (node (lf 1468229559387742214) (lf 9297996777246626889772) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 136904835670185) (lf 8117206980551277395980) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10805780631) (lf 3342663) (lf 9445669823322025230406) (lf 10805780631)) (node (lf 97318524477583) (lf 123156845821996) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430134471) (lf 1008916275210747976) (lf 14430134471) (lf 14430134471)) (node (lf 62129722499121) (lf 8707863078881247084556) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 122608365609119) (lf 3408255) (lf 122608365609119) (lf 122608365609119)) (node (lf 9002839869819446395028) (lf 139654620758136) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 69825498701855) (lf 1112519961656279088) (lf 69825498701855) (lf 69825498701855)) (node (lf 17249018101) (lf 130851816718356) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 1543577607) (lf 70926620958785) (lf 127554355527716) (lf 1543577607)) (node (lf 6912548903) (lf 1035935128759353396) (lf 6912548903) (lf 6912548903)) (node (lf 4228341807) (lf 9150539910550412492830) (lf 4228341807) (lf 4228341807)) (node (lf 61029808365639) (lf 7674611221371986198536) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 46732801122323) (lf 3178789) (lf 8707854091473201627184) (lf 46732801122323)) (node (lf 33538393350187) (lf 10201464856) (lf 33538393350187) (lf 33538393350187)) (node (lf 15638012103) (lf 9298185928430976794668) (lf 15638012103) (lf 15638012103)) (node (lf 1941613) (lf 7674566187574735667212) (lf 1941613) (lf 1941613))) (node (node (lf 14698127507) (lf 3277151) (lf 8707908152260916215888) (lf 14698127507)) (node (lf 8781505959783715618958) (lf 109963242962996) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430052505) (lf 9371981942711529554020) (lf 14430052505) (lf 14430052505)) (node (lf 2007251) (lf 891790796243042318) (lf 2007251) (lf 2007251))) (node (node (lf 53330676293661) (lf 14362894422) (lf 53330676293661) (lf 53330676293661)) (node (lf 1564823) (lf 7895918118056491204636) (lf 1564823) (lf 1564823)) (node (lf 1843297) (lf 15838576691) (lf 1843297) (lf 1843297)) (node (lf 17114816731) (lf 9445804903823055896596) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1122313) (lf 1157564759124410560) (lf 7674638261661448142890) (lf 1122313)) (node (lf 26940786647049) (lf 954870336271843392) (lf 26940786647049) (lf 26940786647049)) (node (lf 35738356162593) (lf 7822257249148155150376) (lf 35738356162593) (lf 35738356162593)) (node (lf 9076870067985174806694) (lf 120955406614536) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 117110136316053) (lf 3178801) (lf 1071977664975962172) (lf 117110136316053)) (node (lf 59927477723173) (lf 126454307012636) (lf 59927477723173) (lf 59927477723173)) (node (lf 761869) (lf 9298023803242437673012) (lf 761869) (lf 761869)) (node (lf 1957999) (lf 8117360102938608271372) (lf 1957999) (lf 1957999))) (node (node (lf 51131384602653) (lf 3309929) (lf 8781713150650979549278) (lf 51131384602653)) (node (lf 11216124835161333678124) (lf 12885819456) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1117015867118911640) (lf 12013633548) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 8389566565) (lf 6051252713483388846100) (lf 8389566565) (lf 8389566565))) (node (node (lf 1008894837821505688) (lf 878300893853155356) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12416622761) (lf 7822194192156302082076) (lf 12416622761) (lf 12416622761)) (node (lf 123710025212113) (lf 1153057308252569680) (lf 123710025212113) (lf 123710025212113)) (node (lf 141304224719085) (lf 10737909792) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1161947396767268868) (lf 141304358756543) (lf 9445669802431304302624) (lf 1161947396767268868)) (node (lf 88255274414894044227608610) (lf 1135014319756378152) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 35738222026805) (lf 8265105201110486532124) (lf 35738222026805) (lf 35738222026805)) (node (lf 6913040483) (lf 8190984947447971807240) (lf 6913040483) (lf 6913040483))) (node (node (lf 95118293049477) (lf 3195149) (lf 8781587021274110623786) (lf 95118293049477)) (node (lf 128104447385737) (lf 1144030866671910996) (lf 128104447385737) (lf 128104447385737)) (node (lf 1153027620231119008) (lf 9150620980841263448104) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 62129453998121) (lf 9445723832432693313544) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 14429642887) (lf 3277117) (lf 127558247841886) (lf 14429642887)) (node (lf 26941189349391) (lf 123156577386536) (lf 26941189349391) (lf 26941189349391)) (node (lf 14832804051) (lf 8412724209487914467392) (lf 14832804051) (lf 14832804051)) (node (lf 62129856946225) (lf 8191246158425383026700) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 52229017165839) (lf 3506553) (lf 52229017165839) (lf 52229017165839)) (node (lf 1482805) (lf 138553498501216) (lf 1482805) (lf 1482805)) (node (lf 139103322218709) (lf 936847139521822752) (lf 139103322218709) (lf 139103322218709)) (node (lf 974935) (lf 8191147083631627206676) (lf 974935) (lf 974935)))) (node (node (node (lf 1409392645) (lf 70927023808577) (lf 96768029491236) (lf 1409392645)) (node (lf 99517413499013) (lf 954870335063883822) (lf 99517413499013) (lf 99517413499013)) (node (lf 68723570810925) (lf 9372080982320913285148) (lf 68723570810925) (lf 68723570810925)) (node (lf 128108474425509) (lf 8117288043145546956808) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1204243) (lf 3408153) (lf 127555160834096) (lf 1204243)) (node (lf 1342104577746755618) (lf 1135033563021803622) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 963880284776317062) (lf 900814490990870572) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9150634525732254580904) (lf 666609714691473420) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10805780629) (lf 3293521) (lf 9445723866517553774662) (lf 10805780629)) (node (lf 131403519221903) (lf 138550008840236) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609976631495) (lf 9150620998433449492552) (lf 122609976631495) (lf 122609976631495)) (node (lf 70926083956785) (lf 87970459942926) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 14966579343) (lf 3309953) (lf 14966579343) (lf 14966579343)) (node (lf 466967) (lf 7084252369413516525592) (lf 466967) (lf 466967)) (node (lf 1576329145255452702) (lf 13289021510) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 141303956185273) (lf 8707754996888236507156) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 4764852231) (lf 116061638510494949099438144) (lf 8117459195324550135844) (lf 4764852231)) (node (lf 11342766215) (lf 1144021519816441908) (lf 11342766215) (lf 11342766215)) (node (lf 8523341871) (lf 1144001175227334686) (lf 8523341871) (lf 8523341871)) (node (lf 131407277777123) (lf 9445498652451324379144) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 46732801187861) (lf 3309861) (lf 8781695110963702595632) (lf 46732801187861)) (node (lf 24741897609229) (lf 86871887822876) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027399305) (lf 1135001672419770412) (lf 14027399305) (lf 14027399305)) (node (lf 68727060930605) (lf 6493992581253686394892) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14698373267) (lf 3375457) (lf 9445804936808404729936) (lf 14698373267)) (node (lf 35737416622125) (lf 105565599039546) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101239449) (lf 1144040757645934694) (lf 15101239449) (lf 15101239449)) (node (lf 2023603) (lf 114358739402766) (lf 2023603) (lf 2023603))) (node (node (lf 87046201075363972919820312) (lf 1597552) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 9076653869361316282518) (lf 6346436651858344083484) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 70925010329681) (lf 15972810803) (lf 70925010329681) (lf 70925010329681)) (node (lf 9372081034554964132026) (lf 8117306070738196004896) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 9740205152082650513412) (lf 1157563659344150720) (lf 891806189405831210) (lf 9740205152082650513412)) (node (lf 31339370061833) (lf 1035935129564659776) (lf 31339370061833) (lf 31339370061833)) (node (lf 70922862567457) (lf 7822320299542938452008) (lf 70922862567457) (lf 70922862567457)) (node (lf 57731273498697) (lf 130851011411976) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7822230220957885309074) (lf 3326257) (lf 122059079008326) (lf 7822230220957885309074)) (node (lf 97318390292645) (lf 139648446742556) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192777) (lf 9298167918430513791028) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826438291503) (lf 8781442889593360089100) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 51131384569869) (lf 3211631) (lf 9445804950002544263272) (lf 51131384569869)) (node (lf 106114751783085) (lf 125357748158536) (lf 106114751783085) (lf 106114751783085)) (node (lf 1810651) (lf 1112510063635562508) (lf 1810651) (lf 1810651)) (node (lf 7852564533) (lf 8560009907512451268628) (lf 7852564533) (lf 7852564533))) (node (node (lf 1008911880453062808) (lf 1135014318951071772) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12953526425) (lf 6862999529118679597084) (lf 12953526425) (lf 12953526425)) (node (lf 17248821471) (lf 1153057309057876060) (lf 17248821471) (lf 17248821471)) (node (lf 9445872513900345131228) (lf 108862389141536) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1597573) (lf 9445881521099734106334) (lf 8781641058972081029152) (lf 1597573)) (node (lf 88255274414894044227608580) (lf 878304193461829676) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 33539064504365) (lf 9150593952646429409308) (lf 33539064504365) (lf 33539064504365)) (node (lf 15772475619) (lf 6051171642093026263048) (lf 15772475619) (lf 15772475619))) (node (node (lf 11544002701) (lf 3162383) (lf 8781641064469639168042) (lf 11544002701)) (node (lf 128105521160329) (lf 1026943873429831776) (lf 128105521160329) (lf 128105521160329)) (node (lf 1630403) (lf 1134999473396514856) (lf 1630403) (lf 1630403)) (node (lf 136904835916005) (lf 9445732839631948070920) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 18143619768329) (lf 3375425) (lf 129757942218856) (lf 18143619768329)) (node (lf 61027123585067) (lf 136350717116456) (lf 61027123585067) (lf 61027123585067)) (node (lf 14832803989) (lf 9371954901322555981888) (lf 14832803989) (lf 14832803989)) (node (lf 70926084202577) (lf 8781587004781436207116) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 10805829783) (lf 3375485) (lf 10805829783) (lf 10805829783)) (node (lf 93091568025198314593337380) (lf 136354743648356) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1135030266232520916) (lf 1112518861070893088) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2023639) (lf 1044916484390223892) (lf 2023639) (lf 2023639)))) (node (node (node (lf 10000343173) (lf 70926889590897) (lf 8707655926492527198244) (lf 10000343173)) (node (lf 6641602578041397330052) (lf 1116999921649516590) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 95509714830349899919687708) (lf 7822176178857304195102) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 134706081079461) (lf 90169080578056) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1220755) (lf 3490077) (lf 8117459201921619902512) (lf 1220755)) (node (lf 129205167055019) (lf 139651063988336) (lf 129205167055019) (lf 129205167055019)) (node (lf 1646665) (lf 9371909854331165917228) (lf 1646665) (lf 1646665)) (node (lf 15906726115) (lf 8117234002149041668108) (lf 15906726115) (lf 15906726115))) (node (node (lf 101715631349897) (lf 3539285) (lf 8707908146763358076998) (lf 101715631349897)) (node (lf 131404458746027) (lf 105564793733166) (lf 131404458746027) (lf 131404458746027)) (node (lf 15101255893) (lf 1026937270790029396) (lf 15101255893) (lf 15101255893)) (node (lf 1007733) (lf 7305649321597894688782) (lf 1007733) (lf 1007733))) (node (node (lf 8191210140627843072142) (lf 13087604776) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1564857) (lf 6862963498122637312024) (lf 1564857) (lf 1564857)) (node (lf 140202833862815) (lf 13959618640) (lf 140202833862815) (lf 140202833862815)) (node (lf 8523849851) (lf 9445669795834234535956) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 11208302727) (lf 141304358969569) (lf 8781641061171104284708) (lf 11208302727)) (node (lf 11745419399) (lf 963877535123947578) (lf 11745419399) (lf 11745419399)) (node (lf 17114341567) (lf 774711502401011752) (lf 17114341567) (lf 17114341567)) (node (lf 128108608413863) (lf 8707655911099364409352) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 83418980840616371454885892) (lf 3457321) (lf 14898937916) (lf 83418980840616371454885892)) (node (lf 59926403964941) (lf 98966515908636) (lf 59926403964941) (lf 59926403964941)) (node (lf 1794243) (lf 864786793483468846) (lf 1794243) (lf 1794243)) (node (lf 130307900350637) (lf 6494019602851450667020) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 119859250954386) (lf 3375461) (lf 9445732885811436437596) (lf 119859250954386)) (node (lf 62126769446959) (lf 12483166266) (lf 62126769446959) (lf 62126769446959)) (node (lf 16711950537) (lf 12013600776) (lf 16711950537) (lf 16711950537)) (node (lf 1859795) (lf 129751902421006) (lf 1859795) (lf 1859795))) (node (node (lf 106113677910173) (lf 878287699444989976) (lf 106113677910173) (lf 106113677910173)) (node (lf 8120639541) (lf 7822176177757792567324) (lf 8120639541) (lf 8120639541)) (node (lf 53332555735073) (lf 17181892736) (lf 53332555735073) (lf 53332555735073)) (node (lf 70926889361469) (lf 8117333092335960277024) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 92919001325703) (lf 3227907) (lf 108863060230186) (lf 92919001325703)) (node (lf 89464347826477860678582280) (lf 1144021520621748288) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 96718788228421268288176160) (lf 900812291967615016) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 62129454243881) (lf 8560181037701221892104) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 2080579607) (lf 3506485) (lf 140750776959046) (lf 2080579607)) (node (lf 130303739125925) (lf 117658348077086) (lf 130303739125925) (lf 130303739125925)) (node (lf 1712328) (lf 864793390553235514) (lf 1712328) (lf 1712328)) (node (lf 13503584177088541540398) (lf 1044912086343712780) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 14832378013) (lf 3309935) (lf 14832378013) (lf 14832378013)) (node (lf 97318457409704) (lf 138551887888456) (lf 97318457409704) (lf 97318457409704)) (node (lf 1794259) (lf 1112518859728715788) (lf 1794259) (lf 1794259)) (node (lf 16712114389) (lf 7674584206371291693076) (lf 16712114389) (lf 16712114389))) (node (node (lf 11476967587) (lf 1008913529518686238) (lf 11476967587) (lf 11476967587)) (node (lf 16711622809) (lf 7084387479601361141788) (lf 16711622809) (lf 16711622809)) (node (lf 141302345490593) (lf 1112519965414375528) (lf 141302345490593) (lf 141302345490593)) (node (lf 1139548161054703836) (lf 127554087092256) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1335443) (lf 9408965512754617893054) (lf 8707908125872637149216) (lf 1335443)) (node (lf 99517413499043) (lf 1026927928967725100) (lf 99517413499043) (lf 99517413499043)) (node (lf 68723570860077) (lf 1026906484464451612) (lf 68723570860077) (lf 68723570860077)) (node (lf 59930162520101) (lf 81372987424776) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 148437156880390) (lf 3293455) (lf 9445777894319919530026) (lf 148437156880390)) (node (lf 8560118005452542083208) (lf 1144037463741677664) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 56630687899719) (lf 8264952087519248678956) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108608430249) (lf 8781713103371979554824) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 88520954929301) (lf 3162439) (lf 140753327095916) (lf 88520954929301)) (node (lf 97318524510375) (lf 98967589650476) (lf 97318524510375) (lf 97318524510375)) (node (lf 1761367) (lf 9298276011418640646208) (lf 1761367) (lf 1761367)) (node (lf 62129722695761) (lf 8707854071681992327180) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 88521357582479) (lf 3473789) (lf 88521357582479) (lf 88521357582479)) (node (lf 134702322458773) (lf 16643981424) (lf 134702322458773) (lf 134702322458773)) (node (lf 1135030266232471708) (lf 12013879338) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 13872528070710259515448) (lf 120956211920916) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 11074183301) (lf 70926889525313) (lf 108862657576996) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 878307492533633076) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592315) (lf 9371720695450234617886) (lf 4362592315) (lf 4362592315)) (node (lf 1099008066820260004) (lf 8707601867903835865096) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1220629) (lf 3244321) (lf 8560226095687728234544) (lf 1220629)) (node (lf 1053944578930204834) (lf 85772107743256) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 57729796874249) (lf 9371954890327439704108) (lf 57729796874249) (lf 57729796874249)) (node (lf 16846282987) (lf 8781316788803793485836) (lf 16846282987) (lf 16846282987))) (node (node (lf 6789122479188201341064) (lf 3195229) (lf 8191345275000580702288) (lf 6789122479188201341064)) (node (lf 7010555477762724118670) (lf 11677859886) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15101255881) (lf 9372063005305799114848) (lf 15101255881) (lf 15101255881)) (node (lf 111830139851395718072385586) (lf 8560054940210190172174) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 53328528793629) (lf 13087752250) (lf 53328528793629) (lf 53328528793629)) (node (lf 1564851) (lf 7084360455804573614104) (lf 1564851) (lf 1564851)) (node (lf 1008928926708973726) (lf 14899634270) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 16980599019) (lf 8781641052375011262484) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13355835527) (lf 141304224751809) (lf 9445732855025110859812) (lf 13355835527)) (node (lf 1384489) (lf 1116999922454822970) (lf 1384489) (lf 1384489)) (node (lf 12819226783) (lf 783718701655769128) (lf 12819226783) (lf 12819226783)) (node (lf 9076870068535266394310) (lf 1044909887320457224) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 117110136283283) (lf 3260715) (lf 17180917820) (lf 117110136283283)) (node (lf 33538393350157) (lf 116558702215196) (lf 33538393350157) (lf 33538393350157)) (node (lf 761937) (lf 7379562419573154644020) (lf 761937) (lf 761937)) (node (lf 130307833233580) (lf 8707628891700623392780) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 33537319477269) (lf 3359079) (lf 8781713149551467921500) (lf 33537319477269)) (node (lf 62126769446953) (lf 116561118134336) (lf 62126769446953) (lf 62126769446953)) (node (lf 1117015867253227720) (lf 1112467182681440268) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 8389599349) (lf 8191345238716696985614) (lf 8389599349) (lf 8389599349))) (node (node (lf 106113677893785) (lf 1008913529116033048) (lf 106113677893785) (lf 106113677893785)) (node (lf 3825541145) (lf 9150341751067296202780) (lf 3825541145) (lf 3825541145)) (node (lf 12987084341976450695200) (lf 1112511167710609488) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 114852675792889672658288700) (lf 7674638256163890004000) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 900803497552822404) (lf 3383707) (lf 127554758180906) (lf 900803497552822404)) (node (lf 97318121824393) (lf 1135017070347386952) (lf 97318121824393) (lf 97318121824393)) (node (lf 141300197744817) (lf 9298113868637915480104) (lf 141300197744817) (lf 141300197744817)) (node (lf 66528037642341) (lf 8191291192222633558024) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10268893331) (lf 3473719) (lf 129756331606096) (lf 10268893331)) (node (lf 130304007577741) (lf 138549069316126) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430150867) (lf 8486457139288823463994) (lf 14430150867) (lf 14430150867)) (node (lf 139654017663206) (lf 120955675049996) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 88521223348365) (lf 3482023) (lf 88521223348365) (lf 88521223348365)) (node (lf 434227) (lf 138552693194836) (lf 434227) (lf 434227)) (node (lf 53332555767837) (lf 16577052686) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980549813) (lf 9445471637450629873684) (lf 16980549813) (lf 16980549813))) (node (node (lf 15235113123) (lf 878300894658461736) (lf 15235113123) (lf 15235113123)) (node (lf 67624059232299) (lf 7379562406379015110684) (lf 67624059232299) (lf 67624059232299)) (node (lf 141302345474257) (lf 5460866824533992112136) (lf 141302345474257) (lf 141302345474257)) (node (lf 115457138711704186634747966) (lf 7674737335355692335136) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))))) (node (node (node (node (node (lf 155655) (lf 141304358985919) (lf 8560226086891635212320) (lf 155655)) (node (lf 55528894308389) (lf 1035935127954047016) (lf 55528894308389) (lf 55528894308389)) (node (lf 16845889723) (lf 8412616103305648078876) (lf 16845889723) (lf 16845889723)) (node (lf 17248821409) (lf 630578718649188360) (lf 17248821409) (lf 17248821409))) (node (node (lf 1155085) (lf 3293449) (lf 8560181056392919564330) (lf 1155085)) (node (lf 128104984289445) (lf 116561319690324) (lf 128104984289445) (lf 128104984289445)) (node (lf 141300197630113) (lf 1026913081534218280) (lf 141300197630113) (lf 141300197630113)) (node (lf 57731139051561) (lf 8560280116893024223240) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 14429642899) (lf 3522875) (lf 129757136912476) (lf 14429642899)) (node (lf 1062946280693907596) (lf 102265856147496) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1531287651155091538) (lf 8412616123096857378880) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 62129856946281) (lf 140746884644876) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1302559) (lf 3424633) (lf 1302559) (lf 1302559)) (node (lf 1532083) (lf 126458870415456) (lf 1532083) (lf 1532083)) (node (lf 139103322218715) (lf 135800423940128) (lf 139103322218715) (lf 139103322218715)) (node (lf 991351) (lf 9445498659048394145812) (lf 991351) (lf 991351)))) (node (node (node (lf 872488965) (lf 70927023841345) (lf 7674611236765148987428) (lf 872488965)) (node (lf 99517145063557) (lf 1144021519279570988) (lf 99517145063557) (lf 99517145063557)) (node (lf 68723839311917) (lf 1134992876326748188) (lf 68723839311917) (lf 68723839311917)) (node (lf 13134568226422340206628) (lf 720650711196762120) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 11678113926) (lf 3277077) (lf 114361021104176) (lf 11678113926)) (node (lf 10994520702001000833058) (lf 1144039662764933220) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 127008023060679) (lf 8265006130714777223212) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117020816129425608) (lf 8707502790911056789516) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10268893321) (lf 3178833) (lf 8191345269503022563398) (lf 10268893321)) (node (lf 131403519221927) (lf 125355869110316) (lf 131403519221927) (lf 131403519221927)) (node (lf 14967038151) (lf 8486529204579442917448) (lf 14967038151) (lf 14967038151)) (node (lf 70926084153425) (lf 81373390077966) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 10671546511) (lf 3441023) (lf 10671546511) (lf 10671546511)) (node (lf 1098977826827436180) (lf 139654889193596) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 69825364418591) (lf 1466428) (lf 69825364418591) (lf 69825364418591)) (node (lf 16712114409) (lf 140747421515796) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 2617319431) (lf 70926084087873) (lf 129753378816036) (lf 2617319431)) (node (lf 6912598055) (lf 107214464221236) (lf 6912598055) (lf 6912598055)) (node (lf 4228341791) (lf 8486511167091189219358) (lf 4228341791) (lf 4228341791)) (node (lf 61029808136231) (lf 8191120055436793167880) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 29139004497941) (lf 3195173) (lf 8781641067768174051376) (lf 29139004497941)) (node (lf 26941055131661) (lf 136349643374616) (lf 26941055131661) (lf 26941055131661)) (node (lf 13490512009) (lf 1035922479812231212) (lf 13490512009) (lf 13490512009)) (node (lf 68727060930661) (lf 8560009903114404757516) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14698373277) (lf 3293535) (lf 8781695128555888640080) (lf 14698373277)) (node (lf 8781505959233624260750) (lf 123157382692916) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16711868569) (lf 1117018059967430756) (lf 16711868569) (lf 16711868569)) (node (lf 2007219) (lf 990869989521588238) (lf 2007219) (lf 2007219))) (node (node (lf 53330676293657) (lf 15033983072) (lf 53330676293657) (lf 53330676293657)) (node (lf 2023615) (lf 8264852999531353325596) (lf 2023615) (lf 2023615)) (node (lf 53332690051153) (lf 15839158380) (lf 53332690051153) (lf 53332690051153)) (node (lf 17114816699) (lf 6493992592248802672672) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 40134926082057) (lf 9482770506747171569856) (lf 8117360119431282688042) (lf 40134926082057)) (node (lf 57727649128485) (lf 963877535526600768) (lf 57727649128485) (lf 57727649128485)) (node (lf 70922862583857) (lf 9297996775047603634216) (lf 70922862583857) (lf 70922862583857)) (node (lf 1908841) (lf 122054918258696) (lf 1908841) (lf 1908841))) (node (node (lf 117110136348821) (lf 3211569) (lf 1071984262045827132) (lf 117110136348821)) (node (lf 59926403915789) (lf 10469900316) (lf 59926403915789) (lf 59926403915789)) (node (lf 892941) (lf 900818889037381684) (lf 892941) (lf 892941)) (node (lf 69826572574823) (lf 8191147079233580695564) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 33537050976269) (lf 3195245) (lf 9445795937305731367006) (lf 33537050976269)) (node (lf 11216124835161333678120) (lf 136352327729216) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14967087323) (lf 9396215820) (lf 14967087323) (lf 14967087323)) (node (lf 8389566549) (lf 720657308266528788) (lf 8389566549) (lf 8389566549))) (node (node (lf 8265006124671624773784) (lf 954870333855924252) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12416622745) (lf 8264916049926136627228) (lf 12416622745) (lf 12416622745)) (node (lf 141302345490653) (lf 1112511168515915868) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304224719069) (lf 891800691847692320) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 1106053) (lf 140204578824415) (lf 8191345248612301635616) (lf 1106053)) (node (lf 88255274378863047984037892) (lf 1144021519011135528) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738222026797) (lf 9371909845535072895004) (lf 35738222026797) (lf 35738222026797)) (node (lf 15504023779) (lf 8559919828922833928200) (lf 15504023779) (lf 15504023779))) (node (node (lf 94568470126724) (lf 3244301) (lf 8191345254109859774506) (lf 94568470126724)) (node (lf 101716705222793) (lf 117660831318102) (lf 101716705222793) (lf 101716705222793)) (node (lf 1153027620231053472) (lf 9298194933431208296488) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 66527500509225) (lf 8560289124092278980616) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7895918115861830975622) (lf 3309885) (lf 129757271130206) (lf 7895918115861830975622)) (node (lf 61026184060971) (lf 125355600674856) (lf 61026184060971) (lf 61026184060971)) (node (lf 14295916693) (lf 1008911877164236864) (lf 14295916693) (lf 14295916693)) (node (lf 70926084202601) (lf 9445624755439914237964) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 52231030448159) (lf 3539321) (lf 52231030448159) (lf 52231030448159)) (node (lf 31339638464533) (lf 139653010145376) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709890928797) (lf 1112503467907874848) (lf 123709890928797) (lf 123709890928797)) (node (lf 2040055) (lf 8560081965106489327636) (lf 2040055) (lf 2040055)))) (node (node (node (lf 2483134469) (lf 70927023743073) (lf 7305703376888051138596) (lf 2483134469)) (node (lf 125906229502117) (lf 1008913530592428078) (lf 125906229502117) (lf 125906229502117)) (node (lf 68723570810909) (lf 6420223629252828135454) (lf 68723570810909) (lf 68723570810909)) (node (lf 130307497681061) (lf 8560009900915381501960) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1543675923) (lf 3424537) (lf 129754184122416) (lf 1543675923)) (node (lf 1342104577880973346) (lf 1144040762276560998) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 1035937878814244998) (lf 9150485875051465343020) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1117020816129196200) (lf 81373255860236) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 101715094446217) (lf 3342673) (lf 8560289158177139441734) (lf 101715094446217)) (node (lf 96218744414351) (lf 139649520484396) (lf 96218744414351) (lf 96218744414351)) (node (lf 118211661586583) (lf 1117002666804641864) (lf 118211661586583) (lf 118211661586583)) (node (lf 111225898279995991999184976) (lf 6272631653468280750094) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 14966841503) (lf 13087473688) (lf 14966841503) (lf 14966841503)) (node (lf 516135) (lf 8264843990133075312664) (lf 516135) (lf 516135)) (node (lf 12913288357932668993566) (lf 16577511494) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 16712016057) (lf 8117504222524730900500) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 4764917767) (lf 141304359002361) (lf 8191246171619522560036) (lf 4764917767)) (node (lf 15503532199) (lf 878307492936286266) (lf 15503532199) (lf 15503532199)) (node (lf 12953575611) (lf 6420241649148895789096) (lf 12953575611) (lf 12953575611)) (node (lf 128108608643271) (lf 96766150443016) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 83417800140907063963435012) (lf 3326245) (lf 13288128572) (lf 83417800140907063963435012)) (node (lf 59926403964965) (lf 92369446043676) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035209) (lf 1144008871808729132) (lf 128107132035209) (lf 128107132035209)) (node (lf 68726792429613) (lf 90169349013516) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 102265185861778) (lf 3440993) (lf 8560289170271767347292) (lf 102265185861778)) (node (lf 62125695688749) (lf 116560715481146) (lf 62125695688749) (lf 62125695688749)) (node (lf 16711852233) (lf 1135043453861691504) (lf 16711852233) (lf 16711852233)) (node (lf 2056419) (lf 120955809267726) (lf 2056419) (lf 2056419))) (node (node (lf 10625756967207516225564) (lf 16644595832) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1515577) (lf 6641584557038233780252) (lf 1515577) (lf 1515577)) (node (lf 53332689952801) (lf 15973376110) (lf 53332689952801) (lf 53332689952801)) (node (lf 2072701) (lf 93469226123296) (lf 2072701) (lf 2072701)))) (node (node (node (lf 79791760605869319544422404) (lf 3162371) (lf 990885382684377130) (lf 79791760605869319544422404)) (node (lf 57727649128457) (lf 107215269527616) (lf 57727649128457) (lf 57727649128457)) (node (lf 70922862534705) (lf 8265042157312772997160) (lf 70922862534705) (lf 70922862534705)) (node (lf 57731273498665) (lf 140746616209416) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7822230218758660702340) (lf 3391797) (lf 127556637229126) (lf 7822230218758660702340)) (node (lf 97318390292621) (lf 92369580261406) (lf 97318390292621) (lf 97318390292621)) (node (lf 1513271053890756680) (lf 9298185932829023305780) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1648386740367253606) (lf 9395732492) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 10478164998020239958036) (lf 3244399) (lf 9445804952201567518828) (lf 10478164998020239958036)) (node (lf 106114751783081) (lf 126457259802696) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967070931) (lf 1112511163147206668) (lf 14967070931) (lf 14967070931)) (node (lf 7852433461) (lf 8781370836397368541204) (lf 7852433461) (lf 7852433461))) (node (node (lf 1335331) (lf 1144021518205829148) (lf 1335331) (lf 1335331)) (node (lf 16711688377) (lf 7084360458003596869660) (lf 16711688377) (lf 16711688377)) (node (lf 15101321377) (lf 1112519964743286878) (lf 15101321377) (lf 15101321377)) (node (lf 1153060609606975724) (lf 114359947362336) (lf 1153060609606975724) (lf 1153060609606975724))))) (node (node (node (node (lf 1204359) (lf 9445881521099734106302) (lf 9445723845626832846880) (lf 1204359)) (node (lf 95119098552483) (lf 878307491996762156) (lf 95119098552483) (lf 95119098552483)) (node (lf 33539064504349) (lf 9298167905236374257692) (lf 33539064504349) (lf 33539064504349)) (node (lf 15504007331) (lf 78074452492296) (lf 15504007331) (lf 15504007331))) (node (node (lf 94568470126724) (lf 3211535) (lf 9445723851124390985770) (lf 94568470126724)) (node (lf 6789194545579406164104) (lf 123158389456992) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1728707) (lf 1144006672785473576) (lf 1728707) (lf 1728707)) (node (lf 128108608659657) (lf 8707908112678497615880) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 18143619751945) (lf 3440961) (lf 130857453863016) (lf 18143619751945)) (node (lf 61026049810447) (lf 138549740404776) (lf 61026049810447) (lf 61026049810447)) (node (lf 16443416725) (lf 1116998268758130752) (lf 16443416725) (lf 16443416725)) (node (lf 70926084202545) (lf 9445669791436188024844) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 10805829775) (lf 3391869) (lf 10805829775) (lf 10805829775)) (node (lf 93091568025198314593337364) (lf 138553766936676) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1008927827197329564) (lf 12013830180) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2039929) (lf 1071938082557100052) (lf 2039929) (lf 2039929)))) (node (node (node (lf 11074084997) (lf 70926889590881) (lf 11006345252) (lf 11074084997)) (node (lf 8412526040113757855906) (lf 1135014320159031342) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 95509714830349899919622172) (lf 756691606333358110) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1099008067021611234) (lf 7305649318299359805448) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 14161191059) (lf 3359007) (lf 8560181059691454447664) (lf 14161191059)) (node (lf 837765199746654370) (lf 1135043458626453624) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 57729796874311) (lf 8486511174787770613804) (lf 57729796874311) (lf 57729796874311)) (node (lf 16846266603) (lf 8191020978444014092300) (lf 16846266603) (lf 16846266603))) (node (node (lf 10805780617) (lf 3359063) (lf 9445777909713082318918) (lf 10805780617)) (node (lf 131403384971407) (lf 109962840309806) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430150857) (lf 1026943867859796064) (lf 14430150857) (lf 14430150857)) (node (lf 958563) (lf 765690006005432334) (lf 958563) (lf 958563))) (node (node (lf 1318945) (lf 13087637548) (lf 1318945) (lf 1318945)) (node (lf 1515687) (lf 7084324427007554584600) (lf 1515687) (lf 1515687)) (node (lf 140202699612375) (lf 16577593424) (lf 140202699612375) (lf 140202699612375)) (node (lf 8389615675) (lf 8191345242015231868948) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 13355786375) (lf 141304358969537) (lf 9445723847825856102436) (lf 13355786375)) (node (lf 15503581351) (lf 1008913531397734458) (lf 15503581351) (lf 15503581351)) (node (lf 12819325103) (lf 9150359772062875484200) (lf 12819325103) (lf 12819325103)) (node (lf 131407143526599) (lf 9127297032) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 83418980840616371656237060) (lf 3162411) (lf 15570108476) (lf 83418980840616371656237060)) (node (lf 33538393350181) (lf 102265050841116) (lf 33538393350181) (lf 33538393350181)) (node (lf 1925315) (lf 1144009971320356910) (lf 1925315) (lf 1925315)) (node (lf 139104127639725) (lf 765688906493804556) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 119859250970770) (lf 3391845) (lf 8707908158857985982556) (lf 119859250970770)) (node (lf 35737416605737) (lf 136351925076026) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101141145) (lf 16577003528) (lf 15101141145) (lf 15101141145)) (node (lf 1859763) (lf 130851414065166) (lf 1859763) (lf 1859763))) (node (node (lf 123705863954589) (lf 878294296514854936) (lf 123705863954589) (lf 123705863954589)) (node (lf 4362543145) (lf 8264898035527627112476) (lf 4362543145) (lf 4362543145)) (node (lf 70925010313249) (lf 936857586157355078) (lf 70925010313249) (lf 70925010313249)) (node (lf 68726792364093) (lf 8560054950105794822176) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 110511187370119) (lf 3318163) (lf 114360618450986) (lf 110511187370119)) (node (lf 97318121824421) (lf 954873085252239432) (lf 97318121824421) (lf 97318121824421)) (node (lf 96718788228421268019740704) (lf 9150485872852442087464) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 66527500755017) (lf 8707754990291166740488) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5838675991) (lf 3522869) (lf 120960238452816) (lf 5838675991)) (node (lf 130303739125901) (lf 123155906297886) (lf 130303739125901) (lf 130303739125901)) (node (lf 1835217) (lf 9298023806540972556346) (lf 1835217) (lf 1835217)) (node (lf 1648386740300070958) (lf 1071933684510588940) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 10537312397) (lf 3342703) (lf 10537312397) (lf 10537312397)) (node (lf 105564995961004) (lf 139651399532616) (lf 105564995961004) (lf 105564995961004)) (node (lf 2056411) (lf 1153057303689166860) (lf 2056411) (lf 2056411)) (node (lf 16712114357) (lf 8117306064141126238228) (lf 16712114357) (lf 16712114357))) (node (node (lf 15235063971) (lf 107212987826206) (lf 15235063971) (lf 15235063971)) (node (lf 9150449853405299277976) (lf 837755300114546716) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15101305041) (lf 1153049059969204328) (lf 15101305041) (lf 15101305041)) (node (lf 1153060609204256988) (lf 129753110380576) (lf 1153060609204256988) (lf 1153060609204256988))))) (node (node (node (node (lf 1597587) (lf 2105473) (lf 9445795903220870905888) (lf 1597587)) (node (lf 125906229436579) (lf 1035935128222482476) (lf 125906229436579) (lf 125906229436579)) (node (lf 68723570860061) (lf 9150611967044938924060) (lf 68723570860061) (lf 68723570860061)) (node (lf 59930430971941) (lf 7674512142180183867400) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 148437157003279) (lf 3326223) (lf 9445804915917683802154) (lf 148437157003279)) (node (lf 8560118009301034123400) (lf 1035953271707844708) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1468229559387750471) (lf 8412526040109193527340) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 136904835899593) (lf 9445804897225986129928) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 84122774184073) (lf 3211591) (lf 140753461313646) (lf 84122774184073)) (node (lf 105015240155307) (lf 102266124582956) (lf 105015240155307) (lf 105015240155307)) (node (lf 52232641372183) (lf 9372062987713613070400) (lf 52232641372183) (lf 52232641372183)) (node (lf 62129722695729) (lf 8781641047976964751372) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 122606352326807) (lf 3539325) (lf 122606352326807) (lf 122606352326807)) (node (lf 828761849185206420) (lf 16912449648) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1826911) (lf 16577282090) (lf 1826911) (lf 1826911)) (node (lf 13872496543863466164280) (lf 122055723565076) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 738671712145571973) (lf 70926889394241) (lf 114360215797796) (lf 738671712145571973)) (node (lf 8412526040113757855876) (lf 900827139937992756) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4362592303) (lf 7084333437505344225310) (lf 4362592303) (lf 4362592303)) (node (lf 1099008067021611172) (lf 8781388844198808289288) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 15944596496403) (lf 3277089) (lf 8781587024572645507120) (lf 15944596496403)) (node (lf 1053944579064422562) (lf 92369177608216) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14027399367) (lf 8486529189186280128556) (lf 14027399367) (lf 14027399367)) (node (lf 16040943787) (lf 9445399575458545303564) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671595667) (lf 3244381) (lf 8560280156475442823248) (lf 10671595667)) (node (lf 8781505959783715651750) (lf 136351119769646) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16711950551) (lf 1035953266137808996) (lf 16711950551) (lf 16711950551)) (node (lf 2023669) (lf 96766553096206) (lf 2023669) (lf 2023669))) (node (node (lf 35736342749209) (lf 13087801408) (lf 35736342749209) (lf 35736342749209)) (node (lf 1466535) (lf 7822284261949826400280) (lf 1466535) (lf 1466535)) (node (lf 1144037465621479582) (lf 16577708126) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 16980599003) (lf 9445723839029763080212) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 13355901063) (lf 141304224555201) (lf 792726996932493354) (lf 13355901063)) (node (lf 22542605918217) (lf 1135014320964337722) (lf 22542605918217) (lf 22542605918217)) (node (lf 17114325167) (lf 7379508369780556333096) (lf 17114325167) (lf 17114325167)) (node (lf 9076870068535266394278) (lf 1071931485487333384) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 99516339658901) (lf 3309867) (lf 990900775847247932) (lf 99516339658901)) (node (lf 59927477755949) (lf 117658213859356) (lf 59927477755949) (lf 59927477755949)) (node (lf 893009) (lf 7822284277342989189172) (lf 893009) (lf 893009)) (node (lf 138554371817644) (lf 9445498654650347634700) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 51129505521685) (lf 3408231) (lf 9445795936206219739228) (lf 51129505521685)) (node (lf 11215908654132681343016) (lf 123158187999296) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1117015867253227672) (lf 1112477078286237708) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8121131109) (lf 8707854072781503954958) (lf 8121131109) (lf 8121131109))) (node (node (lf 123708011454621) (lf 107212585173016) (lf 123708011454621) (lf 123708011454621)) (node (lf 8120639529) (lf 9297915703657241051164) (lf 8120639529) (lf 8120639529)) (node (lf 12987084341976450596896) (lf 1062963873282097232) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 141304224768237) (lf 8117360113933724549152) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 900812293645844612) (lf 3178761) (lf 129753781469226) (lf 900812293645844612)) (node (lf 128104984289447) (lf 1144024269602144328) (lf 128104984289447) (lf 128104984289447)) (node (lf 141300197744801) (lf 1008898683024703528) (lf 141300197744801) (lf 141300197744801)) (node (lf 62129454227529) (lf 8707800026287440527368) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10671562903) (lf 3522871) (lf 130855843250256) (lf 10671562903)) (node (lf 130303739076749) (lf 139648580960286) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698586323) (lf 9150539925943575281722) (lf 14698586323) (lf 14698586323)) (node (lf 131407344877742) (lf 122055186694156) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 121506840682645) (lf 3391859) (lf 121506840682645) (lf 121506840682645)) (node (lf 483379) (lf 123159664394326) (lf 483379) (lf 483379)) (node (lf 68725987057693) (lf 1112510063769780238) (lf 68725987057693) (lf 68725987057693)) (node (lf 16443547861) (lf 93468420816916) (lf 16443547861) (lf 16443547861))) (node (node (lf 8338730055520019054755) (lf 878307491728326696) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 94905178124558541550665770) (lf 7822284264148849655836) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709890896033) (lf 5903588682303826657288) (lf 123709890896033) (lf 123709890896033)) (node (lf 115457138711704186634616894) (lf 8117459193125526880288) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))))))
set_option maxRecDepth 524288 in
private def p41021 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c6601a807aa62f202c19d8700a62b4be409e531388d22d92988cb6b16be20ac5b3436184ce0d82987c8bf03914c362348364931307d415e496193122582476c91311d94c2e0f481e507da122a984c4fd0eb14c1e2f185150b2d4c1613791d6a60717b497853018d7e1c0297fc03902ee02d407852fd803208e297dc0190469228e44080739326228a038c073000201c297cc3c50911220e441898111d122964c088a4a5ef261c4a752f583ea08ea979c4990d82136a978c7ab10c54bbe02880a6a513159c94452ed80a200cc03f48c39226230a975c4db25d31af435d8758a5cf11a40e7493184760e6c1e648ad915a24c2951c5f525454b964048700812f00ec1798096a5c71f0420552e189b64b7e24c8758a5bb1afc26d52db85e647da96cc1f50469242e4c9890aa5af0fb424452d5873603ba969c60909ed4b46094807ca59f0bcc8f352cd8be213da486c97312194b2e00c80a6917f25cc45f48d791ae2644472493d932624f2964d2b3258f003c05252c58ace16fa961c5671012179c2df52c1866e1afc8fb52bf8ef61fba95ec0b50fed4aee02880a4a5731afc15f52b7816a4ad62b98150a567060404852b186d24abe475892ca55b1e543c885c2a5571e543c885baa5530efc3ab865ea54f12040f552a5804e01b2951c8090b7d121623f848507994a861c5838900454a7e12e836891d72524475529d834616f294dc011012d4a6635c84da833b06740d083cca52f13642de521f8f22116c90f48198f22206294ac7c10fdd0e861c383a3074200f410e80b500454a4e1f9829ea5231ed43c488230dd61ff2947c38501be0f9c1d1528d81364a2e0358895912a264443f52898bd21662943c455091549164c08882934349144d049679326259a942c453091110061bf8400a507268c4d052818f1e0fcc3d8527f83be123a93ec04d0946026c93dc9211302226248cc9191236267a93cc13100f923c64c488f0a4ef032c1cb49019346240293ac45d067949ce1278660a4cf114493352718ef6146a937c5ef091949b62d390eca4d718ac3ac526981de032c7d0521d8f1e0fcc90e526784960dbc19e52658f1e1a843d85263899613c28a5c72d0e461c5c8a552618f1e487292fc4cd09e5497629385bca4b7133414f52598a1a1d6292bc24b068d49563a887f0a4a7117c37f525181ca165a8d0c7870ec2463c3cf8937a48a24da468c27107624684468524f82da3e5247bc3ed091921ee43d88f6872f0df41cb524d8f221eec40a524b933224c2924c8790235491e229848c91f30ec43cf88f9248b268c4c1427587be1e1c13a48d592fa2352921c77b0fe1490648b89879312261a91fc7790fe148f63be923890f321e44c643a7870a0e9a13ac2750f3e48ee46a897d131548e61c283e3074548de4778984a46b1df43f8520f8efa483a919c87b123148c62fb8596915f2624457522f817a0462916c7bb0fdd48ae3c7877324420edc3d852298f1e1ddc1f487b0a44f032c7b948ad933222b2912c4f709a5488e47788aca443183c33048ef933223ba90fc7c7103121f643e88f90761234e4c488d292bb268c4ae521d8ee21ec24bdc97d12f5486e3a983cca4331e041d252178f22117c40c881b0ea60c9c1e6521589a2484e09b8080a4231de4907c7bb0fe122c626584f490f321e4458520d870e1e443e38758a4170e141d043a5870a0e92904c1310101481e902906905ce3b52902c2cd059e3baa82fc2e920bd111622282a507ff1edc1bf83fea04340d476682d52041480e268807ea403139c73551ff934624da1a1c7bb102d0d061a083c3068547f635c91f6a3f717ec09691f982fe07b28fbc1f5057147d60f9825a914f25cc45347f78ada05423f9c38708161d241e6439f870a0e7a31fc7f70e821fca31cc79304a6185c32f44938c721d0c31f448f89260ed42474d4f876a0f0c14e4d179a2e353c4138d50a3e7216422a8818a3e30fc414f51ef82fa47b601c8090a3d7120c23e83cc92cb149c256487790ee25928f4c2ff23cf00ec04951e587d60a7c8f1c3c30915478601c8183012112be24a84aea3bf0fac1f881ea81fb0fc41c580fd23150a86127866285370a6c1db82a0a3bb095c307865ea3b722344c988e6a3b30294053807f00fa042c22e83f12315475e25d91b0a3ab264446b48d986461bfa439c87311b20aa28e9c3e30919474617c8092a39f013404d51cd805609ac03648df90ee237a8e5c6b309b5472609480e8919b252446651c78ade1d628e2c6b30db9470e8c882a8a383264c46c51bf808602728dec04d23770c4c04e51b9813a46468c888d8a36f15cc26d51b5802646ce1778092a363012403651af861e0aa28d6c01323570bdc04951a9852601fa8d3c3f1053125fe4cc897ea34b231448ec9911239468e4638993110146864d188f8a33f0a1403f519d809a02728cdc28d00fd463623087bb2319466617d86dca32f222c8cac9911129464e09183cca323264c44b48c9930223224a8c95312a1463e27d8520a31b1e442da88511031462e3c9824f0799462610d822b0045461e22081c308ed46163c886fb2307095c3325181a2fe352c3408c8ca2ff19a43378c92a2fb19a43368d2ea2f7093c32f51798a66040c2b251778cd218343125175852209fc1e6517387a2103423951718c1a1922111c2170446008a3ccc7870f31) (q (ReplayFast.packedGroup 6 0x51460bc944f816a0552a26c1550f92102aa25c5670b29512605b852d0a05087e10f8022a88f17e42ca52d582664b52a22c05900b60f3299dc1ab2675510e05a93510b3651060aa81ab122550fe0ab943d88b61f1c205543b803208eaa1cc13302420f32a1bc31727c650d68c8809ea86712548e55431a84e072ca17c8bf1135482601a9208a2f305e48bc542d806e01f2a15c11f079950a603083cca84f063404d5425816a00d4a11c515284304c4075541f8a46140aa0ec1f505da08e2a0dc317013d506635991b6a82f07f430c541584d6475aa09c04300d5504608b806aa81f092c19f540d88ae0d1243ac30d013903060f882c30416030443a540b85fe00ec047540985fa0252a03c8a71121501632a84b0a8070fac14c5401863a0ae29ffc0e90f0603aa9fec1a325754fee99f819d25754fe63008598998f190c663449f8c86127a9fbc6b727eb1ad43ac53f381d203ac3c1920aa7e31e041d353ef83fa18ea9f6c235047218d41d153eb830e1fda9f4c7e90dbd4f9e251830b0c821bfa9f2c46306d14f8e166937183e24dc29f0d3390eb21adc26d53df866e0afa9eed2210dfd4f6e2bb840902a94f6635992e2a7af4dec44a8068a7ab07dc3278618a7a714949e8c0b70a054f3e14d8b0aa79b007411c534fa69e0e8a9e5c4a301e749ec8ce40ed81e6004407653c98d720bc415c53bb8c6a18bc9dd53c7832e02aa9e2c5750eb14f0e2408378a7830cdc8fe495f92be250431253bf8db64c9e3f587e326724c9c3ac53bd8c6218ac9ddd3390b32165c3f19258a3331acc8cc53b98012128a9dbc27d00f54ed63f28758a7671fa436d51d985f647629c9c30d2752225c44691c12726022a8cbd19701154ec6436886b275f1eec40e53ad88b61f1c40e526b8c6249aa9d5c60f0cbd4ea6186919ca74f213c3f853a5862e46fa9d1c321014d4e86052805907994d3619091fca3b300dc1428375269a0dec19391d9232704d48c9539f863e0f329cec52b021d4e6e31986dca73314140685397923a21fa9cac03b05f2023a9c9c00505514e4640485baa71f465404d538d833205549c5c9130bf616628e1d1c301414e2617793830026023a9c3c01700f94e160f882a8a7070bbc9a053818ca212aa9bfc05700454df629384aaa2e70c348dc9172a6f7010c8dd518f83ee463a9bcc6070ac54dde24381eaa6eb05c49a8537385260de29b8c31705514dbe0f98022a54715cc9515359807a4d629b6c4a900454dae32184a2a6d3128c9b3c6f126cb25d44915361806e4d829b1c6410ff21bba9b0c28500f54d4605a8150a68b11ec9a8531982524c6298fc32d014d4b8e32886fea40b010c04d51d9a6a201ea095c11d02560f328c7c62d0c9a18628bfc32d015145f602e80aaa2f302d407546538ca6096a8b9c30d055545c61468080935b194425749a385520024050427d84fa0a3c1e6499980ba0292468c02711a1265e02891d893271e548bc499189a24d124c0c60324c525f616192048f1b1e2c8b8464b8f16192a324c78b0c91100e1bf84028a431e3429047ff8f1a463a3cec7870f391e863c387a08f371e1c3cd479f8f0e1e7a3c4c7890ffd20063c488008ffb1e243fe496b8cd645fa4acc66b22f90e4e1be8392872b0df41ca439986fa0e624a9c43d22e5246e0b8931e92270e1c97149079236241a459c91b11652446489891091c3244c47048cf9226233a44fc913113d00364c9800c918f264c463493392a624ca45ac9531169255e4be895891c725f447149499332265a4a0c99912ad240e4cc8902916f268c45b4921929226b2487c949121d03ee4c080fa90eb260443a48fd93022482437c99110dd22ae4c8896a90e326444a043b191fa0ec207dc8ab01f50036438800c90eb21d4006486f90de0032954c17301214a462269290a4e71e4c93943438f220d0a932c3f324c948ae34a922aa4431e4c91051f38f2247ca8eec79323b90a863c982a08967125425944ab892a12aa40ac791102920763c8881c902f1e4440b440b870e102a281c4970a051ec63c787b090371e4440d43a3870a0e8a330c7930cc1460e3c991828ccb1e4c332465d8f2619728bdc79322f5197e3c9865e8cc71e4c33144b1892a12c2256c4950959186624c861883ff0e240ff45338f2a14ca3a6c74d255147f617a91fca6bf1bcc2d6897392e225164b98944a6bb196c12d535b85da47da9acc3cd02560e6c07453398ad64ce2051c1970fee07a400b80b908f612040519357864a0f324bac94912e94d563fd86f2a53b159c2f4929ca6a70cb437f52a582524a929a8c48126954d3e01e8238a697014c9a5534d88f60cac1bc534b80aa0f32952d34b01d52346952806b07ba23429a5c01700f54d260c0934780660242444c91311114d1609b80858526020e041800f01094d0e3bc87eea6831afc19182b892ff17f427b48fb80924a9239ec3b10e7a25fc47d423f85160f3211bc23f002608da99fc05b0672029a99ec7790fe94cee0d383cca67315a43ac533789a201f299ac295079923fe1d8891b11fd4cce3d58564a6630cdc980532f87d61222996c6b10d5e183c33247a38f4621b2991c573035a4c8a446c99311194cae112829aa65311c45b25327892e136a3e8d0d30fa24372992c5670b2d4c8e0a89321802e029298fc19725794c763e2881886670ccc1e6531b80a2) (ReplayFast.packedGroup 6 0x9c4af6d23b0f3d4bd618392f506112ffe27d8508977b2ffc5de80c92bd957c6acf90fcabdf222427755ed818e337aaf5c72d09dd2ef65de8bacabd3125426d4bab87222eaa5dfc11703a52ef65de80cd177d579e0ae8fa2abcb017425655e392822612af0c39115a9577e007943aabbb48dc1cc55db803a08eaaecc40f1685575e28e9554abab2af456a80cb15b92ffe5d68bef01962ffaae9c1672ba30b8c04555cf8fd61f9c88e55cd83020252ae5c5b52b93118440d55c7964a13b459155c583e6135401b8055004534b65a48b65081a2d52639cd2d18ee19c4639538f85f6546a657c043271e01b2656ccad195619f4657506989c236ca76ac6510dfe0cf4654c05d098a12ba652c2d105ba417c8344ca3a0be3b841698ed4994340ec77547a38fce1e8a64ccc99195232842068ca49933326465184191935326620984251931417e16a905eab8703e48d055c18a66134c2ae55bf80260242945c0432516027219acb0f0d162e4a198c331066a0f32adec267190d56c6ad88f02ab77187c78055b984ce0e4410a55b787223c9aadac62b267156ce446808a9c17010c0268e0aab63137c77d4107820e008aad7c38903fa4ce2ad6c4e121f156ae27384e121f956a632b84b2a0570ba4173902aa07740ec85182e3206940ee16e82d92075569e16b8ed2ab4b138477c55a3ab3a568626f959f89c23c0aaced0fd2b37139c77d55998e562f6aacbc04d01415656aca8e63097643a2acac4b7097a3982697cb0b1a5a2dc2638cd2f18e1564e13782671c79523e3b1948eab2321ec4cf4979930e25e2610c6791841563e48089949a5b1a2c33a8d2cab1b19cc344868d1919562e87d958989c23c02ac3c7930f221bf2ac2c02b2b07010c036558180be12baabfc03d01d155f62738eaeaaf713541e08063254155e626f8f9aaaef187c6cb557586ca52ec8ce55738d2e4882ab8c4e71b8d52ae01e80ed01d60e14a554d2f9a5e55c4346867f191155c66978c930d0e351a697c6890d1e1a0c6434c7198e255c469486851a5d55c6340868b1a5531c663a8c770cfa31c2ab7c011001e043aab6c1870b7955ae019807caad3121c09b81ecaacf01342515565880a102440b5563821203fc03e51a780fa01fc12591a6aac301f403f824b28b9557e0199474aabb0554a818150aab71fec2d6555980220242aabc1750fed555602684a0aaa715cc0cd85bcaaa31ae415e554f898613ca9dbc129006a11ec24093f3269602cc9db554d832e02929c6d38d02a1552e02484a0aa93003c00b856d02f6136c0aa87f7011e166422c82b31225551e26380812a8b151c256554384ae197aaa0c0670d1e09d2a9fc57302a5094601192a104a20f323dec7bd0f7e136aa9ec44d0ff954ee335878caa73003c00c823caa6f0cec0d080a8aa6b0c3c15555338992015c4d655318302165aa97c6bf26b554b62ff84f6aa571d8c3cf552983be1232a93c05d014d54963da87fcaa471d9c1ec842524ed548602b84ad0a8201f2a8fc77d251d54760658118aa371acc36f55198f762062a8bc56709b5545626e84e11de5544e3218690aa234dac348c69110ee248aa87c50327e954362fc94ccaa1705ec04a51d180764742a84d2970b76118440b55078d661b6aa82c8d511e551fea3f9350aa0711644895501834607aa051c175014553de2fd94f6a9ff159c2de54fd89b21b72a7dc17529f315b42cb54f7890e1eac3f4886ca9eb13642cb54f38f36490423954f18072060c047541180525042a77c50d0a264fdaa76c17726a153ae0c09408a9d30fe4a73c56d02a9539609c812507994e3e9c7887ea9c71e3c35453f58dc61b743de93f4a9c30a1c17d837aa9bf138477854dd83460292a6dd0d109c23bbaa6cc7e90c021664a6bc4d90db553560f8800ca9a7121c1bd54d1913e24ba467c8cf12d12226444892ea99f159c2dd54cd8fd21652a65c91302ad5326440887f118e247410786690945531e0f8820ea7bb1acc196933f27ba1b72a62c4e121a1530e2f785bca983068c2df54bf80524914a0854bd86c6027ca5dd19511c952e62f38598a96f063404f52eb892a4baaa5ac017010152ce2b981b4a9631afc8db5173859245caa26d44d09b552be3598700a56f06b495b54998f0252629efc6bf27bd52b61448279044652ae05983cca953002403654a788161f2426d533782624cdaa52c61b0f9e1b82a51c25d06e906c60d880a4a943183c3ac549f8ae21b0c26d549d898e01f2a4dc4d101054c1e2b38183260d5266117920aa92f16ac28e84aca92b0c4c04f499780ae12bc4cb84aca927015c24a84c712c9524600582a8a91f0f543cd548d862e4672a45c615096552262cc85970ef61ef43ac5487898a26b2a42c7c905665162a41c1871331520624a84c512c9116e3e3845b102d51fe22c8154a8fb0c5c8dc9370a8f705ec0485479835a4aeaa3bc9490fb551d617e8092a8e70c5c8e154718cbe12aaa37c18d0b9650c2a36c049005212ec9b59397282151ae378946992ea2272a33d42f013d5196034838d04ba08d2a31c5e30b29518612e820a84fb069c0d5827d28bf0f34097931aa66b0a0499a545d8276049c1e652e18fc64fdc9705357814a4d5c053545b87ce0e8aa2cc4570815515e19c833b0799515628893f6a8a707d417a8238866701449b0432f865e0cca9abc45d26ad))) (q (ReplayFast.packedGroup 6 0x56e601895b8addb1d94b7654f386ba53caa1ac3172869551e02b9546adef0becbaa51a9899e46a2b6ec3d52ded5ad62fa96b4ab1b20d4b6e4b3b804e2cea815c2e12055417e170905e98e75634639557b877e55eaa94c3e32a515d663b0879ca7370bec9cd573385ea5ccab7dc4532df55bbe33496eeadb70f54b6d5625806e5892b65c4492d9554ae1ea952aa83f15bca0f52a383364a8a4c4c6b91311505e3609416a31f1aec8c752658ee649925d3cba516d620e45d3534fa69e08dababc317031a50d2baac293006e18cc8cc823903e607dc26880190d561ac4aa3866487030dfc1c082d1055950960bc9424aea717cc27b44c3898613d2ba8c56d02ea1662ba7c47106c95d362288344ae9721c42d657498b92556aba3c8190e01259624a8964a4a7494c37e56d7806e5b5aba2c19908f607a2ba1c60f0d3245eaba0c4c724115cfe019808eae7b045c06752bd82f24af2b9dc4b90945518e2b39462ae73179427b52d1806a4b42b9bc12926c1467e01b919ea66f00d40289336ae6b117419f5733806e0a340fa97318c6608e2a11c13128454a9601a92a4ae5f190c5cc572d85de023ab95c2f7011d5ca646488daae4f036401157258b0e136ab91c6b90db94e0629384c527015c860219426ae3f0174a4052df892e4b7ab8ec4bf09e95c6e0c380a4ae3305ec2b68091012a004400a87f702aa136c0d582b328995c5ea788183007202d42b694ed25fe0554075859b0efa116448983e705e6482ab8ac6bf05755c4e9f3887ea6c7149c9be93630b81528e18594a291b31afc46c57118dfe1c0c23086bd0b6a2062b87c6b905715c368d1820aae170994021802b2e0a01b2b84c2ef012959060c685cb2c815c1e0ab80b5030959960bd9664ae0b21fcb81d19510e95c0625d936aadff014498f56fd85b2022aa39c1f128e550c60c69430adf7076447b56f98562115c48956f7adb648dca4756f5816a053a9b7c49500c24dba37cc6f909b554be191952e8fbb1edc3ee56f38eca1edc36387daadcf1d94b7356f18b461ffa072c78301ca516ab77c2470dd21e32b76c4270d9e1f6ab75c75f0d0a5ba61ef879aadcf1b3c3db841d0fb55b961ef868b0f415b8e28a83a2adc3181427b43ff92020ffab6fc843216553ce1eb868b0ec6210ca7956dd8eba1a2c3cd56db8ec60e52b6cc3e32d7957e63b195f8adaf0a1411c56d588be206ab69c4570e015b4694187fcad9f18cc36d56cd850e0deaa1ad43526e15b2e3dc8788ab67009cad956c988260ab2b63c3e907455b161f4877724155b0e17d86dead8307c410556bf8f06039c91c56bd8efa482a9c9c2c727255aee4e38022a50f0fbc42b9286a62b0fb40ee9314aac31174ab051db86ca476c045556380fe558c99a56b9891e2cd293cc03524f15ade12b8344ad6b20340d285bead6746f4026927b26d55ac6266954ead5f1334b215641ac8216aab56c89f12955aae1f883cca84700d4a5a9422ad53027cb53d4bb06c95a9623587d510955a8e2689114ad4359cc823569fa1b20b74781569d85ae4c32b4dc17b011d5a669b8907ead2f07c48d7568f8ace5a3ab4ac26505b20da25dfc5d708e22efab49c05d00455a462729106ad1f17942df568d83e20ab2b45c17723d9583e16b960ead134dec1899680ad0f00ec959568584de0d9ab41c30d10ea5a06a5d8362acff1d6497484992a2d59f626b8704acf700ec04856798c860c3c9b3565dacba441ab3bc5f309e54b260d192c8aceb0f9c1cf567385ae4362b38c60309e521ce0f8836310e6239ab37c1f1059a1bc447082a8ac3f0174b0f5659acb20272b36c527299d59ae02b807eacd301349b556678072024ab32d29b0fed598e26b8022ac230cb4a93418985de5842025c04b0312026ab30c1310105597e3bb928eacbb137487e565ba0fe3c0c16890d8a5fb003c97e5659913a25d43795657803218e425756558976190c2519653924625d43775415805650529b3d3670945594601b941cac9f19742b992f2ac9b249444f809cac971bc4470c8e112ed5926261964780ae12bab22c60f0cb9590e30284f2ac83252c44f809aac7f4e5c037563d801e024ab1dc033012558e6a1385d10ff60634b1bc89b2c6b25142d65633809212ec8eb939726d558c60bd9346ac5f1374883562d817206540a8562b87ca0e7ab14c16525cd589e02e89acac4b09e40f98234ac470a141bd56218c6a18bc3ac535f814a029c0c3830b26bd587e496892712ea21c42d685a9030e147405584b30616190437a561d862e4a2ab0dc37f088e23fab0cc18d195d585e02e8657095d46ce01991b2ac2b1cac277498985ea2622b09c63305fe47129f3c04d232a24749f3809cac230c84049800f014d583e2348368aa9f17ac2795521899a00cca90954e967705840454b37966e2cf43398b3aa92f21c48ca85cb284e06340209496aadb24748ca804d2aaa026c28e956cac1b17dc278560b8bee582625f84f28947012425156078bca13ca15bc1f5056d581605281eb00b2016c24256038c661b8ab00c0bb0a0517c62f884f0abff068c4cc55fd85060deaa66c5670bce5332afdc567253154761e9951c8fff03e43ff55f987aa1e72a02c06128094de63d59378a853017ca1454f988c2055a39ec17b29f10ff61fe873cabef263c3cf55f587220b5c5f04d0d9a22343433e8d0eabe7) (q (ReplayFast.packedGroup 6 0x53f4a8758c7899212b2c62c7df0eb1630ec008758b18306348e758bfb1620dd41bd845123d623dac03c641300d62f61e698ad06f262ee22a8700acc31344b3058b98fc221a2bd5d7ab21a162b619398acb16f13348cf58b58f261e3c35758b389a26192c58c385071208d2c57c4cd2cc162b619583ccb1571bb442558a986420bb41ba58a7a33a1ba4ab358a581761d62c51c26b298d62862fb84f6926300f4bf5801900b224c2c4fc4cb2a9d540e95e94512a066182c4ec7cf0875626e30184f6b133171427c583d870a60f2980c3232601625e0ac8154b12b1f4c236843ab12703fc09e58918ff24c4441688331715623e09b807ab11b1d041d3588b870e0e2415f535982e24d62af9c81f31161c6c8a353a1aeea0ca42f781a33056537402d93a0aa030f7caf953a1a9ca4e842409500b1171c1c3849148b1130e445f058878032004c03e545b8f02516ac42c0570961620e3279416aca30a14b28588180324d829a2d34526c161fe0b390e2a49f493c7dc528d80864a32c3ec7910e0561ee00e801301e161e60b3816d1f7d4d6605a9358b0ef0bb415e58758ace55b2c39c4cb2c8561c6a8c8700b0d71e3c3c8886aab03109458e49ad8ca226b4ac0986b22e961bebbe8156acd71324b3551f9825247e2c36d8690ef21ac24d6c651135a1abcac080610f5a0f34c35c32b10161c0ac34c6b10d5e183c31e58678b2a49662899258b0cb1eac35853338c064ccac31c80d10d5558602892ef2ac24aeaa21c1790ada510ac30c1792f8d512e2f2944ab0bf0ac405546ad8c821ab2c2ec0512335616e2f492c4a7f7014409a93fab0b3131c4cb5171826245c2c2bc7ab0c0e21aac2ac1752f7d614e22b82b1067d61462fd85150b39613e0ba856d2f35608e096851530454b5601e92d4b09b09bcb19584b88e2074ac24c5d108e20742c23c337015561162b68156aadf14a4ab758438bf60792c20c7790c7960fe4d087fc8a3f1eac28f46c38d860ae2c1ec3e3079960ee0f981f70cc960e62ec84eea33700dc8cd58378f5e158a814c2d9058e40a2c1ac05d095e60cea9382572e6960c60ba81e6aa9b553495445178a2e0e74077582f8df61aa2aa6c00f2a9960b61cd80ecb0571e543c885c0b0530b7c3eb86d0b04f0884076582180ba6082c12d23d0475608e0bf80eab043149c0d185ef0b8212cc37d80aab03f07d415f581d90a60d0aaabc1972aad606e07283a30efa1672bbfc751103904d601b81352efd6066228848ab02f11ac8065815830e4af2c09d1af11ae55fa9f5c0ad27d560460ae80d0b01f1a5c259580d8bf21662c05cb651742602622a881ab003143cc00580786161c0ab3fc7e10fce59fac02c5950a72218ac01c65b0965600605b941eafff1eac35440c5818a082aa54d4a904155ff60fb8618aff711a4abf57f98a464e42bfbc7e70b2952e62b394b8afeb11c43fd884aafe7149c25957f18306166aabfc30f058a0d92a27c177289d257e306895f0c9104be097957ea2e300dc2689170afdf02e401157ed88e217640e857eb870a0e2411d57e98aae15442ca562b844258aabf3c71913995f96019830301255f8e32197b88a3f202428f572f8e225cbaba7d2af06c5147e2f6886a88cb1cb4ba741138f561582064c465031e073c06481d081f70a2413c83cc809f02bc02781130a3e03eabf0d2e90e014826268920898b70cdc053434d86ae0d3462d57df81fe0f32abfc39b2afd4c3616f930cafbb0b3c9c25237a46e57e2bedc457067d16e62dc8866afb30cdc9775321835a4c840ab57d791be2334a638353270925a618786f2922324444b457d580160352bded7bd0bf21f843f392590e795f4e40485ed0b7d5f4623885d1039d5f3e1c8843aaf9b2024981423f84f608fabe5c0b902ad5f260bd97c78ada166abe2c15d03a55f0e05a817701d55f060bd97bf8ada054abdec17b2f7717e4bd957718ae65dc2b9ac9992e6a549abdcc30f0de15ede0bb96f4af6b5ecc3f39338af6716642ce851326715ec60b081cea8a315b4a2857af8bae5eb623681ceaf5705840b38f6aaf53014401b92a084670ca4054845306ed087e119821eaf4f08dc91e837aa79b00449e657a585060e6c11b4b9197222e4c3388b94836301640d857a3892a134c4e057a189b21b7abcfc05b26ad5e763c9879500ba12cabcdc19702a55e6617d8633050e538c11b83852f313d9e0b681691ecd4e2e0cb856d02ea1fdc0a9801727160ca40d080aaaf335e64192832927421204148837aaf33029c054837500b206848ba531b82524c6abb5c32d2eea54dc35987012ed60ddc3a9848710315e5e35c82f10db95e562e385d320353db680881691ed95e4e3c984b2af231b6c26c8594af1f1ae419082baaf1b0e2c1c38154820b041407f957eaf17173c2ec9154af1302940d39356af0f244c0aa57858b8a165abc1c1ad01495e060ba819726421fdabbfc28900f55df62bb93c4a5a30144968577b8bf64ef2bbcc1ab28995dde2928758aeeb068c0545773802a008411a5771816a055abb7c78124155db63a0874f0c754e860ce93a0aed70cb43599353263e1c041ba83770152042423083eb23155da63ca810b0799538e3c994e2aecf069c8ba57658dba18ecbb1c7790dbd5d86321870f0ff63532bafc8c904255d7626784f4aeb7047c98d57558ff62e829d1c0512745) (ReplayFast.packedGroup 6 0xac6da82e316760e44449888f112223344879245114a22fc03480cf01ae097c134800b016202bc282856d042654343b591010a0e11b449a81c92c3610ca1fec3fd148a049c8d2862111621d3427186912209188609391e111621884273936780563c049abc26b2c654bbe2718ff0948b644c8f08a4495f32e84ae58af8a34b139c77d91e10c3921bea3d856d02f6004400a97790fed0ff609383fd1f9238a47f788b11fea1a463218707097609ac30f869109450ff609383fd10de0624458935725de38747bf8fa1009200ac25d826b0c3e4dac8d29902a6af049c71a90450c861c1c25d93670616029c007947b14894bbe45880312e324bbc08b991d254312ec95052efae32049c3a652a1809209acb1f936a9223625448886d090df644c4378db189ce138c77e486f824e25fcb0684b509966454310804909ce3c04add864304d65442310c4e71c110ff6093903f1f36398c024959b031264441fe861d89c643da1fec18920ee049c7318117006236d46d890d102ba0e441fe80cf01ae02b4282856d02f6166ca2087f687fb0e440f880311152228446688df10de084c10597dd055a02c4057861d0c42097c134831507f9367e1ef82709b3b138c7ce4a4589c641024b7c77d074d1d362718e648e97557c199c4e11e0909f6378896d12de470447e93b90551049e09383331b96557c6b4874d04fa0144c5b4333824e09f48e884e71ad1049e13e8037050a049c3a5978906651d2ec5882f91ac9049e27081268277139c87e412784fa0ccc02898b70276049c6d9935684fb5bfc13e8dd104fa1d2c6db8a451ad2557c26f8dca948b09f43a5874d89c236da3a5c27d2f3a36bc97783211b3e5d741858d990f1e1d2c39f87931b8618ec3a68d692abe58ec6e5836b32311d36321966f0e1e626c6ea427dadfe1d346e7874d2dfe291413e8fa4996f138c88d4a45adfe1d348248a451e0a557c88d8cb709be43fa65bd6ff031242040f8955f22360b3c019803100a24bbc8d4830b222e5f7486d861f11b60e44baf4a458e9a2914b7f84e531ba4422522d6ff0e9a138487f474d80a25bfc65b8a451b5a125495080331aca41a4b24975d0e9929160288757077e5bfc24d8665325600d495093a325de36745228d6523c2557c6dc84e31b8d291601a8d970eae1d1c1c282cd20d246a46e0863b0c86287c5228a9f06d6081c503592b870a01446cb8d83325636cc8348d652abe00cc6e392a10e16369c1c88a46b257365c1df87572dfe126c332874700a24bbcc958d652abe00ccb1d8dc70c7a46a41b584f71b8201ec2ac9918b2571394c6e8db8ac5f137cb17592989c6400ac93d0f709c643f2bc7c2f12f1d649627090e8996f32dc13ed2ef25760c9413e590b89c23b3a65bccb70066648cc858cb72abe411cc8584df207d642e65b80333216648e2669560b2434454c8ec4e32209642e65b80332abe642cc2c90f109be43a2c85ccb72abe642c028991d324243f405387110c86126cb7f83250cc62e62c90d90b196e6474321849b2abe124c02887070c3e029cb7f83250cc634fac8ed55f21f6137c88a4cb7b1ee647476792ef196e64741908ed9323f0b2c777591d89c240fc2708cb700a2029c166832120ed646e2729120b22f4e1446f8893011532de65b990f9d9e592e270903e996f642c0288cb7321e549c2708f010e22592c3209916b21f32dcc85805132363c0477c87110c86029cb25c30b2c96643ac8dc4e1196d3306b259384996f3304c8580512dfe43f477d8cb7092a549c19284e521ee15b426d86b50cbe645e26384ae996f642c66090fd320e014405390fb21d2190c77d80512dfe0c2c190832520ee198c9c288db2382232447e896d09ca1bc437b90f70e1e4404c8b849f196e5e0c87c4cb78ff216842fc98ef06da32dac8bc67f0d1a531ac6dd3850c86592a660ccc125de0c84173c2e71d9e0b5481142e785ce0b3c76c4cc18d8a642c24998db25de0dacc8999170e0e187c66058dbb1b6566e26f959ab1b74bbc1928329099a636ac8cc61f0e0e321c69f86791a8d645e2738f00b22b1c1c3849118983b30745ed820717e1644e2738eceb22340fc1679076819f00c40ae8391019d643e1858321270a3b62c86d90d05c60b44811590da06e0b34835590b85261344041978982765e22c84c3910425641ec838eaf00623b3ac83c02f005a3dcac82c8c711755e260289788b2070b3ca6359018c861c1c37858ff8e9618eac7ec32127915d9624c84d72ec963ee01b98b0b1f31fa42464cc78e22331ac7bc4cd09e963d636f86e30d6a18eac79c0ff27e54dde09b860726ed49563a29254aeb7121c30081eca8bf5d6ca2f58f18a2a540ac77c5f90fd221a2ae3d5c716515e2e2ea978aa4371d2490d58cfb19e4342288c511016e03aac76cae715b220c457658eb8c724d3aba0c0572e8163a60219410a96752cc0aa58e78a1a140ac72c56724b9638e1418277079948c628a9230b1c322ac9aa58df8b9a4062c6ec5f724bd636ea2e8082af4f0becbd358d984a209541e657a7850e18ccbd39602b1af0dccc69c3b731a563562d984b2b0eb1794c3a58d3876a0d1ac68c7710fe1633e86e85d90b9a3fa2c66c8c704154ede0d483cca68b04a49a293b6886b262435c81f507f21b7c11a87cf071a10d2c65c4cb2c194c962f29324b19302d40b880e8aa1f)))) (q (q (ReplayFast.packedGroup 6 0x13ba7dcc0a708ba02927b6cfb91eda3b1a7dcd9311e36056c7dc593182be058c75c543b806e50ec040592f8b62136a9a5c03704720f9407d934b2fdd612e3f4951aaf0f175cc25574582f615b42fd92b3012a1664ba2801105de5e1ac96cb1316120d54581592ba73236cac94c455323b113c3e6591980ba12bac8ac17f025a644e28a80eca70b46449c251c9806a4722c88c2fb050e18cc11b590f898a1944357590987120e1401e823ab2075344a46569387120e2c24a96929db705d476d58fb8d66545a588c6710d162c42c7cc4bd239931461c88c50b1cf46bc18788d791ae0d8ac5ccb6f0dce2ddac5bc117157d4f7e1c4838727bd625640e8862a55f4abc27754bba9760d7ac1dc04310e955461c483872aa15e26523840d14b54a7e23489be9b370b5c1618d9a980312e4a084bc18d725e225d6c8eb253d06e65d681c1037230025d6cbc1037a2eb2c0dcb43169a10645b457dda9764c32bc4c389070e0bdc15e5779870e0e2cc22576783e25a360189908aca700cc9bf55a185f65682adac389070e0bc4aa855a1850a63eaa48cd55097236b29ccd39909ba36e2a21c32d27731acc37f53999db605ec2708d64a6ff0e241c5849526fd4c860bd8eda980b15cc9904bf5980a10645fa52e196a22d1c2068b5ea0132b5c56a840d15b13b6e2b6978c9da303ac1f380f09cff4fd43f586e29cf718c49f0493b84d601c23d1c5310a5a193c32a87a28f5b21b443487ad101a0f323d1d1eb0bce1e8c3ac8805317124e6a4880d091a3185432f476b82be3bf2323c0ad27310fee292966e8707061c20681c8815f0fec057803928ea4784035864707064022323c3fb015e478403584df3251148626f8ff687f70fec035951087f73fbc035c0af024e01ac1fd91e1007251d473d84df0a410fee1fd84e1024e01ac70446458c6256d21fdc06b024e398a1c7c2a12c8a18e411c406b80d602bc01c947523c258bc03580af007251d48f099268703137476d429189ba3b4209dc2cb270901ae03580af2b420a4427084b91e0235a46b2871126ae23f426e892b1dfa13bc2e7813b1dfd0a4603580af2b421384148831589ba3bf2148c31505223b6218ac2a30a2a510a08ac4df1e0501ae03581152b390aae32193570e1e084e3fd9652822b084c9a6907680d702bcace82130dca0d24100803d1df6045403590d0822b0bec24d84b5097643ec1438633047260ec355406b8092009c1688b3b1126222c44788df123a49141c09357094601ac3c58647022a234418a83fb055504ee2b385153002518c3f592e0815f04ec73f80af2ece0e3ca8583fd89ba3fc21c7c2fd1fed0e0e26e9012815f5a3473f813b0312049c057976707060ff473484b7071d148626e8e88871f062424d812709a6390473582fd071e395a1fec1271c690e0e1c186210972126c269911520fa435c17e838f85962c8a1c1cf7328da4112057d68d1cfe04ec0c483fd2ece02bc134c1270163137473240af8cce02bc26e8f9c815f12e4024811700525044440887f248a01cc463891d12565cecaa584dd0f16191c322904120f207c4bbc800d0dd20c541c180b1015e13bc2e78521127224ec4ab88ff071e09a410582110582188c3b593b901295de68e081f105520b2c869576789be39fa1fece7f0276049c1fe84b92ebb137cbae43fd82765a3473f8189024e137c1fe975d82f65d721fec3fd02f6025417e8fa287fb0124a088881238205ec04a809105820bf4008904720fe15b41fe8154aebf00340f8906aaebb025417e8e6a9cff5a341094e7b9cf6138c73f4213842640fab46d1d1027559be05d98e6ab770f9cc0d413bab763becadd81271cc604ecadd8fef1f3651b487d4db58bc6148ca84413bab76049c731966f2b7636d4b46813b2e0312d4b7fc28705f618ccb0182370d621fac3d783a2ad1b56ec12f566fab763e6cb378027009236d4add815b09ce5044272888110fe223448e808b0946552c16086410a3a43dc87e82870c66580c11b93cd29c61aac35487eb070a153ca87566fab763fbab1fc573035a16f2addc12709c25444add963f1c11592605d941eac7f3c04a368eaeab7713840938e092a2213846da95bb2b613aee26f8ebaab7712e402482fb2c063abca089245125613748d28efd0fd23c1aa88c4e11d8151062fc87e92f2253bc36d53b982b2035a9d1c7e90dc54d5e0249700922305741c882e50fa624426dad90f320e568c6da8049042612e42708eaf1d82045c950806b1e0221fc4429245123a22fc495954b09ba147477e91a51e0e1fa42fc87ab10da118c777815d03a607242e7818729fe3bfa8d2c5d90e2a13ba109cdb7042536d60938e63158313847044581928a16a21fec3f92d19084e1fe90fd0426062417e9077012a024c007803902f643dc0938e6300563fbc7cd8117254243ec0ac81f11b6643441c882cb158222a406b85811b6a0c2c9c288db11ba2324486820b08760974231837a9b6b0ddc1ba80ab08a65d9a560c1f1119a237c10594a32709291658e96751581084e7f783fd21fa3bec109825f0a2a049c73190d12a060b8c0b0978f05e21ae459d83f90dbe224c3e787e9121e10dc236910084270ff487e81271cc63fbc77d80491f36097c10990d08c4300ac9ab429186425e3c17886b906ee113c1ba86df052263e212fc4e521ed084e2bc815b022e) (q (ReplayFast.packedGroup 6 0xb842718ef2987330e478182df1dc530e616e82e9215d2f9e86a8be705ba0ba48644be79dce0b7c7924be5987243547ae8be502da05ac75b4be597ce2fac2bd8be49ebb3a149458f5cb39315142578532b38f09dc18e93cd23ee13640a859c587ce0e8c09e87812dad670e22787f303b206d40a4848900b6049c011803d02791fce0f981f50fe5670622783e3070a1e44a1e93ad307a07e419886bf057166fe10f976eae4f038cb934249849a0922cdec7ab0d5d66eeab6887eb37304dca4d549d80ae04dca4e59b7826e015c263956ab36b1af426d41138a3a044aa02d40521a1621628e86413109501626f90d8a4bb149c4b2925d034a5012b20c0432c8166ce17f8238b36323344439414b35f494ca8c59ad8d720bd44c486dd0dbe18d431787c125be1d64cd5c57509b555ce359933f065a510cab980a90e02463436d50a3809a428ac1bc6b302f615b417e969b25361b7c00993832ab95016a02942929ca60dab55c18d29290406028933f00fa01fc7dc81012d5566a690f8702ae2b0c8cb8a59a784425b8ab72cae92dca2b8ccd18ae6b3431dfc31d42498492008ab72cae915ce6684b728aceb34b1df41d159a195d26684afc8ad4b3431e0411499a10f4219c4572860f0c75668e3af867d0f35668633387a0889b1bac414844d0f362684400599f8f862052ccec28d2cc1666e1258344b3331804ccbc7e90b39331e85090a7214a42bc8568ee321620ba466359958b2218faa3bc763291e51dc4c254a98056239c47488c7248a52a2cc9c6b905756316c6293f70fca18c437158c58dba1b7c318862b318908560158068841b0854002820c9cbb66448198e5d1c716646cc890c304ca3a1acc8c26704d6394acc7c61f220966363019608854f565c8c882a6b14700acc5159878e82661acc5c6751911321ecc5998d190e19ac645598d8d0a19e469f598b8d1619c433e8c84b3131a6c93959878e9e18f2cc2c6e5230507fe129861703fd660e3749116b3031a1c1039044b2ff102c05a8577289959e61e183b5052d53b6186938590ea0b0c9c254a78e2659e280fc4e3203d06be0bb857329da513c0d78097294d65f638086fd04ae1982cbdc453091565e62b9925cb2d30b3c9b85843826e610aa31c51328c56166041807f00aa5172b79c33b0155246641e841308e62464b7958118f6e1f6cac7d58f08015b8e1f296bca75f0fa4b715207870a0f941e6502188be4eba23cc2212d8911d623c83a908e93366216841d19b132d608b9810996711cc920948e987b20b44188c929877481c8104c39987232cc61d85a7197930e665a8c390b4230f265ac5a30b4a32d266dc40f084e108466d5413822e504a8d8c02b04ca46c2719ce3320bf099472ec26f208938ce72e82671c653296652905e99871fe46615693ad266162035c1b700d557ce39095f2a667132c99958658996619228bc03d0a2d4a160ea9284809f062c02757958baa5e52aa4c01b2a91265eb498996b2bf17a4cb4569785865a5ac9dc62f32bd51fe05a947e8edf1dbcc9d566f8ad259ba1fdc57507f551262b7944884bf138412f587783ea61dacbbc00f28f556361ef958c9b1b4e646c64ddfa732377aa44c4d92911084e9ab8643042565d63e184dab2e717ac27b5971822e6552cb7d37b062651aa950c02b254165b608b9952afaf0b0cbeb596b8e4e13babe9c573035a5f4acb4c5672a61659e2639278a5b70c2c96d53cb809a2024851c7010dfa0c2c32093caa0e31814b04505fa0be41c416390a2b2cb000443a596380ae466acb0c02b04ca01b273dc62b1cf5657e0fb8657326d56161329584935b13144d653dda63e01749ee595d828e0af2cadc2f70d72024c26d801302960af2c73c71331cd6566328943332af1bf4929931cb27311c486e51a3899a59c2037c06f2346628a95ccc5b0d7e0cdc00c801b09b602a40a592b8a61f4c3c44d538780224e1a814c2e120514d965948b2d0d8e2c9a81dd03b222a447439490aea07740ec856871b216540ee391871f223140aeb3493653201354e008801700fd3476815903a9a2f0d0422b82bc9987347468b8cc332713476414883110463472661c843105a20e46a94cbf86de0facc0c4cab997e32ac33b8cc2ad035a0404e54bb861a52ec43a595582be51ba30ac49502f615b42fb83fb09b65524a448615095d654e0c6928c91a3018446855c98ba21fec57b95c9171d25ce4b986eeb2a314542fb994f8ada05e42cb53f98fd24fe2c06c7e9301965360b99346b22b14cc2af5851a3f605fcc8a96d930a1533eb2c85270ff2533aca5c31306c965261fc9534b28f4a6c0a859458ae657a2ca1d76d0db560164758364afb75e0c0d68c0500b65f6c054567f8e1a5aa29c8c70d2619179e2f3856727222024291967f300965060d685bea94315bc2b884d91012546c36e86fd0fca5282c9fc027011564f602880aaabef094c30b8660916b03d4b0d95f682df0e5c0b788b511e93fa60c3851d0b82168c7f455058d16523a139c3952a0a09cac9dc3d301960e6269ecd3d05ba0b6481b4d3da1420b8c8164d1f985230944158c129a2364ec68f8d11106234f268fc82f108e347ac9dc843108220a468a410181fe04040524ee19dc23a841898ef6b27320845b45891b1222e3ac9bc6b50c3164d629c854f095964ce42786fcb2631c648dd94d1a9a2) (ReplayFast.packedGroup 6 0x199c07e8385179260f48f5845517f20b0403a896b0cc2197c24a971503fe5c9c2548c7092d725ac5e88d01183635046a18d450836208486e4bd198722e524b5cbd121ba25ac5cd8685191e20846484c6798ce19b434386831919319e63386770cf63222633cc850d1e350203ac3e724161d0cb3a96c52ede199c14e807500f219ce4ac8c670ce634fc3448d408ce719dc3398d4698cf34ac69386711a5125664ac8b6f0cfe1a0c6a54bf988aa0f9c90587432d8a5dbcb3a866718ce0dc414e8079195a01d465589590d06332203ac3e7053a01d48bd8661260212545fc4c67acea11541f3920b0e865b14bb78667190e198432f849518e24c042548bf983fe5c9a5e4c3e72cea037c06c80e32d8a5dbc07e8bc904922f9c6434bd198ce10742188bd10d0a2fe2633cc6708362f7c3428c2a98cf34143378c66987319e45874c0da966053a5f3c25318192f2626a8154863b1a1433e8a088293282c5588681154503f61f3844f01fa59d4bb7920b2d8a037c39f8741307a102c0fc8bc90292199c61c831d1aba006c26a84d726a20ae4b7d81d906e22f9c12d81b525ca593a6aec1f901b2038cb93824904b2321e64391811a8e662c6a04c39acea0f9c09684888293113c07e967507ce482c39f983d0e82102c0fc80df01c65b64bb7814909120764954935109aa1364b93825505721b6c1844bc987ce0e1424a94292e4d27ae0b08ff08293113c1f380fd24161cfcc1e8741081607e418e967501be5b64b62976f025a23dc4f58bc905720dc45f381b526a2052426a86a9181b0964b934149863a07e4227812d1792037c0719351257a1354b938c3910c6180c0a44bc981be135c26c8bc92e4d0526b96814897cf016c053414997ce13940a44bc980b606d49a849eb889e03f4b3a812d11ee0f9c905873f307a1d0420581f9063a037c06c80e32db25b14bb780e50bda27ac13f86a930ca0964b9384d705720bbc2ce8bc905665aec2bf89b097933bf45e3c4e121ed27aeb3a80df2db203942f6859d220a59d4b4586c189ca3c020a4c4dd1e2503f622783e701fa23dc2448bc9178e052c3608913287a102c90d8149003627acce14be7a27e138478d49eb8bda218c2f685470b751fce2c1857f16f11b0e6cf875d1ab90c96376895e82930c941f3844f0d82102c90d80fd09122f245e381490e820e8c071936f04820e143a498e30f921d3ca1e891302961fcc072972704b6166c3808be707ce12241c298e3069223dc40f820101ca1c0432e86c3181a27ac5458a0d156e1d846cf8d5da4761e624f5cd611aba27aa6b0c75d0f32260c4c5928311aa367c4fd8a092522283a6aeca891572288c5588a350b061bac21890e4981b218c1c298e3045e155c35846c38f5623da192c3e7089e1b04205921b0e820e1407e84890e92638c3e4874f287a244c5e48bc711ee1fcc1b68325269e06d436f93030c6d1b061f3844f01fa12243f982ed0d82486c18e86c28d830f9c22780fd09121fcc17699c5073a2f245e380e5070a303411486c1315206d2360c44f01fa23dc36085ed1ab91b061f3844f01fa12243f982ed338a0e745e48bc7070a60f496f831d33864d6c36098c29abb113c07e83e709122f245e3814b0fe63574c7e92ab03693576072844f01fa0f9c2448bc9178e052c6b087f31aba23da6b0d4f525564d6c19081b49abb1e3c17699c50f220e743fa8862981b122417688f7269e0dbcc71939523fa4d6c3c78791181a218ca7a87f4981b23dc30185f904be2f2eacd8d7497930f9c94780df0e821e0409e965108152f1e5e483e7089e1fcc5e5840b0e822f1c1d14bcb97920f9c22780fd09121fcc1768bc733892f261f3844f01fa122447b87f3022260f490d873f08160e8c94792bd26a20bb426a84d90ae647dcb939395064201045f28bcb0b8a217cbd08c0d1ade357c6b68d611aba35d40c687d7179135be6b78d91286235fa6b7cd6f286236546078d869adf36046bc8c0f85d21f5c5f54c0d9ade13946f34bcba72a2f943c8879509ee2f145e54be597ca357c6b681651ac12f965f28dab02c236425f2c16302da361a5e5cde709ba37725e3c3cb073a0e149a884d50f9615d45e3972732fe1d641178259282d03f609680fc978f135426c972732fe09548fb4bc5978a2f1c60685a718312f1e2d285a3181d2f165e38bc50b422f2a159caeb16fa15f45c640fd83b2113c1f383a30e7e60f43a0840b01fa0ac40f081dd05da4c2c11682f50566088404b87770e8a48f4add87f301ca13dc4318c3904b63adc5f293ad1d4215cc4e684da9d6f097c7814ea1998e42c438590a6998f1c9438690fe9873005c12c81510ae61bfc9d64be58ca6623c5f24be78cce19725f2c65b25464b4cae040fd83ba113c1f383a30e82102c04b873f307a1e043bb874503b21fcc0728385338e2f9400b801f279a03f49a5823f049647dc8fe86bf17ce0f9c1d18781247a078461c85450966489261cc4f32b8e4d9487e4be783b202ac0f08c3917ce4a5ccbc854509e6331cb4f82df05c23bba61cc59f3392157425984b51872428486c82e11de23a8477b8ef51dc240aa5f2c1d903ba0f9c1d18781089e1cfcc1e87410816671c04b87770e8a48f40f095bb0fe60394088838502a21364ae285730dc247dcce0830b0496095c197825504720094ce4855d096a2f9461c90a121b2))) (q (ReplayFast.packedGroup 6 0x48f4343855700ea061403bc56d0b2901d61f38687095204f403c80e507461e043bb967501c601d407e896b00ee2f2a4b5c20106920db4569468787ce0e8c3bb8741247a038c25480fd03c211ec0ec81dd090e54fc40c8545178a2f6488940e3895201d407e83e7070a05644b58b9101c61a1cb3a83a300ee2f447b6873f0f0211ecc718bca8d0f056407e96f528a2076434340e392d605640714bd18aae56ea5e5d6f5029e4f34b3a40e3a72a023c071967497232f940ac84a901fa0f9c5e887812ede1a7c31983a318421d243c88c2d17961fd44318b9097970f9c5f28bd12ede1e041d18c21185a1d243198159095203948f0859d0fde121c2658bcb1b5205846c54c2d8aae12a2610cbe507ce2f443c083a301b225ac0ac80fd07ce0e141ba845119152f960ac80fd07ce0e14143967524161cfc6164bd189522f442ad86a897a330844b5c0fd06da2f940f0847b03b2121c0ac985502a65bd4a9f84d9263a59d427b8c930e020bec5e8896b192205aca024c919e223c7c78c8f211e3a1c84baa496b9d5a25ac75a4bd197a22dfa5f2cc9117c9324e9ca91ed2ce92f960ac80e52f8e1a1e0ac84a900ea0f9c3439675027a4e542688f6c8d0f056407e83e7070a03648f6868717ca322e645983c9923056407e83e70efa5af491e82fb01b251440aa85770fe9323e5f391ea991b090ca804ad3959e2b745698ae90486367c1ef87612bd92e6e5cd90e299175bd40ec979f056d2dfe8698eef02d23e4a254c0fd16fe59d4a2884a8990b2b4456b841d15d531ce6398b5908362cb2639c431083e2c7a61cc5a70ffd309e8ba86b0895312a43c08b7f2cea037c3bb873f01fa0e1461386b1185b1a1c8ba4c2796fe59d406f91ed00ea303e360910496ff12a43c0873f01fa0f9c1c2839d184e2dfc0f08c3896ff12a439f877d0eee1e041ce838507ce03f4613939516fe30b43a0807518e611ec0ec848731c632149e682fb2a7e20646078c89a20a3c040b48fa0981f2f646074c85870a0f9c07e84a90e7e1e041ce8c7303b2309c0a74c73984e30e609e8127050a354c15b814e985b03f41f38385184e56ec0f0813d024e0a146a982b70fed309e0ee813d050a00dcc2c8d53233e114c97e82f9183512a61f384a9184704b41d14b7f850e1ac4357822f18412bde5c78b7f0b4e2bda254c3e7074612a407e945098432cfc1ba4c1f8f1e1e444314c198c661ac2607cc0f223208bc3584c0f8c7e30346078c17982e1f4486c4c178faa1f4c8834c0f984e30ac4148c2c981b18fc86e910b223a303c7834bd99a3e2f6441d882318312f666158841182d0ba616882e920fd12a607e928f095223dc1f3868707452f262708f189737139477a4b91adf65bd2254d28f07ce482c03a838508fa12a41438b9131c512a61f3928f241601d425498b5172337a427184e51be2502c6b84b819cd243bc25c90fa89530f9c1c291eb08fa0e8c06c928f01fa12a203ac0fd07ce0e1433380750f1e1ddc91483a3251e11f424391eb01b212a6bcf8c0c863b0c746978c730cee1a3c6454335866a12a45ec867117b512a63458c20866b2f74612867518450ade2298c0c84331e4422a983c80ef0f9c1d1873f070a5bec0ec91eb03e6671203ac4a900ea08641ba8077045e0cd415b44a9856e086459f84a90d162c4633c8b9889532c4458942b784320adc59f84a9190d2cfe228879304ae60f2254c2b70432199c1f3838509522c545ce89598cea2e6a254c793315a477218ecd2f18e6352c33d8c92856f03f45ab831d09520adc595468788a65bd215bc2b7054a2cfa15bc31d15d203f403a831d09520adc9ca841b01123b5a254c21900ee01d433383e7070a087411782fb1546307c6388c871a8e1e4c3438be72e4e12a433086630d7662f2343c07701fa340c1f3923d1a92107c86c871b0e3a43748688487099a04f218ec077251e1e045ca421980ee01d411482191729089e0ee80df0279086603a8285044e08a410c80770d0e2e4c1f3813d0cce1a244e48b6d2e4e12a418e468780ea08a403b8b90844f01d4114807707ce0e1423d918b172101de03a80fd07ce01dc13b822708f607640ee92070d071cfc33fd6f50745089e03b837101fa0dbc03a8219044e0a141f3813d01b2037c34395270cfe155c2a28c0d08a611543418ae916562e2c5c08afb16ae06f420d8fe88d071254335867d26da2e6233fc67f0d0619f45b8467f96e619fc5ce468787ce0dbc3338385063a25648c582a124e6115435d8700863b155c91241ff81be061203bc6870c3601d45e4821d06da321c3c9814903fe5c9c5f38077095260f403184530151052630d831d029107fe0ff83e717921a1c09e923d099a01d417d82f91872097cad84c398ada5fa25e4c1ff00ea2f24009803d33892f2603a861b047207cc0ff8bc911ee0f1cc5f4c1bb08a06125fcceef05a63b625e4c61b070a47ac3c98c868d0f2f24343868316292f265b98685161507fe03a861b190e11ec3c9983d04ae0dd417d822d04b2076463881dd272a121c0f0866707ce13dc09681ff074648f4add87410e86205c32e84a72aa62fe45e48bc52226347c387872722852fe633390dd21b2434486a95f30b9a1f4469c4bc997922f460b681671f392f2677e896b82d63aec75941ff8cb6623c269407587ce482c3a1873f2cea037cb6c96c52ede) (q (ReplayFast.packedGroup 6 0x2e5e36d82fb0c752e4633e8b7297032d646b24b79b1ee64aa5acc4e51b712d5e30d820c96a7121cc7743898ce22732031c757077e0e241e0838b0cc2018cb3186fe969f17a40d192c4967f4f8c8c893a49667186cb464b11804e613257dd5771b812bde235836495eb0e141c591c895c30c4cb404adf89be36ca569c61f161d2b369cc90691ad5294e5a5840d16b1112e22580f510f926862e985d71fdd266e2728dec8b6f16dc98e468f96222e72344c68917ba302c3468c248d131a3c5e9868917b51a3e347868b1811265665182c905c23b623e6c7cd25bd241ec7a8492914331ec2c18c948fbb12a4585476b90422c623a2c6df0c7919fe3c0863c8bc31bfc40b45dd88aa20622d1c4011d821dac757457fa32a2282254d59517010ace61d82db056510062008f9d02b63fc2200c1631ecd0dfe2298451327909ee1bf827b0afe15ec5ea437f98fa32042be8bde85670b24765427b95a62f5a126d02918750646638958a81fb0f2cbcf40d99c0a3ba41358ecc80eb03f403a83e701b20f0c24481e103b207740c896f52cea09e41d187770e8a09ec072824f049a54fcce4855d09665b84269419187ce01d406c83c3091207740ec80fd03225bd491e41ff939a26e41a989b483230f9c03a80d9078612240ee81d901fa06443bb867e83230f9c03a80d9078612240ee81e101ca167407e84a903222d6407e8b5703fe03f458383e700ea03641e1848903c203f45a880fd00ea0f9c06c83c3091612240db81d90b061d9c40f81dd0566260c4c2898d12ba25244a885e10fba0f9c03a80d90786122c40f824101fa2d54345872506a61c643ec8b330e722cfc3248b52832312a41f3807501b20f0c0ff848b103e06442c18767083e1edc2d1899b132a261c480840106fe01d41f380d9078612240ec8afa8803111c200437faeb20ea4200419187ce01d406c83c3091207845c683e700ea03641e1848903b22bf40ff84a906fe111c58b80fd00ea0f9c06c83c3091207640ee96f501fa01d41f380d9078612240ec81dd03c203942ce81b7091609041d1875b0f0215f440f814f0022005c0528091172e2e8c34296eb0f0e17741ef898310fa064457b8ea48fbb5bd40a7955915e912a60728b7d07ce01d406c83c3091207740f080e50b3a2de40ff83e700ea03641e1848b103e12240ee81d901fa03942bf84a9188a33fc223841f0f6e100448396f5133e0e8c3ad85a2895307fc2bf83e700ea03641e1848b103e12240ec80fd01ca1d7425487dd0d0a19e434589a1083e42841378e5b02520e8c3c08d34934303941f38a5319f633f43c08be707451f7640f857f0eba5ba44c28949169e168e20f87dc895330d46328447083e1edcac787dc83ff0f9c03a80d9078612240ee80e515ba0f9c03a80d9078612240ee81e113421f3c5e281ff0916207c0ec81b709522b845c88ae90af61e644c689510bc22b9c56684ed0b462b6c2a28ade97231f3c254881f036e15ec57485dd8f324bdc2ee49a1978a07fc03a80d901fa0f9c1e1848903b2122c0ee81e101ca2bac4298ae1172226825e2c3e700ea03641e18bc5091107fe1f3807501b20f0c24481ff178b1ddc61141ff978a0f9c03a80d9078612240ee81fe978b0f9c03a80d9078612243c08c2297232b743b08ae88dd71baca9e4b8390be123a4d0cad713422ba4576868790561a1a57fcaeb15da208457444a98ec21d9c61542b387be5d6210cd0d11cae12e486741ff95c62ba43428ace81b312a4229821900ea03f407282b309b2054c0ab81dd2a3e4a3c06f80d90022123c3bb9675288e07fc5c18d530aae218a159c21900ea0acc0ee951f251e123c3bb8aff10c5171e2e585c71fb92bfe03a82b301b2037c0ee9675251e1e0401b8777091e547c2ab85f90db607fc57f8b838442024a57fc6b118e264824d0cae1159a169457647f39fe2173c87b46878f321a0e4d096ca8c2f3054608868517ad0ace30b80fd0952114c0a9814f002e0f9cb7a83a30f021ddc3a19675303e15b4008923d0566086403a87010db61a0c0f0847f17b202441838c0c8d07123c43185570a8212b433286a70ce66482159c4a908a6185c10c807501fa0f9c0ac82b303c2123c43096f5029e054c1d185410022005c26c856d0e861e042ab8701095a199435380910ce63db2279d4990dbd0ace0ac84a908a603f4b7a80750566123c10c923d07ce0e8c3bb88628567056425484530c2e086403a80fd01ca11fc343923d2b760acc0a781532a7e004400b801d09b24f1c15f809115ea1fcc27985450d06435478c81671f6d1fce57f8f831f5e3edc79487f31f7d2bfe77e8af702ce437486a906f21a21fce2e6830d16710ace0ac87f305652bde79481671e8d2bd68508f8b02ce3b92569cc790b063202343c0fd0952114c343468395ee1a0c57f85a115e925ae86e90d50b9a4342343c1592de91a0e2d185a5170512a603a80fd07ce12a230bc07501fa0f9c22884a9891260f40ec81dd0d050ade052833c844f185c31c84c50cc904f622882553079038e030980280eb01d464980df23a259d206cc3e7044d01d625480fd07ce0e1403a80d901be5bd4a2881552df6076422982b709aa13642bb81270a8a155c2ad80e309ee134c09e91eb22ea016c5f399bf2ffd04f639f87912416218c9cd87f481c70e14bce805d191e12ca03ac4a901ca) (ReplayFast.packedGroup 6 0x139c78353518ec21e62924c7790c6d1e762b899b4845b0874116802281ef03dc1f092490f392fee02b98c697eb2fd4206842517f54cf62b69432a5ef01340c6809b25b750bc9734ccb8b2a039c2cc4c95902252ba5e5c28501052e061c580bb2c411a261db83a32c4906560ca97ca8a07140c3698ccb25ee003caf48c9525b5140e9a886330d12332c97b8bcb0fbe2e0401b801109a6180c435933d30d6153c2a18502a6a32f2c00a86d310be4cf426d534b9dfa137477d533d8c661a2466592f7006e003c64a84f709a64b6e259879324b9332e2728ccb007a3e746658bcb21a6059c01b8e6525b600f4115803b0db2434c99e90a906f6534c42e818515d22b3c3458ae6a67b09bc16e8b00a67318cc780532f89ca440a981c4e522114a5e2728e64a51f1394885525d8f7e354a912c72721652f2e6658bca96b314f42594689807608ac01e8ccb252e4b6c5ac8689179700543bc87bd0fe11a262fa885b0d112d6611592db252e332c01e803b16b2216c3038689830a168c3444b59a44a4b6c01b803b16b238246b284bb24ba3be25acd22525b62e0401b862f0c661b4c3bc8b5925ca197494784bb1cde399c5e58e6ca51f4a3c8764b5999962d6492e528f8ef24b9432e90f5179643ca912d28f0076489427a8efaa5ef00ec6b2522599962d6411592db170218bc31986d324ba4b9432e9224a5cb34c491086fca51f137494752db999600ec3198c0ea4bb003c369925d2bd14b162729104a52f4a5c26e92c4a5af139470452c5a52e4a3e665803b251d4a5e94b8ccb09e243da95fc25f1df54a5e27c9296a547217460652978076139477d528f89c23bf292ecc950959488e585922316e14906858923b85663d5a91bc4e11e0d48965b78b0b0cea2dc2281c5032c41488e3458b72a3db13848804cd1a1ba0b748594ccb8da600548f64cb999722c94417884119a132e66658ccf105632e28e4cb2916020d4c58d4b81802a1b4c8e48b8123db15b426d4b8180762e028e4c7bb0f22005436999ab2c4146d61e1866124a532563ca87bf1929467eb6280eea32318ec17d86369a5f0c846974ead866e3ab28c0c309060244fe35c86da9aff0fc46bf4fbf8f761dc442787ee8a1326144a4924b1316255c40f86c70cfa21b43ec83e30e72142431280bd1f7d3fa62c992429f7f08041cf4f8b8fae36227c1c35d04e20ebc23b4f6d88c60d74c964f678f821fd27aeca37107228d27a3c0532fdd142e1f092490a153ca62b999409e4b1a5cb224f1d820603fc2e14f1b87da11445f283cd0206170a456c45308a202a2285c7610f3d046e27d811b115a142a78cc75d106e1e72677c36f19dd3c4e41e835d08e53bde36c933c9deb0fac1b8848a9de7077496b4ef187d60dc42444ee78cfa0824b6e4ee1887e11ca76ec3e309113b5e228836d09113b4e1ed84772482668a766c5670b313b2e3b1882b246e0e5a75dc04d29753adea1484b29d5b51140554ea58f16091c2254df181ea586a43cd52b10f204626f4c3e30915047608e80749a631bf412b870099f33424698841319f13776afb86610932008a6e3c6b30df936ae883998f2081364623582c530251cde3f482fb28821b7cbd0863527ee1434a86462985b20b0c76c46278c4e1cdc314497d831a52f2159c30d06264202126c2b3049a3b744be8ed2856709341594d878d66561c96f9339239536066ae91ca9aff092c5f24d79861e4d526b8d3f90c8a536258cc7fb163112ae3ca8793095535be2fd856724b935b635f92da9ad70ee41da81b49ac303342be816e9abb15a473d4d538aea58826a6c3e307d608ea6a5c7df0fca4b7a6a4c64314d9351eb3c932e9a8b0bdc35c83372e1e0aec00c80210156052c94c4c65858631926a1c265005630e249dc4bd127535063de92be9a7f0f0c1da829e9a73090c1a98d9e8f1b091c376878c9a6b037cb3a4d3382066722697d557032e005c0554d2b88d60b5c1b24d29b2764f4c3ac4d278bc65524a404d1f85265982682c2fd011d340e0bc856d257a51fc0da4d0186161fe4380471d8e561c74850955f21b133fe16d90a099fb0b6c1328c3499f705dc5e94cef87d6092c14b4cc98496322c14f4cad912a560a655c51d0955328e2708fee992b1404b104c9385ba3f92648c71304de5a22647c3130ff61bd2645c3b5068931f6030865b095d31e63218c65861e3302622c2f72e1d09f6187827c912b225404e48d791ae5a5a61dc2f72c7530e60219583112a46ea61ac70d2d1130b635f93e6985746d49c14c2589ee13d419695272ae501b6024971300d9308e2e9996a8467029c02c83750466638a610cacf15ce0d7456c4c15889e217c246434388be1eeca8c83430fe263ec3f74c11909e546249bc761187224dc3ce4c0d87de1ec25f3cbdd007a5b125f2c45d2fbd2f7e3b4842507291cee3b792232a391cd62b885ba8a131cd439d850897bb1ddcb63410d8eee0fa41d24107821a041a5ecc371091d070607a81c12a39046e07b811a97ab667c92686de97a700e4b954bcb8cce1b9440f870f0ff649346998d4d0cee19ec6a89281192d2bee190917c8faf2f2c6e38adf1796371c6d087570ea61d1c1c28bd31aca5a2c8e88d831b2e18f46d383912a5a36e43fa87d719de61cc57d4bd3aae22f2e9cc8db3179654b46dc4bcb97962f462728d64979736845e2c1732811))))) (q (q (q (ReplayFast.packedGroup 6 0x19a45518a0b14ba0dac933951b144647cc538526f80c6190446c84d70dfa50f49a986ff2b0e2ac452d866b0cf22a84504836b24ce546c5108a6f23e748442078da680c7135cac3840104ae126424a91f300c62aa4939866102920efc1db83c31a625b645504063a3e6309420083490932005424a926f070a0e1c1d983bd077e1f5c6d38b7900c6198424696612a7a2962937c4d72b0e095c24c84952b8e49cc3308149076e0f0c698926f15465b6690896c324125db42ee97530919571e26b95870dfa571ca8d9211238949be12b88350d1628149088a0ca3e7125412b8401325647cc39384d72b0e49bcb6c921125c95b66c95849909ae561c99386dd05fa4afa937c257080264acb3191f389ae561c12b8499092a2aa4939866102920edc1e18d31154248449c7883724125db493791f2a423135c24c93272421531603f84a8a55b190c9b44695893a43ba200c25709ae1354458840107760f1c3c787911b6e561c6e88715156a2ac43fd882b105a36fc54b8a6f255a076c246440191620054200869528ea3bea34ac4011162135c12b94c505fa5b6436d89cd092a3be400a801b0d2a482434f86a100fe382425c89c08d2b1c5478284d706da1bfc34a9662adb3100412b88b1298a0bf426b992b09324c9c18a564b84ae48d4b6287bb2df55316c9584d72736125c36e86df24d61f04a62964b1442296c207841514de5b64523564b89ae1b7c24b86dd24d61f04bd187bb2736005438a964b1b8e1a54b7580931d9e0b2c76c564b89ae1b7c24b86dd24d61f04bd1939b092a3c14824908121e6557c1658e6d2dd612e434f8a18a98b0054a3a8eee880322c4a6288b109ae4e6cb2588b13256135c24c97ef08015bae26b84970dba5f2c3dd926a9343268487b85d91fe11006bd988b13256135c9cd8257092e1b6c318926b0802607c1d397ff2dd65112c09c4d50aa6604ac0fc2572ffe135400a801f0a2a467cc09c5590b295bae26b84d507de64a42465209add62acc558883914dd27b600d836d014d100612b840113da4824bffd6631399482612b8015003e1a7c904854b0ab2467a904d81324121f544d08a9aa413607c73249ed80360a4c9044837906e2a6454d8835152d10060438401030a0e9c4f689e50faa0e447ce57b3916264acbff825f093217ec0ba97b2b03f125487b84b921d520de41b8ab310822ada41bc83b106e2ac2c09ca7914fa20ec53d580394fe29f44118a7aafff22c4c95849909ae5fbe993825eafd35bec55a882d15615f7e520883314995f2e5138a211052288abe3d18d02ad5e8e26b802105e20af2b7dd6fb1062210c55c579faf3e20c441e8abaaf3f2ad44138ab2ae27135400f8156adf729d44148a70add75bac539883514e15bae421883d156d5b1e4218a98ad3f095cb31c9cf106a2742b27c3ef0919589626a801f312d57ce2729078a827135400f81592ab94d6e2728ff084af135c24c941304ae4d6c6e98dd51e0e447436f9327251d56eebb287bb2c4156c616f90dcab2b49cc4e555718042005400d801f2d7555ae3bf89c2a9b319e44e7536d8036029a2a0c4d50b7e15042e1535ba8264d6a12bc499092a55c44e694d92be6095c1b5918309ea5704265911884af57cca6c95952ae24db400a801b2ad646a412b95b0aad7006c05395f32ad62734aca90dd05824db4add84b51ff639bc7ac911f1676222caf6d195123a629aae0c667093257b450386810d162a7cae08aaaab77006cab880a72ad6565486e82c109e24db4add55f3a9b22734ab8936d09ae126424a95f32c4a593cb3086ff24e619841db83c3091a0de2b30c499092a0c9c27a84f70cc21554ae3564fa2325896af9956b29b25654ab890dd05824db400a801b23525894053964f096a13c4addcffb1cde3d64add8049111646542f594272225593e7ac95671ff639bc48f888d1675589600d9571002a53648d495f32b2a0c2c19684f5096a3d64ab38e6f24f646faaf9d4d92ae2135c32086ff06d622c4af9561b804e4a2aaf9d4d9139a4464af6c4990ce219d43348a0b2b82281247bc6710cea282a12bc499002a006c24a92730cc201ec1e1825711ee0de2ae3c4d70dfe2aac1b595c58d16281aae0c77323215366a6c90b2ab772cec73755b193964464321911eab2b125487a558f849e1992abbc9cb0dce274a787c4e11e1d55ce3be823aaae34404270956ba8263c1aaabc781137553d651e8419149d52ce5508a050d162a8aa09d4f5002a006c8809413268e58eca6c90b32d164744a3a91a91f4e412c249911d21ba44641c8861f148634d4b15807aa8274db47fd90dd282652cc8595413a9ea4404a098f59002a006c24a90f51cde474498f94751162412c88f911d0d224462a09ce6f282612d49b68ffb2d163e9c08b849521ea0124a7a91012aae05ec88599552a9e444aaabc0150121504ea09968b1f4d504e737936d1ff6125487a94f5220213540149413022e21fc946818d222617acab654f5802a5364859947529e954f6a8e8a17082a28f2a8ec40f081a284aa6cd36d1ff60d249b694d8a9eb137c88e54d9a1ba52ce247929ea88f26ec20689bca88b26fc4e884251375505e01080150c6666caa02c00b04154db6b70936d22014f4e09b84d12ad54db69b680151e0e4acc26e910aa78f12549c1c4a92f454db6b7091eca6cb1cac38c916ca6b7) (q (ReplayFast.packedGroup 6 0x46342d989f32b86299a51ad6fb14dd28ae33791f313b628ac12b97e909ae008415f91fd0bc2018c12b8499092e487c90695650b3e48ecb71877b146a291c5588a87108a2a5ca95918d0b66260c4fb8a8f23fe1ffa51ac4d51086211c1aa8a4915324284816918d24de0e449ba8f889457135c01082bf04ae28ac5578a392aca28cc37f88430d3628d2557c8311465276e8f9866f00c6095c4ed923b24222abc9b682b2a423135c35086da8567490490882b3062e4182908cf39061e3cfa75dd0a920f20c347a749db84ae018c33791f324ce484400d89db070e50f448987c1078e1164b3c92df015665343b896fb1d7649bc5374ebb892a4284867906b24d23f947a184711d75276e933825700c619bc8f992112e265b8c0318257282626fc937846b205a276c423978893b7005404891ef03ae276c7c45413a14226fc12b84711fca273412b88470e5a0d54517860521a149a6850906b058640da908c4d5003e0c045cb91912422285c5118845105a286c513943d2f8d499e33792670c66135c36d943d070e095c48987c1078e4b7c3b88f5ca4cf19bc8f9806324ce18cc26b86dd334e49a29fad26f21424d4e2388fe4a4df11ac2368fdaa4d326fc4e689b9137a26ec1aa840d2141499e319925b89ae1b6a91dc4d70dfe1a6436d521189ae1b7a8f9c9b507d647ca8c8c4d70d421b727aec9cd139e20a44e949db87222902337c2570cde276c908846307de0fac7ae91911419484612b920926a6281650489ff107a28324edc66f140a178403190ad1b82370c12b84d70932005400f932721ae11ac7ae8717222e1bf43dd9235248648444ff8a3d14ca0fc493489daa423005400f83eb07da27f4500926913ad3d7650483eb14dd19be33782570bc2018c85690d708d649848f98a6f14e21cb438b96fb108243ec88b87bb14d219d47ae51f380c6281e26a801f0916114c360c44f02ad19be50285e100c642b412b84d723e61b7c36d92090cde0f0c3608a06a3c711ac86b4a07940e135c010801b08a21154229844f13f6283cb3e80ab057e1bb491d5191906a282a502c6410bc2018c85682572322435c2358a04a323126424a8661153f0edc8f14a0589321254536927313fd27be77187a989ca42a22f0c5e10cce018c12b84d7093212544f789cd0e521c3c6d090b1140a47cc1db83ef0f52198496f86fd14da1eec41e8aac940b018c12b89cd0e52368433389ef0bc2126424a8a0524125bec9088a5d24e605248c88a6a94bb2aac33e8a9e940b199c0318257139a1ca438790b10cea178424c84950cde0edc1f586612b8a2aaa33ac4d7093212548da466f80c6122a2f0c66f0cea49bc12b866f0cea19e4320806309ae1784394867114ba29c492983eb09151b0611282988bc3095c33389ef0cde19d433c864100c62a845588a6f0cee0fac53d85e10d820efc9cc925b1b65178612b84d70dbe2acc11288212eda0a6455a83c3049617824f7c4d72b0e27ba360c6d914425d943bc84d7092a4b7c9088cbf335a1f049728ab514661b0452d46758cce47cc9a983ef14de19d44ff466f8cce095c9fa878f245223648f993530f52499c33794130cea20f450286d91419504e3378aa114121b6433d8ab314f620fc2aa8a968cdf19a43378a08a7eb4644937c66b0cd22ac28c8c46300c6095c8c8926ea6a70fcc8f9526f8cce125c558920915461ca4b7d86d91b42368cadd519188c6199c12b84970f2e210c422882d24122a8454b8ab50db21e443dd97652c420ef49cc8db31ebb17ac40c4d498f2234f63dd92de97bf0f445ef4c0f81262e5e69e8eef1dc60b5c7674aaf9eba28aa52ec4952162190c8524679a9b226d220dc7730c7510062ad807a80c70d2420080630cf2125424c865d04ae135c4f7841b0dba4efc36d82fd14ba303c5578aa10cd619bc558921d14112abe33495c10ce248745514a5d89ae0d2420080630cf2106c36e82fd0db6095c4f78499277e125432e8aa9153e303cae0867d243a2aaa33cc4950932197412b83b3077a1f5c7c58da71b5a37046e7848d08da352220dc4d704ae100403186790dbe5d944f784972c424844cd6841a93df125424c865d1b5e370c6e886430e1e2aa220dc40104ae018c33c97650836008400a922924ca08d220dc4d704ae100403186790dbe1f0424a84990cba135400f97cb172e5bec5578a5d157229844208671153a435c88b841b082a1ba44f78a4d02ae28e422e952894bb20a48c88a5d06de1b0451a4aaf955620a4557519190521b9c5058675222d2e5e12b840100c619e4be584d70dbe1f04bb28495093219745588aa9156a296c416882b14de2a5c3608a3308a20dbcbb99529282627a2360c2a50dda420233cc4950932197417891910db21dcc904935306e227b43608a372b822ac45548679141128de88b907d062e3d4a360ca33146a20d451b40638802095c26b84d5003e1254ac3926f00c6370436092e524222e5c36f883724121d0417885dd0b6a50fa360c40124de018c6e084d72b0e126436e93bf220a0bf4360535389ae1b7c1b69208972f135c24c92df0f762e5c36f526f89ae561c24c8495245223648f983b707e61ea433092df24ce1bf43dd8b96a4cf126424b97730c764fd28f9c4d724c21ec43b986da91b30ecc3a387b080c7135cac380630c821bfc9a988d90dfa50f493786750ce2) (ReplayFast.packedGroup 6 0x1786311806304ae20dc26a801f091e49fc1e7c1db02a105f607c825d00c6095c00a83cf0cde189c0be83bb0766303cb75417d8c4605f407c80630f3e1782313c3cf01f205f4313879f86b226da313c62307de05f407c80630bc328841a5981914650f3e31180f904ba018c12b84d70932008424a86d9153e0f3c1f7928709166064227936d0e020afc33282b30d5628cc51c8555105e28ba1e7c0630c462a7c07c825d0db2538c2f086c504ae135c24c84950d52255433294af08a260646f483b3079e0fb499389d90c4e2a9c55088291545189e24b82070eda189c4ad894110f626141cc80bd0f3e49c44eb49d9948e29244148a4c93af2a24543882915191e7e065879f13c1255607c825d0db2538c311817d00c6135c24c8015003e125422a87bb230a37a4245873507660fb4993924301de275c1a98aa1148e277c4aa8a8693af005400f80ef146228a44ec8a2d12ab081c913466f80420054b9846238c4626fa0bec4d70cde1b6c33780631b4636842f090ad0c4603e412e825709ae1264010801500361f3c99390a9214205f45358955058229bc4eb902d0476505c1c692351dc61eec0b68a3508762f744879171112664fc72749d78402081cb258a3c92ab29ac12e8021002a08e450b8205205905f60318da11b46123c850849909ae4c9c33785e1215a188c07c825d0dba0b0450390a90f9e12548528021002a0fbc1f18d4d0d521ac4816864113ae05f42658e4f1f12429cb9d816b0722247c485843a8cdf018c6d18da10bc242b431180f904ba095c26b8021092e18cc935902d0cde1b643e090a1057a41841658a172dd6123c34f89f3143119be0318495214a188c337895514e6095c24a920914de48ac41d8a6d14d2127429f8a6692ab018c07c825d0bc242b44f9848e8cdf095c31185e100c642b4337895514f6600c943969e92ab018c2f090ad092e18c412b84990d3e5a7c5588ab310422ad422a920d1bd2296c5238419214119be531869f2411188e07c825d0bc2018c12b84630c4619bc856895513b627cc4f79209107a1a7c53e49f3896a27cc27a90a693e7125485284b913ae393a4f7d2090d3e29ea4edc62324b52556031866f04ae49bc85047ff99463b02337c9db01f1188e2f0806304ae188c8f190ac8c47018c12b86230cde0e143be87ff25be1eec23197e88fff368c2358da88cdf03e412e873500c6095c4aa866f0ffe42842388fe513af005400d92148cdf03e412e87350c46018c12b84d7093249bc2358da3205a4c9c854817d1f120e445248843148d05f600a801f025a03a40be866e8c47095c031878f01f2097426b84990c460e1499396c5282e275c85089db86ba27324ebc46b13dd19be2728ee28c471dc43c780f904ba018c12b8015003e188c39a866f0aaa156c26884cb01de64ac96f87ff0f7611acbef8f89072240b2337c0f904ba1cd4311825700c6281400a801b003e19bc2ac80ef01021ffc937846b2c86429c7278f89205a12e41c88a3e8fff428472b8265206d1cd601080150c6608ea337c7710f1e03e412e806304ae005400d84f132564b7c4f987bb2fbe1cd452b866f081a0204850813726a51cd642388331569188e3b8878f01f2097412b8015003612542a585530a9e13c4040992b25be27cc3dd97df0cde20cc530862314fd19be24a8a7914ae188e206821881f3018c12b866f13b627ec4ff80f90f1e1dc44eb86230a9614e42a784f132564b7c4f987bb2fbe1cd43ff85b38b66280a3ffc69b1b8e1ffc86d90a121aa1c5c3fd8ab48c47275c502862314021a9434d8a8714ee2a14423849d150614fc54049d78ee21e3c1c292df0f76275c50788311411275e23c91908c471e3c50287710c461a9434d91912df2255496f87bb1b8e275c86d90a10e2e2ad453d8aa91066127454b853f151d275e937846b2c86429c85887152f1125566d0846b1b4d1ffe2068a0514a2296424e8a548c47005400f89fd0b66280c2ac89d701de032c7c9846b1f1116ce4238a0881f327fc4fd89db0cde1784362825709ae126424a8aaf1a7a461422f86dd0d521a9ca8c99a70b3e188c1ed884510862a5c8c685b313ee2a3c07c91a10a922a1a311c59f15462ac45558a49108e18343b68a990c4646342d9895513f22a448ff85490ffe2a2269ec9ff23e65fa412b4aaf93fe47cc12b97e913f619bc4ff89db00c6095c24b879108be1eeca8c926b1b4264ac23897531b1127fe4fd91f30cde018c12b84d7092e27fc5579191142e28d43c887bb0dba18cc9358d971b4255446cd4aafa3e627fc3378257092a29bc55796fb14ea1a9434d882f14c6371c5368a690dce14fc879849d14cd2abe8f989fb13fe669c51e86d914d61db44ed866f0bc21b1424c84950f22461422f87bb14da5464306862312822614a958a710ee24b7cc4f992a93f747cc337825713f648449044a2ba14e282e2708ee2940b1254852846b219d27ee8f98a0504ad276e8f9825713b627fc515825700c647cc4ed89ff14161e3c4fd8771141220c41aa8a0f1b4234f2505c9ff1412210c5054a2b941a20f450449f38f1e135c24c87c1264e63424edc66f09ae126401089db31160afc4f9878f0d4248449df87c131a127ce4ed84d700420afc8fe91f30cde178412b8499092e28ac5388a35243e4834ab2859f247629bcb71877b108228f45328a6907aa))) (q (ReplayFast.packedGroup 6 0x29ec3b283d900ce046a27dca25107a288223cc17d106e1b04031825709ae135424c8021092e09742d9979f09f611e43bb922917ba48349d782872fe2265227dc257106e09742d9926502fa080436085791362274441e883f148e2a5c550876d17be163c29f88f5150e2a3c49984fb0a0d05f60be96c502fa20dc36089b100c6095c4e7883913a2095c2c8877d245a16f20bec2e704ae05f4904817d106e1b044d882570b221aac390d6c7152d1aae423884515611a5623590ac8b7b16f454e882d153116f64228833157105f60be85bd0b67018c7df89b10d82164441b825709ae16cc329921d0d36632c37e89f28ca72ad44198a968b7b05f43b889b10d8216442de883700c6095c32987530fdd194e3b8878f25be3efc3e097df040e40dc2068a57106629820bec5bd0c3620dc36089b100c6095c4f68a4b13ea1a54506817d040e411c24a8a0d040e40f430d849900365e7c55986ab108e1c848c28a9b207e029c2c786530bfe179479981111f92410c02694308d2b1db441b83d10d8215e44d882570932125c4fe858f15165e7c29f8a9309f6141c49a887b0d2a604c90689e314be103493b49fd84ae27de54d8847156527d636084d50aaa153c2ca49ed8b7a1d9441b8257107e20f436085791362291c54b853f0b1e2a3c54384fb0a0e24d443d95230ab2277a2dec8370d8226c4031825713da12642c885bd30822a544228aa28b7b16f454a88331f7e2a9a4f6c9c900c616f44f4c9cf04ae20dc4eec83913a121e64158a74906f0b9c4df46c184ae018c60b83cf13a11a5603185bd154a005400f877515161a544f18653233e032c7d1861f0f4e3e8234ac499092a1e9c2ad854724e629f45498aad0cda1a52329c9e3002a007c545919f244d16f624c87730c790f3e031863e85d3126431b863d0d425dca173c6c105ce077c00f84d5079d0b9e12b89e905d216f441b82e70ca62a5c55a8593104a2aca41bc2e90b7a018c12b863f182e2acc54d882f1575194e36089e903aa135417485bd0b7e07740bf8bdd05ce2a5c4fb89df150e291c55a80cb0b4a3e7a173c2e90d8227a40bf8bdd030216f427b806304ae0b9c4f942e98d8227a40ee81d5036e0ba4333806304ae20dc31f817f0b2648f443c89ed153229044ee89f50ca62a0a4f6c841139d21e64fb89df15622a1c523865381ea0f5406588788b7b1b044f484f703aa018c12b84d51f7e194c4f99809156616f460b85390b29194e360928706921f5c0318fbf07de11544f481dd03aa0ba412b84d50ca614e42ca8c1713a1194e3c884d50042006c00f85bd021e485c1e691750ca527a6360806304ae135400a801f13d213dc4e689f313f627b41f1811d27e6122ca9789fd287a05524fec2e904ae018c27b89cd13e627ec4f683e30916007c4f486c1023a00549f9828723de135c01084950dfa1c044fe922b06da08e24f6c25700c613dc4e689f313d21b048f78015003e03a407889ed07da154c3bd87ef0f7627f6031825713f627fc24549e989aa27f4031863f0b2e1dec3f787c105d2632c3dd923d0d8200549598a0113d2291c52d841729b52806031825713e60b9c7ae49ff89ae1c04980836d05aa32e2173c4d70e0232fc37e89fb00c6095c0108015092a0fbc915848b04764c041b682e7143620bc51349fd8d820ba4031825709aa008400a801b106e16643c783ef17ba024427b89fd13e65e34b1689fb079a122c13f83270ca527f64f48ab3148e10bc5bf4995857a26dc4ca90af20fe0b1c78149ed84ae005400f80e901e207842a988368d832734247806309aa007c36089fd140218fc4ff89ed09ee5ce4cca8a0302a9281601080150ef255ca501c4d5003e30546b5815093ff018c31f82e909ae12640108495140627fc15c82bd26820dbc8c187c126861aa2501c2572f96280c22a85e52a31280633a89fd80c6095c4f989fb2c9e095c03189f313f6135c360848f0042005400d801f0c7e27f41b687012a32178c4e788412d7527f6247825700c627cc3608021002a4d04500999513fa280e50d88411445280626a801f2ab927fe00a82c113fb024c16a42e785ce41fc78182cd208d27ee26b89f988a262ea360c2572cc60fbc26a801f091a491c36049f393e61c8438490fe93e743f438a911a93c31b1c50e49db82ee05e42469247089e5c1a4ecc4e3215d25564aa83068e7703d439d49d78b6a487a47bc015003e03a42a680f08ceb13dc311c55509e90ba6031825709ae12640108015003612544eb89cd05d213dc27a862324e632fc1b88555014e1bfc04982b905aa28445118a1f0ce228da311c25700c6273417484f713ae005433a91150e12445c302862306da024cc508db08ceb095c03189cd05d213dc4eb8499092a1c6c387911b0cea1814311848d064e0fbc33088f71395275e031903b1399255622782be8c47135c24c84950cea1bfc4eb848c85d30ba438d872121f50ba688a872721f90b56b2d8bf905aa0ba4835417d941a29f455299811495052655086cf156503e60a494b280c705f431180f904ba018c4aa848e93af0edc3304955adc2005400d84950f3f623c9c1466f88a20cfa2f0c4dd208105f6311806309ae05f436d85e107de1a7c33783bd3256590c248466f89ae05f436d86310bc2188c3c7806325be0fbc26b84d5250e647424545e182fa1782313c3c70915) (q (ReplayFast.packedGroup 6 0xa1c13f87ab139e1d743cc898b131e25ec9198401089611e436286cd0c7a26dc3c0837106d626ec4df89b907a210947704479848a06a41a489d100c609fc3d5881f0cce273c3ae8799131625ec200844b0d32272c4e08287139a135c24c87330e6213b437295770dd2271c4dc85ed06d6117c40e87410e89112e33389cd00c6207c24c849513921a9c36386650dca1cc2200c1a9048a2744031881f0cce1eac4e7875d0f3226144a4898b12f6260c4ae89cd06921a8c34e89c913961b1cb77873113721b94abb836b06de26dc43696e70bda4eb44de424580c6091413ad89b278d091624a8499035249cc4e589cd050a09143388669139e106c4e442458352125424c927313a2273426b824506d626dc36f86cd222909164e589cd09ae26e437f9982840b018c40f8499092a0ebc121824513ba26e44e589d323061b94a9241a98352081420089ce84b7005400d825a840b27440d4820500c626d41a487970eba273443688650d16180c4ee93c700ca09d2102c9b50802273c102868b1399100600a801b0cea4f1c12dc40100fd08160318483103e26d41a4875d2dd2260c4c5928311aa08141b689cd1372090c948827513a6019442c84f7278d08164da8021002a12544db8205208a367c11c8241048a48844e541a993a2018c40f89b50692126424a86670f5627344e7958d1306262c941897b0352096c43289d3252226e41b689b70d9a1cc437291832aed08161008203040a26ecbb789c884b726d403189cd0f56273cac6898f246626144778499092e125442c89bf06f226548c289bd0d5e1aa490685570a921e044d789c32a4626ea0d4c9d1136a018c4e687ab139e56343ae86670692008400a801b003e5aec436886309061b2c4d7847913822774a80820103521a5c4e482071376482c3c189c30af614220d4c9d100c61eac4368863139e1d741a489b50cce2774a8089e91372006c10086cb135e1e4423e89cd2b1a262c4bd898307be1e1c458992b103e135c01089cb0d521bfc12d86e923d63734398844b0d8a26cccc381a9103927a610089b509ae126424a836d230a26dc36f86a90406555c31e49dd893212541218245137246144e54479939e26d41a484b52a8211e412189b88d97274403187ab10da121c2418021003e005400d96bb136a27344e7958d130a492c4c191ff0eba27744f489c109da56344c5897b0cce0d2436549e98aa215144e189c50af65bc45ff89b3017a624a365c063103e1b2c39949e389321d6c3b2875d0c7a2a8a4eec0150036480a4ebc425082628ea4cac3d7087a104c789441b8932106a49ac02919691f362b487cc92671364a84493195ea4d12075c45501d50ba63b982e891ef1a2c69c48f58976529a46cc1271cad21e62138cd8888b18b49ea441d883a1112113c253044d20fe2f198e4906f00e4be147ef8ee24a8a3e8c455303910d617a84348c2b12fc30a47adb0d61eb2060c8c901811f363a88db48d83016c49846abb16a4cb2329c0292e7916f699097bc8b670594bd7458385ae56e2283d5a123b1028e76d80a289f7126424a998888f3126400a801b092a461435784f529890f3e12389b885cf55c40ef89b084e7113c6f440eb89ae13541e3844f0f99019e4148823156d018e12b80eb00c65e7c41b406384e61dc4033815900c6135400f87ef02fb1f040aa40eb85ce05f40758a7304e6019c0ac806304ae13ec60b417d84e6018c3b887bb1a921fb446c98cb325503ae139806702b2018c12b84d5079e154c2cd80eb107a11e48838583150d03ae0338159002a03ac00f8273079e154c07884d50b36292c54580cd1f3a15f40be8a9a879f0f3c033815904e603ac00a801f01d213ec0318257107a11e47d18a47018e277a27dc4d50b32152c2cd447980ce10a43e843cf80ce05640758015003e03a44f18a4b018e11e2075c25701d627dc41e883f152d03ae139806702b2005400f85590a9603ac5ee4273939e09cc1e789dd04ad0f3e173825724120b9c538827384e60f3a23cc4231f2505f626a801f02aa275c0a8411b80ce056403184d5003e05f41e7811b02a90f3e0338159002a007c1e780f10a2a019c0ac8015003e03c43bd82e700c6095c3f688f70f7616f443c8a68879f0b9c03183cf147a18fc12b82e700ce13ec0ac801508f229d44158a690b1a29940668f930bf63da40b080911d5d13ee0ac84d52f1911e63dd879102b2135400f92df0ef611e42cb43cf84ae125c422882d10860f3c3bd851b0b1a2a5a1e7c0630c7e019c0ac825709aa165c1e78f9308da108c2088f69149a28ec2f4921e879f056426a801f079e11e68c68150879f2a340668a4c82fb019c0ac82e704ae005400f8a7102fa0f3c2c68a8904e629240788423019a3e4a139c06700c6589408dc77d2529019e03388370d8226c417382570236482442188450b222a5a08dc067106e1b044d88257023616440bec6ab1531046e4f48067906e1b044d8806304ae019c2c88fbf0ca6211c4188a9c80cf11e40be8201106e1b04173806304ae12640108015092a046c11d89d10ee648ac41e863730262aa452389df1412199c4f7824507a210943b4806704e5046e12b88372f3e11e40be86c11362018c26b84d50932125c3bb8bdd2cbe48349d780bd02fe332cbf893f50a7e1554c3b82d509f608bc4e8883d1542277c5438a09151e) (ReplayFast.packedGroup 6 0xa664e881a900f21b1414c424580f21b144e881a9048a0a66184827e848b01e436289d1083a06a400a801b01260c0c15182b10532091424986a313c6199c03e83ff08a211e214cc9d10d9601e213fc9cd0d9a26da0aac4990cfd01e626b82990db61b7c03c83e5293101e620e84d705321b7c4e8806302aa1b6c122886501ee19a403c40f7856250f203cc6a121a206a44e884d705321b6c122854102aa176c20e806310ca117c36f848300f2207c1258499002a125c00d86a523560adca07827f0802200c935875926561dfc03280f70e3a435a352c4950932461418085a78546169a2edc385070e4e6433490d08b4f27344e789cb0ce20ffa14cc079083a092c0d485db0b4e0a622edd0d902aa01e44e88063083a06a400a83f307ca2194334943d0562024c0818a17084a284a2d3c079083a06a42ed83030562169cb89466993ae53d21ffc063103e0ffa2d3c1a9083a092c35080790bb60a5c3338ddf13a2018c0aa8483002a006c22e95630d4a169a2edc01501260cc22d3c9e300c6207c18182a305620ffe1ff89be82ab107412581a900f20fac14c8cef09ae169c36d86df0d46114400a801b00fa11e426a801f06023bcc0aa45a784960fac14c8cef08a2006c2d393d30911169e1848331936e040e86c8d1d2b4e328203cc9d100c6207c24c8495040201e41228225045227344e789b7137610b4b6e86670ce2565203cc6a113a2018c20e84d70932125436d8ddf00f2040c19884fb230a2192241c78f0f2221921d5c7190bb50cc61008063103e126424b89cd135e26fc4e489cb07b21d948bb895b1282255c43d8985133a2f7ccd189bb139e1ddc110878f0eb226dc3d996ec8207135c36d86a10352040c857911b2fce43f2081c41d08a20fac10089d100c606a424c849513920eac27d918510c6181c24440798d42135c36d8ddf0402274420e824b0352135424c801b092a0fc403c845104fe120c052974d2b0e0cc44e489b3020627141d591851e36274c2d3910e87571d944e686e500c6135c01080150036007c37e89cb10ae21643349177139e5aec4af89410756261478c44839bbe135c6bf87930f22561c6fd9577139909fe12584d700360adca0795871afd01e6031827f0f561a8403c84d70db6377c20e827f09f61c1422f848313a51c1613f841d049606a494986a109ae1b6c6ef878f28b909fe35084d70db6377c031841d049606a424c801b092a21943c8918508be35fc05282b704fe199c03c867284ff274403188650f221a8426b86db1bbe126424b81a9083a117cccd88030eb21d6c24a9185040209fc4df82a300c6207c15883fe8d43626c03141558562055207bcab1151e277c52380f7150d18f631e86a115611b2e4e486c713991a8631e8aa90cd62a8231eca5d0cd219c455145db9d4242ba033c0670892112e3dc843fb07e523a20ec4d7083a1c0436781a913a2274c4dc89cd1396018c4119291134e25844c396ef139209144328863139e1d74338879b291e0f844dd89af070a1e040f080eb1db909163508244883b107422a8063101a112c42a89d1087e26fa225c791083a0ef424c849708aa018c40387591016274438289b8883b2744031844b10b2215c20e44eb89d60c4c1878f3a89d71b2c7a0441d89ee018c40f87910036008400a801f13722734b5d89cf0eba18f4367841d1396167c40286e90ce21e644c1898d12ba2544b7789c909d6018c40f8499092e37842ed87590af655aa31ec75d139a018c40f84d70932125437286ff049e1984333869d0d321e644e089c9131613b4363897b0e5d10763ae8063103e126440e93ad0e8226f436789cb0dd219c43cc898313162574480897b2dde272420e89b7044a5db431e86a30d8a2704276872e8d9f126424a958e8897274403181a909ae008400a801b003e26fc4dc89cd06aa1b3c399843f09f6215437f89cb09ee5aec37490bf0b9e432a21fc9b9139a0d5421f8063103e135c24c8495139e1d741ed87450dfe093c33086670d3a1a643cd897908951d161ed875d00c6207c9d689bd0826246423989c9122e5d0c4c389cb0ce21e6a399c1a9137e27341aa8da100c61e4424c8497101220143ac85ed0e091b3e0d489b9137e27341aa8da113a2018c3c88499092e1b3c40488050eb21c142fa8fda8e0b26fc4e6835500c606a426a8021002a006c00f886d2d7613ec3ba89cb0b2a270c374857b218d1b3e4dc89bf139a0d5403181a909ae1b3c382886d09f61bfc9d689bd08264282382c60700c51b3e0d48fda8d970c5c832462587720f2414f40f7819603da306c4d7004225522dcc3d52bba57e2085c497092a042c29945418ed21d7452445098682115c4c444838ff2135c00a801b092a272c4e093c700fa120c2848d7f0e0a26e4376911721e612dc87f450993961fe424b801b092a26cc2a08d33138a12749364483892a1e543c789c5139e127433b8dda88f3005477980908837092cba64079892a01e20e3c021002a006c00f81c680f301e426941c7937e5aec0e389ae87ff273c4de83db0f3610f420983ff130510060318497092a042c29985ed0b7109fe031881f13a2272c4e789c9137e26dc3ae83db0d9e18343cd95e30c49091626b849908361dcc11286df0c6d05260a48a2513c228820a4c1490d9a1b2455241a983520d2424c89d100c6207c4e682450cce)))) (q (q (ReplayFast.packedGroup 6 0x35243ac857d13a64aac03a8de681ef005408c80f700ce135c26a84990042125c00d801f00c6214c42f84f73256270cb5d89d3139a1dec03a81550eb21e4cac392ab0235055626a801f02f9048e3c789ce8233018c08c806710be271a08cc243040606a408c8067040a5afc3bd8155048a217409189cf017a26bc4dd89bd136e0f8420a8eca8247019c102877b092e1fe40d485c509ae126401083870f82113c205875902460ae2122c77b02aa135412b89db10560fbc4e7420380ce03dc10141a980ce03dc0d48203938607fe07081fe8353090c0d48257105e27320d4c0670232080c12d8243002a006c03d85c509ee03dc42e81a906da270c4d789cd00ea4f1c4e789b92d7e0f84333844d0ec626ea0d4c0670232080c12d82430932125c12284891dba0eec1d98d4b061228143ac87c1035109161e383bd08a2091212dc3eb17b20dc47788ed7078e0ef4122cd4b0c19090e03380f713a6214c3dd8fe91385080eb4582028353273441789bb00ea26f434181a8840b03dc4e1420381ee019c4e181ff8ef6055208cc1d503ba06dc033815901ee270c17389af13662734b5f877b02aa03d44dd80bd07a60464459898f0352207c4178fe90f76274a0d4c06704ae57e442e89ce82ab125c2c9851a8293126424a82450cb903de03180f704ba019c24c8021002a125c00d801f10a6217c42e89cd13a65aec4e7868b07be1d8403a844d0d0e26e44de83870f825be44db81231a961d643bc877d140a27241ff86c9208d048e4e98021003e005400d96bb00ea273426b84d52556561c24c84952306046eabb8dee80eb01d414b40f780ce126401080150036007c4da80f70fa21b3c4e589cd2aee018c40f885f10ba13dcb5d89cf0ec219c43cc898312ba4a0c08d89c90ef2048c3518df31bea352c31b412380ce008400f80150036217cb5d87d12aee270427690fe82371b3c4e580670fa2274c00d878d2a7626e41d7836f08a2666c4008075014903de4da83eb0a0a019c26b84d50042005424b801b003e12544e689fb01ee091437e84fb0d3a13d44e0811b10be5aec2768db3231615742b28f1d132503de033885300c501e63e0841c80eb167c2d0810b1389019e03c8499092e019c07b807500c6207c3508123136a27444e689bf278e0f5c33387ab10ca21b44e785ed0f42262c4c7897b246626544de920d275a1e0437283310e61048e03a806300f2005400d807f00f6096c24140f983ae5b1443640eb845e055203ac07500c64b4c07c407580ce0f8c1c280790352126424a848f09120f141e180eb13f601d43c087770cca1aa423c40f983fe019c1f18203024603e4031412381ee06a426b8021002a024c15c89d104fe26dc6528eea81f3207c03c8067024607fc1f1820301ee06a4a4c80f9061226d44e893c71372080433387ab04861b0c4e740f980f2019c0ff83e301ee47bc1cf8bdd0746052410080f90eb626e464689ce83ff019c1f18079035260642288489024607fa101c4d709e61b6a0ffd2d3103e03dc0338079093212544da89d1278e199c3d5860710c6273c4ee91850d861aa4100976e8247005400d807b024601d20a4c079136903de03c89b513a2018c40f806700f208941f181a909ae135400a801b139a07fc1ac8451136e3b74a4c86db0d96272407b90d90eca26f420f87b713620b9cb5f92851de6077c4e189b300f626bc2ca857b07ba3a243ec8deb04c237c44cf40f7802a0ac4954830680cf01e44da8149139e0f7c10189d10a8226ec13a866700c6207cb74898511de08141ca8201139a0d644db81ff044a06a407b89bd0f6e51dc386872500ce43444e9885909ed03de031881f01ee0ac44e983030f6a1b14a3b4205840601e44da89cd06b226dc11281ff08a226ec4e881a909ae006c2d38419137a03dc1588141014a0adc6988340840709d40a4807903520a642df8201136a27444e689cf137615041018205135e0df42d3944508323bcc22789bc86fb06a4850420580f226d44e8958d13064a0c102898b12f626dc1ef8835035255044e086972142272c4dd837d13a2199c0d48499092e169c20c89bd0bb61b143188731241a55da2edc30302820ac44d98ea5137116fe13a8667029201e44da89d1139a273c4dd96632a0a260c94182050d8509d603185bf00f2089400a801b04ea01ec1f685db0352122422881fe8bb7005400d849525a61e7a2dfc1a9215a27342df8149139d16fe03c868b1369169e4e889bb085e26c2241c55710d911e603c8015003601ec13a441d889e102a0a4c14900f2096c112806310c213dc200c7ab278d052603c814904b61dcc3c781a90932125c6d08759083a5db431b8201080110763d58062880319d49e3807903521cd4816414982920a6603c8021002a08ec26b86db03520a641989034853301e41ff414980f2008400a823b09ae1b6c0d4822507de4a1c031886102924bd4048928505320ffe4da89bb040e272214cc4d70db60a64198c6cb13a10a6626a85bf0036008400a801f20b2274cb5d82978b4a26ca0a4c0790042005411d84d70db606a404981490661091626b80150036007c24a8d311bba1bf2112c9b5139a0d744df407993a201e4122822500f209fc4e84225844a1b2a122c0790d8a2744031841d049606a424c8015092a0914677829707e6278c43291850532024c18180f70b4d) (q (ReplayFast.packedGroup 6 0x81401080748207042c102806701ee040a085c01500ce21444e9807500361904102801500ce214440f84430216098410487b9139a26ecabb8671087d042e03a801b103e042c4dd8119134e261c1c4948e82330814221807507b6006c320801500ce214440f89cd2aee26f433887fd291e32cc39c8983084225744db86492df20f3a085c205088601d400d8641002a019c42d881f13760f6c24c840d12a632cc48b86670c7a23c43bc863b04025b6a03ac01500ce216c4e7401b802a019c42d801b139d007e3be87588037273400f801b13961e4c03a810b040a00540338851103e126424b89d3137626d4221948f29e6262c210944711aa26dc1c387c12df21d644dc877907fe23da085c0750216081400a806710a2207c26b86cf0d321c0408c89bb139226dc2108ee68233081403396f906d6511c850410b840a00540338851103e03dc11282610d9e08244e989bb0dca10f42254103844a669c1304075802a019c42882050f261df424c8497070a1d643e081550f66207c24a807513064a0c4e986eb0ffa66144dc4075840a00861ed881f0f41006e00a806710a2006a00fc01500ce2144333801b8292272a00ac0f7137e008400a801b003e5aec08d807500ce04642c989c30932125c12b87e70fc2040c4dd83d1021610344de8387028248343ac89b313a61e543c789c5126e273a085c06700ea1f843f3810a823301d403384d51362165c3bd812304ae1f8408189bb0846042e6d381188207019c03a87e10fce126424b83850eb20eeccd281030a2a1e3c3ca855e82071354a8f925081cb1eec3b893a680eb01d40728021003e005400d96bb01ee26fc049809100ce13dc4e6884704ae61ac08189bb070a1df4a8f99a71a9201ec200886a820703dc4df89cd108e095c0338103038a1dc4085410380ce00540498209081a040c868410b81ee26fc0338499092e36848508759081a1f044de40e581ee26fc033801500ea0d248e8947503fe5b1431f8fbf0ee226ec40f89d31ece1fd427b89cd088626f43d9810a80eb03dc0338499092e03941a489bf03fe1e3c3b8812304ae213c27b89cd13a664ac22187591a961ecc3e089bd021626ec1f4920b038e0dec03a80eb81d627220e3c287050a4f1a03ac49700ce07fc3b8812304ae1e3c24c834909ee64ac6a5884f13a603dc4df89cd0eb21ecc22187c1137a042c4dd83e924160804010801f002a006cb5d80750f1226a491989a711a626d41bc83d70d02461c23b82711366071c1208be483ff008400f801500365aec07b89bf0692019c4e7884504ae07144dd83850efa096a0e2c0f7137e273c1ed88452bf2263c919918712a626cc4de8141136207142118474821710344a990d121b2245438596d081cb03dc4df80f70246095cc3584f700ce039485090d1139a040e39290d92732352a072c06701ca040c07b812304ae61ac08581b703fe080c6a5820900ce26f44e687c102823d9c77b89b30ee227242208ed3139d082603389bd139a5be41aa89b884070e1c4de41ff81ee048c12b986b00ce103410481ff1a960e144dd41ff80ce1fd43dd89cd0246019c072810306120804206810b036e008400a801b003e5aec4e9807513765b2ca8f99a701d6269c4d489af136a2724469923307b21a047c1410381ee048c12b986b00ce09846d08d4b02061df47b382428207098407b812304ae61ac0338da12142352c08581b701ca008400a951d03fe1dc41748f67047a040c50a41ff84c203dc12b986b00ce3684850951d1a96008400a886b1a921de411e81ff0206288450e820308823b4a081c4210206291c3648a42840728540a089f083ff29242108a2282ab110c21e8a608217042c091c11b138d042e0ff815500ce126424b810b070e1f040918758821713dc101810b040a090c130c9b706b62732121d0a1136e103c4de420381ee36849cc8d8d253e4342085c0f704ae61ac26a80e52e0e05544e38185017a019c26b84990042125c6a487591a961ecc184830704020a8c15f820314de296c55a843d0806240c4d287890b3e16840858a8e840703dc24c8495040629d452784490806240c4d287fd0dca1b9c8c18a6c840726f421e8403120a240c47889a5040626ec1e8840d0725080e27b80f700ce547ccd381c713a608947ef85c70f1107fe0aa80f700ce1e5c101825703fe090c12dcd4910d5091616f8ff684071e5c07b8245040507fe03380e501ee071c0ff951f138e26fc40f83db0386270c4dd975913661d844c2814111de26f42068397017a06120aac0670ee205544e789c704ae03dc122c845137d055607281550413019c3be89ba82ab019c0c28771139e02f403387e5103e1de43ad80f72bf216e41ea8985040223bc184839702aa28742108a6a82ab08244db40e581ee019c00a801f01ca071c0f681550ef61df49ff85a313aa279c4f280cb1ed1055607b80e5038e07b4121806709aa35244e389d302aa01d49558d9282ab126424b81550eb1090e27b8d8c840b03dc4df420381ee1c8453441a98ebe19ac3cd411b81ee26fc42389cc81cb03dc03384d50042005400d801f2aba5e349ed89bf13625aec0e280e513760f4421181190eb61dec6b089c28233008400f801500365aec03384d50932125c6a4875913a64aac03a90d481cb008400f801500365aec03384d50932125c072877d1386) (ReplayFast.packedGroup 6 0x3bf237cc2a71dfa0e9437c910527321c1417e951b238a1de4359862b208239947a7802b09721c2c8819953022e5a2c7ce470b89b61b0a382c2fd07fd1be61d2939909d21bac88282fd221236ec8208e651e9e12e402486f9234a442cc6290d30e0a440c2e79721031a13bc44c889b11fa25142d686e72acd1c16c008f9d02ba504408b8391110201cc05d80030a0a507a37cc049124e24ac8ca9245291a504483c8cfb1f391bae05791088d9f1ae417b86dc8c9b1934c9b468388d264e2153c683054e03da366c15f02ca3e52365c5cf25ed1a8644495ea854f0e9435082a706290ae619b82b88d93123c3968c028b6750bc2d942a789ba0a9a361d587238e120a352cb33316519fe3968fa6888b123c1c9c72d16c90a9e9cc84d10d6619fc8548f4f07260a9c7ce90d302ba1a92153cf4f21520a9c35290d2872736ec35985d90b9e442c1c99102854f42a482090d305ae3d3c01986b302b25cac24b844520f23aec88183f903e2063415346a5a5ee15f488146a189ba1acc73290a92082096c443887f11d62474b9d864121a6099423482d706be0c2c37f468381ee1a0c18a83a527321374350469d9ba200cc2688051266e4bb4b1d807d1f4a0a04b15869d21b51a8688490a920821c643508f4f237a0c4c44e88eb2d3a434a350cdbb00661344028933725da58ec03e8f9d050258ac869869da8ba11a41c8837f16851a6e16b83910faa10ea34cc033187601449a3807d02b204440e9846920d65a5c86d46879252470488490a920825a5c61d90788d070e9426e90a920824424732871904b6099444388eb2c1e434a33fd587020119e62478cdc820300cc08043938726120a334c83725fe0f9cb5e464985ae11a40ae97ce88eb0bc436f422d809a11d200ac015045918f600a8f468c4f00543ce460d802a35022f3c0152e49176e00a98d8820f00540834343802a0d0a0d7c015035d092600a82488b8f0054b9345bf802a66fa2d3c0152395164e00a995a8afb0054a0c457b802a64ba2aec01531f5150600a8e7a843f005410f4533802a5ea2290c01527c1146e00a86f889f70054afd44f3802a4b7226dc0150f79135e00a951684a3005412844d5802a513224cc015293d125e00a91b6892b00548c44483802a136a111c0150445008e00a802284130054359805123960cdcc23814b041111e6026968288ef5e5480b4475862e4da213ec2c504f911ce16593708743005435991cb07423574a7e87430c9a1864ad78300874b0e94a88444d862e636a1d2c3fd2c620e92225d7bb2f6a1f8492c859688930e9cb628d350a261592222c03302ee02d409897b71ad64fca221c131106d110635993ca887f11ac425443d802a0144a56945e885f005495d91cb0857050c9a3441f87222d221d2c3a51c51105e8f48ff6881f46b46224403802a1acc8e598fb0742357432686db276666bc6e343a589be0e92200c79330f90ffeb1e931e87d31acca2195870c9a0e821d2d51107fa0e947fb43df859651f21d2c3a507bb0bf4a8543db85965d9a1ecc049232a247404e98072e750f5e2b392ab0bcd0e961d2852087a711acabf43a5874a3f6a1e7c46b06d10ebe2358c6a874b138476083a51fda096c44088c704ca00ac1fe83cf0e321cb41d78ff8879f3fb41fe83a504b649144958265040212e403284e909de0f3c269829b18e90f3e00a825b110247041e78ff92d2e3f3c17b95fb0d723fcc2e693e91ff50f3e00a8d8b273263ec7f985cd1ff63604a2043af9ff61accc2593b305820bdc30d94c71f9d0e96a8891e91f91089e11c8c19044e1aa21d0c0150d6636049df43978e56308c23592b0872715bc40483930c9a371a1cac2d718a10e4ebe683898fbe4ed2184c5650612158a1c3c30f04ca0b0c46b437d878a14ca1b8c44531060c0215fc6b9057d0db63c183e507490dae127869924410d7600a929886633ccc81e9049291a408a0e1c727307106fe3c19238837706ec6188c3f06a6310a0ddc1bb185e0d5461b41bb86a20d7462041b98372070c0df81bb175d0c263bf93088213060ca78856d02110c1e1c897d52d19042600a80b50072513c0a8947f036a35ac07f810927fe0e8407440d78b3e0634ae440d38e1a65ba001c0d70006034a174cd6b31e606d2173c30131890ac6b7a93750aee107214cc01508b652c490f4297885e10ac596427f96aa2b9c20b8b4884eb005422d98fb243d09c61f282292edd096634d928084a7005412982590045098600a931d32ea206212dc4b92361095e25e961484972e4c3428b9c8487099c71a42419d32099c71f4225866e1afc104c2bf2bee1bfa102c36d30a50086212802084070ae48fb93ee83ff137488441c78c42446a0e2d05f215903c6078855101d101b6013806c835306a481682df206d06a61728cfe82ab137483c414989723822091d6971f9d046e26e910282331374854410b89ba43aa081c4df1cd503de26e910481d72014935407584961bfa033c3b925f1018e1dd862680431da45ef95910fb5006e1629086802b018c00a80f700ce135c24c8497103e216c42882050036190437e807507b6042c1c2877d020604644e689d32aee110c01084730236352c3ac87b30f821ff44de89a7081e261c4db81a901d5046e1dd8da51bea5af414396cd045e1aa208cc6410932199c33c863d045218ea010c917130e))) (q (ReplayFast.packedGroup 6 0x654cb0c811704ca60dc7c44745897215740268f9f022e3004946887f02f615b40c383d9301a487cbe04739809a410c7b9818d3182226444d9245117e05ec2b6980d2096300471a955f205a40dc0ae97d08e635104322950c8d3b5104978862b0c8a200c92c950c87af4e641eb869d1cd65a8c398469d8d3a58c4734469da732103a1ebc3d7306e3d54201d977263d0f5e02484b9074a100c8f093990d3242bc7d1996110fe2474aa5851d32c2221445f81171b960f5c88785cf0d4244742b6966f0b7a120c3a192e887af178ca7f83d7030e5fb488e46998ada169a323c17b0ada6032201d399208a411c6cc8402881f1accac38402837b137c0de433f85ca0e440ae8be0837b0a9c1d2833f0576446c0269047037a39ac0198647215e46cc20780928c8f1c6418991bd113a23acb4e90d8837b013425c8d43005642bc34c8fa32822045c440887f248a4a3403995ed1256061c27781bd0c8e654c887464782f6159c2f1873d0c8e054234cc039030653c4b96840f858251f483f42bb854e0cfc02683a50576103c34e86992abe39a49cc955f05fa355c39c8e410d721b3c36f862b264d1ce61ef8e568d330e9434e8699215a1c6418991bd113a23acb4e90d68d330e9434e93990d4a1a6417b873900665a6a39cce4f0e320c4c8de889d1cae23acb4e46998d3a013404c83410566467444e89750d311a963f485f901d61eac60f886d0ec6218c22a977f0a811a6635285d90e2a4d54247873519a6178c34c907a8d4b420c85982c328f91a7688b8e6d2abe00cc86d90b10d3a0bdcb4d469d88d20b5c268804d01320acc840919d03e252ec44b889d04ba231c475877508ca3e94352911e8d330f7c86a440f9c6a4124aaf8033205a1c6418991bd206e227423488eb06ca0b04b4d42bb867e01341d2939909721d14015840f0e721a6434e86b905fa53c425c804d0f0e504408b887f248a654c946928b123a57b44958187061655548d284ef0576147488985c504ea17023c3cfa70bb2469438a892d124e1b7c4909195123a3e4c3e7919d2ace11b4c55469d85fa53c401584b9009a1a747d38f7f3206469234ed411022e4914b0e892b234a420a34cc2fd29e200ac7d28dd1222e1a6408b979732a605ec88885e327791a660158fa52102504408b81f111024a34006817b27d5103e25c804d074a47842078d4321421a741ef869920c1103e02680992162658443f9195233a0c2c20782b28ec71fa460f94408e8b12e4026939920921d8c17e873929e2412c3a28f728ec7013481691bd23c22264a5f8f72867f0cfc3c387630f3358c473547639eaa012425c83a509d2446c05790d90ec642ba3c3c33f208d1d8ecb088830ec51dd60c194228ec71c64132960e8e6b1a0c859846d214119267378e411cae393c38a81f11b210dfe3f4817b29710cfe1d2833f06fe192434cc6b905ee4fa2324c3a50e6a13ec34c83a50e6a192461d873505ee53c41d284e91cda385c7378e1d015e4fd4727848f0432057416b817b17c5192617b963b09f639b432481891c2d192617b94f10d72393c38c84ef125224b448589210c921f3c36f475d874e0e4466e473585ee53c41d284b9009213ec1ee87750d3a1e643bb469d809212e485991a512564914a088f888d3317642e78c3b1d29192634c97f521ba192471246999c46435474a846d0722057416b843a86ff0bdca7886b927d23dcc824904b187638d425c80490e890cfe1d287350ec61a643f485f90eba0cfc2e7910d0f563d441bf8e66867f4e641d287390d3a17e419f8f53215a1e1c25a907d1cd20c3c0198051234e2ce23c3c7190f0e13ba3aed3990e720e9425c80490f361e742e790ab0eba41ea3ced3990e720cfc3bb90ac867f1ce42fc87e90f5621b44318c1f288211543158489076e199419f8b89170e1ba459c479b80561ce48589961110e4914495879b0b9e44423cdc5f90fd213bc60f94410c365f5c84047398bf21fa417e97a10dbe307ca77859486ff1344b1d886d25da0dfc778469987ba1d8c1d287390d321e662ec85cf22251a669cc869d0d3258c472746998e321e1c27784b50d3258c4737469988e21e6434c91d5238223944b6879b1ea20acc9aa479ba5da58ec12e82c106d11a66b4b86991e7241ac46092ed05ae2eb23ccce671c821e3618796970f1323849aa4787925224bc8e088c32d2e1a66720907d1e72134434c469d9eae42c488b869d1cd91ddecb087192bdd1ce625c804923c21ce23bad0b10eea447c350c6a132c11dd62ec85cf22d11d8e2b3876302f660323b1c76927321d8a3b4c7eb28c51d8e2f185672556120c3b0c7cd27ed1d7638c83868e731ce48598f8921621d16a08888923491ce63a285d921061ce41c3911e8e8b6584922892b09de57ac39cc02b2166437438c826532c20b5c84f8fc5110207c41c898cc8e6b13a439c83a5208a4e6439a87e90bf2307ca20817b27791cd639a87452c6238d23a2c4b92092408c8259043234a1fec4968975205a1c644b44739a09202bc79947358bc6159c0bd8ecd2aba4a6c36b848281d7178c3f494cd0f56307c431850d01d65102153c2a72c5d1cce1f1839e8e6300cc7aa8dcb2ac11cbe03980d4860f00c416b83068e4b0134a764721816a1356a3f84d4860f0574183471da37a0c4cbee42a789ba0a9a37cc01129690a9e15386f92abe) (q (ReplayFast.packedGroup 6 0x166486e955d015a420c4038823209522d6131804d02f6502c24d8087027621649a4857d116a218683d93a91132491443048b584c605ec2b6940b0936021c09d93f92692013445a93a911324654922892709de173442f48b5809a098c0bd940b0936021c09d88590ada4fe42be90830b9a13bc459c927232a247404d809d2ace061c18586413352054a441c5cd09dd218673399612085217e7379961209520067be8e252e163e1a183c2632c620c1a343c89d061a6012183c26302f60c1c400803b012e023c16084df215e1cac735868720fd200618384df0ffa42ba183c30704c61ede0bd967a860f137c8578e6b060e446c6a19046860f098c0bd856d0936021c09d85fb0b2e144c28693211b964ba4241426384c60c1a343c26f08f10c1e043849b0d0e12e425b8861060d1bae42f88968d0f200426e86870f6e1a1c441866709ba2004274849b1e9e553426988b30e0a1baa459c667092636ac5b6468789ba42a440084dd11063d3c459954d09be441c217947909360e94343887b220522ce26e88830cce0a6c72e90a909d2199c24d84d311131cac63a48839002021c24d83072a9a1d9a43dc5cf2c292006b458087093621ec1d2830709be137488388831112557c8208801221251b47324889a1525acc8844883810e126c43d830709be0e9426e91072d16220c2be955f220602c47ce81170052654a441c04d220e42a42be87db220520067de8621100121ee0b9887b281258ba43dc86102e6046443d962f2e56004c622830b233a226492295850bc121ee26e904110cb5c2c83c4861b29a02c242fc8c72ecd2176a368f5690b747a4857485985ee5732121c6670692134c14d824284fb190c13e485785ee02523fec72b0cce0d24274849b0536564c3fe4807809a4ea44038e348c9339b471a8d571ae21922411c2c5005207c441148559c6a187c735482384ca096c1c8970c900f225c402c03129a920067dd955f1c411ff62698c748feb173435047dba84e173c8ca89272c291f660c180392e5639023e8d07d208a5c2c7a947b7aabe049c3db47bd859607c4a6447b98596628a3dbc4df1ebd1ece16d967284872c2c13782428f3f09ac657479d84ce583a3cdc72b16251e66094982725491e1ec1694aa8eeb110431387f08ecf13747a74765ac5a4d623aec57109050eae8e883a523d20eaa33cc4df1ea90eae2c792cf09be39ac1d5804911d2491460091e11f45163e26f90ae8757436423484e920fe436488d83ab2afd142e38c872d223d12761a58cd287d31e4405a943d30dd0e8623094ae827b0064029813d04690c1e09d826306290a9e2f6845a84c747a4b1741bd89ba442438c90a882770e9415381bd009e137c9cc8ecf04c63c0478193991d4615740e88f071dfe17640c698c1113622fc09d8e091dde11b40e7815d284a3aba09dd8c11136251444c88fd112e47040c685d9009a12e4350973b1dc619042d68eef0ff21c0c185832302763b62131cf011e061acc1f495870741013e26f804e8193159c1ae81bf1db1013e0de8f03054e06f4782804f074a4e647678f0101923b8c6b4804d037e3b64bcb864506b906fe1ef8eee81930c4c8de8719113a23acb4e8eee809f0a9c0de87751d9e3c0c0de8ea3054e06f478283a5273213a40578ee30e32013c25c8f0101923bfc70485cf04c614542898eaf060e17e43d587e910da06fc7778311872233aa183cf0708e23abc777848f074e05741c88bef0b1e3382131cd69273250943988eff1e0e1fec2388eaf1dde123c1c88d0b19be623440a40c98a0a3bfc6b480c90e623c1a064c4710ff6173c25c8e091ace1c647778b97284a3abc0ae83910316239445c8909135603220c5c871115616a424e86ee819310cc21d84652c1e2134be881d30ece0c4413188b4809f0a9c0de84e91e0a02bc77183a5009e3c1478080c90b9e3bfa064c719273213bc494892b00e6231c922825b019214542898eaf1c1213440c5861b060e3bba0c5ceaf0ec63c1c77793f5091e1d72064ce0909a2348a027c4e9015e06f477181bd1e021c6428284e9015e0a9c0de83a527323bfc6b485cf09de24b4495892f12424914461825b1c12134402786450c62543478387fb2fea11c43e7884d0b360564be881d30316142c05e80cb074e19e2027c1bd0e320e9477f85cf09de24ac922825b1c12134449788c3125a24844758d631ace0a9c9cc8763284a3c1c7778b9727ea123c75787fb2fea1194b07884d1a0e032402787650622098c47c47638bf21d8a3bad3991e063c043b0c5e30ace4aac24180eb8ed203ac3b041bd854e0f5c0de474585ee41ea39cc6b327650f5e26f80bf874a4e641eb91e1017e3e8c0268739221e630444c924518021e6239ccdcb0d3b135c2f184458d761af492c873c817f01349cc855d0e721d14222910d3182225c44e889b118e23ac45f80bf0fd2612c2fc8c1f28820b0417b861b1f42435cbb3907c888b1d140269399088a630444b889d113623ac45f81d1017f60dc05f41d18fd217e460f869c817f06342e78775017e00cc3c38e6e817f00c439a81cf03a205640ae80bf2e565d7a3c3ce4f2fa2057472b4775831a38747c48fa70cfe00ccbe881591f265cac695830d1efd19fe33f8f88888b15749cc8e671b7e557c85590d508d211143f485f90d391116855844522251d1601584b90e8a) (ReplayFast.packedGroup 6 0x2312224c81f0b9a1fec37a8ba117120c2cae5993c883f15b42794323824e3a8a081c6b306460bc4bcb970f2a36612c3bc95f703fa040a1e9c515329d08663039568827714542fc999682070c8cb8a870b33510326064804f2b110326027990b02061384064847d027604020cfc4dd1e3d0496092819f2add04ee0278448819304ec081841f09c211f40808049009e032209dc1030432126c270813b009e0d243eb93a11d45040e08186490432126c270813b009e0f4c23e46c9b02a3aba1e9cf051ad20d243eb85fb02ea15b4a7d93bd0b321434289979707a50f668ca83d9239e487c0c398548cf3473c0c398308c93126c270813b0432013c23e8eff009e1b942fd94f71e0e17343fd87151a762054ccf85978ad6120a23ec4e108f3013c08a441f89c2013c78082190936138420f813a88931574782441f809e26447044403802255721ebc47d30c50eaec7e832125950c461c881670005086610c8295809e282a10cc4e104310a061c88a4484b70e44a3042198432013c24d813b06220404780804f1e0a1c646b48d650bf6137c781825b1c1213441d592d133723abc14a8281033a610c224841f1ddd0eae0278f050e32359475191bd0626227447586a51e0e0c1e6958eee84b717ec38c804f097201243bb826504b60c1c6a18387110e14747518ed911d64a7435c8eff0b9a3c1c3d587e927d221b416093e486630684c9e4311809e3b3a183c25b272e552a10cc4e104320afe0278f0084c715b40ba93f884331384081804f093604ec6b28ee309be3c0c0e88f070e5a0864121c5cd0483157477f42198bf62e220e3c1ef057d040e2708101862a013e02791d10206137c080804f09d208640e380af012a0bf488d41c784325a2c131804f0206137c24d8101074a021c09d84b709d24d1c33384d3038e385c42e8f2684335a2c131804f0206137c24d8101074a021c09d84b709d24d1c33384d3038e100cc1b8678838f15b49a3849b013208641208899239e061c0a880112e5a341419881c71cd5090692288fd2cd23e94c748e6c843301349c49347306e39ac86c90471f4641fc13a80291812505413587bc820705ec1314101809e5d14131404f84c6021c24d8241097212dc0278e4f269204ec26f90af017f05eca05404f84c658c405f82410972098c24d804f07560604a058102809f090425c80bf0936524425b8e6904c6021c027818109be39acae682f70c9102fe12084b7096a098c043849b017e4d241d293990276040410c855d2c26502c7a990d7221a0564365410180a204048cd8dc284335a2c1318241096e02fc24d9349074a021c09d84df04ea445486c918f08d2372c0bd85bd0d92447205fc241096e12e4131968b09d2126c6ab8e692922387412186c50d6615740e89613017e399c7378e35030217ec39685cd277a1b6c3f5821905770e9c1884243848212e4081424184c658c4183824304c605ecb45808709360aeca0582412a9a0e940278f891c9e51b485842418482090c79f430784c615b42d382bb8b1e090e131963104c605ecb3d824284eb579c86c42438576021c24d824304ea013c333829b09d2126c33384d30e5631d4133905f1c6909d6131856d100e120c2fd817b0ada166436b929b2ab9090e15d808709d2126c13a954d0486013a15dc2632c62098c0bd82bb28160f5c131856d060e120c35d86bd093655341d2817b0576502c99084df1cd643646e58049022e5044234815d110a22fc0e992592f090f5eb4584df1f450c1e15d824104c605eca0586788577098cb1882630ada126c15d954d0b4e0f5c26f87fc8577098c13a857d048205ec2b6980d1c2e3ccc0248f590fea3d4213ac6790483098c0bd808709360c1c362940b048211e413a803326925cac15d90b10c861c44116906084eb11e4120826302f60c1ca0586c52d16021c274849b04ea0e942cb82ba84eb098c1838807048205ec2b693f921661f6c855817b0ada4fe42f4928932be066c3f1815304ea10742e0853b03cd1f6e23c82410b9a1f6c277871521611f6e0268099124e4654159809c88f30904183857d2156098c0bd83072816126c0438479269204ec1d28241009a15b43268727301a42ca326d4270b9e534223cc24104c605ec183940b2d16021c274849b08f20e9409d85978cce3e2485084d302ba2b6a23cc30704c615f4120817b009a15b49fc90b308f21c9c459864c88f30c1c120847904c605ec2b69321215a368c2fd85970b324ef43bd850d07a5193627785cd215511e61318859060d0f4e3f1955d0eb20074326424184c605ec183940b0d8a021c24d87db048200cc9a4973f2e560aec160872b2d66420423c8267209109063ed826302f60c1ca0584e909360f4c33396b30536134c585866704de09021e9c26302f6502c362856d010e126c15d93f9100e142c02688012752227444c88eb248a217c392903707a64122400d0812046350c72047db84c605ec183804d093615f4400872b104600cc9a4973f2e560e9416087db20f643549d4830d08d25a9a411c801060e098c2be817b281601342b6849b100e21843ed882327f20e92430c04d10c1208e0268823275222648ca9245124e217c2e696149047390481187f52105201e0bd885690030c1c131817b281615b4043849b02764d249fc8859116a1cb42fd968b04c605eca0588010ada)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa547828ee30e32040c2e7810127321d8c783843f0ff624b427784b91c12062cb9988e50a0e3b62224c04f052a3c142748103036e02bc77187190b9e35a408080c9093e3c042778449125a38244ba803700a25f8c76c81f513120bd435c80230dba10245c043d989be0f62283d7fb1ddd11e628c945487b3013c14a81012732178c2b38f030ed24aac24193f70f9a0e3e28694cc852b11e434c8100848715b42414241afa63c1a081c4df0205067635995870a0d040e0ce8103052a126c1d280c9009e090c08082411e06040c1a48f8b052a126c1d280c9009e1acc17d984b273646649c78f071e0218d431787e30d863bfc1ec892708f9090602780c909360e9414a82410205090e25c82419e0635a42838e08833b013c064849b074a0a54081824102060d247c580c9052a126c1d2804f1d4e35d4196931f22fe4cfca9b8059033a638c9e1424185f65dac7514103809e3b8c26f804f1e064e641c784b902020a5435981030192013c1209195124e1ab431993b31e0e090caf546ad8972126c274804f00ca3c04269872b16e10e3e0818101052a126c1d280c9009e3824365849f1e021cac1209195124e13bc1c782431e0d0e3e24d83a5020217ec0278d69052a032439c817527750906064804f071d040e26f8219009e3c0c08082950d5a040c12046ad8d664e64064918f0c661b6c3f187eb1b0d040e0818101009e3c0c9cc829509360e942fd85a70ad615a478084e900ca126c26984b90192013c3958d692c421ce478385cd1a49040e35681028d9704dc01b8633051a134460c86f928761ebc3d3982307451ab624d83a5009e4e6414a80c91ad24fec75145a1aada21fc982438fa7521c9c8ce429588f20e3c14a444185ea5c8a1c7c44109360e94064838f0c66040435680490b420bec143939b2f2e4e8c36580eb819218cca719399009e3b6478383170e2a59643fd80eb1dfd168624d83a508820e3c08086ad0972032431986cb0b4207d417a91fd13121ae437084570fd60d14ccd83b7269d1ab6064804f0d5a5bdc70446ad809e032431986cb009a040c01b828d2e66168425a8ee31db21c648dd8137113a50ec37c897530465ee45ee86ac8b4301340278ee305661c648dd993111321714b2c88fd0ff2555428e85a11dfe066c2e0475d81920a1cc8884b90c6647f4a0e830b17ce467435488990c8223f4251438f8882126c1d2804f09d20e3cac580490972032402786430e223a8c9b4822d0e4f0c2c25bd1fd1db10e3e064804f096e0bec1c793391c1e1baeb6b813731010e3e25b80c905f6126c0818037071e5cba349c5cd1e0d12de15f8219096e013cb598ea2893f12dc7804441852a0404064849b074a127cbcc84412732013c3b08eff2732032431987630972013c7718f070e321734af5843f125919e600895da887f24844ba8ee31e0e1fec2e6843f1af23b6221fc2f50d721b8477787cf087d197635b875c893f110424d83a5009e13a4ac5804f02021124782804f0e223bfcb2a87f9169d11260278f05009212e49cc80c9009e190c3888d692caa4da43fd830b1e0e47f439b8ed911ea3b8a220c0c90882040c15f84d130b91106333849b074a03240278103024e110424f8b990c860a52220c051026a00dcb22865d0c720a843a1823b26360e8a064c04f09c2032476740f984a63772064c0c901f2505443f91950882467418584b7123a128c32084df0c4213840278f0527723c0a220c4490882032407c9415096e21fc48e84a30c82137c270804f1e06510c751447d8e4e220a224c0f900ca0324333829b04d6138425b804f09d2126c26988891dc5110606480f90c42138414ac04f1e0903e626e80f88207013c70440f989c2013c70484e1009e3bf423e844901f20a5424d8679074a0324393871109c2013c782849b0192199c9cc810309c212dc0278d691e0e3b647779441088207c4165861b1dfe630444b88c723820ab4b4683f928a23aba33cc4e1009e3bf402784e1019203e438884490e4e11f49cc8667052a126c7828d691e0e040c09b85fb30a25104c2584871db23bbc757861b05821bac33c429581921cac14a4219809e3b8a07cc44908fa1384027849b0d2603e41d28efd009a032425b864d09c2013c12040f98eee13840278efd09c2013c2ae8eff09c2013c77785fb30a22e2475785cd07223c1c5a487e926ee086424380f88eef032402684e1096e013c24d8777074a19341208efc8eef013c2708ee31dfa13840278241026e17ec064826709c212dc02782631e0e1734277892d124e23ac8ca867908c62e5c1b446f58fd25d42349c0c9089211f427084b7009e3c143219669045a248c49288fd12ea227c49586ef239e13bc2d286928d97013c751444989c2013c19184e10192013c22486cb0e563b8a365c4e10192013c7518ee300a25f6413380a706163b64314887288931384064804f0892127e388872b1dd9112623e84e10192013c24d8449074a3c14771864318ca127c349cefd0c933b6427d8efe893f032413384e1096e013c2e784ef125a23acb078eee889311f4270804f1e0a3a8c9fe8eff009e138477180c90c86099c27084b7009e3bf42fd9851320e3abc7778b970722127c475897510ee0da437784490d26118c3fc8f070f2e1fa4433449f84ce190c25b8923125a127c9b596150012168410586ef1156) (q (ReplayFast.packedGroup 6 0x43e4024826524d61b3c36d86dd20ee1f3c1608fef03e200c40af81170b9601a4440893d118e161406288048c27013c81f45b7809e3e6a2bdc04f1e9a10bc77d4533807e013cb098efa889300b40ad9197284d00fe01f843d809e43da15cc02b0f3d00fe272803f009e5a2c77d403f89ca0ae401f849b087a12a40278449178a3bea224c04d009e3bec17e91c52a361de43ba843f9f36398c7f7997121f110f6027955f1df50ae615c804f214d00fe36284e5007d10ae0c6962885730ae412f83d887ff013c87d42b9a3d20d24027849b085600cc8f482b92356013c1f9d0770e4a40fa1a1c68710e90ae6362825f007d0ade18682c32d010a662e592f6849b15ec3054219816a008a104c8512a3102de0c28acf2c562b52048c6ff24a60cf201fc03f1eaa02dc04886b305fa1b74a8d8779007e126c1a18091016e0bf415b40dd852a4c7205bc03f07fe5b8401f8f53007e3cfc24d8091043200fc1ff98f7049a1acc24180392af602dc06e82f71e5a0a6479982671e8611a479c8e1703e201240159415110e23ac10440b780721accac3848305fe4714a8d86350c5e4b9414a84db0fe21d640728851016e13fc280855f25aa04842ed86290799093601f8f3f0122086401f83ff31ee47a414c80dd05ee093214cc4bb1c2d09367968f3304ce3d0c2348f271e72385c018839103e20124a0894a9041353241b440dd807e02441ff98f723d2086401f829b238a546c3bc863b0c1e1acc24d92e51e66099c62a8c530ce203744278c5681bb1ca401f8f5881233a8c01fc03f0936082419680dd014e4cfc054800f1e06024427b814309061aec33086032e21082601f820901b9089639483ce8413626c31f903b223a305c5cf40dd809e43f201fc219007e093406e41bb8d1e1a2c4ac41b99c6642820a6c3f321a10376b4580dc8267134c3ee40dd81ba126c1ec82090536169c35995872dc20a6498b82b906020cdc9ef82252662052c0a398471d5a003c0a6918110a2214c0998ee3037606e476042b98d664714a8d861b0ef218ec30982b908790a6624d86cb0602089414c9330887b192478040dda3d203721f9c735302e3f7206ec49b07b210fc6b28f010d66126cac385a7007a10f4b7084490db6136c29993170fca03743128ef10b6e462c1f9860310d620247718efd1dde3b0477f84690b9634322e3c03d016a03ba2dbd5872ffa4f1206ed3172b0e00f436085b7043a0e6c00a85c701b602dc05980dd0f0e1d64a2b865923e916de11d85192bee64ca299c4db246a490c3f887430ee2146469f92730dfe1bf419c85b72a3247c42bd855e88931acc97287c51aa510fe21e803d0b4e1accac391c52a3610fc92e443d8d66561c299805108924cfc7dc843c8a3308ecafb8c86807f00fc28c82fd27b9146661283d8807f126c01f851909ee4cfc8f485a70d66180c2f586e10db6136c3f887430cc2655a370d2e52eda0a5440c46cba38a546cbb6923e8d5b2c4c587867d1629185e58b8b0508322c1a28cc5a7009e126c8f482530857134c2548241279d094e21592ba84831464731403f843200fc1ec40d98afa20640d596f3002e053a01fc5a70d66126c1208209007e5b840c285a301b247148c08301044a4cc4072857d0532214478085a3030a0a6c30b8efd1d82172c77f40d98536126c30d814d06022f3406c86491c1d053619b82250dfe053412992208413082422446499d9e3b6470499b13145090632496e10b463bf47808eaf1c123bbc7608029022e3b8c9828469110a22fc0e997870b96090477f46498d66561c29980373245082610483008c53094c37f4519a0be42f413590308a0f41dc16290a681b3417c06c443f87660efc14f98b087b3013c77d42198582086415b83d91eaa0b0424d86b3238a546c3bc83438c76183c1ff92e509ee1bfc428834287ff013c7a643d9849a0ffc78142b7856e474475142b7849a47441968d731aea08ca126c04f184a1c1477d421987b2013c12682191e7e3ccc16b8f42843310fc10c96a1215d0866160849b238a1acca8d82950ef218ec309860f05721bfc19c85070126086400782b68a0f3b8c3148ece887f019414d804f0936134c25490a720be2c2a126c24d05823a8cb1d8e16849b0b0424d843f049a58ec049800f18b6029410c8e3d1caa0b0c724424d8a0e3844bec824c8a0f0b048e286b32a361de431d8613057211247008e050586380a224c219257510fe77d82c12c76398a1ecc2c107b2479c75143d98582479c9608ee31db20afe1628eee852b0f0c91092528433471435984f725ca4634a8d418b8d6e49620b4d43d10d505260f481ed1afe0dda081c72d22b50406a1290d281d714349fb8482809f138402740c9a49e05a4c3f404f89be040c02782bf07b2062c026829502024e64064843f050e35a47818e090c664e6c3ae944101d5040e26f804f057e05240c583d90432013408081032732032478186330ec63b8c78385d932610afe26f80c9009e0afc21f96f71e0510fe0278f03009e127c274958b07b2062c02681010206013c3218711045a193432442bf8316026414a8101020606dc9cc80c9009e3c0c10c86332e661d8c1a0848f0e6a0acc59a4219809e127c15f83d903165acc10c43d9809e0a54782418b809e3a8c26f83d9052a040c0db804f09d23c0c7828eff015e11240648633009e) (ReplayFast.packedGroup 6 0x219c13d84479fe2434c0ae8f9c838b1fd49cc885f01ca1accac394330ae6073c36786db29fa0b040e281fb2efa1f943bd877d0cd265641cbc29b10ce0ebc25e87bd18f6318c0668f931f3a3e241cb8fa6875f435c882816b1f41071635987f50db60564a19857310be4e640e7954d10e61f943bd877d0cd221d4305848f0536071413587bd18d631fc6318423319d071624780f704ca07148ad8103075e438a0e2c6cd2f2a3fac630842318d103de86190a102d63e3a072c6b32b0e1fd4a1985750aee217c9cc81cf038a1b74bd0926b0ef248fc14d977d0c1e494c37f86fd01ca214c07b805d2c2e0ce4ad485370a8a14ac33483cd074e0fda0e2c6b32b0e1fd4a19857310be1b149cc81cf05ee071430c885926561b643e886572efa1d6c3b987810efe4bfc4338b1710ee050c0a38b1516262bbc5838617106a111cc08487790ce2f6c5e788770e5642841c88f8890ef00ac7a9907d215a3e84060c0430181219e82f826b21591f4692986fd012209841db80e318fa14f425a854310da12240b983350fa242b230cc1c50fea0bdc3599587286615cc42f9399039e1b6c0fd977d0fca1df4cac829b0c3205cc30588672f1626847fd4867968e2c341038b848c33307426e810283f7195c30c81fb012107163fa94330ae6217c9cc81cf0d66553443088670db221cc3f2877d0c16071443ad3d90ca20cec98e8dc6838b0a6c60e87bd02065e540e28bd682071ef408190c290e7561cbbe86572b7e1862433d43310c21acc42f9399039e1b6c42c932b09ba66448549599220921860a1899890bf073c05887f50d660bf4a1997a109b61b743bc870501ef1accac393990aea5df4935860f0dfe0c2c3b38043013a226492298f901ed216635995870c6218ac427d77d2865202658e8b1f081a2c823edcc81104e320a3cdd05f0f351ebe0c681610cb11e7e2e6879da55e0da22eacb89106a2e2a215c05d290e6084791405fa90e017ca1491750f5e643a0e8c04331f1073e0e7842f0d324afc0e7842f09c21a6418a41cf83a24cf42ea842b03a254cc3ce955f214e43ec81f8f4d21ee099caaf90a70d6615f486890f902ca0b5c234818d0b96073c46088b911d621c41af8d010b591e7621592be8bab10ac4048fee88570744215933d0ecd10ae0e8933d03a254cc07b880903a217541fe955f00ae15f421584b5095a147408d884f128e23ac08c872b09ba434c3ce9040885717542be880907fa557c3ed892f11861e7c8209043206e10ac816479f8baa557c40481d107fa15f43ed892710e224b44758057098e12b428e879f109f06342e785aa8fb71374881887b21511e7e86a884f21551e5e04f85ad06161fe4a5745d58fb6074221bc05732cd07460e8879e860335ac92341d1807e3d2c01f903d0f2e00cc0e882f72d361e5c18088090afa074417b951b0d9e18c4019972b02b2557c01f83a50f9e429417b8437224e43542ea82d708d233ec7d583a70722326c5c18c9c886f0bdc0c685cf086d074601f830110120e943cb955f03a11f360ae8bee83a31acc8529075061a0b0c0e8849721d907469cc818d0b9e027c44e889b11d622fc23290f503a2433cb1490ea886f433c16b846925ce22ec45c890b232a10dc3e6809e8857175421543018f3e0c043cb803f00660bdc26e969b21d5208e23497b086030c043cfc03f21d10c0640483a50f3e00fc3598859060241148178f3520724094395830d08d25aa40c68497209d0c0601f8f4b007e1e7c42c8809074a1acc41190b721c2421c18684690602217c894855d225e0634b54856d02f61cb4c06913690bf175424b912f031a519cb14430186022c6c5908451067a21761db84889047202401f879f10b20e9483a810b0aba429441190ec90b321648179039058a409242cc85920da0b0c850485985960b5c8314851831a5aa2427c72b0f39208e3958267061a25f23cfd55f0f3d2026ca687f4900300fc08547fd89ba44a23fac79f267a1f7695f879f0fb74cf43c347cd86160fe4cc947bd8e564892347c39102ce1a3a3d3c72d18251e7e01f90e90f2f00fcad2478789c20c523bbd2210e051dd6c8d8f088ebb1384785413d850a00dc09e945d26c11ce65c080c48e4f0cac23d83768e4b1acca5084828e171cfcc7f40c582ea0312365c4db24691b0e37194fd29951a3ea0280d48b6f05d42b685b70db51a1e17b83d982e60252062c56d271900fe06283d90d0e60dc01f468787b20314382804f1e9a01341ec80c505fa546c8e2877932561acc315870b2abe013c343868f21ee5a2c21f46c1a00644f4cb68fae8d1f0f645e280c48d0f0f64c1b80c48cb31744bd64085a3260212324c08b005e40fa062c699018a5a2c1ec459b92261b8a21ec3a70f061fac2cd43d9887a0f62314c0ad29d1184e01580c08b6f1fac3f198a52ab915ee31786351b0d10f627286990879031602780c521ed030613288752e0a030444c40c589ca013c06290f687e7189c36140c5818a013c1f983d9214e00fc2db9613009a013c2be8613087e05cc2bd907705ee1b3c31890d1074e05acafa457b8062013402788752e0a22647318265018303040344533988a004cb9543f3818a00fc02783d92c2600cc8d583f3214d031602790f70a66013c2bd85b707b20314aa68f4c818b15f401f86b3009e169cac385750aee184c73190a71b66))) (q (ReplayFast.packedGroup 6 0x5c1c3bd94d681d302cc0a1943281830ecc14f990881670304359810f012a02cc1ce9587327602d41c2885880eb189403a829e8183025405986b32b0e64ec1cd8385285200f410c81f5043a073a059c105012a1accac380c1007a03c413c828901660f341c5813101d102ce02b80b281e300f4bf5823b003a07cc074812f285503060608095025600f4aef823b003a61ec078993518e243ea114c47f30321154a5740c1818204161da83c3012a02e421b8104823f1dec36d410f88c211743804105807a0a7caef823b003a61ec07480f10a7612b203ad18b00e9030604a93990d66561c060812b00ae03ec059c0b30a56047c082810e8257025401e80b9016a03a49b791f081bf2b9c56a8ae315b21db41e8839911e623bc4ab898522ee2b9432d929315d2210cb7240c1a7321accac38095007a08ec00e81f3287203a205cc09505f6037c05c812b0a0e1dfc11440b981be0254060992b0d8202e2213c4271e2205ac759442782da059c7d7412b81be0254359958732560bec392839b2852087c24a40df8182025417d8727012a1accac3992b3276143c06f8095018264ac05c40df812a030417d86b32b0e64ac39287cb01be04b4213812a8743097c78b412b807a64ac11a837b06ea006424081d50fb5037e060809505f61accac3819d0f9664ac392976b0f0e5e94a9c823704ba09dcc71812b273a07541d08377096a0c2c77d8e631e9a009c33440c18d66561cc95809505f654bcc9d84770cae061405a803d26de030407380df073a0e6cbbe94290b7e1b8c36187052ed24f443ac87df2452182c2af40c1812a1accac3992b32760304287c635109d030604a8657030a00f405a936f08ee1e1c86886b32b0e64ac17d952f32761b8cbd286c3079a0e8407f85c70a2e143c2a487590c561f7c06046578cae200404a82fb10be1b04371485fb34a48f4afe4859aefa054232bc8010b461e1c32b90d0900311dc04a86b32b0e64ac17d952f3276073c04a803d05f664ac35995870e4a03a40788c7d28711f6e9ce98ac81b3036472b47d189b648fa3e5c03d32561c9407480f118fa04aa3cfcc0917fa210c605477f865652bc405920e8e4b00f400b801d0166638c11a839b079a62b49ae4495a332025223bc09505f611da05dd8791d7e05ac79040b98d66561ca9780b9092a02ea318c631193221e4672841519ed1c1605a82fb2f4a4edc36146fd897a39ba366ccc3174d125617d83b50a0e6694114c2290dc502ee17d86e329fa48f405d837a884f0a0ca148494832b06542138ced0842344a213c42d084e33820cacc9d1976109465340b981721accac382fb2a5e1b8ca7e823701760cac0cc943f295d02eec718913032902e6359958705f6004400e80b9017608d411e96210506638cc568c948d830bec31a822924720dea32bc09505f654bc568847715aa10b420a8aeb12262b5a283c32b0a0d18c62318cdb193118ae5a38b25085a10545c6891316a1141ea57845506e511de19594af08aa0dda21fd77d2bd10e86359958704f60cac1d0427baed250a425641cf816a0e741cd977d28fe5574a14821f0dc50396bc5847681b312f486b409581ca00fc874933d0fea02540e786b30ca2494ca19857301b20efc5e08ed4839f1fd4a1980950d66561c17e91c5325618c4315977c812b073c07280951cc503064d09100812b039481f992b01ca141c3fa943304f6434404a81730aea15dc0e782410d6610fc06082f72e56003c0098c4506161b0425a84ab095e195c3ac97630d9d1b060158f4d0cd3010c65640c18056429c7a6907701823e6a21fd68b0fe902562b980e5039e09043fa86b32d1610fc17b91ad32ba0252283c7f52866039486881cf04f63514aa6857304825a2c21fc02b21f2429c87b8fef20ee141c7cd81650b9611a40f88391022e074cc82820a84f7039481f87f53256502413d80e50e0a0bf48e2951b0ef21accac39433039e5df40b986570cd20bf4b33843f096a12bc0079474887f010c015843f0d8119a67a680e58d320392313c2d7058641aa30cc46b0e5a1e7a0fdc7cb0815036606c81fa81cb03942f04617822e010ccaa427b8d66120c31382fd2b0e09ea072c0e5100107eea1985750aee1acc328958732ae49ac36781fb0db5111ea1e96d3081507ee3f281fb2ef90cee02e861681b350cc2ba85771a8a5e7435993d90ca249ac19d94fd0db6371c2058861088e036230bcb59323103960e780e50161111ea1988610d661b643f2887284f71c9413d43f78fb631a21cbc05d2fe509ee36e923f2f410716235834281cb1fd49cc885f0d66561ca1985750aee073c07281c524d60a6c1fb84470ef21e043bf86df25fe0b0417b839710ce0ebc25e827b1e9e2194854427b82b209ec3038616888f0fdc3fa94330aee1accac393990aea0714935885f01ca05640e7977d0c1e111c36c8094888f50cc2b986b324a61bf4130829b0dbe0b0417b809110ce038c63e853d0a8614dc436827b08c63d3c8549079008652ea1fbc1cf10be1fd4a1985770d66561c9cc8575038a49ac14d80e52a9a0fdc3bc87810efe4bfc43383af088e185e30b872b1141185e85081651fb50fde3fa954d00ba073c42f94330aee1accac393990aea0714935829b01ca05642b9977d0c1e585cad492530dfe1bf429b85450a7a14ac1308543106e515c1d383f710a6) (q (ReplayFast.packedGroup 6 0xd6459e40df81be2c4c1a58b3c819703dc0654105973a2e844108b9e81f72d7c5c48831171d03de0718ba1104a2e7a071c841105e2e9206fc359069e2c0a065c5d51719005604a91e9002903266398c84817737942708d76817302e414b8b4b08622c7205ccad515a210b457540759a7e0fac03a40b7a1a2428486e817d0e5a49945b28b2906ae2c4a00ac6b32b0e025400a863532762b34427401f81ca076200ac01f00ae025400a80b70176669405c86e2817700dc14483e700f502e602b80370442032205bc6b30dba025400f80570446005405c80cb051202ec07b80b68177123c1148ef4816f025410b828904ba00dc082805701c264ec359863d26fe03ec0a2810f02a654fcbbe86db0ee202ec073949d0b46093405b8ad915ae10341cd40bba1ba02ec80440cb812a007c01b80570193131c03f401f803e1acc05c8095002a2b3469f807507ca0edca83822301c647940648185067226648ef80df05ea47f4a9c81510196039e073827b108620c45d240cb8172007c69f95070d66025400a8acd00ea03240c282230672477c1db899901be0f9417a898908121fc43ad9243036e0fc407191e5040242cc06583e916ba2bcc561873b1685032e5ce8ac51692032c5bd43e986b62c9c1f48b2a82a3082437d98d481bf0cf4a5785ef0411032600f86b30172025400a8acd1a7e01d41f283f12a0e088c07191e504021b1406489130f820bd4082924329fa004406f81510b4632240f6918d01b6039c13d87bd075f109c868427b973a20b45d040c9812a262400f86b30172025400a8acd1a7e01d41f283f1076e541c11191e504021b1426d84972486098406f87010b46032419e41d99642560459641d58d9a04ac86e40e3a526038c2a18c7c82fb434485090dd0e5a051e5cf8b9d10722d9206dc0bb21b9007e1118015017209ec00f80db262a07640f083ed04524c2a06dc01f0172088c3599587012a2b34c9d80db2a0e547c0a34145888e1f1c2038d312435036e00f80b9002a088c13d80db03d2156411e8c8918422b6457396df15d1036e00f80b9002a088c13d8acd0d6603fc09c8144803f02e400a822304f6025400f817d03aa49fca83923d046e0bd403c80da82fb007c00a8223012a0804a83923d0fde08f46448abd15aa2ba4a9584db130a490c477876f15b90516ac3810f079a05142a280e2803f088ca8386cb012a02e4111801f2a0e2b3435995873276051ea1981472efa1dc411e817d2232435c696838b8e5a43ea19cc6b3021e05040cd81971312546469892750e0105f686184e51dd102ce0a080b2803f02e400a822304f61acc0f681e3021e541c8c68d310e0202e400a822304f61accac38095003e53f411b93cd02fa48d200fd93b05ea5be400f833c84f7123c2d1818518422b3c5718ae715b21a0439a8fe081830304404422596e22e445b640dfabaa037a111d5070fca1accac3809532762b3421f419199ea338c20c8d18828b31f413d40f78d66051411140db8d96025456686b32b0e64ec33c986f02ae15f43bd877132ae157c2538190819302549e080b91a7e244c8f28625243a1accac3825d002a549cbcd819706160ce4a7e87bf03ce481c16092430b8a03dc25a838b01b602ec21380c90f7a13bc49688eb044a1384755816b1dc9036eac580db0733300c5fb840d17e103de1cc80f701b2109c1d784bd1c12059c70e40f7871602ec21380c90f7a339c2118d088193032407b861908550e2e86890a121ba0e2c396974e8733108406c839d08c24afc1cc84bd08d6393a230c39d21f61a541cc40d981b24342210c79f1812301c60583e98cfa44621c5d0d12bd6428200fc1972f36053c2ba87bf0716007c33c4145828a57a21d0c847105e34821ced1010dfa44621cdd0d1214225ac3d340cb819616e21cccbbd0cfe300a1c2cbf517da2fcc2098bee83cb0794cbd81ec84f32c5c3b58b14849712cc29e84ae8433118413040e5a166437466880e4816704ac059412f8b9a174c5e4412d8f0e0e8208fcb7310422dda074c03d016a4dbc9ac40e5858a3b7a070c7952f25036e3de90a70e520e8200ac4370029030606084152bb103065a08421169902cea8a90d0802b02cc35980b9012a64ec060801501c20e7406d80e481cf2d945b3882916d50396087958730de1014203844681c302e400a86b3021e34fc1da8095016600f4aef823b003a039411480e701c207ac2a485350959039e09680ee81cb025401e80b9002a34fc11d801d2bbe0304059993b01ce03bc072855b2a89039e359810f2b0e039c3808457023e61ba073c6b31016204409740e581720054359810f1a7e08f404a993b0182561c01e823b003a0414073870108a2115cc3797710f0a1f9407240e7901650f422a881301cb43ec3058b9b25c20394bc598de802b025405c80c101661accac3993b01ce03a41cd80db28520e7401e821930de00540fa859a847b1ab410ec24b0d161a045ca40e7817202cc074809501821accac3839b2852039c06d839d007a050c0a0936f002a262499d86e3067a34a43dd94ae81830efc06041cf9a620cf4380412f9fd21b6a074c0b302e203a2095d81b14a6104c2128b4081e321b440193b481d3025401e810501661accac380b9016a4dbc06080e9133203c4a1c80ee820b07d417a823c81e302d401e936f32760cf4a57943d07d2) (ReplayFast.packedGroup 6 0x38c0ef81db029d02ee1dd97a1002a60249f6937503b6038c6f684dd1bc902e6371862f003e005405c91e508f6041a05cc015003e02ccc0480bb153e5d3406f90b32142032c0648273017102ee00f848108f650a4371862f002a02ccc0483752a86092c071812c816748a460687430c6a1b8c17d80b3153e479432f95df0455007e00f878f0f221b3405d401f803e02de01b949c816702dc94084c70e8645ecb23401f803e0bec06c8221016605f40a3911922021ef40788b9e8167005417d8d3f103608043629293049e018412580b281b3007c17d801505ea0d0406c8145028e08f4859914922da3d8c38c83131679051617d8201002a1b1491495df028a02cc40d8815076a1d043d840b3a45203ec914839d0042156c0f580b303d903ee07480fa828b14fc2aa84ac81d30a541c5814481b3007c17d801505ea0d0436a862f045e03640be8147025642ccc9681030786197c074410383f6120a074c1bb2231036600f822f0c6a0bec10080150d8a1ec41fa83b9076a206c074812d020602ccc7681ed19120ebc2aa87bd00422e7c07880d8820706dc0f5854b0aaa093401080d90faa03c410b8103214d03c65b284251691007e00a86e30c5e007c05b917b098e591a05bc0370451007e14186e30c6a005405b80f125023324138814723fa007a078c6e3050602dc31a862f002a04b40a380f108b61ec410d83b719150a0e37186350c5e00541bd82832502041c1e2812d0d9a485c1bb422b8966150c25740cb83be032a111c14704130c9c0279100839f1b8c00a96450c6a12a426981cf16ea2dc41118b5b181a602410483f73172013c8a34223907a088a10dc0df21661b340a287b101f60edc29f855528e1041e10d828322f6638c11581071d6d0cf62f697f88477148c11d40e3867a038c5ce882b17410cf65c78b8b10522e2219cc7132fc50ac60b882b0833b0b0c0ce429590760e8207ec3bf01f908ce1b7841a844b13146b7419d8e2631e209ec7171b2104ce38b8c8e81fb0f2407e4095879604ca00ac095002a584c3fa4133878e0cf420040dd86a62cd203ac847105e2daa01fcae90cfa2b8a00ac03f002a0fa41ab80750fd243ac048c4dd21d101d604a91e9002a00fc1f48357026602442ae80dd012a0a5409e87ef0d660674269807521dd04ce048855d0265073e25484d3164504ce01f801507d20d5c0488295012a04cc8cc87e30bba1acc36e82f5039d04ce01f801507d20d5c04887e3052a177435992e481230a5401f801507d20254048813d02660f9c112419d8d66561c9fd848e80eb01d4638413d8d660bec19695870465024614a803f002a0fa41ab8095026604f41128339033a00dc048419d8d664b94407923e827b0a5401f801507d2025435982fb13f2561c1128037050a067409e91d30dfe57dc11a4225826600fc00a83e906ae0a543f780950952134c87782250d6618bc31a83f282670a541ad813306730fac35989f9091504ce19c8095007e00541f48357052a0d6c09980370fde2a7c8778c870a3219843a79234867300fc00a83e906ae0a541f2840682671fbc1f484a909a62dcc1b58b6d067204cc1f586251a7e462c5b7866b2b150ce6342833886d7134c87783f706d6488a1adc295012a1acc17d835b050a06741cd823713f2474a1cdc095050a00dc17d8295007e00541f4835707ca54648e982352bee1c0c6d7813c86b7025417d8295007e00541f483570d66134c877839b06b627e41b7987087370a5401f801507d20d5c1f2951907360dac1b787028737005401f83e906ae0a5425487ef073510c63a1874f0fe10246a2986b30d960242215c3bb07960a7a1adc237245231c214ac09523d20a5404a9199007e0054193823f214a0d6c2358b64884700dc91492612bbe0fd403d4295807e00541f480950d6618bc31a83f30529108690f84570e05101e3598406852b00543598295007e00541f483570d661084a8c80e721e9037635985a701ba4b92210d261076a101ea8c92e487ef2dc45b9867116dd0fa69cc8dd687cf4ff4247423b8346530a0f9c3a51ff903e62f794c08123577c33c823b01f207cc04843e58786115422887768737134c91190ee86af0d5c35980950db6169c2b5857a871725ac23581911a32487c4128d1a86b71ca4396912286af02548f487dc869b0d5c1a683f6825f0c9c097823f214a11ac1c587d516d22e3424781df03b62bac158835a87171d74890435b847e0ebc2708f0b02d63ac21acd2290ab21554a1d4357997a329c4138cba869b0d3424e419188d606421a7c7910f8a1d6428084ff0ac10d2e27290ea86731ff4891402196ea2d145bb8b5b0f6a209c01043279e1e449211fd4df21a104be0978774823f047c5ba420996ea2dcc5b88835224a44dc39590b2827b025417d832702790616606818481e348a46068630802b025400a961306722b349c086b30ca2494c6e395870c664f64c9d951904123044429982f01e20a2c11f852f1d6d0ce600a86b32d9e025214bc56b0ad2588436d427ba46e44020e7c9f9039d093657e8b4b15921cec5be4015a67a0052114c057098e484a111c35b2165085e394838a828f051c10b883d10862e8a10bcb67106a2da20ecc84710822d9a0c2d26506f505469149281046d05160a285c90ba642ea06fc0df2391051686085cd217103dec9691c90696)))) (q (q (ReplayFast.packedGroup 6 0xd243eb801f00c6039205dc04307bd018e40f8eff1e0a35a42e687150ff603640788293017603dc094817f12624c649b9837b03c6095422e806281ef3bbc757839119e60e9c1cf96c50fd60f8c36640f19dfe3c143fd87151dde3a8c40f8e0900860f7c76c82f117aa2e8206cceff1e0a1fec40f80d901d317ec69d40e5819a207c1a487d7003e3b3a071d4070621033627090d1103e0d243eb801f207e3d3417180cd1322207c1a487d7003e13847a6801521a240fc17190f921fe1fec7318b3f20ee0bc45ea8b2e819b43e400a90ff0ff640fc40f80d9028a333c06682f120ed0366ccf8815249a650a066c31727c6032647086f281776024b6a937281674eb4b6a999280eb1c54baa406385e20d1a010cc6b187a325a00fd1e9002a008403a8037003e262417a91fd08ae666c1a292d928a60edc02a8781043e02d41d1401f84f601d401b8021002a007c92680d9016604a405d87e30fd605fc28880630eb258840fb8e7f0f3216348fc8d4d03c9018e03180e6817701d4059801f01b2005492680f100f202ec91a87bf02a502ee0948037319102ce00f807501b200dc00a924d01761fac05980c9051a1aa4a71966b01d21b5c2f393bf01ca07dcc1240c98166007c05d807501b2008400a924d01e248f403c8579036e0054071858d0b22061406f8b9d16922e4c5bd827f0ebe0f54066816e8167007c05d87eb00ea036401080150682493431986d90c5e02cc06f86890cbe039c91e8b2917422cf45a48b9916aa1bb4152841520e502ee03a801f01ee0324144828d01b200dc0108015026e527406f80f100f248f408f827f0175047e0ef9255091649c41e2991481931b2c06440f78fa2007a078c01f00ea036400a924d01cd036606c80f1051a66e2078d21d0845036601b86330db24994930922901b103a634486dd0d6a1992072cd1131224c4442288331aa1037e074814480eb008400a801f00ea262417a91fd0f82115c1a283c907960edcb9185031702176a03ac01f025a01d48fd807928a101d60108015068201d48599101223e1c6459e830f09c23b7a03ac0df0c66007c096802101ca01d491e806300f21b5c00a80f1023e02ec09784830b1609fa078c371277d01d607280df0c66199c00f812d004200541a0924d04021b1407380f102fa434423585fb16ca01d45af40f1802a007c926802101ce1e3c36b8633025a047c1b885b681cb037c319801f025a1f8c0108015249a1b7435a80e5247a01e411b828b01e10396073878f0bf64964a7d40df803e04b401080150682493406f86d901ca42cc88090dd26ca03dc91e807902ea09fa07bc0dd334e34fc4898d2c81cb005492680e50fde17ec07140e581ce487491486790189037e07b90b301ca037c5948b1b23ca0d5459040f78fd603dc0a880e7247a479411b40f78fc6005405980f70fde2a7c03191e52756076c06f831d215903de073921d245203dc06090a082fb1dc439680dd17262e8459e99a704b22d245cc876d048e0c9208ec633044d008617d801f004218cc143991129c604b473f94e1247a05fc01e811d0a21008617d801f002a04b43f187eb02fa07740a886dd0d6a073c240847b0dd60e7488c81951baa45ec1fb84d3285200820e7c2fb0dba1ad4b9187eb02a21f8c00a96232232073c6ea917b1cfe19cc26992590a4a008400b950e83bb007c09686d30485076eb10862f09a617ec92c93bb0a4a07742af417d803e04b417d8015249a05f40fa91fd2e46140c0f080e7090208cc9f680e303b64af20f0d21d24524b620bec01f02fa1fbc03c812d002a493407181db30a905f600f82fb002a49340be80e6839f0dcc11b93cd31a6669401e982281671f8c0598912832b08dc643877d31d5054e07181df03b6054a0c2cae915ce20a4576417da43a635c9304145a1f61c3c87f402181c25ddc259401f8042007a097c72d0e2e43fa00fc01f2c060bfc096c25f2695047e8538107809e429206ed92d020e3db406e410796ca0d4459e40fbaa8e3062078c48b08a66152065c4d9052d02de35c82f50dbd02ce1e38738803f007c010c5fb2ea1007e8f4801f004202cc05b8a9f002a5d348fe80ca81b34bec09a40cb825e0054c04804f0412434407180cb15fe076c1588426816f2a7c00a974d23fa0fbc914848b089e04bc05d804f214e43ec05b87130e52453205bcb55173e10645a440b3802a0084c04801f05f61b8c31a8c0d0412005417d86e32c8a02cc1428279037602da059c4a909a6047a010d1e9003e02cc11182fb05ea036401040e98e5a1ef438a90cc819300dcaef988e804304bc914801506820804362804f019243ec22d8021041203ec1ac855505420acc59b40218952134c01040d9a4520bd436a86350f620ed408180c9825602ee868804f047d02ce00f80b3044502e6284999a816f0ffc87740b38dc618d43d88139030a005437186350f620ed440d83b724ca48a40e78345006e08d400c80810aaa0824074834d032a428200fd1e9016e005400f80b301720b0417a82fb23ca032405d823c8193602423180c9216645248b68f63213a3a6c38c80430685032607180cb15fe076c1588c888177007c00a9809016602e417d91e5045e08c454f93ab025a038c13c80cb15fe07840dd98c9191102e600a801f016602e43a480e1002e003c00c80bb197e47f420e8dd53012) (q (ReplayFast.packedGroup 6 0x16f2114c17b1fde59ec0bd90d123c20c0c7cd815d17d1089e2b68db725e616f204ac4df043e566c11191012a9a18046d981810ada5d44113871f1d4243ec20f955d012a0044181808e844f15b486882df0c0253ec28297511cc63d340218181044e41dc0b4955d061a60ec8b9834323c2061c05691c3112e10342088f9b000a1cba113d0d105be398c7a68181012e40fc1328c35083e43fa0c2c1850da1088e10f96312b35088610f93492b3507de32886bf03ed079e26287ab0d5e61b4c5a864f2f7505a63f0860130aa05a403c855303cd05a620e8168812b02548c7844a843f5974b17861c843705f4a998f56842f1afc19b92e2841321b422a8862840b013c77c41e38e3e078a0fdc04304ca1ecc57041f7b2ae13ca0f6c3b706890796a3f876482df0174af29919326a14d429d860f02de0c220f1c61f2b7907860ae8baa83bf47040f888050c520ab20eec6a72b1e1ac20edc7a12a564d441f08002839f1324cb140cd819a443a0d0d829030b233c106417d806613244cb416f89b614d443187c3069e120a066c4df21f1031e06390f901ca0334063801f103e05f40c290d5091e1cd40d0871502f6542c8f0940b18060bdc0ae8f8d1f0a05bc7bc41a182fa033440f801f0e6a123c06380150726432a0c2c0c70235033606683dd01c905f6063801f1fe5039606390f9018e0392066c0c7023643e2063c0cd02fa031c00a90a708e243fc38b881f028b1fecc0540ff8a3a190425840cd819a0f740be80c7103e007c066801521fe1fec868818501fe051408fc0f7174103fe6db801521fe64ac08f80af01fe43a20c2c0c702fa207c2e8801521fe1fec07b8b8e823f3bec0b08f4d0f5e05fc45d8e63111a5bdc81f82e30c9103360be80c721a2007c40f860b0ba2005487f90f7023e1fec0b2812d2abe0bf40668e6302fe3d340c491d120ee0b2c81f417f831a5c84a178658823f174440f90a721fe1c5c23887fb023d05f6063801f1fdd03fe02e84c5095a14ac29f85250a823ee461340cd97aa32f2063c0c7019a0d2400f881f091e1cb499440cd818e1cb41a4801f103e005406687fb01ee123c9fa8d1a81ef667c40a87c50905033600f80151ff103264b985a8818f05f406484e1003e207c00a80f70ff6031c7718fdb019a123c39a8d1b275a572cbe040c7802a007c2e684e1019203dc3fd817d018e033405780ff28ea003c9af40ff8ff6173477c80d9067613bc32084b50dde57944b8851d0b01031e00a801f09c2032407b87fb02fa207c0c2955f05fa53c45ea80c701fe11b40bf8191830e599207fcf431cae3e4c0c68117189a2f0c6b59892818f0bf4a7887fb27320e946c58f6902f60fec94d9395185239fc3fb94e71ad6116490c81b519e603fc0638bc2830b1fec2e6881f1d463b040c68eef08da047c0bf98092b96310a0bfcc4d0602346a0bec0c909c2005438a80f68217045cbe240f79e0a0f7485840c9803e207c30580c9019b17345c440c9802a1c540ff40758df2055a00fc07521f201d400f954d01c9028e1d5938a80eb03dc06680a30e2e0d2403a87fb003e207c00a81752a9a065c48d984f08b630a4868846b0192346c139844f091633cc1f6810b1786031c759410b889e0d2454f90d1002a116c16e816702fe3e041028ef505ea64f464b8f7504ca387a064c349061e0324b6a8d1b153e0d24151830f0cde335a07bc07501ee007a051c075003e429c07b8db70bf6028a07bd0f709ca553477d40d98e2a17343fd961e80eb03640668715003e207c00a807510364eb4ccf9809249a5b545ea83b503421b6c8be804f2932064486740e9809e042a03ac0750199036606c80cd003e207c00a80e91c9e05f403a40e981d2036400f812729d62b02074c0d9003e09a408c40d9803e0364270954d1dc5036600a801f019a1fec2e6871501d21384100881f030a53ac06c8eef01ee4eb4ccf9809249a5b541bc86db2a4e1a8c77c84b919f103de10087fb123603da0c2c01517426024b6a837705fa04b2074c4e101d2007caa68ece81d313848f48ee323d2033438a85cd0ff6207c00a82fb025a2f54074417f97aa333a0bec81b2daa0cc2066c01521fe007c00a84e12a9a3c1200fc0cd003e43e20b7c1f10279032666b980919a9018e0649696803f05bc03187170ff6033440f992b1e9a007c189903f0de625dc86888ed1a55018e0668063214d05be066812f802a43fa066c063103e00549cc801f019a04bc0b7934921aa44448558f510e2a410c73382d704ca5a220b7c12f023505461a08b3c825f033440f9399003e005409787150ff605440b7817d0b9a207c0bf8f4282fb4d242e687150ff60654189818502fa395a0cac313008659620c2c715103e40dc0bfc46b0bf6047a0b7c0631e7e018c40f9399003e0334850812f0e2a40b40a9868720c10546097881f2732007c0a8876706261c542f0816f02fb34acc7088e482df13748694153862e1e24239415180c60462097c0cd103e4e6400f8063002a04a47ab8015216241243969349030217349cc8dd11cda010c13286a1056e12f484091172ef61b3a094c01503fd03c63e0923e819b0334072c4e11dfd033600a8333019a039427080f11d45047e69d98091a1d03c6189871509c24d544bb88ed060d03960318a0a819b207c9cc801f3215018e5e280cd1df6033400a812d103e) (ReplayFast.packedGroup 6 0x12f40ef8fa300525d147fb811731d24a34ca99245030e443c49592c3038644720efc183272a411cc0a82b881770b3c0ef40a38136028c0c484dd10de137c883947500723e7417e91d1031241e4aa68ff1022e3e74820828121a5028e04d84dd09d264ac0518269046213a402790f309be43c405d94eb1f320e940f384b509521a94b7f90f5207a176438a80c7219e178c3b482ba83cf53ac1d2811700524a2cb0e9953251a0c2c0c3817b0601028e04d84dd09d264ac26f80a30176079c7ab911b1f4a010ca7580291ff2089408b928d097a445c69391110b9e0d0c86d41e781765d140bd8359272a079c7aa8f271e5a0bf494d81170fee35acc49835683cf05ec9ca811506b215b4274804306b60dac08b836f1132226c92288bf128a63a403484bd04ba0dc40c685cf039605741b990d702f64e541ac856d03ce603418341e783ce44721b9c5cf2ab50dc6887980d018e444a1b7c043240a0274b9093a5030e0c2c180910e86d73e8c7cf980d2e4206342e78fa711361fecb1a435b82f615b42748ff7301a031c7fd40a389be13a47a7910700860bf45e28ff12d163e7401481170146440c3f99431054b057486940a3a212651435c9079062e4e94b0e889d113612d425e8975117e4df44b291050c82003c15286f1011e061c27680a286b305ec2b683fb0a4e178cca295492556522ca444357a9d63cb42b6817b1e663c9c7a1843d03c10d5601d969a817700e40c18d052e5a4e5486c911b1eaa41fc05d904686a70bf4b334115805600a47b9409b89c2026a051c1590395026e274809b002a045204dc4dd09d264ac04d84e10145052e0a5835c86a3159c3b4883f037e197424193f703660e3c40b40e580ba1504296980f2bc9028e2748efd1ad23c140518ec1015e566c77c8f0301ca3c0425e871106a23bfc2e784ef125203644638f070fd20c9476c87630e6e186c76787b91ddd0d466b485670cba120c35a85e30a4e4964a66893281cb13a478280a32b363c0c0578ef91ad20d440728f0702df131439887630a2605ba1a8c4e9015e5c7c77c40a38146045200fc01f1e0d026e26e84e93256138404d4225830e063441f9110837f178cb3640eb830e20fa04dcefd1d4635a47828043044a3b040df8f01097a1c443268eff0ace026c26f81c31e063c1ca66876901d5026e021892712564654922809b28221b220dfc04f1df2010c27484df1e060d4476c84c531e25bfc0df8ece844b013c77c8ea300863c146b484e9022a17ec1128f01097a1c441458eaf00520d4c76782950e6e02747839195124e11f4a678efe86a73c1438884bd009e3be4021826b239a32bc43f9245030e4654495883f013a4e942778eff06163b642e682f133263c1c9d68b52851717ec1e942259ad253dc112828a86a313ec17886b901ca4fa4783434f8e220d3a071c11701c50d3eaf7893a869b066cc2a40cd8f2a03321a3c56d0b2255721a1c15d28610cde22b8102866334fca07432b862e4d52193d8d30bb50c9635c84748207102c3e48102863b15cc26a43119a9e495a07cc573180a50f407c4309864263f400c80aa860f13a406390dc830b0e440c2405fa702017a180c2fd011e4a6c00992b5279241ea15bcf5528163cca158c2cf28f9017e02f84c509550a9e0cd95592569017e328948700be26b400b832b0842494c38184d929f10a061658280854b5204293857332f2005c2e182a702ad0a5e178999283a33d540e89114852b0c2c18b84b6850f0a1c60c8bdd32210a2e0638f06823b1eac08e4289903e05a213fc1650b9609fa141c70d0e3909fe0c692db2d5509d630f858284e73cf41878f6084e30054782422b882654d2110c313009a4ab20d0c2df0722099c30f81a0825f04bc110822b2926007a097c12f020e04bc853424785ba00b40b391da825f091c097804f26925692097c22b0442007c9fe8f4d0456088412390d108d64d24097871721d20c4c8de889d11d60d9416e8efa84b30c4c1869088848f65340964221848e09cc110424d809e43c2125c2b302a10886110959f048f0934ace422b8456096412599b7009e43d2115c25904e2005411593fd0d0e0d041259399269209d41238119056608cc59e4279861a0c4c84a427584b24d24074824a84e74d24b17427184b24d24b17824a84b308aca498258848f015c07085f5048d0966125804f04b23be2134c04f1e950966270824bb29a092a127c0332ca64cd4b35424da692649a123c4c917f6091cb23424bab3a08ac09691010fd217a4ba842478a6214b43278655090a0e243d6423f88520d92118c04f21d508aeca6823102d208ac783423189c208c2119c7190e56445a118c169220208ae131812c845313841024227841262520fdd3b109fa0df20b4c09502d242ba0ccc0332d2505a604a84df214d03363c984b0812b033410f8095223a57c487e8ddf02d243f4af88dcb03321c64113911a83333fdc2e7817b0bf2478413a8c1282d3013c878911d0c02372c2b697512b9e05a438c911b07f64baa0b4d3491cd655347aa80430c025d443f0873d0ada060486c8dcb03f641fc0b482c5061a0d0c1fd8187033252f423192eb103a09bcc2b911483f74d247358181012e107c82381fb2235025626f8094821711a408542278ada08aa04ac21f2b36025488090d105be36dc2b6822704523a84115c4830d76))) (q (ReplayFast.packedGroup 6 0x195432080e104964e64274812f2abe0a4c042847b034a0de41bd830b063e117c160985b0522067c6608380850313a412580151d9e3b646608f0480f30a0403c83fc850301e412584fb09d2092c00a805f1ff23f247608ff51f9e557c05f8fda80f3017c12584e9025e557c096824b09f601e2139c2730749067e274824b002a067a139c05f049613a40978269aabe081212bd89d042d092e26f824b2b3d094625787a30959092e26e84df00be58c488342178ada085a07fc6ef01fe16ba0c2c2e5030908c602f8ec102fa0e92114c04f21dd085e0bd859883ef013c86741eda1e601347ab41d18a265fda0d8cf332b6e3d0a0aac285006e5944176945b25b10546239972907b503962e7805f2d560634189889d113625d44a286f1310a16aa05fc267017d02c631c94012755023612e867880bf137c02f406384ca0f3a02fc04f00c63984031804f21e2013c03184e9002a43cc058808d00c6017c02780e523d240f2072c719009e0e1c40390748163018c114408d81d2018e0728e6b011a03949cc80b102aa47a402f84e9002a39b470b8e3502a2399c0318e6904ce06c405f8e408363017c71a80631cd2099c1a4829b05461ae417b87d90dba387471a805f1cae4fc41ca406380be13a400a8e6d0e320c4c6ab81b11c820b0c03194350ff6063473782171c5106c602f84e9002a39b438c83130d720bdc9f48e6f1cae5a6c0bd82d708d600443fb81872d51054602f84e9002a39b438c8e1706260d2427d8150811b03940468e6a817f07c416198e6811b05540729399016247a427480151cda017c1188e41061e023473387191c6a5a5c1618c6500c6237c8ea86410ff21fec49688e5323239bc25a87e900be13a400a8e6d0e320d9427784630b8a21a2058c0e50161023626e8e65017e13a400a8e6d00be137473284fb1c820c3caff8e29069238d40469697058639bc8ea88e508c905560728ac0828b09bc19e413f84e60c4c186909a81cb04fc07291e900761374a3d910681cb567c274805f069203940a2801506661c6412540e5828a567c2748015066609a40aa84e9002a017c1a480e503ee074427081b11e023b0477f826f0b9e549cc19833106762c320e8c4e9097a562a0d8c05f061e1384780826f036224b447582bf06c506c627484ef036204b42e286f48363138427786931dfd055627480150362017a09fc14500be05540f6907f208e3d5418682c304ca010cb8294bb2d0251f40e884630e5a04fc88d851f223907b60f684e9002a412402f87190692092a10bc1811ae107b602f81ed069213a400a82b31eae4204021938483db017c1328719070e3ce4313968882ab051402f93990692094414d81ed042e017c2748015046605541409023208a4124821954d1f92173c12b892d11d65fec81b428180be13a400a834905360a043cd91168503017c274801504660d2414d83870f3641f20aac05f09d20054bce815506a217820aac4e9002a5e740aa835103fd0556274801504665e741c3835102a907b602f834904a20a6c82f814503da3c0c8148305222a1cac62a41ed80be13a400a990b046607b2072c05f09d200541a480e484a3051402f849b069213a433382691b8a372483f904705860994b8f813f04a202541c3911b0ca2589c25a879d0d4211bc2338047008a23fc4b1864b173109a602f834909d20054c198ca883ef138476c41ed89c23b641c38f04828b0a0496781ed00be051488a834905361e6a0a2c14503da3d5402f834909d209a409f910f012a207c0fb82bb223509a614081ed1a4e58ba0a2c281259e017c1a48145053607b410bc79b222905160f6805f21b202641a484e9042e446c38c971f221e025440f846b028907b6140830704d102e605c850903da4fb219ec029187109a68f4880704d10aee3fd819484d3017c27480150bc2099415d84dd1e9e442413490d2860f08c414043019fca0b5c7e442bb89d200541a481bc85730d2482f829b16250a06acf81df0f0d09a616b9688842f085c7aa4251869213a488785cd01290936235969483631c64199413f869213a4396809480c3123c3e6401985ee1ae400c8061057a5034b87408d802a0232072d833072d02363f4979d09ae52e4a6686b5011a1b8c07299a0811b0174bce808d2a4e2664b9a8fb9036204fc1db82508463164c4cc4225835a26620f4c2ef2b99079e3f48324831719740d68573180a02a41ae945883071fa49d185f90dbe5e8460f85950c22062a0b7c56d02f651ec20185988277057432c40d983024a24caf877b0bd2159c26b92ab0c1a0cf4974405f81b2017c72740d980be13a406c80150b1d036602f81e701b2137c42d40d980be041c02f902d03d242c426e90a903ce368c274992b09be42bc06c87150e2242cc0b790ac81b313a4c958da306a242ac858954d1fb6173c11290ad097a0d3c277811701b23e24859818302750896274992b1b460d4426295e50a4a15043b180c7216507a60f3805f09ba42a426f90af03d247a481641e989be3cfc02190b103d2201c85741e9a0c20f7c85041e780be282a0efc56d06b9066e2b397750a362d3a04dc17b2729017e02f809b09ba5d7473240a3859650d204dc05f158101e60ba85e9033654fc944807903d1017e27480a3002a017c26f824c80bf13a4051801501361374c95961109be3d54883805f222a) (q (ReplayFast.packedGroup 6 0x60008240829b00040a64315800213aa188c0012f550c1e00090d0860b000478a42ed8002402a175c0011bc50afe0008ec48577000478b42b78002363a14ac0010bbd0a460009144850300048a04273800242fa138c001200909a60008e7c84af000487e4251800243e2127c0011e99092e0008f9a846700046db423180023ec2116c0011f6508a60008eb2843700047da421180023daa107c00121fd0816000914283ff000474041f7800240320efc0012179073e00090068397000472241c3800241920dec001211506960008fd2833f0004846417d80023a0a0a4c0011ca104d6000903e825300047e5411b8002409a08cc0011eb5041e8f7807881ff000473140fb86f60c441bb40e9800243da072c0011fdd038600090a68193000487d40b9800241da051c03723fa07d417a80b8810b0c4c815407980023bea02fc6912081013e0009100809743a4000c4e1009e01e4025800109d2092c00a805f1e0a086c879407989c2017c03c80c90146012c0be8084819303a4051c05f2c6201e6274812d09d2017c07d8349025e1c6402584d10002092c9cc80151d4608c46b48761009e3bfc77c85cf17f6646428e85250c8215043b18f070ff60322025c4e100960004274824b002a017c7ab8f05009e0664879404b89c2092c02f80a301c2013c03c804b0f0d038602f80a3024e012c08c40a3810a012e125805f01f60384027804b00f301e461d8199045240f405f9074809703ec07280e101fe013c38c805f1df2131cc8c864101463b64bdc897711da012a07fc05f074a066476040e181f6000412586c51ea63a8c0708f39017e05ec15b40fb80be03ec0938ee30332041a07dc0010496017c79f955f1d450396000805f09d204bc9a483228147077c125408580021d9a025c71904963bbc0ef97fb1db10006270824b00020214a05804b02f604a2042c4e904960054782804b89c2012a03cd1e90495012e125800123d2017c000804b039e0812025c04b09c20212025c0790096017c85682290e32524c26380e52219021603c804b0e2203fc04284dd00f2012c027805f21d642a4a4984c701ca440a042c24b00020bfc02f80372d3501e6270824b0002017caaf8285006e081403c84c901f501e602f824b2abe012c10280571ad2000414a8285036e4e6403c9493098e5d0477f942d0b9e0634088809f113a226c4ba88bf03964d542d187371e0d012e270804a80cf47f47e7404b89ba13a402f804b025e000412591e91d81012e125800100be019c02b93612abe3b0477e9737026a012a033c24b04d2017a025c24b00020bec02f8285006e05549f6801d018900062708000803f35ac9424001809613a412580151e0a012c274824b002a07fc00f84e9049600540258001010a42c4119850b009e43cc0db8066810b138402f824b2abe012c2748270809713a402580850002092c00a81bc810b012c125805f09d20212025c4e10096046c0008719003e40b485580a31dc5012e02f824b2abe012a08dc4e10236092c00087190e2a017caaf837f216504de3f482168237000438c8ee30097046c00087150e22007c780804b1e0d046e00087190496017c816955f1d9d0006000811b025313a4094824a8003138400f80010236052409b809909d2092c00a8f05209244440c690db08d20b5cb5488070565052608d804f049613a400a805f292643ca09bc24b09d20054858411b826e000400f805f023203a4a4984c701ca046a09bc4e10002007c125805f026e052418980ff033e069426380e521aa5a7447391c12a1611cc3a241a5809e43b40fb818d08d20b5cb54419f80be013ca4985e3260e07dc7cc846905ae5a741c8815d11ce242c12b40ff80be0814a4984c701fd052602793991dc642941ac90ab014742840c680e10146418209bc001003e013c9cc805f1d9e40f48168359098e039482140ff9dc6039477f4001800213a412580150e96017a000c4e10496007c02f955f1d9e000410284c900ae13a43c3804b1e0e031c27d84af1db2190418b991f0501012e02f824b2abe081426480571ad24e6412881e71dfe3b640c6991f2869000602f824b2abe04dc78385d91e02081402b8d631ace0d243629493098e3bfc0c687fb01fe070c1b98943128e252c46389751242227c9aa86ef0096509c18c831b0cf619b433b8009000208441078849109a10b41e883b111c6506c17540ff925a249c4ba887101fd04de02f824b2abe0c5402f824b2abe08140f38ed9292604dc77f82c12ead04de12593990305007e270801e819b121ca69986b0291019e3d5805f0496557c02b84c9019a1fa42fc886d0412019c127401f803e04dc12584e9002a3fe400f813700be092c760955f0e323f6a09bc4e90496017c097955f132201e2042d55f025901e6274824b002a3c143888f00803f01e400f808507fa092c27480151ff23f247f980e11fca3f3c0a986471ff50386403824a810b01e4760801f8496017c274812f2abe04b4042805f026e131c9c380c509d2092c02f812f2abe079c00f408589d2017c125812f2abe04b4274824b00be04bcaaf8ef91322017c12584e9025e557c00a8f051e02127c321822d03be3b6203cc27300f202141fe827300f2021402f8057099212bc320824b09f613a4125801500be3fe47e48ec11f9e557c6328fda810b017c02b84c9095e) (ReplayFast.packedGroup 6 0x3e4a180c0153196582c2258fa11f32502c137811523ad0a2606c806f0d66561c19382890446120c1d08fdb1b12010c03285750aee113c7e482650c263f3c17b86cf073a4fc47f28301053631421d0c0d900de088c35980150906561c1d0861708fe36f408b80290086113c82182650c2601a483d90d511021b3c1c882d7118e2d5a1d0c029220611f4cb684b52ce10366037857d00de0054b70806f002a0e8406c84cd097e39821d0c32700de0054359804d01b212d426690a31cce38a473287f9284e06341b1c5cb2c6d0c9e34c806e84ef0bec1fb4223802a1acc27a82fd23a2132c25f989b0dc247120f1c5c5096a0f120d4c5eb077103661da806e813717dc1dc406f80de095c7d182232dc23fdc04d910f2a9e11dc25a90f131d2036443f409b8052095c30b996d08de441a037c09b00de65cc125409b89ce026a06cc4652a9e1364193409b813601bc0d4975301b201ba0dac4bb0b4106a603783a101350686cdd98e8813701bc04d997300de104cc9582330d39026e03782231d8236c403c85672c16583477c84b508ca21fcc74406f80de026cabe40bb89262b4a04dc06f1b3a360c6c2847b049501be03796e12b3602ec064806f0446010c032809b01c21164137843d017206a40748307087a02e416f81a104ee5a020d4c0e10192060404b81350536124c0f1409b80de5d14209406f89ce088c05d809b0052010c03781a91b7a36fc77f90ab1fe6443408b826f0e3e01a443f8885117e11ec881815f2f0e444c30196712c1212d4876836308a506a611180bb00de026c24581b5090200a40d49670836b088c05d809b0bee00a40328099036a090c22282170d761e4c3c78d8b1b8610ac9248c6732d9122e0148ec1051211bccb6406f813600a4021848b1dfe3fcc88684f523a230ac08b84b5208601bc83d448b813600a4c5084f5035312d4cb692ee813700a4021825101ca032408b97210c2e2264074924500d209ac137813501c2139c04d8078817702ec12598cb1b3902ee05d98732b36104c2fd992b04661112031c0e1113a23ac031889d11d60c3423a830680c702e404b8307026a06a40314485a2065c847f840bb844622c405d448189c611f223fcfdb0c2e42aa23ed0a922063fc4233910a85133bfc76086171df902ee021825101ca5c8430b889701d20a2405d959a85130944070828908ce013a05dc17b27124e5405c80bb026911ee2fb844488f33f8c30b90c888ef17acb04447585be2bda237c4b52c19119e08b818d2e4250bcc244223844639ac3a698a101fd1116222824288cb17acab68461896a553a193c4b527cd088ec7b822284ef35b409a42238446095a0f2d6af1d5105c60c697d081e3138c73540cd816a05c417d803d07ee03340f2962d01e209dc19343c38d660f0c218997d236a546222ec6cd2215036656f80d908251166391816888ab032430f813486c70b241b14149825e0522167c12f04d101be30f826b059e01ba229cc2d20f50d8e1868362889f0bfc1fb436386c623944749195248a6594ac1444b8d66120c2c483b887830f0436d43c38d665b0c37086da87834b9440c83cb078648820dac3c1077a06d4bbc44478ada0d7424184792a05043e35984830aee15f405a8cfb02ee111c08742e9a32a21c43cb410faf6e043c1744441831a525c45c9628887b0b24b41442d88d23e4a214c4b52c0d109e2348306884b0c3459a43838706055a211c14d2d711086b878d172d6d0dde59083771635107eb1880fe863b05dc05a8cfb0639107601790408837441c9c890d28833138c7fb441389c603a2206d30d060d102e3199796880f588473f44038c661102200d15726ae44aa1ffc0872b350ff606b90f487f70c1c18895d0864f0dd41bd8451064d0fde2ba85772c4253f21fac89f013d015626184cf00a90cae38b832a87e75a5c05c40f193125e5c07880b687df0b74c9f43e986160c5c1f3d1fd01710f9616f8c90812b452c04a43e18d72125a1efd55f07b7138c12b42b980ca0ae21d8c2e30761035e40f80d6872756d41c943d59a5e4e2a144c0150511068638f81a0875f11ac1d743d1a64218520e8c5f903a102561a48094879f167c06343cb89b2655a0fcc1f9280108ee2b7823a81fb0edc07e43c98aea58021e3cc2500290f162788014877313dc00a43b589ea00521d8c02d0d1d035e37280d6875f05ac34d41e582e207921d2c30b062e02e41d1d1fd2b550e86ba98078819b182406640b18d725e5c17880b0873b49ac36e439b9cd621543838d36872f13942739106872b414c384905687271ae4178970f28024e7a1c7c0c7009d0e2e09780fe8713031c8f64387825e328a1c0d05f18710dfe01795d286fb139c7fb437988d20b5c1af41e182f60c1c1b881e086ef5d34228885c86e700ac021826527ad0dc61d3877d0f065f221b7cbb9176e104c5da436b8dca0aca1add30f29290d5e021889531d10d463fc81872d1d0d3e18991bd28d264021a1c2cb28e50cf6387810486771c1c167844c86675d2c4d54331acd249eca46432380764aa2149c5e5264a183476642459ff61c5c1898e291ff63f949bd93f5048a5a9a041cfc91c5233f47fb405589f200cc14991a9010601542ac86aa863f46e4239431b83e204f40be4315861614cc18a43198e1a0c4c02691bd2cb222643fc88fd2bae16ea120c71726a9))))) (q (q (q (ReplayFast.packedGroup 6 0x1904cde910a83c7028c0f3803d020e0a149bd889d12ea225c4468313006e078c2b68f9305ba1104c9f8f6902b24fe41208fa683c700dc0f1428589ce07d412ac4e7006e3e8a0fad9512d21008e8fe81f50a12008c12a8344820f00f408384e5024365448814107806e3e7a01ec09904be0a1416c8515257a340c0bc81071ad6048401e99132d7a618216cc03704950a1601b828b0495079e07f81e732a24a5a0f3c0371c39028e03684e501464424ca8849c814700dc7d2409f85c62cea033c31720cd00de033971d006d019e033809f0509019e04f849f05b23fd40f380a326ae12ec492889f237e0c2c1988621013e127c1be80671f910b6604f82d9093e4d6a16cd8cb006d079e04f81e7093e38a2142c49f03f301b47fc41e7806e027c24f98dd26b5028e04f849f1fd9027e01b806d03ce027c24080a331ba39b2051c06d090215b46e7804d02b600dc08b80a322221124a1884e70582174488d8183223d028e2fb84290341027e0f3804d006e027c05184cd2ce207e4272910b2c72440a0fcc0372d62027a051d8dd006d027e0f3804d0146355c6aa929703f2399c24b8285013e4802142c50d2c9107e66aa84492c72139c1608e6f030639aa051c1e7014607e4a3692c528da0a1405e82d9265e1394b90889709ce2234883828721a60dfc82042d9806e51b4aa78285806e00b425a996d09ca440cc4f910483f3079ca368037005a07e425a98e932da21fcc3a84cb221907e6b06803683cf01b40518037017a43cc27290eb0bee07e4730811703ce41d418b84e7167e12c4b0d90f1207a5c0487741f980da43cc26696b12ce20ff487641e789ca43ac03690f30146010c27390f109f6079c876963921e9028e051834b03f2028c14284e5215239941f791bc850b13940ad802d010e42a42739107237a4e4c0b8889720f244144469733172e022a0fcc4e500da028c884417186261c4c25c415582e250bca1340a3b14200da04fc76927ed02068b2909923fa416a01bc49f005a00dc24e808105b2027c651815b0116222c8ca91bd3249027e24f8ca3006e020416c849d074a127c016815b0116222c8ca80ff2926015a040c09f010204d204fc037093e328c0ad809f00964e4c05c409f82b6127401b83a5093e00b407f80b929260b1c8cb8056810300dc2738349074a01b405e809901fe028c12b405781ca5aac128403780da083c01b849f194500dead5992b093e00b405e80e1006e04d402b804b009a12b405c83fb0d720bc40ad8893111623344879195233a0c2c9e4829703de0fe418382e307225a34a52843880af00dc09a83a501fe08cc24f802d00ae131ca498251031a50dc05c82f10d7207e40aa8897013e509c185800927920a5c009828511262334202830728ba0b8c1c8946101010a1624f802d017a0fea0aac02d017a12da01bc307074a03fc142803707d208cc0ad802d02aa012c8ce8897111a242c272808b01d20b4439b80b9009e11b421a4155874a03fc0ad802d017a015c263949302aa094405c94b705a2465a25cd19d0c8651aa0aac15528590e961d284b91116465425ec49d26f6038225cc3a5093e03940708441060d12de44683fa874b12741d28135167e02e424f80e5022e00b405e84e704ae0bc41fd80431116223c8ca9245237e528c03443a5817a0e9406497a72b550e9624f80e5093a0e94258c117008600b48df961b113a22644ba924500d21a3433d86f0895b0c5c8dc93e2893f127c27296e1325608cc07485fb02ea53ec121850d0d6a522224fd6e12b551276036820e892b4df44b288d109ad122e03691088427415c826905104264112240c06d26050fbe44b888d07de434a23fc06d223511f6383821288f7198cbb0446f80da42c2232c4cb22b10fbe0b383ee843b087479281ba88a701b472f444f80da3a720ffc12f03fd112e8b2871722cd11161838fe52d5e395a220c2dd167510f609a804b04ca012410a442b807201e220ec8df32910f0e03991c112710e5e8f7812c849b1c5c12641c786be082c18581c686c706341b1972080df16cc8e7406d80de01b4174960b097e0ed41cb42e989ce06a600a8256820f45e40908d0280db01b40378107002a62841a5406d820e0054b708107002a06a4037842b020e005435982e9087a4a5c1e1841d076a12d4036826f25890f0e0378107002a10ac94b804d0d660ba41e19671096a4f9c445887f258a47342728ff121a6410459d952f05a241e221ec699020d10ae08398f7002910760378289b1421ea2083c06f020e628414443c5ad5e04ba180ce2909763fd2174c30105d10c9e04584e508390ba6037810731960a26b4884e700dd041ead5806f85125b84037810705130a2400a81a9051201bc04c82e9021e3b02174c28900de02640878327051200547718eff3142063477e85cb05d222e4b148eee864f0c9c144c289078a3c0c27183f7b1423bf21e2c06f00f2095c27183a1a3c203a21cec4cd02622f2a193c301002a0ee42fb801531365c741e1430191620052087c0392cce0bfc0874289ad1601ba06cc4bf088101be037857d01b1078e2728f9c81b301bc00a96e100de1acc14480d909ca090c7ce40d98512021c19385a326b60364037932f022e009c021996d03c650c2144c0d900de0a247cf8f691d5e5c840c682231132226c7c49245117e0c047ce85cb2c52) (q (ReplayFast.packedGroup 6 0xdcc1af811108c64de40fd93328243027405b8717062617243fd80a1003a0f1409096a5135622ac3794121805e065470340b7803a00bc77140a1803a00bc771809d02d600bc13f8eee81130c4c13f818d0e6a022486e40238d720bd405b86dd0fbe140c5c08022813b00bc782401d805e00740368f04803b007401e802f013a627c2f5954f2c1212d477c802f06623c0204ec02f1dfe00bc04e812100860284b9096411132226c28e88fd128a058c0f393571df1079e01e8603005e3c0426587ab1dde158c0b2811128dd0286021809d003a0c5c01e802f03ce028444c88fd1df24d5c76098731e01079e04e802f1df2061c00e8317007a00bc0b598730c0a590c780864326ae0aac4918f0712ea121c37b81eb0ff2156c435416b805e3b02090c03d005e04840c6816b2d5e3b020b5c02f1c11048601e802f0242468c7044121803a0c5c0f1974907ea252a04ec01d062e00f401784bf331a130cb21809d1bfe384c0c68120813b00f4cc6802f0086027444d89451d82058e017818d02d5007600e802f1db104a625d927c803b00f400e802f13023c04017803d003a66348d18e0b130204a435c8497064a5e5c3bc82f104060c2c0b184b503ce0634050889911fa59a477c41e7805e382c7068f0d2c9a4d5a0b1c03d2ce20072094c03d064a007409897970ef20bc435c802f234666346ff8ec313023b1c079830b040503ce0799356803b04c419282f10d725e5c3bc95b5005e058c0948297057a0c2c00e81fd03ce357c764843f30de1fec2e48ec3030e16b4b56959683cf06340f1812182425d220f1c02f1e0d05aeba48f06824304844a54129af2e0c943bc85790251058ebcb832502c600bc77f41638ef215e424c87f082635b8401e41298f821fc2066cbeb12de2f8201ec02f00f200f40668bc507b50476271811b826a47a412b41018bda0472066c10101ca033408d83df0079046e12580ff0c2e0942080c3db06a600f6b4580e102361b141838101026247a424e812904fe00f48214131893a0c4c08d86c502020c1c036809904020b5c072827f08d204c41bb839105ee0d0459a8733166104c601e82308237040418389d9093a138c20c827f007a0a02080c4e304ae0404021838a8203038424e91bb112e47041838173281604c40b181010235058e8e0849d08e602e2098c17328160384183806d01320bdc35c972b0026311468b8345076e0e7c125816b2bea04d2080c1010939048644f94b6823b1eac1eb40cd89c600f2048c11728ca194a01ec257007a0f8405c4057a3d2014a01ec053007a01b402b849d062e0334a49803302420bfc0708091112e239c04e91bd001207cc18382c508d25fec09e835f0e2643d412e811d21dd0246070809101ca4704026940b05fe00cc18b809900da0a8c1a08307058a11a48d794bb166a07bc12e823504721e04b5f84432471048607080cd292612740908897237a012a090d1c102035a5c09a40cd81fe127418b8053008602748f48897238204d4b4b80e080af01b410780532abe03fc02982fd2cce00f4072824b062e010c04e8899248a225c8e080530466557c17e815f2822045c014806904ba0334282964900ad03368e08073000603441e1800b055e10541834057896a64ac1838473026a0a1c25489650cba015a029c02f00f1010609c92a6807b5d4c017807902e60a9a01bc4bf26f900be01b802f32e600f201bc4e5178e0b64017803d0bc60f4a017c037005e097a01bd425006e092c017d8dd09ca122c01b802f09ca033426684c31f5237641ce813124f262bc82698870082014c14784ad09ce42141c9912a819b13940368037019a3e7432186670936468cc5782a122161c3c5cc40cd89ca441401780371a3e3e72051c2dd05a2070a02bd62125f900be017805731ba497c2f5932e805f028c01b812f0496038407284370626012c017919c814701b401b8fa509ca509488440898e2e5aa202bc089025e039404480370496028c044812f0b3e127402b802f912e22340178163284a03a2017c09900da127421b804b026200d49c980b9005e04d4cce80c92d660d3c25a8257270e008a017c02f2df9028e070808985125abc04480a309ca50947f840a3806e3da2044c59f007a139c044803700da3e94b55889b117e3e4c3d791a31f4d0226036808909ca6284884408986265aac44b888d2382022416382a909ca0014045816102010226272808909ca5aac44b888d006a01b404c80a3314241e48698161064e02d401140a389ca0b74c5090d281136374883403d89ce00f4051808903e9028e0448254813f3de47e086211f55022601e803709ca079c01380a30dca02247cf8f9d0bee582c7c98f99013e3da4b21987329f63e842a7821d2c65027e01b8d832e42058444b817f111a3e9c59d82c10305022601e8037011213940f181e701460264ca88121019a3fc424288971132226c44688fd117e027c86987af1676442c168998d2be60d2c20593572589027e01e995103ce121444b888d1fe2410404f90d2819b65446dc8dbb0dca1814c3980cd2c124414820862121d5078e7c499512151041e26c87208113028c0f3803d03c665449bd8897111a009c272808901160b74869408989ca028c0f3803d020e078cca8937b113a25d402180891922441426582410e2e59c4885424186265a04378935504ba) (ReplayFast.packedGroup 6 0x364059937b113a23ac0f5913708e21c5cca584970d72006c87041eb807a11dc0d7c0a1007200f4b8e912e814300f405081af331a00e487641af814201bc06c8713062602cc01c81af26f609bc44e88eb06ce11c488941af8142068403780d9062602cc01c806d007a007404c971d036e39cc8998c3b08e2123c0d740a1807a5ac405081eb016e39620f5c1eb00de0364389831301664dec137889d11d61a0c1b341eb814200f4cc690ce814300f4b5880d900de0284472919526f607accc68e6083d702cc06c806f062601b404c81eb036e123c23481af86822cd2050c0b301b211a401e96b10bd601bc38981a1062601b40db80992ff65a741b3826f035e123c0f58341014239320f5c3e1034106becc68e371ab2008c72141a180de036418980b30342138c0d781eb26f6227447590d908d207d40fc87132d0907e601e86031302582489a41f58342138c01e81af130203640f5806f03e74dec44c88fd26ae44520f5c03d2d6239aa0d7c4e30072443a0d0c4e3034201bc06c8313016600e4036801d22ce112c23881af1d224dec44e889b11d622fcca583670582099482c803b011e05640bb9787022e3f0a0d7c06f01b20c4c01c801d007a58eca9082c12aea44c20d0c0d900de00f42f596b12a9e627cb0484b509c6068474b96b31ced068625a80b300de01b400e803d00864dec44c924511fa63a425a85eb0266147429b8545094220dc7d640d9807a65cc06c40d1822e034206cc039215502263839654807302cc0c685cb00de01b401e801d013200e4189949504fe226c4a2974901124374301898116720d0466492cf03722c32044c0b3007201bc00e803d2c7613341609671011100e601c9061007a007406c963b058202640368039068202cc0c685cb00de0c5c59c860321665d244a1894b2382227c4d140d981b25a2c00e40d9835e02ca01cc0b3003a068427180d9235600e40d7ce4f0c2e3e220d0c01d1876276206cc59f016606dc00e8e5508f25a2c7c8406f80de007403680d91cda557c65b40d9835e00f406c85eb00da553cb0484b5034243ca0d7c06d003a5a2c7d240d9803a5a2c0f940818c3e2442037c46f03ea00f403781eb01b201b400e85eb010215cc0d781b500564122040c03d00da627c88b406f80de0204036803d223e260488b408183d6036425d808103e60686059803d0bd615cc0d0408180da3e92037c1eb01b202cc0368081031a185c0378f96810301b47d280b303d60364021815f022e00a4bc388b9117a465492293a9233a63a403484b504ca138c185806d007a553c04041eb83d607d6036911101b202cc03685cb031a5c8444d88bf2c52436a0f9c06d01663e9430b911083d700f40f5998d00da43ca0f5c4e3007a17ac059834900da06dc04c84970266149c89d91390d720d0412c848f014104ce24b85731266048c2dd40d980da39b401e91a3013201b41a480d9068202cc00e803d03d65484b58934702b207cc099908883e70d2405981b7091e0c343418b3483d7114c04c806d069203641a080b3036e11a424781eb084a392a0f5c349016606dc247846902ca02640368341003a00f4a9096b1166a09641868133809a427c0aa909881b302cc036801d007a138c09981eb01b25484b588c3b227245948b7818d00dd036605981eb02ca04cc271806d007a113c74f86b90bae125c74992f701b239e20f5c4e303d60072099c4e3003a04cc0f5c45318764362099c4e300da02cc00e803d02ca04cca9096b1187644e414c9164826702cc0b284e300da00f4227998d1cf20f8414c8e92826309941bc41238ae21f0c24140b38262138c7fb80b3016f5c7401e40b39fda02dc0598fdb03ce07e4036803d003a15e4b4591d132e60bf4a3a8f6900263f247fa8ff326ae190c48f89252382227c09195971fca11cc1c88fcf01621ae4bcb82bd064a5db49f893ad247e33c430185a519d1048e1858317188a3f3a05bc1331c5102ce0598417003902ce7e481e703f204cc01e80b3096a350c0f58e2e8167048c2cf813303ce0d2414d81f9062601b400e81f326f6099444b91c12d2e02cc80e8fd705ee1ae47f582d72d12313c36786df23ba408462986e718b102ce0fc813303ce0d2414d812303e64dec44b91c12d2e226c4a2889d12ea0994015806d007a3244c2682c105ae3fdc0598fd1331a02dc7ec40b3816666347f340b38b3e02cc58c8ffa83e707e418981e7026601b400e80991c6238bc389826703e60bdc62a82d71c4d07ce133871306920d0462e41238266048c71441eb8e2612d425f82211c55048e7f981f926f6225c8e081e700560e04099806d003a02647fb84b50692048c1808fed003225920f3c8b10079048e0918fc882c709147ed413389c600f400e963b2d5e5484032806d1fda3fdc7fc82ff05ee557c7e484451f9e3f6c239819d2d1623747fa8f69121a26041d78ffa803b138c00e41219e0a190c780401d803a00bc78140b78ff604cc2e48641195616a200ec06d005e007477f9973007902862eb847119a5007605b8121005e3c1c050801d078a0274189859f007a00bccc68e0b1dde3be4704937b113a22644ba88fd26ae3c0426587ab02c6100c3198c191db21a9c12e82c52976190437b84630ff2615a0b1c02f1df20f14704937b113223f49ab8f010f56132c44e88eb0c0a0c4c5cb8ecf04ca))) (q (ReplayFast.packedGroup 6 0x1b47d28f931ed20b7c033409f80263e72037d1d11f11019e0c6801e804b01b47d2801b19fa387401293491ed1009600d806d002600bc75a822903ca3aa475e8dfd30e63ae4b0586911d61007e00d83132cfd006e00d806f003e027c2fb880702dd006e037809f003e006c0098067014258ecaaf8c3b2d625abca9082c11fbe3f5480780b11ffe4dc40ce91c1202225b44c0802481430284059c0131cc9019e05080131cca06dc036806f013e007c00980992abe30ec8d183410e6a123c59a827900ce431a050c06d017e02cc05080b700263e7406c801b005601bc04f801f2812056400e40d9802642a205fd68b013d02ce05080b72e42227447580b30036004c189813121a502de05980b709ea007a05bc01f0036004c26584bf32e6453c31091268167004c88440a1803e0284b7080b1802601b480a40a1803e22c400980a1003e5c747ff9973201e404415584f70c06405a050d6e1003d01be00f801b00260284036806f218a457418980b31d124dec44e889911d623f405b901320e202c420040b782624362059c0a1002601bc862806d22ba007cb5896af22a2404c03091a322bd01be00f960b00de007c2fb925f1cd501be03790f0816361cc00f406f814242bc03781f308fd028600f997300da007c04f801b00260284b57907130e64364058915d1d12100448f91c108e6424c17783d88163027cba280a1a21e01b400f809f2d16006c00980a1202645747dd818d006202c4744996d2e4212d444d9671117e457c09d90d88163007c04f801b0026130c8d9912b2126436402683428143007c05084cd1cd6027cb4580a1096a3fdc00d802b32da3e8a050d60d003d027e04e806d005e3c1400f85f724c6007cb05802f1df2007cc6e801b005e38240179366813b004c0178efc80df632c00f4061813a5aaa00fc0530036095c00f8057802603a200fc17b10ae0c1c00f83dd00da015c13981ff033e478416b8043005609940f8822d0722082cb8188c480af007c0bd83dd01320c5402b81490386010c18f4057803e4d2416b826300ae09949bd9689112e1c5c8e096972105015e18d81ca803f007c0bd83dd00da0bb46c682b71fb6069418380bf03e204f40e781f70ec61914c06401f82f60f740368201036e0c1c2b691e106e2007c139822d301a11a41c88060803f02640db806d06820c54c0684228037007c00d805704ad007e00d806f23d2007a012c32b202d007e03791d1215e01bc86c92cf00da007c009809f1d12424c8ae8043058a0094648915f1302455a04fc06f013e5a1c05085f700da007c0bd91e10ada085c39e955d0a0a02b40588e771f5a44e449a857f26f502c61e884bf095502866ca83d12001007e03791d1003d027e03791d1013e007e96790d92c624d1c0098099218a424c03696b12d5e0c341a09151202606342348af1003e2cd204fc09f00de4744735806d215e12ecb59911a813f445400998cb220d027644e89750e2e0c4c9aa406f802600bc1fb403d80da0272012c7170389008e25f84948037006ccb98134803704d400d802f1d9d006e00d904700264104036904900460094a968fc6804b008c01285f723c2582c93190451c6a00e608a984d207900969a48fc8804717dc92f9043036e008c04c81091ee5008e2fb902d1c6a119c09b904a8037411c009801b31425b847e6401ba086006ca04815928ea0094aaf8013003a628471c401d808665b408b84b5313250c200dd40902b2557cb4580131ef23ddc70d897f29d63df481b817f1ec9004e00e801b2d1647440098f7309c6004c00e803d0036474405980230c2e65cc8214023a3a238d4aaf9046802700f4cb984e30046004c887402380260074b4580b30046185c2718fa2804702cc2e58013003a00f400d91d100de008c30191a31302124c1cd8e688047008c7378013003601bc036803d003a548402a91b32232420c88e833b21e9008e059818d0026006c037801d2e92250c8e084e31cd658ec8d982c12d31004e01e801d003601bc036955f32e60bf4b8e81e7002613dc36f86e30c06667cb2280230072398473497611cdd00e600e968b00de02cc30b83630ff63e9a011c0b3003a006c01e82fd002613dcb4584f50aae1b8c0f391d1120e1dcc03699730c061b7cccf971d00de028404f811715922b1c56588212225004e0f3803d003a006cb8e94750026502417e997323a25a2c037806d016606dc2bc809900465e5c05893c90d720af4bb6830b2042050491f86032ce212d401c80a106ae027a050c03d003a006ccb9955f1ccd00e603780b30b9606346248c4b0dce311a011c2fd2abe474407d803906ea0fac6a780228073634c2288023b136123200dc03d1162068403780d9062602cc01c806d007a026400d91bd113a2264475897511fa028405b91a302661c4c9ab83391ab6391c01190d52d3a38ea099c0a10072443205bc0a101b201bc059801b237a226c45f83130072007405b916308e21c5caba82c12cce58ec7e08e8f02be2efa05bc0d900de05c400d40a1814200f42f580d900de006c8de889911fa013403681330a3a118425040a1807a5ac406c806f003617c425a96b31cd2006c05980d900de068401e85f1096a5acc8de8899248a013400e9411063a3e8200dc03d0142006ccc690ee803700f40d796b10142006c05b8e74803706bc05081a100de) (q (ReplayFast.packedGroup 6 0x17c0274067804658c402a40538046474409a8053010201542b3802303a24c1c1d3801b00ce55e2040c4550035019e183839100360b94011803d0d8a054405c82ef0926327a029c2333256019c3d58101004601542b381d100a5019e072802300ce0be4011835500a9019e01180550ace074498383a700460154983801b2af20154011817b060e0574af0813480a7178c00d86c5256600ec092805322ea61a2031c7d3060d018603080550bc613dc025406180aa178c011806d0a4e06fc26b812312664b34c9583588047006c011959a80bf1c244884023803a00bc77f96b1313e008c02a803d003601b40178e091e02048404483510251008e017806d00aa008c77c403d807a01b4858806d041e025c02ac06d00264424009802f1dfa007400d806d0026015c030805f1d0a4304a9091b300aa4744893908f229e0cec828405f80c2015c00996b100be394a030c057003a019403090d500be4282030c0610086007400d801300c643048e8968b20a23edc17282b1022e0e4484782ef1489018e02b806500be0362030c01301d2007400980d900c25abcb58900e80c3474400e801b0026017c8078e8520a261cc838914f0d22449a02fd1d1002617ac45896090166441400980a1209a006c009805e8073106c7f8401d805e00e403c801d0072004c01799511df900e6b45801c804b006c67e96872c1600e44c0967b20890076012801d12fe018a029c1812eb61544a984025804a019c00e806300a6006c36285f7010a123c030963102c501862cf801b00da1cd403090b321421fec3e985d11a2a49346894061831a006c04a80612b6100960128067003a018c029806d23a217dc8258fc901ae4122012c01d00c6632c04c8067004a006c362903b01020804033805300361b140414099803a018c02980978bee025a040c01b00da3fe488f91170102436a04bc17b2e1205ba041c097268e026467e808300c239ba04cc053012e4d1c033802521663f6c72785d10086045ca18815d2141025e029817b00390256341801e810b019c031805300da026404293472a4205647fc90b103da055488f408580ce00940368ff9216239b4233911e80cf0074a968062803b018c012801b00da004c04a809f0c0a5abc838801d09f212d40338e8b1ca60214738406780da004c06c81452211007604a80d900ce01b40099109013e0074029801b00261c3467e81950ff60c8c82b406780c6027cb5786050026498c743401d812a0074029806300ce02c404b8013130259ec0b99010816301b4009898122b1025e00980971302006c00990c319fa411204bc0972d5e2604743409793024042033c095003a018c01280130162025c03380b71fe2004cb578e64816f006c0098cfd0d223f7c83890b48163014c01d92a9013f004c00e8ff0812f01b4009903320aa3f34b5790711c72413425d8144812b014c031801323a2025404b998d013e410403680132212028600d80130d2243aa04fc9810026441204bc01d00263fc40098063003a014c8e8859f004a025404b809f003601b4362987322b64564871863f0e121f4c172815321220bbc249998f1989027e82298731f99025e8e8801b00da1b140098667012e41541ca8fcd20e2084a04bc01b00da004c135861f013e458438d809721c9027e00d861f04d6004c3488707013e41c47f8409f8036004c89690df012f1f4c0c2409580c6014c8e8801d003601b4009809701665abcb1d91b32a4201540588fcd202e0b047ea8fff016e404200ec063012a007404bc0132346399200ec063003a009204ac063004a025400ec029003a004c152409580c6014c04a818d004a006c0368013013e025c02a8e8d0ff61c2457c80d6812f00940298063012a027c8e88096813f474400d806d002641548b08e8b00aa43948ac871b0101025e04b963b23660b04a90801b0026027c82b915b225a0cec84b409f831a006c2e887fb0e12027c23687d30666212a04fc013206e438c86f844d20dd025e029809523a2009400d80131d1a38e474387090c3e244472d409581b2019c00d870d2d560c4c44e88eb261a004c86940678026122a031c01301d2019c031801b00da12740728ea101c20c4cb55889d11d61032033c053083e0094021805300c6006c072849d02f64e5409a82b101720bbc1838371067d018e029859f00361b14009806702d203842cf801b00da1b1404a801300ce05cc00d838b00c612f2037c01300ce181c0b9801b0626015c39e82170fc21f9c282850d071612f41198759060e010c0148cfd112e227416f813500e623ac57080970c5a0d9412e80b9018a19e48b980ad071a104406a4067ae8a03a2029c053013a54b40338025234659c401784b51c1200a4cb6816a80cf01b40178f05005e01bc03398731d81019e033802f1c12078cb05802f1e02006c017847d1df101be0178f070bee035a033c5f700da00bcb578f051e0e035c7604025805e3abc012806f004a3e24125809f01423dca012c09f00da019c05f8f6f2d0e00947bd40bf80ce02fc04f80fb2d0e3da2033c42d00cd03ee00d8cfd1ee502fe04f96311c39019e00980671f3902de384844c80cf00bc757824b016e4744b4380671f1102de00d806d1ee63e940508f8905b60c4c3868851004902862fb801b00da3e94931960b1f423e6419d86911efe46cc70e40678036) (ReplayFast.packedGroup 6 0x22c445889123aa22fc154830b0156061c12f856d060e543432c804e81e703ec1ff8257009a06b407c80e5015e012c57d917d01720c2c079815902b64adc12540f3800a03fc01380f3026a0b34c8b40f9835a0c2407c40fb810e083cacd81a881e756ac075c0d701c203ac02782fb3256060c12f40eb800a03fc02680d7008602e418382d1327e224445f80e1036e005410780af009603ac12894830cb103ae00280ff009a035c02180b9060e0b44c9f8891117e03840db8015041e02bc0258087046664ac075824b289204b417d865d080d03ae23681b7022e074c0e480eb1341035e06b80df85ba0c1a06bc00501fe0134c9f88931116223c475891d248a0ffc0d4820f01ae037c09a8307026211a418583692a4e1c4c38b86e9009610f4064804f009223ec08884a5096a044a06fc0d9084e0d7a06cc1a9041e036412b40d787fe06a41078257000a03fcc9f889311d6099409a842701ae0d9406cc30b061e0f9a06bc3ff04ae001407f826f019206a4107823332561c5c027873104bd004e00981b081a7004c6be40d18026064a066c0131af503160098f36817f004c79c40b780263cca059c0131e5d02c60098f308143004c70a409f80263a8a04ec0131e4d02660098f2a812b004c08c408980263d12042c0131e91020e0098f428103004c7ac407780263d5a03ac0131c2d01b60098f3c80c3004c70c405780263d4a01ac0131e690016002801500ae568a002c057025a015c03c8075006a0564030806d060e0b74041802d0116224c4758469000a0b7410780c90e260da41b2826706160e8c09a4075ab560014b9984d1026a00d40ac806100da0c1c16e8083005a022c44888bf1126243c46688eb08d215b40028391086602041fc8077038e171412e882303a6061c0888074810700d40bc824a800b001405c403580ae00d403c4081860e0134093812f0f9e1fa40a6843a80cf0bd4568403580c20c1c01a804d024e04bc002805701ca083c05c824b08d2019c09a8081198e1c4c12b973301910206123830b23fa568a033c035060e092c02b8391025a0c1c030804d024e04bc072846905ba00d4188824b005a022c449890f08660fe421d87cf112222fc2ce85c525ce061cbdf4035806a02d4a10406180ae01340938a2a800b015c02681271456083c030806723da0c3c03382c70e2e01b4238836511ce22348e091af000a022c037c161060d01b6033804d024e0e1a030c0572b4601842b6950c80cf015c03c40638e2e1e32030c12d00af00cc030947b00ad0186160963a80af013409380610332012c1078057026a03842098257187602e4183819d03e25a5c06488db08861344464824b25da00c412d406180ae013409380152fb25f9202fc01507b5015e019947b00ab47a410f405381be005402982910e46077a029c7290e3642ba026c013049d010e9a680e0807b00a406840398026139c7aa403780263cb2017c0131ea100960098f4a8047004c7aa401f80263cfa00ece6531ee03a200dcf4f0027004c00d8023004a00bc01c801d05be396a00ec0230072004c0178025007a00dc265801d1d0a59dc71689811d1a11c42f5801b00da3a2c189870d3296007caba88e5030e39c4455936280730094009806d2212008c9bd889d11d60c4c01e80370996009400e801b0d8a004c8819677007100de017802500263994012806d0026442401b8013004a441201bc0230036034c3208313007a009400e801301e6440c01b90ea807b009402b402f80260094074802306920f140178025003a006c03680132d625484b1d9153201e449c160870d06260d3caba914f08e226048aa402f813a0096011802f004a007477f80790ace178c00d806d1e0a581cb0584b506323be2012c02500a60154ba98fe5004a015400d803d00461c3402f81950ff25a3c0c380d30c8200dc9bd8899248a010c0298313260e1b147c990cf022e00a4c7480f300d212d486b825d337a013202fc02500aa5ac40298e5680ab0c1c029c0230692014c02a838b00aa014c01e80250046006c07f80e529260a0c025405580a600f4012802300365ac4ba98d551c520d641418e6080a7008c01e831300361c3401283490d8a01949bd83e5113a23ac98680532ea609144c08ff480a7008c00d803d0e1a0c4c9bd889d11d64c340728025004600f4189801b0e1a4dec44e88eb08ea013c1f293073256092c03780c8809b0a4c341815906b500f601285670bc64c1c011801b00da1b1424e96b11f4a373c7368359005243cc0da817b222e26041494025803a01b4012803d2c623a4a01ec01d21aa013401280230692007400d8e67078a54847f9828321d9009600e8251004600f4189801b003a4354386937b113a23ac23a930d05be30d412e80d30c820f9467e805323de0604b43802520b9014e00e90192036132ccde403d803a01b48884023804600f400e90aa8047008c02a8097007a013600e8250807b01542f184f701c2008c8e8802300aa00f4ba280e4807b006c030805300be04d40118055260e092c03380ff0102013c031803d010621fc018804d022e0ac403480b9040e0bbc0bd830702ba0332041c023007a015400d919523aa65a405c82ef03224812040c01b05ca0c1a02fc135060e008c02a930700be008c01e80550496054405c81e901c9017e029802300aa4c1c01e801b0496)))) (q (q (ReplayFast.packedGroup 6 0x1348e880b7006e045cb8e8035004a4a8402b403591620132017d68b01390066093804c80130024b1d807500320024b334019803e002402686e523d200bc333826f006a0454b198025003212fc35c9657084212ba01ac0092c7647a401786670536007c13786e506820acc05f8035016d00be8f4801f001258ec02686e500be00f4c4f80bf016e00bc0318981010100f61a0803c80bf47a400f80090d721a1c01b86dd0c36004e05b8265013a020c00982d700e6083201ec29b20be04fc0369045006b0b0c6274009803e013400491ef05fe0bdcc3996af20e2017c01a80bf2d2e236c464803d00c2026401582650722002a01ac0b30142411447a8034807b0674012400985fe0bdc160804d007a548400f803700ce12d4267805f08d202fc034803500124112034c30f2d2e475447280570e260d8202fc05f0161019e27a804c80bf0314042819d011100f617f80b70106007c37282f70682013401e825d04ce099403080dd1302123a01ec03d05ee0daa01ec6e505ee0d0417f8b031a8e2cd423480368053138c00d87b7016e017c01e802900ea199c1008029053609ac33382010d8a02ea02fc01b0bee010e9318056807b025c00d402980ca58c4008c4e30039002e16596c080131c4c13e400781463b8c1628ed8800b06dc001c009026a000c03c8055001204d400187b700f1000e001800501720b4418340058006021c004813501be010a001c087025a00a407f802701ca00440ad993f111e491408b80050a0a229401e800700d20974001838d001602b444888bf1126237c0438009026a08ccc95804d0ada0c1c02f82ad017201ac2048067008609bc06492590c5a08dcaef985e8087013402195a280cf050403395a280d72624ad1405f87f20e0a008c24b00220012014c0050052092c008c087002100a6072804d024e038400481350052083cad586c501b20c1c234824700de1c4c02780c90c660a34c594029805200ee02f80e8805364ac119800504861af435d92588013001428280e5009a0c1c00480e1024e03fc01480e902ca01ac1c881170076000c03c88a9114a062446f88bd127e02e405782cb03e2061c07c82510b960734b64858480d700a4074800901c2092c0358079085651d41ed406b84be00a6026800901c2049c07f8307000a1414072802900f200ec28a824a80770b8c0718b3a8053013400480e1024e03fc100800501ca06248f0824b022e07842a6816e801300241258029074200a4004824b02ee0c1c07283db002a33ec1079347017203fcb4b830f23aa239409840298012092c00280118a2a04b2004c30705ae039400285050062057400480ff0022044401480790116224c44788cd114a0ec412e826729360322014c04d0a0a002407f80510722057401880bd08d20d24100803300fa01ec2a484d106da032401488a901aa02b4b189479049203a412894030b963382014c8cd11be09d40144011860e002407f839102ba000c45288bd002100a60d48257041e30ec1f94011809a0144234971b039100261c8815d00620b5c132811700e6000c10588a700122214034400581ca001403580ff00f202ac047824b0052045c183801101c202d401d813504ca0e44039820b0012002c03488a3019d01ce08b88cb119a229c44380cf000e085201dc06b00f20c1c05a800501fe045c12880e108d20574014803b01ae02e404686c505fe0364b4d80e90b96074c45d88bd00e6470492282a90012002c0f78090811b0014035807901c203fc08b830708d2035c05a815d04ae116427180e90e7a5f242e287cf068e074c05688bb1182259c03988eb0da2194c1b4861b071a023206bc03b05e647a4b4d821e816b038416f82d702350046183806b00f201340c480b901f601340358079031202d417e825709c603a439e97c928f600441a340b581ca01ac03c80af011e092c183815d000a03fc08b950b01d202d40a0811d060e08041c880d7176625bc1cf83e306dd035e06b9892816b0c1c1259395175204d4b3a9888811f01ac215807902ee4bfc05a8ed10202095c5e9808f2816041ca4c96bd0db5040603580792e2e104a07dc2d30596046a057c04d22fe266405740f9809a06b4112917f015f012c057820e815701340558573035a120c6029485015102ae0358079009a06b42b9994700d601e4055817b082503ae035807881af0fc41f6837a815701340c5825680df1c8c38b81a9041d01ae026806b01c201bc12880ab01ca035c0ac9322815701bc128804d05d202ac40f825f169e116c1a640ab809e01bc12880eb015602e2075c5f5009a021c1518f29287a0d34096406f80d603842cf806f01d61b1422c40eb8b3e095c06384e5009e03ac074406f89ce06a4037820e81e7237c8ea889311ca08fc045406f815602e403580e109ca03a418782c7009a0ffc12b806f01ca03ac027935512da4704a9a83f9309d03ae03780e502ea6662055c0872b46097c03580e100de039418382dd000a03fc01380eb0116224c4758175015503ae026816d02ce03a448d824a815701ac070830705ba01bc0728015041e001407f999900ce013c126813480df01ac070806f01ad01ae026806b01ca0f5412f406b81f60ffc12b804d00d6012c05580b92f1e052c57d40ab800a03fc07d83ff04ae01bc0758135009a01ac025805d01e6094401382cd03e2) (q (ReplayFast.packedGroup 6 0x7486e8055246a48fc00b8483005e050c07685a3223200fc1cc401780120eac27b860321ba007400b4055801213dc30190dd001e069c07e80690052049c458801b032e17dc27a8555078e5c743318025009a14f42a483c90756007402a93f700c21e049038c87223101863c286d50c61015600484f70c06437409380fd005222c400d800f032e17dc27a8555078e5c743318025009a155c2a483ab003a069c241802f0286446402a9207070a03b406d4055866a015479081651d9101560b689ea809b0eec39f87490e16123414e87f1190e01546fc4025801213dc27a85550c0617dc0078197003600a48f4804d07761cfc3a4848d0fe20092026c00905f613dc27a853d0a920f24034800f034e00a407e827731c6120c1bd86b7307a588411b404384d62afa00bc12b0dae0302007c009003600a445883ab014a005c00e814f02ae13642b6857700120f1c052800f28ea005c4cc84f509ee049c00586050a92180c2ab8555183603bc91a95292d86015482590f5223e188488c40399dfe00de7838ef91e0a5d84780402980120ca40d580a8804b01544cd8d76804756cc48f401b80365e0c004401b801215cc0d6801702ae02a4190801c8013002406680d30036111c011401b8036008c01c80248037018400d4025a3c2027a004c0090035008e00480230035002600480608047008c026952d006d008e02680290046026c026809d00da582c01285f7001601dca36804280db63740264029809a139c014809e80ab0984366403b8afa5f6a00ec1030356115c0544019800265cc0014001aea601340008019003a048c01a401d8bde3ca2000c5f509ee64ac03981a30bea60ac000853b2c09000601d80730a4e015400e85f5103e4ff40d181b70b3e01d403680010536134c2548c77186631bc6368295129e25344c388b72eb20ea41d680d080db068c2fa982b00e601b42a2960480db00ec11d8055003a068c2fa982b00da159c03d807300ea17d42b281390a52068cc15832f2ee901ee10f805f05cd01b603a85f50aca068cc1596b500d901d601d80730a4e015400e81a30bea207c9fe81b70b3e150c3d5854700020a6c2548c33176231bc63680f5052a253c4a688af116e07040688c5f075248bc0864073834617d4c159605034617d42e0880d305601b6a72805b29b901562fa84f6803b4b4cc958055003a14ec0d185f53056581202ac0eb2592015201dc3490fae4e8200ec5f52aa500660cd97530075004e0098f7102c23afa009c15d02ce3b22008c17d000a00640fb400b81fe13dc2fb801d002239b403a8e6509c639ac07f80130b4e13d499f857709961acc005989b07810076b8e80fe8027004c73580ff2e721d32009c0110afa39b2008c06d003a03c40098075010238248f48e352d1638741c8954d0022393c0398e6900f60a6c3898267115a12241f18c6280e722c407f401380e6004c704808180da139400e407380e601b603a806d2e323822036c0ff2a5a0044727856d00da0b841638e6b06ba3902036d2010ada00447278e2901fe355c6aa844706ba3874720815b005a022c44988eb01021c5c73785fd00d902060088e4f2ff6395a03dc0810022393c734871301fe39bc041807b0be64ca471440839cde399c3fd80111c9e39a438986e5023d020607f807b0c1238a40088e4f1cd21c4c9898e56802303fc00884f680df301422d8f28802303fc2f580ff00f6180c008806f00ea03fc07e8e670dca03dc73784f509963984372847b1cd101ee27b80fe80e703c400e401181fe01d40088e6b09ee54b400e92d7281251d40eb92c6802303fc27b80ff0bfe0042037ce292e3a0012036ce2909ee0012035c1ad180a125c05482b5066d00d640b81b3006901a6cb996e1116201ac1a480690eae1d4c3a383bf077a0ecc27b98a131ee13d4c4d971d053e155440c84910cc265f435987ed0c6e1b346438df680d701a43ab83bf1b420334196952700d622c4330406b9b4201a4066832d0ea60ef4381989b103101a627b8603077a1d4c40e8dd30c0a36242fb80691b9e36845bc8db91aaa2f448e8968b1b2e360c458971d022e37049508dac80d3180c30283bd07660d2424880678c46039a030c4e30045006600c812e801300240304063859e0064134406189ca027a02fc0092a9a000a02bc45f04c1004e009803d8d6e15dc241401380265c640044013807a002418391e900261acc02b805f214240dcb4588d921ae3e4c86d811725425c74867405fa3d21accc7b8e5721ae436c38982b880af5b847f2403d91620c1a01ac45f015100c67d08fa72ec23e62010cff31fea3fec7f697611ff1004e18384830aea004a00fc05d003d004e45884830026094c004401389ee47a4009802f03720a6c27a90a12dc217ac3018555102a123c86e80210e2e1ca4873402f85fa13dc36e86df0c0648fa00fd8330965004e00483c7076a0ee4ac3848323d210bcaa6968b0aae369c00986db24d60a6c0dc8fe51f2662dc72b4013892e4cfc1da971d0996002ec4d84310cc20f2a004c08300ae1acc24b822323d2007c05b802f001200f405e8031072201d400982650c3601cc367800b017d00be01a803680130024c7b802e80af002403b403d801201dc01e81b7021e027201ec09d23de00da01ac0092dc200be00a809480130024a0481730012557c03a802f0012) (ReplayFast.packedGroup 6 0xbc107805700d6012a00fc62f0c6a007c3a88520803f032cc33401d8b3e0e3a009c3cf0db65e4435b86b50a1a144c83487590ec63752004c4f700be562a003c00709ee1fa4004805f04f50026004992b004100260298307002e11ac5b287e9004a0152003c7e90b0e164400390dd0bee007c2fd805f00aa025c0098ad8800f178c2fb80c68007002427a8015000e1fa401180030c02082400e88628047005401884d6800f0c1c02f801500120e3c00084d709f6015404b86b5000e01e459086d503b900461c482ba80130024c65801500be0044011800100c1008e25a866700ae025c02a801716c62d943c58023060a1c5c15d4023812e01545b38b65060e005c03182dd327e2b644478891248a229445f802316be01bc0ec911300820bac0fb811703b6504403881c913060114023826d031e21f2011c0170b8a16440a38041021607da008c5f90fd2632c00a820910c6007427d803a8013017400480690982103c011400980ba1a5c00a801127661ae402d84a70011016e00a8023a306016c332401180ba12d4008805f094e008c030c0c704f5008e00a84fb0011004602f80150c8219941df8021060e0aec02080110122008a02ec6970f26190425a87550eae1ad43278e7f27660b0402e805f060e018415d80410022008e01190f480c31ad426b87930eae0174063402382ce008c251405d8102120a00cd2cf0031013600c806d00050066458806d0032017402680930066005c82f80431601017616a82c123ce005c02e82db0592408a02ec2d50582005c8f3907f0586411a01cc0490071002e02e8d7f0015010e032804280170184005405d80ba002a03ec4cd001500ce019800a809301240054021802a008201ac03501ed01de0448016803f48c400f406b9622005a031c01f06210186024807c80bb012403f40598002018a02bc0990005014e40f805280a3007c1184041803e086a01fc01f042100d60918034806f16c42da851b007d00c601b809b00ee0ad401f401780d6005cc508058802f023400b806d00c1005e272803100ba01ac0438041002e00cc047404189ca5a2c01840178016015c08b806b09ca00c40db88b100a2005c021804104d613dc27a8557157d0236272803080b7016c01c408189b2191427b85e70db500be01780810a6e12ca044cc93057d00ae389802a803f000c14583968037000477f80012b590066b458017b142006404f801b23d2007c33a989b00521b3400b401fb136015200dd1e7003247a404e809f00362f74b15801f0112023200fd89b005202543668b6516d208f45b086c722d5006e967801b23d2007a04fd1e9313618fa04ed1e7259e006c00c91e9045e007e27b84f50c06155401480550c7e0752006c1b7012a01545844009801a007c004409b801a5f6c004406f80de002201ac0350011001e00680068077003401d8008813300341c54053801a014a04bc00d02990256006873481230034668408fb2460022046c00d1db902264568008810f00346d04085a5720022041d63f00110206c8c800880f7613c0044079801a60d40044077980a002203ad781001101ceb8c800880db5534004405b80b60022035c00d01c101860068fda80bb00346d14059801a42a202bc00d1f110156006848e80a30034856404d801a0c0a024c0510011010e006829a80830034816403f8152002201ec0a5001100e60538008806f06b40044031801a3b8a017c05d001100ae137951326ad00a6004821900ae02a2012c001018d007640e87c30b2d003e02f8078801b002400e800d001e0f5409640218ec2031a00ec0092a9a003e001800db1360094007800d0052008426584f70bd617dc2aa801d0c7e442c13081050e361c242324021801e58346d88009116206244378025220a002427a818910de003431f802900d60984aa6802509ee00842aa845c804b138c007c00f001a22c488a400fb14200340079106803b002407e9611065a02a4b8886610e9e1aecba3400f89ca003400e8ff7001201a4007800d005203f4aa681970c0a35d402083cc803b626c2bc81b7003a00640068f03004300243338069001a00a407e968b23a213d427b82612e3a1ccc31f848d092614f42a4855507760fac3c28c870792198c19697e0803b15e4010989b001200740d685eb01520cb4037401d801a00a48b384f509ee098400e40218af2167cc4d800d005213d427b82610c7e1554366911c803b18fc2aa86cc803700740044017a03e405a007c00900b2069c052400d801200f40078197034e061c00d8029116213d427b83c701fa049c034971d0bee152430185570aaa198c012804d079a005c1f5802f00120f1c07b80fd0cc60eac093800b00420034643923f0daa00acb458039321a06ec580402b80563e9c88f904b21ea045c950402b867a3e9482481170085003600483c701ee03f433183ab024e002c82290ef220a446486b911720fa4434015804909ca1fec16581f12e923c044a1968b05fa00340188bbb018632c2017c009001e065c27b85f709ea15242ab812701fa00a4458801b0c0615541e3971d0cc6009402681a7007a005cc1e803f00d20f341f580f7090600bc0a18335221a44142728036802f002400d83c709ee180c07b84f50aaa039c00b403f82b2502407685a2802f002400788b1032e13dc2fb84f50c0615542ab85490756))) (q (ReplayFast.packedGroup 4 0x82003c01d002e47a4017905f00860024006800f000d002600f800880070064001400b8036002a018c07d000500be4588002800300046d5402db31a000a014c9810005009e0009108804b00048824005800a3752011c00121d500860028f06803f180c001401d8006626c002911c803701a40014015800a0004885401380023bf2008c001000a4a3a003cffb000b003c001881f000a001c001806709ed003eb708002801313dc0014007903e0152002c029006a00dc27b4003800a13940078002800b00040744003843e0006001800100ea3fdc03984e71d8100060008003b1420012000d8a10012017c00d830700be005400b80010006002400382bf00ee00fc13882ed039e00b426b84fb0e261b540d28ccd061e091c079822a8003002400386e3227e541c1608001001254b4b9c8ff2800700240038003002254b47f985e5289614e40414011800e004437182c12a0e44fc004800180be0c1c000803b04e1000600b800100b23bfc0288205037a009c0b3808b1126107403d40118006002434f84f500be006c0094009802217dc00440118012167c02f80c700261804008401380be1ffa004c009000613dc1e787ab009d002627b800700be0024ba882be8013017c00a80090b3e001c009801d183e41a400f976d044e1e9431d860f01d6) (q (ReplayFast.packedGroup 1 0xe0248001800e138c0008015005a008a000c001004a00a400a4001802e001c362866709ce12ec009804d00060214000802b004d001e00380090022) (ReplayFast.packedGroup 0 0x240038001000600440108033000a00c40054003800600f2003c0010071)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41021 : (runProg 6 (evenMask 217) (s41021,get4 s41021 0) p41021).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h38 h72 h77 h94 h98 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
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
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have good : Claims4 f s41021 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3236,Z7458,(R u1 Z3 1)⟩,⟨Z883,Z4280,Z883,Z883⟩,⟨(R Z1470 u13 13),Z5141,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2477,Z6717,Z2477,Z2477⟩⟩,⟨⟨Z191,Z3352,(R (R Z7595 u34 34) u98 98),Z191⟩,⟨Z1025,Z4592,Z1025,Z1025⟩,⟨Z1649,Z5401,Z1649,Z1649⟩,⟨Z2660,Z6861,Z2660,Z2660⟩⟩,⟨⟨(R u91 Z546 91),Z3589,(R (R Z7747 u34 34) u98 98),(R u91 Z546 91)⟩,⟨(R Z1142 u94 94),(R (R Z4784 u8 8) u72 72),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u121 Z2102 121),Z5693,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R (R Z2856 u103 103) u120 120),(R (R Z6997 u34 34) u98 98),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨Z712,Z3854,Z712,Z712⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4880 u8 8) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u38 Z2346 38),Z6160,(R u38 Z2346 38),(R u38 Z2346 38)⟩,⟨(R u121 Z2981 121),Z7219,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3265,Z7489,(R u65 Z33 65)⟩,⟨Z920,(R Z4356 u120 120),Z920,Z920⟩,⟨Z1511,(R Z5183 u120 120),Z1511,Z1511⟩,⟨Z2559,Z6758,Z2559,Z2559⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3412,(R (R (R Z7633 u34 34) u94 94) u98 98),(R (R Z326 u5 5) u39 39)⟩,⟨Z1041,(R Z4680 u120 120),Z1041,Z1041⟩,⟨(R (R Z1787 u33 33) u39 39),Z5441,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2688,(R Z6890 u94 94),Z2688,Z2688⟩⟩,⟨⟨(R u108 Z595 108),Z3645,Z7770,(R u108 Z595 108)⟩,⟨Z1177,(R (R Z4802 u8 8) u72 72),Z1177,Z1177⟩,⟨(R Z2193 u44 44),Z5752,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2873,Z7026,Z2873,Z2873⟩⟩,⟨⟨Z758,Z3880,Z758,Z758⟩,⟨(R Z1355 u94 94),(R (R (R Z4900 u8 8) u72 72) u120 120),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2388,(R (R Z6454 u34 34) u98 98),Z2388,Z2388⟩,⟨(R Z3077 u44 44),(R (R Z7253 u34 34) u98 98),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩⟩,⟨⟨⟨Z88,Z3281,(R (R Z7525 u34 34) u98 98),Z88⟩,⟨Z936,Z4444,Z936,Z936⟩,⟨(R u27 Z1559 27),(R Z5231 u120 120),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2594,(R (R Z6808 u34 34) u98 98),Z2594,Z2594⟩⟩,⟨⟨Z462,Z3473,Z7673,Z462⟩,⟨Z1095,(R (R Z4736 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1850,(R Z5495 u120 120),Z1850,Z1850⟩,⟨(R u101 Z2745 101),(R (R Z6936 u34 34) u98 98),(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨(R u77 Z647 77),Z3750,Z7809,(R u77 Z647 77)⟩,⟨Z1197,(R (R Z4826 u8 8) u72 72),Z1197,Z1197⟩,⟨(R u108 Z2256 108),Z5854,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2931 121),Z7110,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z784,(R (R Z4012 u8 8) u72 72),Z784,Z784⟩,⟨(R u91 Z1385 91),Z5005,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2433 u103 103),(R (R Z6554 u34 34) u98 98),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u121 Z3138 121),Z7283,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3309,(R (R Z7568 u34 34) u98 98),(R u65 Z130 65)⟩,⟨Z995,Z4512,Z995,Z995⟩,⟨(R u91 Z1598 91),Z5345,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2644,(R (R Z6839 u34 34) u98 98),Z2644,Z2644⟩⟩,⟨⟨Z498,Z3525,(R Z7701 u94 94),Z498⟩,⟨Z1111,(R (R Z4761 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u38 (R u37 Z1909 37) 38),Z5601,(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩,⟨(R Z2804 u102 102),(R Z6971 u94 94),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z685,Z3787,Z7842,Z685⟩,⟨Z1223,(R (R Z4853 u8 8) u72 72),Z1223,Z1223⟩,⟨(R u108 Z2273 108),(R Z6060 u94 94),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 Z2949 57),Z7168,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z822,Z4112,Z822,Z822⟩,⟨(R u27 Z1404 27),Z5089,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2461 u44 44),Z6622,(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3187,Z7430,Z3187,Z3187⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3245,Z7465,(R u1 Z10 1)⟩,⟨Z901,(R Z4300 u120 120),Z901,Z901⟩,⟨(R u77 Z1493 77),(R Z5153 u120 120),(R u77 Z1493 77),(R u77 Z1493 77)⟩,⟨Z2481,(R (R Z6721 u34 34) u98 98),Z2481,Z2481⟩⟩,⟨⟨(R u38 Z267 38),Z3359,Z7603,(R u38 Z267 38)⟩,⟨Z1029,Z4612,Z1029,Z1029⟩,⟨(R Z1653 u94 94),Z5405,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2664,Z6871,Z2664,Z2664⟩⟩,⟨⟨(R u91 Z555 91),Z3598,(R (R Z7757 u34 34) u98 98),(R u91 Z555 91)⟩,⟨(R Z1147 u94 94),(R (R Z4788 u8 8) u72 72),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R Z2140 u44 44),(R Z5713 u120 120),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2861,Z7001,Z2861,Z2861⟩⟩,⟨⟨Z729,Z3861,Z729,Z729⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R (R Z4885 u8 8) u72 72) u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2359,(R (R Z6310 u34 34) u98 98),Z2359,Z2359⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7228 u34 34) u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3269,Z7498,(R u1 Z37 1)⟩,⟨Z924,Z4372,Z924,Z924⟩,⟨Z1516,(R Z5189 u120 120),Z1516,Z1516⟩,⟨(R Z2567 u34 34),(R (R Z6783 u34 34) u98 98),(R Z2567 u34 34),(R Z2567 u34 34)⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z3418,(R (R Z7646 u34 34) u98 98),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R (R Z1065 u5 5) u53 53),(R Z4696 u120 120),(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨Z1801,Z5462,Z1801,Z1801⟩,⟨(R Z2695 u120 120),Z6902,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z602,Z3690,Z7783,Z602⟩,⟨Z1182,(R (R (R Z4809 u8 8) u72 72) u120 120),Z1182,Z1182⟩,⟨(R u108 Z2203 108),(R Z5775 u120 120),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z2877,Z7047,Z2877,Z2877⟩⟩,⟨⟨(R u77 Z763 77),Z3886,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨(R u27 Z1363 27),Z4906,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R (R Z2403 u39 39) u45 45),(R (R (R Z6496 u34 34) u94 94) u98 98),(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨(R u108 Z3094 108),Z7259,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3285,(R (R Z7529 u34 34) u98 98),(R u1 Z92 1)⟩,⟨(R u91 Z964 91),Z4460,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u27 Z1566 27),(R Z5294 u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2616,Z6815,Z2616,Z2616⟩⟩,⟨⟨Z472,Z3491,Z7679,Z472⟩,⟨Z1099,(R (R Z4749 u8 8) u72 72),Z1099,Z1099⟩,⟨Z1854,Z5500,Z1854,Z1854⟩,⟨Z2766,Z6945,Z2766,Z2766⟩⟩,⟨⟨(R u77 Z656 77),Z3756,Z7814,(R u77 Z656 77)⟩,⟨Z1201,(R (R (R Z4834 u8 8) u72 72) u120 120),Z1201,Z1201⟩,⟨(R u108 Z2260 108),Z5860,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2935 121),(R Z7124 u94 94),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4028 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1390 91),Z5071,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2438,(R (R Z6559 u34 34) u98 98),Z2438,Z2438⟩,⟨(R u121 Z3149 121),(R (R Z7401 u34 34) u98 98),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z3314 u120 120),Z7575,(R Z162 u8 8)⟩,⟨Z1003,Z4528,Z1003,Z1003⟩,⟨Z1620,Z5366,Z1620,Z1620⟩,⟨Z2648,(R (R Z6844 u34 34) u98 98),Z2648,Z2648⟩⟩,⟨⟨Z506,Z3547,(R (R Z7733 u34 34) u98 98),Z506⟩,⟨Z1115,(R (R Z4765 u8 8) u72 72),Z1115,Z1115⟩,⟨Z2011,Z5633,Z2011,Z2011⟩,⟨Z2813,Z6978,Z2813,Z2813⟩⟩,⟨⟨Z689,Z3817,Z7848,Z689⟩,⟨(R Z1227 u8 8),(R (R Z4857 u8 8) u72 72),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z2307 101),(R (R Z6064 u34 34) u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2953 57),(R (R Z7192 u34 34) u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z827 u72 72),(R Z4176 u120 120),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1424 91),(R Z5098 u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2465,Z6660,Z2465,Z2465⟩,⟨Z3198,(R Z7439 u94 94),Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3252,Z7475,(R u65 Z21 65)⟩,⟨Z907,Z4316,Z907,Z907⟩,⟨Z1503,Z5172,Z1503,Z1503⟩,⟨(R u121 Z2519 121),Z6728,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3376,Z7619,(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1033,Z4640,Z1033,Z1033⟩,⟨Z1657,Z5411,Z1657,Z1657⟩,⟨Z2670,Z6875,Z2670,Z2670⟩⟩,⟨⟨Z565,Z3604,(R (R Z7761 u34 34) u98 98),Z565⟩,⟨Z1155,(R (R Z4794 u8 8) u72 72),Z1155,Z1155⟩,⟨Z2150,Z5735,Z2150,Z2150⟩,⟨Z2865,Z7010,Z2865,Z2865⟩⟩,⟨⟨Z742,Z3866,Z742,Z742⟩,⟨Z1324,(R (R Z4889 u8 8) u72 72),Z1324,Z1324⟩,⟨Z2371,Z6328,Z2371,Z2371⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7235,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3273,Z7504,(R u1 Z43 1)⟩,⟨Z928,Z4400,Z928,Z928⟩,⟨Z1520,Z5197,Z1520,Z1520⟩,⟨Z2578,Z6790,Z2578,Z2578⟩⟩,⟨⟨(R u1 Z415 1),Z3437,(R (R Z7650 u34 34) u98 98),(R u1 Z415 1)⟩,⟨Z1070,(R Z4712 u120 120),Z1070,Z1070⟩,⟨Z1815,Z5480,Z1815,Z1815⟩,⟨(R Z2699 u120 120),Z6908,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u108 Z606 108),Z3708,Z7788,(R u108 Z606 108)⟩,⟨Z1187,(R (R Z4813 u8 8) u72 72),Z1187,Z1187⟩,⟨Z2214,(R Z5784 u120 120),Z2214,Z2214⟩,⟨Z2881,(R Z7084 u94 94),Z2881,Z2881⟩⟩,⟨⟨Z768,(R (R Z3980 u8 8) u72 72),Z768,Z768⟩,⟨(R u27 Z1377 27),Z4942,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2411,(R (R Z6537 u34 34) u98 98),Z2411,Z2411⟩,⟨Z3100,Z7267,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3293,Z7552,(R u65 Z115 65)⟩,⟨(R u91 Z973 91),Z4476,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u91 Z1584 91),Z5314,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2626,Z6821,Z2626,Z2626⟩⟩,⟨⟨Z481,Z3508,(R (R (R Z7689 u34 34) u94 94) u98 98),Z481⟩,⟨Z1103,(R (R Z4753 u8 8) u72 72),Z1103,Z1103⟩,⟨(R u108 Z1864 108),Z5507,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2775 u53 53),Z6953,(R Z2775 u53 53),(R Z2775 u53 53)⟩⟩,⟨⟨(R u77 (R Z666 u69 69) 77),Z3762,Z7834,(R u77 (R Z666 u69 69) 77)⟩,⟨Z1206,(R (R Z4842 u8 8) u72 72),Z1206,Z1206⟩,⟨(R u108 Z2264 108),(R Z5870 u120 120),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2940 121),(R (R Z7132 u34 34) u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4044 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1395 27),Z5076,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2445,(R (R Z6564 u34 34) u98 98),Z2445,Z2445⟩,⟨Z3172,Z7414,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3319,(R Z7585 u94 94),(R Z166 u8 8)⟩,⟨Z1011,Z4544,Z1011,Z1011⟩,⟨Z1626,Z5376,Z1626,Z1626⟩,⟨Z2652,Z6850,Z2652,Z2652⟩⟩,⟨⟨Z510,Z3566,(R (R Z7738 u34 34) u98 98),Z510⟩,⟨Z1125,(R (R Z4770 u8 8) u72 72),Z1125,Z1125⟩,⟨(R (R (R Z2058 u102 102) u103 103) u120 120),Z5646,(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R (R Z2058 u102 102) u103 103) u120 120)⟩,⟨(R (R Z2829 u39 39) u53 53),(R Z6983 u94 94),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨(R u77 Z698 77),Z3822,(R u77 Z698 77),(R u77 Z698 77)⟩,⟨Z1238,(R (R (R Z4864 u8 8) u72 72) u120 120),Z1238,Z1238⟩,⟨(R u101 Z2316 101),Z6088,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2973 121),Z7201,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u1 Z836 1),Z4196,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u91 Z1428 91),(R Z5123 u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2469,Z6692,Z2469,Z2469⟩,⟨(R Z3207 u94 94),(R (R Z7447 u34 34) u98 98),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3260,Z7479,(R u65 Z26 65)⟩,⟨Z911,Z4332,Z911,Z911⟩,⟨Z1507,Z5177,Z1507,Z1507⟩,⟨Z2537,Z6744,Z2537,Z2537⟩⟩,⟨⟨Z300,Z3385,Z7625,Z300⟩,⟨Z1037,Z4664,Z1037,Z1037⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5431,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2677,Z6879,Z2677,Z2677⟩⟩,⟨⟨(R Z588 u44 44),Z3619,(R (R Z7765 u34 34) u98 98),(R Z588 u44 44)⟩,⟨Z1167,(R (R Z4798 u8 8) u72 72),Z1167,Z1167⟩,⟨Z2162,(R Z5748 u120 120),Z2162,Z2162⟩,⟨Z2869,Z7022,Z2869,Z2869⟩⟩,⟨⟨(R u77 Z753 77),Z3875,(R u77 Z753 77),(R u77 Z753 77)⟩,⟨Z1331,(R (R (R Z4894 u8 8) u72 72) u120 120),Z1331,Z1331⟩,⟨(R Z2379 u102 102),(R (R Z6364 u34 34) u98 98),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R Z3073 u44 44),(R (R Z7248 u34 34) u98 98),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3277,(R Z7513 u94 94),(R u65 Z66 65)⟩,⟨Z932,Z4420,Z932,Z932⟩,⟨Z1525,Z5214,Z1525,Z1525⟩,⟨(R Z2590 u98 98),Z6800,(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z3469,Z7661,(R u77 (R u65 Z443 65) 77)⟩,⟨(R Z1091 u69 69),Z4728,(R Z1091 u69 69),(R Z1091 u69 69)⟩,⟨Z1825,(R Z5490 u120 120),Z1825,Z1825⟩,⟨(R u101 Z2736 101),Z6913,(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨(R u108 Z610 108),Z3721,Z7794,(R u108 Z610 108)⟩,⟨Z1193,(R (R Z4819 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u108 Z2252 108),(R Z5848 u120 120),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2923 57),(R (R Z7097 u34 34) u98 98),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z778,(R (R Z3996 u8 8) u72 72),Z778,Z778⟩,⟨(R u91 Z1381 91),Z4964,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2427,(R (R Z6546 u34 34) u98 98),Z2427,Z2427⟩,⟨(R u57 Z3118 57),Z7279,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3300,Z7558,(R u65 Z125 65)⟩,⟨(R u91 Z982 91),Z4496,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u91 Z1591 91),Z5326,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2633,(R Z6830 u94 94),Z2633,Z2633⟩⟩,⟨⟨Z488,Z3519,(R (R (R Z7694 u34 34) u94 94) u98 98),Z488⟩,⟨Z1107,(R (R Z4757 u8 8) u72 72),Z1107,Z1107⟩,⟨(R u101 Z1901 101),Z5587,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2797,(R (R Z6961 u34 34) u98 98),Z2797,Z2797⟩⟩,⟨⟨Z671,Z3780,Z7838,Z671⟩,⟨Z1214,(R (R Z4847 u8 8) u72 72),Z1214,Z1214⟩,⟨(R u108 Z2268 108),Z5996,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2945 121),(R (R Z7136 u34 34) u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z809,Z4068,Z809,Z809⟩,⟨(R u27 Z1400 27),Z5083,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2455,Z6580,Z2455,Z2455⟩,⟨Z3179,Z7422,Z3179,Z3179⟩⟩⟩,⟨⟨⟨Z187,Z3337,(R (R Z7591 u34 34) u98 98),Z187⟩,⟨Z1018,Z4564,Z1018,Z1018⟩,⟨Z1632,Z5383,Z1632,Z1632⟩,⟨Z2656,Z6854,Z2656,Z2656⟩⟩,⟨⟨(R u27 Z531 27),Z3572,(R (R Z7743 u34 34) u98 98),(R u27 Z531 27)⟩,⟨Z1133,(R (R (R Z4780 u8 8) u72 72) u120 120),Z1133,Z1133⟩,⟨(R (R (R Z2063 u72 72) u102 102) u120 120),(R Z5668 u120 120),(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R (R Z2063 u72 72) u102 102) u120 120)⟩,⟨Z2847,(R (R Z6992 u34 34) u98 98),Z2847,Z2847⟩⟩,⟨⟨(R u77 Z704 77),Z3828,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z4869 u8 8) u72 72),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2329,(R Z6128 u94 94),Z2329,Z2329⟩,⟨(R u121 Z2977 121),Z7210,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z868 65),Z4244,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨Z1447,Z5135,Z1447,Z1447⟩,⟨(R u108 Z2473 108),Z6700,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3211,(R (R Z7451 u34 34) u98 98),Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3239,Z7462,(R u1 Z5 1)⟩,⟨Z894,Z4288,Z894,Z894⟩,⟨(R Z1473 u13 13),(R Z5144 u120 120),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R u108 Z2478 108),Z6718,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨(R Z192 u72 72),Z3353,(R (R Z7596 u34 34) u98 98),(R Z192 u72 72)⟩,⟨Z1026,Z4596,Z1026,Z1026⟩,⟨Z1650,Z5402,Z1650,Z1650⟩,⟨Z2661,Z6862,Z2661,Z2661⟩⟩,⟨⟨(R u91 Z548 91),Z3591,(R (R Z7754 u34 34) u98 98),(R u91 Z548 91)⟩,⟨(R Z1143 u94 94),(R (R Z4785 u8 8) u72 72),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2112,Z5695,Z2112,Z2112⟩,⟨(R (R Z2857 u103 103) u120 120),(R (R Z6998 u34 34) u98 98),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨Z715,Z3858,Z715,Z715⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4882 u8 8) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2348,(R (R Z6194 u34 34) u98 98),Z2348,Z2348⟩,⟨(R u121 Z2982 121),Z7221,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3266,(R (R Z7491 u34 34) u98 98),(R (R u65 Z34 65) u69 69)⟩,⟨Z921,Z4360,Z921,Z921⟩,⟨Z1512,Z5184,Z1512,Z1512⟩,⟨(R Z2562 u34 34),Z6759,(R Z2562 u34 34),(R Z2562 u34 34)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3413,(R Z7640 u94 94),(R (R Z347 u69 69) u72 72)⟩,⟨Z1042,Z4684,Z1042,Z1042⟩,⟨(R (R Z1788 u33 33) u39 39),Z5443,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2689,(R (R Z6891 u34 34) u98 98),Z2689,Z2689⟩⟩,⟨⟨Z596,Z3649,Z7772,Z596⟩,⟨Z1178,(R (R Z4803 u8 8) u72 72),Z1178,Z1178⟩,⟨(R u108 Z2197 108),(R Z5757 u120 120),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z2874,Z7027,Z2874,Z2874⟩⟩,⟨⟨Z759,Z3881,Z759,Z759⟩,⟨(R Z1356 u94 94),(R (R Z4901 u8 8) u72 72),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2389,(R (R Z6456 u34 34) u98 98),Z2389,Z2389⟩,⟨Z3089,(R (R Z7254 u34 34) u98 98),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3282,(R (R Z7526 u34 34) u98 98),(R u1 Z89 1)⟩,⟨(R u27 Z941 27),Z4448,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u27 Z1560 27),(R Z5264 u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2600,Z6809,Z2600,Z2600⟩⟩,⟨⟨Z463,Z3475,Z7674,Z463⟩,⟨Z1096,(R (R Z4740 u8 8) u72 72),Z1096,Z1096⟩,⟨Z1851,Z5496,Z1851,Z1851⟩,⟨(R u101 Z2746 101),Z6937,(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨(R u77 Z648 77),Z3752,Z7810,(R u77 Z648 77)⟩,⟨Z1198,(R (R Z4827 u8 8) u72 72),Z1198,Z1198⟩,⟨(R u108 Z2257 108),Z5855,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2932 121),(R (R (R Z7118 u34 34) u94 94) u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z787,(R (R Z4016 u8 8) u72 72),Z787,Z787⟩,⟨(R u91 Z1387 91),(R Z5053 u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2434 u103 103),(R (R Z6556 u34 34) u98 98),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R u121 Z3142 121),Z7284,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨Z139,(R Z3311 u120 120),Z7569,Z139⟩,⟨Z1000,Z4516,Z1000,Z1000⟩,⟨Z1606,(R Z5348 u120 120),Z1606,Z1606⟩,⟨Z2645,(R (R Z6840 u34 34) u98 98),Z2645,Z2645⟩⟩,⟨⟨Z499,Z3531,(R Z7719 u94 94),Z499⟩,⟨Z1112,(R (R Z4762 u8 8) u72 72),Z1112,Z1112⟩,⟨(R u38 (R u37 Z1913 37) 38),(R Z5604 u120 120),(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨(R (R Z2805 u102 102) u120 120),(R (R Z6972 u34 34) u98 98),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z686,Z3792,Z7845,Z686⟩,⟨(R Z1224 u8 8),(R (R Z4854 u8 8) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u108 Z2274 108),(R (R Z6061 u34 34) u98 98),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 Z2950 57),Z7169,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z824 u72 72),Z4116,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1421 91),Z5091,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2462 108),Z6625,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3192,Z7431,Z3192,Z3192⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3246,Z7466,(R u1 Z15 1)⟩,⟨Z904,Z4304,Z904,Z904⟩,⟨(R Z1495 u94 94),Z5154,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2485,Z6722,Z2485,Z2485⟩⟩,⟨⟨(R (R Z268 u5 5) u8 8),Z3372,Z7607,(R (R Z268 u5 5) u8 8)⟩,⟨Z1030,Z4616,Z1030,Z1030⟩,⟨(R Z1654 u94 94),(R Z5408 u120 120),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2665,Z6872,Z2665,Z2665⟩⟩,⟨⟨(R u91 Z557 91),Z3599,(R (R Z7758 u34 34) u98 98),(R u91 Z557 91)⟩,⟨Z1148,(R (R Z4789 u8 8) u72 72),Z1148,Z1148⟩,⟨(R (R Z2141 u34 34) u44 44),Z5724,(R (R Z2141 u34 34) u44 44),(R (R Z2141 u34 34) u44 44)⟩,⟨Z2862,Z7003,Z2862,Z2862⟩⟩,⟨⟨Z731,Z3862,Z731,Z731⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4886 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2365,(R (R Z6312 u34 34) u98 98),Z2365,Z2365⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7232,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3270,(R Z7501 u94 94),(R u1 Z38 1)⟩,⟨Z925,Z4380,Z925,Z925⟩,⟨Z1517,Z5190,Z1517,Z1517⟩,⟨Z2568,Z6784,Z2568,Z2568⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3425,(R (R Z7647 u34 34) u98 98),(R (R Z352 u69 69) u103 103)⟩,⟨(R (R Z1066 u5 5) u53 53),Z4700,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨(R Z1812 u103 103),Z5467,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2696 u120 120),Z6905,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z603,Z3691,Z7784,Z603⟩,⟨Z1183,(R (R Z4810 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u108 Z2205 108),Z5776,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z2878,Z7049,Z2878,Z2878⟩⟩,⟨⟨(R u77 Z764 77),Z3887,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u27 Z1364 27),Z4908,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R (R Z2404 u39 39) u45 45),(R Z6512 u94 94),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨(R u108 Z3095 108),Z7260,(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3288,(R (R Z7530 u34 34) u98 98),(R u1 Z99 1)⟩,⟨(R u91 Z967 91),Z4464,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u27 Z1570 27),Z5297,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2619,Z6816,Z2619,Z2619⟩⟩,⟨⟨Z475,Z3493,Z7680,Z475⟩,⟨Z1100,(R (R Z4750 u8 8) u72 72),Z1100,Z1100⟩,⟨(R u108 Z1861 108),(R Z5503 u120 120),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u38 Z2767 38),Z6946,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u77 Z660 77),Z3757,Z7815,(R u77 Z660 77)⟩,⟨Z1202,(R (R Z4836 u8 8) u72 72),Z1202,Z1202⟩,⟨(R u108 Z2261 108),(R Z5863 u120 120),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2936 121),(R (R Z7128 u34 34) u98 98),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4032 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1391 91),Z5072,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2439,(R (R Z6560 u34 34) u98 98),Z2439,Z2439⟩,⟨(R u121 Z3150 121),Z7403,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z3315 u120 120),(R (R (R Z7578 u34 34) u94 94) u98 98),(R Z163 u8 8)⟩,⟨Z1005,Z4532,Z1005,Z1005⟩,⟨Z1621,(R Z5369 u120 120),Z1621,Z1621⟩,⟨Z2649,(R (R Z6845 u34 34) u98 98),Z2649,Z2649⟩⟩,⟨⟨Z507,Z3550,(R (R Z7735 u34 34) u98 98),Z507⟩,⟨Z1119,(R (R Z4766 u8 8) u72 72),Z1119,Z1119⟩,⟨(R u38 Z2025 38),(R Z5634 u120 120),(R u38 Z2025 38),(R u38 Z2025 38)⟩,⟨Z2815,Z6979,Z2815,Z2815⟩⟩,⟨⟨Z690,Z3818,Z7850,Z690⟩,⟨Z1228,(R (R Z4858 u8 8) u72 72),Z1228,Z1228⟩,⟨(R u101 Z2310 101),Z6070,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2954 57),Z7194,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z828 u72 72),Z4180,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1425 91),Z5100,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2466 108),Z6663,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3201,(R Z7440 u94 94),Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3257,Z7476,(R u65 Z22 65)⟩,⟨Z908,Z4320,Z908,Z908⟩,⟨Z1504,(R Z5174 u120 120),Z1504,Z1504⟩,⟨(R u121 Z2523 121),Z6730,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3378,Z7620,(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1034,Z4644,Z1034,Z1034⟩,⟨(R Z1658 u94 94),(R Z5412 u120 120),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2672,Z6876,Z2672,Z2672⟩⟩,⟨⟨Z566,Z3613,(R (R Z7762 u34 34) u98 98),Z566⟩,⟨Z1158,(R (R (R Z4795 u8 8) u72 72) u120 120),Z1158,Z1158⟩,⟨(R u108 Z2155 108),Z5736,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z2866,Z7012,Z2866,Z2866⟩⟩,⟨⟨Z749,Z3868,Z749,Z749⟩,⟨Z1328,(R (R (R Z4890 u8 8) u72 72) u120 120),Z1328,Z1328⟩,⟨Z2374,Z6332,Z2374,Z2374⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7238 u34 34) u94 94) u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3274,Z7506,(R u65 Z62 65)⟩,⟨Z929,(R Z4408 u120 120),Z929,Z929⟩,⟨Z1521,Z5198,Z1521,Z1521⟩,⟨Z2580,(R Z6795 u94 94),Z2580,Z2580⟩⟩,⟨⟨(R u65 Z434 65),Z3439,(R (R Z7651 u34 34) u98 98),(R u65 Z434 65)⟩,⟨Z1077,(R Z4716 u120 120),Z1077,Z1077⟩,⟨(R Z1817 u103 103),Z5481,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u101 Z2729 101),Z6909,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u108 Z607 108),Z3713,Z7790,(R u108 Z607 108)⟩,⟨Z1188,(R (R Z4814 u8 8) u72 72),Z1188,Z1188⟩,⟨Z2222,(R Z5785 u120 120),Z2222,Z2222⟩,⟨Z2885,(R (R Z7085 u34 34) u98 98),Z2885,Z2885⟩⟩,⟨⟨Z770,(R (R Z3984 u8 8) u72 72),Z770,Z770⟩,⟨(R u91 Z1378 91),Z4953,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2414,(R (R Z6538 u34 34) u98 98),Z2414,Z2414⟩,⟨Z3105,Z7270,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3294,Z7554,(R u65 Z116 65)⟩,⟨(R u91 Z977 91),Z4480,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u91 Z1585 91),Z5322,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2627,Z6823,Z2627,Z2627⟩⟩,⟨⟨Z482,Z3510,(R (R (R Z7691 u34 34) u94 94) u98 98),Z482⟩,⟨Z1104,(R (R Z4754 u8 8) u72 72),Z1104,Z1104⟩,⟨(R Z1867 u98 98),Z5535,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2784,Z6956,Z2784,Z2784⟩⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z3763,Z7835,(R u77 (R Z668 u69 69) 77)⟩,⟨Z1208,(R (R Z4844 u8 8) u72 72),Z1208,Z1208⟩,⟨(R u108 Z2265 108),(R Z5871 u120 120),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2941 121),(R (R Z7133 u34 34) u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4048 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1397 27),Z5078,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2449,(R (R Z6566 u34 34) u98 98),Z2449,Z2449⟩,⟨Z3173,Z7415,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3320,(R Z7586 u94 94),(R Z167 u8 8)⟩,⟨Z1013,Z4548,Z1013,Z1013⟩,⟨Z1628,Z5377,Z1628,Z1628⟩,⟨Z2653,Z6851,Z2653,Z2653⟩⟩,⟨⟨Z511,Z3568,(R (R Z7739 u34 34) u98 98),Z511⟩,⟨Z1127,(R (R Z4773 u8 8) u72 72),Z1127,Z1127⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),(R Z5649 u120 120),(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨(R (R Z2830 u39 39) u53 53),(R Z6986 u94 94),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨(R u77 Z699 77),Z3823,(R u77 Z699 77),(R u77 Z699 77)⟩,⟨(R Z1249 u120 120),(R (R Z4865 u8 8) u72 72),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u101 (R u77 Z2317 77) 101),Z6090,(R u101 (R u77 Z2317 77) 101),(R u101 (R u77 Z2317 77) 101)⟩,⟨(R u121 Z2974 121),(R (R Z7205 u34 34) u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4212,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1429 91),Z5125,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2470,Z6694,Z2470,Z2470⟩,⟨(R Z3208 u94 94),(R (R Z7448 u34 34) u98 98),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3262,Z7482,(R u65 Z27 65)⟩,⟨Z913,Z4344,Z913,Z913⟩,⟨Z1508,Z5178,Z1508,Z1508⟩,⟨Z2541,Z6750,Z2541,Z2541⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3386,Z7628,(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1038,Z4668,Z1038,Z1038⟩,⟨Z1765,Z5432,Z1765,Z1765⟩,⟨Z2682,Z6880,Z2682,Z2682⟩⟩,⟨⟨(R Z589 u44 44),Z3620,(R (R Z7766 u34 34) u98 98),(R Z589 u44 44)⟩,⟨Z1168,(R (R Z4799 u8 8) u72 72),Z1168,Z1168⟩,⟨(R Z2168 u98 98),(R Z5749 u120 120),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2870,Z7023,Z2870,Z2870⟩⟩,⟨⟨(R u77 Z754 77),Z3876,(R u77 Z754 77),(R u77 Z754 77)⟩,⟨Z1347,(R (R Z4895 u8 8) u72 72),Z1347,Z1347⟩,⟨(R Z2380 u102 102),(R Z6406 u94 94),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3074,(R (R Z7249 u34 34) u98 98),Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3278,(R Z7519 u94 94),(R u65 Z67 65)⟩,⟨Z933,Z4424,Z933,Z933⟩,⟨Z1526,Z5215,Z1526,Z1526⟩,⟨(R Z2591 u98 98),Z6801,(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z3470,Z7662,(R u77 (R u65 Z450 65) 77)⟩,⟨(R Z1092 u69 69),Z4732,(R Z1092 u69 69),(R Z1092 u69 69)⟩,⟨Z1828,Z5492,Z1828,Z1828⟩,⟨(R u101 Z2738 101),Z6914,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u108 Z611 108),Z3724,Z7796,(R u108 Z611 108)⟩,⟨Z1194,(R (R Z4821 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u108 Z2253 108),(R Z5849 u120 120),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z2924 57),Z7099,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z780,(R (R Z4000 u8 8) u72 72),Z780,Z780⟩,⟨(R u91 Z1382 91),Z4965,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2429 u103 103),(R (R Z6548 u34 34) u98 98),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨(R u121 Z3132 121),Z7280,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3302,Z7559,(R u65 Z126 65)⟩,⟨Z985,(R Z4500 u120 120),Z985,Z985⟩,⟨(R u91 Z1592 91),Z5333,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2639,(R Z6833 u94 94),Z2639,Z2639⟩⟩,⟨⟨Z491,Z3521,(R (R (R Z7695 u34 34) u94 94) u98 98),Z491⟩,⟨Z1108,(R (R Z4758 u8 8) u72 72),Z1108,Z1108⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),Z5596,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,⟨(R (R Z2800 u102 102) u120 120),Z6965,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z682,Z3783,Z7839,Z682⟩,⟨Z1216,(R (R Z4849 u8 8) u72 72),Z1216,Z1216⟩,⟨(R u108 Z2269 108),Z6012,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2946,Z7150,Z2946,Z2946⟩⟩,⟨⟨Z813,Z4080,Z813,Z813⟩,⟨(R u27 Z1401 27),(R Z5084 u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2456 u44 44),Z6588,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3180,(R (R Z7424 u34 34) u98 98),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3339,(R (R Z7592 u34 34) u98 98),(R Z188 u72 72)⟩,⟨Z1019,(R Z4576 u120 120),Z1019,Z1019⟩,⟨Z1640,(R Z5386 u120 120),Z1640,Z1640⟩,⟨Z2657,Z6857,Z2657,Z2657⟩⟩,⟨⟨Z534,Z3574,(R (R Z7744 u34 34) u98 98),Z534⟩,⟨Z1134,(R (R Z4781 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u57 Z2067 57),Z5674,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2850,(R (R Z6993 u34 34) u98 98),Z2850,Z2850⟩⟩,⟨⟨(R u77 Z706 77),Z3829,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R (R Z4872 u8 8) u72 72) u120 120),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2341,(R (R Z6130 u34 34) u98 98),Z2341,Z2341⟩,⟨(R u121 Z2978 121),Z7213,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u65 Z872 65),Z4260,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1449,Z5136,Z1449,Z1449⟩,⟨(R u108 Z2474 108),Z6704,(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3219,(R (R Z7452 u34 34) u98 98),Z3219,Z3219⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3240,Z7463,(R u1 Z6 1)⟩,⟨Z896,Z4292,Z896,Z896⟩,⟨(R u77 Z1487 77),Z5146,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R u108 Z2479 108),Z6719,(R u108 Z2479 108),(R u108 Z2479 108)⟩⟩,⟨⟨(R Z193 u72 72),Z3355,Z7599,(R Z193 u72 72)⟩,⟨Z1027,Z4604,Z1027,Z1027⟩,⟨Z1651,Z5403,Z1651,Z1651⟩,⟨Z2662,Z6869,Z2662,Z2662⟩⟩,⟨⟨(R u91 Z550 91),Z3593,(R (R Z7755 u34 34) u98 98),(R u91 Z550 91)⟩,⟨Z1144,(R (R Z4786 u8 8) u72 72),Z1144,Z1144⟩,⟨Z2117,Z5700,Z2117,Z2117⟩,⟨(R Z2858 u103 103),(R (R Z6999 u34 34) u98 98),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R Z723 u94 94),Z3859,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4883 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2352 u45 45),(R (R Z6196 u34 34) u98 98),(R Z2352 u45 45),(R Z2352 u45 45)⟩,⟨Z2998,Z7222,Z2998,Z2998⟩⟩⟩,⟨⟨⟨Z35,Z3267,Z7492,Z35⟩,⟨Z922,Z4364,Z922,Z922⟩,⟨Z1513,(R Z5187 u120 120),Z1513,Z1513⟩,⟨Z2563,Z6763,Z2563,Z2563⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z3415,(R (R Z7643 u34 34) u98 98),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨Z1044,Z4688,Z1044,Z1044⟩,⟨(R (R Z1791 u33 33) u39 39),Z5452,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨Z2693,Z6895,Z2693,Z2693⟩⟩,⟨⟨(R u108 Z598 108),Z3651,Z7775,(R u108 Z598 108)⟩,⟨Z1180,(R (R Z4806 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u108 Z2198 108),(R Z5770 u120 120),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z2875,Z7028,Z2875,Z2875⟩⟩,⟨⟨Z760,Z3882,Z760,Z760⟩,⟨Z1357,(R (R Z4902 u8 8) u72 72),Z1357,Z1357⟩,⟨Z2392,Z6488,Z2392,Z2392⟩,⟨(R u108 Z3090 108),(R (R Z7255 u34 34) u98 98),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3283,(R (R Z7527 u34 34) u98 98),(R u1 Z90 1)⟩,⟨(R u27 Z945 27),Z4452,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u27 Z1564 27),Z5282,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2606,Z6810,Z2606,Z2606⟩⟩,⟨⟨Z469,Z3488,Z7675,Z469⟩,⟨Z1097,(R (R (R Z4747 u8 8) u72 72) u120 120),Z1097,Z1097⟩,⟨(R u108 Z1852 108),Z5497,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2753,Z6938,Z2753,Z2753⟩⟩,⟨⟨(R u77 Z651 77),Z3754,Z7812,(R u77 Z651 77)⟩,⟨Z1199,(R (R Z4828 u8 8) u72 72),Z1199,Z1199⟩,⟨(R u108 Z2258 108),Z5856,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2933 121),(R Z7119 u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z793,(R (R Z4020 u8 8) u72 72),Z793,Z793⟩,⟨(R u91 Z1388 91),Z5065,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2435,(R (R Z6557 u34 34) u98 98),Z2435,Z2435⟩,⟨(R u121 Z3143 121),Z7292,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨Z141,(R Z3312 u120 120),Z7570,Z141⟩,⟨Z1001,Z4520,Z1001,Z1001⟩,⟨Z1614,Z5354,Z1614,Z1614⟩,⟨Z2646,(R (R Z6842 u34 34) u98 98),Z2646,Z2646⟩⟩,⟨⟨Z501,Z3545,(R Z7721 u94 94),Z501⟩,⟨Z1113,(R (R Z4763 u8 8) u72 72),Z1113,Z1113⟩,⟨(R u38 (R u37 Z1914 37) 38),Z5606,(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨Z2806,Z6976,Z2806,Z2806⟩⟩,⟨⟨Z687,Z3799,Z7846,Z687⟩,⟨(R Z1225 u8 8),(R (R (R Z4855 u8 8) u72 72) u120 120),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u108 Z2275 108),(R (R Z6062 u34 34) u98 98),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 Z2951 57),Z7188,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z825 u72 72),Z4140,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1422 91),Z5093,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2463,Z6628,Z2463,Z2463⟩,⟨Z3195,(R (R (R Z7434 u34 34) u94 94) u98 98),Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3247,Z7467,(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z905,Z4308,Z905,Z905⟩,⟨Z1501,Z5165,Z1501,Z1501⟩,⟨(R u57 Z2490 57),Z6726,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z290,Z3373,Z7610,Z290⟩,⟨Z1031,Z4620,Z1031,Z1031⟩,⟨(R Z1655 u94 94),Z5409,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2666,Z6873,Z2666,Z2666⟩⟩,⟨⟨(R u91 Z558 91),Z3602,(R (R Z7759 u34 34) u98 98),(R u91 Z558 91)⟩,⟨Z1151,(R (R Z4792 u8 8) u72 72),Z1151,Z1151⟩,⟨(R u108 Z2144 108),Z5732,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2863,Z7004,Z2863,Z2863⟩⟩,⟨⟨Z733,Z3863,Z733,Z733⟩,⟨Z1307,(R (R Z4887 u8 8) u72 72),Z1307,Z1307⟩,⟨Z2367,Z6318,Z2367,Z2367⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7233,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3271,(R (R Z7502 u34 34) u98 98),(R u1 Z40 1)⟩,⟨Z926,Z4388,Z926,Z926⟩,⟨Z1518,Z5192,Z1518,Z1518⟩,⟨Z2571,Z6787,Z2571,Z2571⟩⟩,⟨⟨Z406,Z3433,(R (R Z7648 u34 34) u98 98),Z406⟩,⟨(R (R Z1067 u5 5) u53 53),Z4704,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨(R Z1813 u103 103),(R Z5469 u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2697,(R Z6906 u94 94),Z2697,Z2697⟩⟩,⟨⟨(R u108 Z604 108),Z3694,Z7786,(R u108 Z604 108)⟩,⟨Z1184,(R (R Z4811 u8 8) u72 72),Z1184,Z1184⟩,⟨Z2207,Z5780,Z2207,Z2207⟩,⟨Z2879,(R (R Z7072 u34 34) u98 98),Z2879,Z2879⟩⟩,⟨⟨(R u77 Z765 77),Z3891,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u27 Z1365 27),Z4910,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R (R Z2406 u39 39) u45 45),(R (R Z6534 u34 34) u98 98),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3096,Z7262,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3289,Z7533,(R u1 Z101 1)⟩,⟨(R u91 Z970 91),Z4468,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u27 Z1571 27),(R Z5309 u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2621,Z6817,Z2621,Z2621⟩⟩,⟨⟨Z478,Z3495,Z7683,Z478⟩,⟨Z1101,(R (R Z4751 u8 8) u72 72),Z1101,Z1101⟩,⟨(R u108 Z1862 108),(R Z5504 u120 120),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2768,Z6947,Z2768,Z2768⟩⟩,⟨⟨(R u77 Z663 77),Z3758,Z7817,(R u77 Z663 77)⟩,⟨Z1203,(R (R Z4838 u8 8) u72 72),Z1203,Z1203⟩,⟨(R u108 Z2262 108),(R Z5865 u120 120),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2938 121),(R (R Z7129 u34 34) u98 98),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z800,(R (R (R Z4036 u8 8) u72 72) u120 120),Z800,Z800⟩,⟨(R u91 Z1393 91),Z5073,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2443,(R (R Z6561 u34 34) u98 98),Z2443,Z2443⟩,⟨Z3155,Z7405,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z3316 u120 120),(R Z7579 u94 94),(R Z164 u8 8)⟩,⟨Z1006,Z4536,Z1006,Z1006⟩,⟨Z1622,Z5373,Z1622,Z1622⟩,⟨Z2650,(R (R Z6846 u34 34) u98 98),Z2650,Z2650⟩⟩,⟨⟨Z508,Z3551,(R (R Z7736 u34 34) u98 98),Z508⟩,⟨Z1122,(R (R Z4767 u8 8) u72 72),Z1122,Z1122⟩,⟨Z2028,Z5636,Z2028,Z2028⟩,⟨Z2824,Z6980,Z2824,Z2824⟩⟩,⟨⟨Z691,Z3820,Z7851,Z691⟩,⟨Z1229,(R (R Z4862 u8 8) u72 72),Z1229,Z1229⟩,⟨(R u101 (R u77 Z2311 77) 101),Z6080,(R u101 (R u77 Z2311 77) 101),(R u101 (R u77 Z2311 77) 101)⟩,⟨(R u57 Z2955 57),Z7198,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z829 u72 72),Z4184,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1426 91),Z5115,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2467 108),Z6672,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3205,(R (R Z7444 u34 34) u98 98),Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3258,Z7477,(R u65 Z23 65)⟩,⟨Z909,Z4324,Z909,Z909⟩,⟨Z1505,Z5175,Z1505,Z1505⟩,⟨(R u121 Z2525 121),Z6734,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3382,Z7621,(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1035,Z4652,Z1035,Z1035⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5413 u120 120),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2675,Z6877,Z2675,Z2675⟩⟩,⟨⟨Z570,Z3614,(R (R Z7763 u34 34) u98 98),Z570⟩,⟨Z1163,(R (R Z4796 u8 8) u72 72),Z1163,Z1163⟩,⟨(R u108 Z2156 108),Z5737,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨Z2867,Z7014,Z2867,Z2867⟩⟩,⟨⟨(R u77 Z751 77),Z3873,(R u77 Z751 77),(R u77 Z751 77)⟩,⟨Z1329,(R (R Z4891 u8 8) u72 72),Z1329,Z1329⟩,⟨(R Z2376 u102 102),Z6340,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7244 u94 94),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3275,Z7509,(R u65 Z63 65)⟩,⟨Z930,Z4412,Z930,Z930⟩,⟨Z1523,Z5199,Z1523,Z1523⟩,⟨Z2585,(R (R Z6796 u34 34) u98 98),Z2585,Z2585⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z3456,Z7654,(R u77 (R u65 Z437 65) 77)⟩,⟨Z1083,(R Z4720 u120 120),Z1083,Z1083⟩,⟨Z1818,Z5487,Z1818,Z1818⟩,⟨(R u101 Z2732 101),Z6911,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z608,Z3715,Z7791,Z608⟩,⟨Z1189,(R (R Z4815 u8 8) u72 72),Z1189,Z1189⟩,⟨(R u108 Z2250 108),(R Z5803 u120 120),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2915 57),Z7086,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z775,(R (R Z3988 u8 8) u72 72),Z775,Z775⟩,⟨(R u91 Z1379 91),Z4954,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2418,(R (R Z6539 u34 34) u98 98),Z2418,Z2418⟩,⟨(R u57 Z3106 57),Z7271,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3296,Z7555,(R u65 Z117 65)⟩,⟨(R u91 Z979 91),Z4484,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u91 Z1586 91),(R Z5323 u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2630,Z6826,Z2630,Z2630⟩⟩,⟨⟨Z484,Z3512,(R (R (R Z7692 u34 34) u94 94) u98 98),Z484⟩,⟨Z1105,(R (R Z4755 u8 8) u72 72),Z1105,Z1105⟩,⟨(R u101 Z1898 101),(R Z5538 u120 120),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2786,Z6959,Z2786,Z2786⟩⟩,⟨⟨(R u77 (R Z669 u69 69) 77),Z3775,Z7836,(R u77 (R Z669 u69 69) 77)⟩,⟨Z1210,(R (R (R Z4845 u8 8) u72 72) u120 120),Z1210,Z1210⟩,⟨(R u108 Z2266 108),(R (R Z5990 u34 34) u98 98),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2942 121),(R (R Z7134 u34 34) u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z806,Z4052,Z806,Z806⟩,⟨(R u27 Z1398 27),Z5079,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2450,(R (R Z6568 u34 34) u98 98),Z2450,Z2450⟩,⟨Z3174,Z7417,Z3174,Z3174⟩⟩⟩,⟨⟨⟨Z175,Z3321,(R (R Z7588 u34 34) u98 98),Z175⟩,⟨Z1014,Z4552,Z1014,Z1014⟩,⟨Z1630,(R Z5378 u120 120),Z1630,Z1630⟩,⟨Z2654,Z6852,Z2654,Z2654⟩⟩,⟨⟨(R u27 Z518 27),Z3569,(R (R Z7740 u34 34) u98 98),(R u27 Z518 27)⟩,⟨Z1128,(R (R Z4776 u8 8) u72 72),Z1128,Z1128⟩,⟨(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R Z5659 u120 120),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R Z2831 u39 39),(R Z6988 u94 94),(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨(R u77 Z701 77),Z3824,(R u77 Z701 77),(R u77 Z701 77)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z4866 u8 8) u72 72),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u101 (R u77 Z2320 77) 101),Z6092,(R u101 (R u77 Z2320 77) 101),(R u101 (R u77 Z2320 77) 101)⟩,⟨(R u121 Z2975 121),Z7207,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u65 Z862 65),Z4228,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨(R u91 Z1430 91),Z5127,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2471,Z6696,Z2471,Z2471⟩,⟨(R Z3209 u94 94),(R (R Z7449 u34 34) u98 98),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3263,Z7483,(R u65 Z31 65)⟩,⟨Z914,Z4348,Z914,Z914⟩,⟨Z1509,(R Z5179 u120 120),Z1509,Z1509⟩,⟨Z2548,(R (R Z6754 u34 34) u98 98),Z2548,Z2548⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3388,Z7629,(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1039,Z4672,Z1039,Z1039⟩,⟨Z1773,Z5436,Z1773,Z1773⟩,⟨Z2683,Z6881,Z2683,Z2683⟩⟩,⟨⟨Z592,Z3642,(R (R Z7767 u34 34) u98 98),Z592⟩,⟨Z1175,(R (R Z4800 u8 8) u72 72),Z1175,Z1175⟩,⟨Z2170,Z5750,Z2170,Z2170⟩,⟨Z2871,Z7024,Z2871,Z2871⟩⟩,⟨⟨Z755,Z3877,Z755,Z755⟩,⟨Z1353,(R (R (R Z4898 u8 8) u72 72) u120 120),Z1353,Z1353⟩,⟨(R Z2381 u102 102),(R (R Z6410 u34 34) u98 98),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R Z3075 u44 44),(R (R Z7251 u34 34) u98 98),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3279,(R (R Z7522 u34 34) u98 98),(R u65 Z69 65)⟩,⟨Z934,Z4428,Z934,Z934⟩,⟨(R u27 Z1554 27),Z5221,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2592 u98 98),Z6803,(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨Z459,Z3471,Z7663,Z459⟩,⟨(R Z1093 u69 69),(R (R Z4733 u8 8) u72 72),(R Z1093 u69 69),(R Z1093 u69 69)⟩,⟨Z1837,Z5493,Z1837,Z1837⟩,⟨(R u101 Z2740 101),Z6915,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z612,Z3743,Z7803,Z612⟩,⟨Z1195,(R (R (R Z4822 u8 8) u72 72) u120 120),Z1195,Z1195⟩,⟨(R u108 Z2254 108),Z5851,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z2929 57),Z7103,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z781,(R (R Z4004 u8 8) u72 72),Z781,Z781⟩,⟨(R u91 Z1383 91),Z4980,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2430 u103 103),(R (R Z6550 u34 34) u98 98),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨(R u121 Z3136 121),Z7281,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3303,Z7560,(R u65 Z127 65)⟩,⟨Z989,Z4504,Z989,Z989⟩,⟨(R u91 Z1596 91),(R Z5336 u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2641,(R Z6835 u94 94),Z2641,Z2641⟩⟩,⟨⟨Z495,Z3522,(R (R (R Z7696 u34 34) u94 94) u98 98),Z495⟩,⟨Z1109,(R (R Z4759 u8 8) u72 72),Z1109,Z1109⟩,⟨(R u38 (R u37 Z1907 37) 38),Z5598,(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨(R (R Z2802 u102 102) u120 120),Z6968,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨Z683,Z3784,Z7840,Z683⟩,⟨Z1219,(R (R Z4850 u8 8) u72 72),Z1219,Z1219⟩,⟨(R u108 Z2270 108),Z6032,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u57 Z2947 57),Z7158,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z815,Z4096,Z815,Z815⟩,⟨(R u27 Z1402 27),Z5085,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2458 u44 44),Z6612,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3181,Z7426,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3341,(R (R Z7593 u34 34) u98 98),(R Z189 u72 72)⟩,⟨Z1021,Z4584,Z1021,Z1021⟩,⟨Z1641,Z5388,Z1641,Z1641⟩,⟨Z2658,Z6858,Z2658,Z2658⟩⟩,⟨⟨(R u91 Z541 91),Z3577,(R (R Z7745 u34 34) u98 98),(R u91 Z541 91)⟩,⟨Z1137,(R (R Z4782 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u121 Z2093 121),Z5675,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R (R Z2853 u103 103) u120 120),(R (R Z6995 u34 34) u98 98),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨Z708,Z3830,Z708,Z708⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4874 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2342,(R (R Z6132 u34 34) u98 98),Z2342,Z2342⟩,⟨(R u121 Z2979 121),Z7214,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z875 65),Z4264,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨Z1456,Z5138,Z1456,Z1456⟩,⟨Z2475,Z6714,Z2475,Z2475⟩,⟨Z3233,Z7453,Z3233,Z3233⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3241,Z7464,(R u1 Z9 1)⟩,⟨Z898,Z4296,Z898,Z898⟩,⟨(R u77 Z1489 77),Z5151,(R u77 Z1489 77),(R u77 Z1489 77)⟩,⟨(R u108 Z2480 108),(R Z6720 u94 94),(R u108 Z2480 108),(R u108 Z2480 108)⟩⟩,⟨⟨Z247,Z3357,Z7601,Z247⟩,⟨Z1028,(R Z4608 u120 120),Z1028,Z1028⟩,⟨Z1652,(R Z5404 u120 120),Z1652,Z1652⟩,⟨Z2663,Z6870,Z2663,Z2663⟩⟩,⟨⟨(R u91 Z554 91),Z3596,(R (R Z7756 u34 34) u98 98),(R u91 Z554 91)⟩,⟨(R Z1145 u94 94),(R (R Z4787 u8 8) u72 72),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R (R Z2138 u34 34) u44 44),Z5711,(R (R Z2138 u34 34) u44 44),(R (R Z2138 u34 34) u44 44)⟩,⟨Z2860,(R (R Z7000 u34 34) u98 98),Z2860,Z2860⟩⟩,⟨⟨Z724,Z3860,Z724,Z724⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4884 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2358,(R Z6308 u94 94),Z2358,Z2358⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7226,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3268,Z7493,(R u1 Z36 1)⟩,⟨Z923,Z4368,Z923,Z923⟩,⟨Z1515,(R Z5188 u120 120),Z1515,Z1515⟩,⟨(R Z2564 u34 34),(R Z6782 u94 94),(R Z2564 u34 34),(R Z2564 u34 34)⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z3417,(R (R Z7644 u34 34) u98 98),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R Z1063 u5 5),Z4692,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨Z1799,Z5457,Z1799,Z1799⟩,⟨(R Z2694 u120 120),Z6898,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u108 Z600 108),Z3689,Z7782,(R u108 Z600 108)⟩,⟨Z1181,(R (R Z4807 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u108 Z2201 108),Z5774,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z2876,(R (R Z7043 u34 34) u98 98),Z2876,Z2876⟩⟩,⟨⟨(R u77 Z761 77),Z3883,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R Z1358 u94 94),(R (R Z4903 u8 8) u72 72),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2401,(R (R (R Z6494 u34 34) u94 94) u98 98),Z2401,Z2401⟩,⟨(R u108 Z3092 108),(R (R Z7256 u34 34) u98 98),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3284,(R (R Z7528 u34 34) u98 98),(R u1 Z91 1)⟩,⟨(R u27 Z954 27),(R Z4456 u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u27 Z1565 27),Z5293,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2613,Z6813,Z2613,Z2613⟩⟩,⟨⟨Z471,Z3489,Z7676,Z471⟩,⟨Z1098,(R (R Z4748 u8 8) u72 72),Z1098,Z1098⟩,⟨(R u108 Z1853 108),(R Z5499 u120 120),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2764,Z6942,Z2764,Z2764⟩⟩,⟨⟨(R u77 Z654 77),Z3755,Z7813,(R u77 Z654 77)⟩,⟨Z1200,(R (R Z4831 u8 8) u72 72),Z1200,Z1200⟩,⟨(R u108 Z2259 108),(R Z5857 u120 120),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2934 121),(R Z7122 u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z796,(R (R Z4024 u8 8) u72 72),Z796,Z796⟩,⟨(R u91 Z1389 91),Z5066,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2437,(R (R Z6558 u34 34) u98 98),Z2437,Z2437⟩,⟨(R u121 Z3144 121),Z7399,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨Z161,Z3313,Z7572,Z161⟩,⟨Z1002,Z4524,Z1002,Z1002⟩,⟨Z1615,Z5361,Z1615,Z1615⟩,⟨Z2647,(R (R Z6843 u34 34) u98 98),Z2647,Z2647⟩⟩,⟨⟨Z504,Z3546,(R Z7728 u94 94),Z504⟩,⟨Z1114,(R (R (R Z4764 u8 8) u72 72) u120 120),Z1114,Z1114⟩,⟨(R u38 (R u37 Z1915 37) 38),(R Z5613 u120 120),(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨Z2811,Z6977,Z2811,Z2811⟩⟩,⟨⟨Z688,Z3811,Z7847,Z688⟩,⟨(R Z1226 u8 8),(R (R Z4856 u8 8) u72 72),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u101 Z2304 101),(R (R Z6063 u34 34) u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2952 57),(R Z7191 u94 94),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z826,Z4156,Z826,Z826⟩,⟨(R u91 Z1423 91),Z5095,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2464,Z6656,Z2464,Z2464⟩,⟨Z3196,(R Z7435 u94 94),Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3251,Z7474,(R u65 Z19 65)⟩,⟨Z906,Z4312,Z906,Z906⟩,⟨Z1502,Z5171,Z1502,Z1502⟩,⟨(R u121 Z2516 121),Z6727,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3375,Z7618,(R (R Z294 u69 69) u72 72)⟩,⟨Z1032,(R Z4636 u120 120),Z1032,Z1032⟩,⟨(R Z1656 u94 94),Z5410,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2667,Z6874,Z2667,Z2667⟩⟩,⟨⟨Z560,Z3603,(R (R Z7760 u34 34) u98 98),Z560⟩,⟨Z1152,(R (R Z4793 u8 8) u72 72),Z1152,Z1152⟩,⟨(R u108 Z2147 108),(R Z5734 u120 120),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨Z2864,Z7008,Z2864,Z2864⟩⟩,⟨⟨Z734,Z3864,Z734,Z734⟩,⟨Z1321,(R (R Z4888 u8 8) u72 72),Z1321,Z1321⟩,⟨Z2368,Z6320,Z2368,Z2368⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7234,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3272,Z7503,(R u1 Z41 1)⟩,⟨Z927,Z4396,Z927,Z927⟩,⟨Z1519,Z5194,Z1519,Z1519⟩,⟨Z2574,Z6789,Z2574,Z2574⟩⟩,⟨⟨(R u1 Z408 1),Z3434,(R (R Z7649 u34 34) u98 98),(R u1 Z408 1)⟩,⟨(R (R Z1068 u5 5) u53 53),Z4708,(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨(R Z1814 u103 103),Z5470,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2698 u120 120),(R (R Z6907 u34 34) u98 98),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z605,Z3696,Z7787,Z605⟩,⟨Z1186,(R (R Z4812 u8 8) u72 72),Z1186,Z1186⟩,⟨Z2211,(R Z5783 u120 120),Z2211,Z2211⟩,⟨Z2880,Z7082,Z2880,Z2880⟩⟩,⟨⟨(R u77 Z766 77),(R (R Z3976 u8 8) u72 72),(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R u27 Z1371 27),Z4914,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2407 u39 39),(R (R Z6536 u34 34) u98 98),(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨(R u108 Z3098 108),Z7266,(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3291,Z7534,(R u1 Z103 1)⟩,⟨(R u91 Z971 91),Z4472,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1580 91),Z5313,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2623,(R (R Z6819 u34 34) u98 98),Z2623,Z2623⟩⟩,⟨⟨Z480,Z3496,(R (R (R Z7688 u34 34) u94 94) u98 98),Z480⟩,⟨Z1102,(R (R Z4752 u8 8) u72 72),Z1102,Z1102⟩,⟨Z1863,(R Z5505 u120 120),Z1863,Z1863⟩,⟨Z2771,(R (R Z6949 u34 34) u98 98),Z2771,Z2771⟩⟩,⟨⟨(R u77 (R Z665 u69 69) 77),Z3760,Z7833,(R u77 (R Z665 u69 69) 77)⟩,⟨Z1205,(R (R Z4840 u8 8) u72 72),Z1205,Z1205⟩,⟨(R u108 Z2263 108),(R Z5869 u120 120),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2939 121),(R (R Z7131 u34 34) u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4040 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1394,Z5075,Z1394,Z1394⟩,⟨Z2444,(R (R Z6562 u34 34) u98 98),Z2444,Z2444⟩,⟨Z3158,(R (R Z7413 u34 34) u98 98),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z165,Z3317,(R Z7582 u94 94),Z165⟩,⟨Z1008,(R Z4540 u120 120),Z1008,Z1008⟩,⟨Z1624,Z5375,Z1624,Z1624⟩,⟨Z2651,(R (R Z6847 u34 34) u98 98),Z2651,Z2651⟩⟩,⟨⟨Z509,Z3564,(R (R Z7737 u34 34) u98 98),Z509⟩,⟨Z1124,(R (R Z4768 u8 8) u72 72),Z1124,Z1124⟩,⟨(R (R Z2036 u8 8) u39 39),Z5641,(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,⟨(R (R Z2827 u39 39) u53 53),(R (R (R Z6982 u34 34) u94 94) u98 98),(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩,⟨⟨(R Z694 u13 13),Z3821,Z7852,(R Z694 u13 13)⟩,⟨Z1232,(R (R Z4863 u8 8) u72 72),Z1232,Z1232⟩,⟨(R u101 Z2313 101),Z6084,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2956 57),Z7200,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z830,Z4188,Z830,Z830⟩,⟨(R u91 Z1427 91),Z5116,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2468 108),Z6684,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨(R Z3206 u94 94),(R (R Z7445 u34 34) u98 98),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3259,Z7478,(R u65 Z25 65)⟩,⟨Z910,Z4328,Z910,Z910⟩,⟨Z1506,Z5176,Z1506,Z1506⟩,⟨(R u121 Z2529 121),(R (R Z6738 u34 34) u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3384,Z7622,(R (R Z298 u69 69) u102 102)⟩,⟨Z1036,(R Z4660 u120 120),Z1036,Z1036⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5414 u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2676,Z6878,Z2676,Z2676⟩⟩,⟨⟨Z576,Z3616,(R (R Z7764 u34 34) u98 98),Z576⟩,⟨Z1164,(R (R Z4797 u8 8) u72 72),Z1164,Z1164⟩,⟨(R u108 Z2159 108),(R Z5747 u120 120),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z2868,Z7015,Z2868,Z2868⟩⟩,⟨⟨(R u77 Z752 77),Z3874,(R u77 Z752 77),(R u77 Z752 77)⟩,⟨Z1330,(R (R Z4892 u8 8) u72 72),Z1330,Z1330⟩,⟨(R Z2377 u102 102),(R (R Z6362 u34 34) u98 98),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3052,(R Z7246 u94 94),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3276,(R (R (R Z7512 u34 34) u94 94) u98 98),(R u65 Z64 65)⟩,⟨Z931,Z4416,Z931,Z931⟩,⟨Z1524,(R Z5204 u120 120),Z1524,Z1524⟩,⟨(R Z2588 u98 98),Z6797,(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R u65 Z441 65),Z3460,Z7656,(R u65 Z441 65)⟩,⟨(R Z1089 u69 69),Z4724,(R Z1089 u69 69),(R Z1089 u69 69)⟩,⟨Z1824,Z5489,Z1824,Z1824⟩,⟨(R u101 Z2734 101),Z6912,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u108 Z609 108),Z3716,Z7793,(R u108 Z609 108)⟩,⟨Z1190,(R (R Z4816 u8 8) u72 72),Z1190,Z1190⟩,⟨(R u108 Z2251 108),(R Z5839 u120 120),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z2916 57),(R Z7096 u94 94),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z777,(R (R Z3992 u8 8) u72 72),Z777,Z777⟩,⟨(R u91 Z1380 91),Z4955,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2420,(R (R Z6540 u34 34) u98 98),Z2420,Z2420⟩,⟨(R u57 Z3112 57),Z7278,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3297,Z7556,(R u65 Z118 65)⟩,⟨(R u91 Z980 91),Z4488,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u91 Z1590 91),Z5324,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2632,(R (R (R Z6829 u34 34) u94 94) u98 98),Z2632,Z2632⟩⟩,⟨⟨Z485,Z3517,(R (R (R Z7693 u34 34) u94 94) u98 98),Z485⟩,⟨Z1106,(R (R Z4756 u8 8) u72 72),Z1106,Z1106⟩,⟨(R u101 Z1899 101),(R Z5583 u120 120),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2788,(R Z6960 u94 94),Z2788,Z2788⟩⟩,⟨⟨(R u77 (R Z670 u69 69) 77),Z3776,Z7837,(R u77 (R Z670 u69 69) 77)⟩,⟨Z1212,(R (R Z4846 u8 8) u72 72),Z1212,Z1212⟩,⟨(R u108 Z2267 108),(R (R Z5992 u34 34) u98 98),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2943 121),(R (R Z7135 u34 34) u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z807,Z4060,Z807,Z807⟩,⟨(R u27 Z1399 27),Z5081,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2451,Z6570,Z2451,Z2451⟩,⟨Z3178,Z7419,Z3178,Z3178⟩⟩⟩,⟨⟨⟨Z176,Z3326,(R (R Z7589 u34 34) u98 98),Z176⟩,⟨Z1016,Z4556,Z1016,Z1016⟩,⟨Z1631,Z5379,Z1631,Z1631⟩,⟨Z2655,Z6853,Z2655,Z2655⟩⟩,⟨⟨(R u27 Z522 27),Z3570,(R (R Z7742 u34 34) u98 98),(R u27 Z522 27)⟩,⟨Z1131,(R (R Z4777 u8 8) u72 72),Z1131,Z1131⟩,⟨(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),Z5661,(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R (R Z2832 u39 39) u53 53),(R Z6990 u94 94),(R (R Z2832 u39 39) u53 53),(R (R Z2832 u39 39) u53 53)⟩⟩,⟨⟨(R u77 Z702 77),Z3825,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z4867 u8 8) u72 72),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u101 (R u77 Z2322 77) 101),Z6100,(R u101 (R u77 Z2322 77) 101),(R u101 (R u77 Z2322 77) 101)⟩,⟨(R u121 Z2976 121),Z7209,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z866 65),(R Z4240 u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1446,(R Z5134 u120 120),Z1446,Z1446⟩,⟨(R u108 Z2472 108),Z6698,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨(R Z3210 u94 94),(R (R Z7450 u34 34) u98 98),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3264,Z7487,(R u65 Z32 65)⟩,⟨Z918,Z4352,Z918,Z918⟩,⟨Z1510,Z5180,Z1510,Z1510⟩,⟨Z2554,Z6756,Z2554,Z2554⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3390,Z7632,(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1040,Z4676,Z1040,Z1040⟩,⟨(R (R Z1786 u33 33) u39 39),Z5437,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2687,Z6883,Z2687,Z2687⟩⟩,⟨⟨Z593,Z3644,(R (R Z7768 u34 34) u98 98),Z593⟩,⟨Z1176,(R (R Z4801 u8 8) u72 72),Z1176,Z1176⟩,⟨Z2188,Z5751,Z2188,Z2188⟩,⟨Z2872,Z7025,Z2872,Z2872⟩⟩,⟨⟨Z757,Z3879,Z757,Z757⟩,⟨(R Z1354 u94 94),(R (R (R Z4899 u8 8) u72 72) u120 120),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2382,(R (R Z6412 u34 34) u98 98),Z2382,Z2382⟩,⟨(R Z3076 u44 44),(R (R Z7252 u34 34) u98 98),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3280,(R (R Z7523 u34 34) u98 98),(R Z87 u98 98)⟩,⟨Z935,Z4432,Z935,Z935⟩,⟨(R u27 Z1558 27),Z5224,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2593 u98 98),Z6804,(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨Z460,Z3472,Z7665,Z460⟩,⟨(R Z1094 u69 69),(R (R Z4735 u8 8) u72 72),(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨(R u108 Z1849 108),Z5494,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u101 Z2742 101),Z6916,(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨(R u77 Z645 77),Z3745,Z7804,(R u77 Z645 77)⟩,⟨Z1196,(R (R Z4823 u8 8) u72 72),Z1196,Z1196⟩,⟨(R u108 Z2255 108),(R Z5853 u120 120),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2930 121),(R (R Z7108 u34 34) u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z783,(R (R Z4008 u8 8) u72 72),Z783,Z783⟩,⟨(R u91 Z1384 91),Z5003,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2432 u103 103),(R (R Z6552 u34 34) u98 98),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨(R u121 Z3137 121),Z7282,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3306,(R Z7567 u94 94),(R u65 Z129 65)⟩,⟨Z992,Z4508,Z992,Z992⟩,⟨(R u91 Z1597 91),Z5342,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2642,(R Z6837 u94 94),Z2642,Z2642⟩⟩,⟨⟨Z497,Z3524,(R Z7699 u94 94),Z497⟩,⟨Z1110,(R (R Z4760 u8 8) u72 72),Z1110,Z1110⟩,⟨(R u38 (R u37 Z1908 37) 38),Z5599,(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨(R (R Z2803 u102 102) u120 120),Z6970,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨Z684,Z3786,Z7841,Z684⟩,⟨(R Z1222 u8 8),(R (R Z4852 u8 8) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2272 108),Z6044,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 Z2948 57),Z7160,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z819,(R Z4108 u120 120),Z819,Z819⟩,⟨(R u27 Z1403 27),Z5086,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2460 u44 44),Z6618,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3186,Z7428,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3351,(R (R Z7594 u34 34) u98 98),(R Z190 u72 72)⟩,⟨Z1022,Z4588,Z1022,Z1022⟩,⟨Z1642,(R Z5399 u120 120),Z1642,Z1642⟩,⟨Z2659,Z6860,Z2659,Z2659⟩⟩,⟨⟨(R u91 Z544 91),Z3579,(R (R Z7746 u34 34) u98 98),(R u91 Z544 91)⟩,⟨Z1140,(R (R Z4783 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u121 Z2096 121),Z5677,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R Z6996 u34 34) u98 98),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z710,Z3835,Z710,Z710⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4876 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2345,Z6148,Z2345,Z2345⟩,⟨(R u121 Z2980 121),(R (R Z7217 u34 34) u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z878,Z4272,Z878,Z878⟩,⟨Z1469,Z5139,Z1469,Z1469⟩,⟨Z2476,Z6716,Z2476,Z2476⟩,⟨Z3234,Z7455,Z3234,Z3234⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41021 ok41021)
