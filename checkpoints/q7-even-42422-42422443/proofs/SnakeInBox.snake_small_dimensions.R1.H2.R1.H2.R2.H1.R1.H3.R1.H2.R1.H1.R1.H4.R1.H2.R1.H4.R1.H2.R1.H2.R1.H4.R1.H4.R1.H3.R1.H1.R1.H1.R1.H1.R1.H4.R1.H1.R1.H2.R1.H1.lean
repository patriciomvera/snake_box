import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s20768 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138548935098396) (lf 57349) (lf 57349)) (node (lf 11342766243) (lf 8855392020763685584954) (lf 11342766243) (lf 11342766243)) (node (lf 1827015) (lf 108862657576996) (lf 1827015) (lf 1827015)) (lf 8389566565)) (node (node (lf 11544002701) (lf 138550948364346) (lf 11544002701) (lf 11544002701)) (node (lf 1062952877763625100) (lf 87970057289736) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 69825498701911) (lf 8781650074967428808752) (lf 69825498701911) (lf 69825498701911)) (lf 1153061709118423230)) (node (node (lf 1269787) (lf 7822194192156302082076) (lf 1269787) (lf 1269787)) (node (lf 8120639513) (lf 8191147079233580695564) (lf 8120639513) (lf 8120639513)) (lf 1892455) (lf 3326229)) (node (node (lf 52228882882575) (lf 8486457129393218813992) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523341871) (lf 140747421515796) (lf 8523341871) (lf 8523341871)) (lf 62129856929839) (lf 3424615))) (node (node (node (lf 89070240841860) (lf 102265856147496) (lf 89070240841860) (lf 89070240841860)) (node (lf 89464347826477860678565896) (lf 9372026958916594040896) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 121510330785941) (lf 130852890460196) (lf 121510330785941) (lf 121510330785941)) (lf 13872528070710125199416)) (node (node (lf 945840594210685075) (lf 139652204838996) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 35737416622121) (lf 129751499767816) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510338129) (lf 127556637229126) (lf 6510338129) (lf 6510338129)) (lf 70926889590849)) (node (node (lf 33537051025429) (lf 8264979100320919928860) (lf 33537051025429) (lf 33537051025429)) (node (lf 138001394393243) (lf 9445732841830971326476) (lf 138001394393243) (lf 138001394393243)) (lf 57731273498665) (lf 3375401)) (node (node (lf 10625756950164884652056) (lf 9298275998224501112872) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 70922862469153) (lf 8117360110635189665818) (lf 70922862469153) (lf 70922862469153)) (lf 62129856913489) (lf 3482023))) (node (node (node (lf 1543626759) (lf 125355869110316) (lf 1543626759) (lf 1543626759)) (node (lf 128105521160329) (lf 9150612004428334268512) (lf 128105521160329) (lf 128105521160329)) (node (lf 794711) (lf 1802332) (lf 794711) (lf 794711)) (lf 2072701)) (node (node (lf 7822230220957885309074) (lf 138553901154406) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 864788446912544936) (lf 78074720927756) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 123710025113761) (lf 129757271130206) (lf 123710025113761) (lf 123710025113761)) (lf 141304224751857)) (node (node (lf 88521223397525) (lf 8855464061865049227292) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738221977645) (lf 108861181181966) (lf 35738221977645) (lf 35738221977645)) (lf 8121032745) (lf 3359035)) (node (node (lf 11208532131) (lf 8265105209906579554348) (lf 11208532131) (lf 11208532131)) (node (lf 106115288670369) (lf 8781641055673546145818) (lf 106115288670369) (lf 106115288670369)) (lf 132507192107185) (lf 3359103))) (node (node (node (lf 83572078723204) (lf 102266661453876) (lf 83572078723204) (lf 83572078723204)) (node (lf 59926403915789) (lf 9298276032309361573990) (lf 59926403915789) (lf 59926403915789)) (node (lf 53332555767837) (lf 140753058660456) (lf 53332555767837) (lf 53332555767837)) (lf 141304224522429)) (node (node (lf 2214797333) (lf 7822131141761518780444) (lf 2214797333) (lf 2214797333)) (node (lf 516153) (lf 87970325725196) (lf 516153) (lf 516153)) (node (lf 1876069) (lf 9445732879214366670928) (lf 1876069) (lf 1876069)) (lf 3227913)) (node (node (lf 103914386137229) (lf 9297942726354516951070) (lf 103914386137229) (lf 103914386137229)) (node (lf 139101174472885) (lf 8117288049742616723476) (lf 139101174472885) (lf 139101174472885)) (lf 62129722662957) (lf 3293521)) (node (node (lf 125906229469349) (lf 9150539919346505515054) (lf 125906229469349) (lf 125906229469349)) (node (lf 126458200121478) (lf 108862389141536) (lf 126458200121478) (lf 126458200121478)) (lf 9445818464106941382832) (lf 86871619387416)))) (node (node (node (node (lf 155655) (lf 95668115193886) (lf 155655) (lf 155655)) (node (lf 11745419427) (lf 9298185936127558189114) (lf 11745419427) (lf 11745419427)) (node (lf 1826959) (lf 129753378816036) (lf 1826959) (lf 1826959)) (lf 16980582645)) (node (node (lf 1215997189164187654) (lf 123158187999296) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 61026049777679) (lf 6493992579054663139336) (lf 61026049777679) (lf 61026049777679)) (node (lf 69825364418591) (lf 120958896275516) (lf 69825364418591) (lf 69825364418591)) (lf 70927023841401)) (node (node (lf 85232590957988797898440714) (lf 9150359765465805717532) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16711622837) (lf 8560136003903971360780) (lf 16711622837) (lf 16711622837)) (lf 13208364209916567142438) (lf 3277083)) (node (node (lf 122606352326811) (lf 9150593959243499175976) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953575583) (lf 6051252716781923729434) (lf 12953575583) (lf 12953575583)) (lf 69826438324271) (lf 3195245))) (node (node (node (lf 2483101701) (lf 126455112319016) (lf 2483101701) (lf 2483101701)) (node (lf 97318121824393) (lf 8486511196778003169364) (lf 97318121824393) (lf 97318121824393)) (node (lf 134154714497172) (lf 1441840) (lf 134154714497172) (lf 134154714497172)) (lf 1153058410180968632)) (node (node (lf 83418980732527781374738436) (lf 125359358771296) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62125695672361) (lf 8560136001704948105224) (lf 62125695672361) (lf 62125695672361)) (node (lf 53332689952801) (lf 120960238452816) (lf 53332689952801) (lf 53332689952801)) (lf 70926621089889)) (node (node (lf 51131384569883) (lf 7896161312436369653788) (lf 51131384569883) (lf 51131384569883)) (node (lf 137451571470490) (lf 90169483231246) (lf 137451571470490) (lf 137451571470490)) (lf 8121032807) (lf 3178801)) (node (node (lf 123705863954589) (lf 7084360466799689891884) (lf 123705863954589) (lf 123705863954589)) (node (lf 96718788228421268019740704) (lf 8560136011600552755226) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 62129856716849) (lf 3408249))) (node (node (node (lf 10134560903) (lf 139649520484396) (lf 10134560903) (lf 10134560903)) (node (lf 8560118005452542083208) (lf 9298276029010826690656) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 794709) (lf 1949806) (lf 794709) (lf 794709)) (lf 70926889361469)) (node (node (lf 2080579607) (lf 139654083887216) (lf 2080579607) (lf 2080579607)) (node (lf 1080969475564880040) (lf 81373255860236) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 141302345474209) (lf 130857453863016) (lf 141302345474209) (lf 141302345474209)) (lf 141304224555201)) (node (node (lf 86322065875085) (lf 9150620974244193681436) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723839311901) (lf 129751902421006) (lf 68723839311901) (lf 68723839311901)) (lf 136905372803301) (lf 3375425)) (node (node (lf 1351717) (lf 9298167914032467279916) (lf 1351717) (lf 1351717)) (node (lf 7121298999747529801888) (lf 8117306070738196004896) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 132507057856721) (lf 3473791))) (node (node (node (lf 92369178402948) (lf 126455917625396) (lf 92369178402948) (lf 92369178402948)) (node (lf 130304007577765) (lf 9372081028500401651824) (lf 130304007577765) (lf 130304007577765)) (node (lf 12839366271999406669852) (lf 114361021104176) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 139104127525053)) (node (node (lf 84122774184073) (lf 6346436651858344083484) (lf 84122774184073) (lf 84122774184073)) (node (lf 1515671) (lf 6936714439023520940044) (lf 1515671) (lf 1515671)) (node (lf 130307766132963) (lf 9445804950002544263272) (lf 130307766132963) (lf 130307766132963)) (lf 3260685)) (node (node (lf 6936696433977169445004) (lf 8412724190796216795166) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9298023808194401632412) (lf 114359142055956) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 13429734148749317144620) (lf 3244381)) (node (node (lf 125905692565637) (lf 9372080992216517935150) (lf 125905692565637) (lf 125905692565637)) (node (lf 581641) (lf 127554087092256) (lf 581641) (lf 581641)) (lf 2056437) (lf 138548666662936)))) (node (node (node (node (lf 548883) (lf 123155906297886) (lf 548883) (lf 548883)) (node (lf 15503515783) (lf 8265105220901695832128) (lf 15503515783) (lf 15503515783)) (node (lf 184725470445649) (lf 7305757420083579682852) (lf 184725470445649) (lf 184725470445649)) (lf 16980549861)) (node (node (lf 95668115988614) (lf 136352327729216) (lf 95668115988614) (lf 95668115988614)) (node (lf 1071961176731410598) (lf 8707601867903835865096) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 12913288357932668993566) (lf 130854501072956) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 70927023808625)) (node (node (lf 102265051635858) (lf 7822203199355556839452) (lf 102265051635858) (lf 102265051635858)) (node (lf 12416524441) (lf 122055186694156) (lf 12416524441) (lf 12416524441)) (lf 1071984270166999206) (lf 3440927)) (node (node (lf 8191210140627843104918) (lf 9150611973642008690728) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325179) (lf 8117288053041151606810) (lf 17114325179) (lf 17114325179)) (lf 13503584177088541540398) (lf 3162479))) (node (node (node (lf 9463472261) (lf 139649252048936) (lf 9463472261) (lf 9463472261)) (node (lf 97318121808009) (lf 9150666041026793046100) (lf 97318121808009) (lf 97318121808009)) (node (lf 118211661586583) (lf 129754184122416) (lf 118211661586583) (lf 118211661586583)) (lf 2056315)) (node (node (lf 99516071190675) (lf 139653010145376) (lf 99516071190675) (lf 99516071190675)) (node (lf 11216124835161333661736) (lf 122054918258696) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 70925010313297) (lf 130855843250256) (lf 70925010313297) (lf 70925010313297)) (lf 116061638510497148122693696)) (node (node (lf 33537319477261) (lf 9371900838335818137628) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738222026797) (lf 108861181181966) (lf 35738222026797) (lf 35738222026797)) (lf 7584161893) (lf 3326257)) (node (node (lf 106113677893785) (lf 7822257251347178405932) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197744829) (lf 120956614574106) (lf 141300197744829) (lf 141300197744829)) (lf 62129722499121) (lf 3539321))) (node (node (node (lf 13356032135) (lf 116559910174766) (lf 13356032135) (lf 13356032135)) (node (lf 33538393350181) (lf 9298194966416557129828) (lf 33538393350181) (lf 33538393350181)) (node (lf 991329) (lf 129755660517446) (lf 991329) (lf 991329)) (lf 114852675792889672658419772)) (node (node (lf 10268893319) (lf 6420169582758764707864) (lf 10268893319) (lf 10268893319)) (node (lf 11363716797751741415444) (lf 6493947545257412608012) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1153045214564941984) (lf 8191345269503022563398) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 9482770506747171700960)) (node (node (lf 121506572230797) (lf 9298275991627431346204) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557187757) (lf 9445777878926756741134) (lf 106115557187757) (lf 106115557187757)) (lf 1117024664621465828) (lf 3547567)) (node (node (lf 55528894341157) (lf 9150620983040286703660) (lf 55528894341157) (lf 55528894341157)) (node (lf 9445602264933327044768) (lf 96767761055776) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 132507057660081) (lf 11677491246))) (node (node (node (lf 1155085) (lf 139650057355316) (lf 1155085) (lf 1155085)) (node (lf 103915460010125) (lf 6051198663690790535176) (lf 103915460010125) (lf 103915460010125)) (node (lf 139103322218709) (lf 129754184122416) (lf 139103322218709) (lf 139103322218709)) (lf 9335178535360133824700)) (node (node (lf 101715094446217) (lf 8264898035527627112476) (lf 101715094446217) (lf 101715094446217)) (node (lf 104465954029718) (lf 103363488743436) (lf 104465954029718) (lf 104465954029718)) (lf 130307766132901) (lf 3211535)) (node (node (lf 1302559) (lf 7822194198753371848744) (lf 1302559) (lf 1302559)) (node (lf 4362592315) (lf 8560136008302017871892) (lf 4362592315) (lf 4362592315)) (lf 139104127590573) (lf 3162463)) (node (node (lf 8412490009117514285188) (lf 8855301945472603127860) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047094281) (lf 7674737335355692335136) (lf 7047094281) (lf 7047094281)) (lf 2056403) (lf 95667980976156)))) (node (node (node (node (lf 1335429) (lf 139648580960286) (lf 1335429) (lf 1335429)) (node (lf 57727649128485) (lf 9298167925027583557696) (lf 57727649128485) (lf 57727649128485)) (node (lf 14430134419) (lf 120957285662756) (lf 14430134419) (lf 14430134419)) (lf 16443547829)) (node (node (lf 10403094675) (lf 123159530176596) (lf 10403094675) (lf 10403094675)) (node (lf 1071961176664227982) (lf 1114120) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510338141) (lf 8781641074365243818044) (lf 6510338141) (lf 6510338141)) (lf 70927023743041)) (node (node (lf 18143888236557) (lf 9150368772665060474908) (lf 18143888236557) (lf 18143888236557)) (node (lf 11585104751533025091610) (lf 140746884644876) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 1908841) (lf 3326241)) (node (node (lf 1318945) (lf 9371981909726180720680) (lf 1318945) (lf 1318945)) (node (lf 1581121) (lf 90170288537626) (lf 1581121) (lf 1581121)) (lf 70926084202605) (lf 3342703))) (node (node (node (lf 11074117765) (lf 105564659515436) (lf 11074117765) (lf 11074117765)) (node (lf 128104447385737) (lf 9372062998708729348180) (lf 128104447385737) (lf 128104447385737)) (node (lf 122060220711062) (lf 129754989428796) (lf 122060220711062) (lf 122060220711062)) (lf 17114833147)) (node (node (lf 117110136316053) (lf 138553766936676) (lf 117110136316053) (lf 117110136316053)) (node (lf 106114751766697) (lf 140746616209416) (lf 106114751766697) (lf 106114751766697)) (node (lf 6510223393) (lf 129757136912476) (lf 6510223393) (lf 6510223393)) (lf 141304358969569)) (node (node (lf 51129237020685) (lf 9150593952646429409308) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570860085) (lf 129751902421006) (lf 68723570860085) (lf 68723570860085)) (lf 7047258153) (lf 3359031)) (node (node (lf 864779649745649816) (lf 8265096202707324796972) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115557171361) (lf 130852219371546) (lf 106115557171361) (lf 106115557171361)) (lf 70926083956785) (lf 3391869))) (node (node (node (lf 9740061028098481635332) (lf 131953073193006) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 59927477755949) (lf 9372063007504822370404) (lf 59927477755949) (lf 59927477755949)) (node (lf 6241869851) (lf 140751448047696) (lf 6241869851) (lf 6241869851)) (lf 139105067049149)) (node (node (lf 14429642887) (lf 8265105198911463276568) (lf 14429642887) (lf 14429642887)) (node (lf 846777897163456660) (lf 8191048000041778364428) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 15504023779) (lf 8560280156475442823248) (lf 15504023779) (lf 15504023779)) (lf 9482761497348356702400)) (node (node (lf 121506840682645) (lf 8264898036627138740254) (lf 121506840682645) (lf 121506840682645)) (node (lf 103916399599773) (lf 6051252713483388846100) (lf 103916399599773) (lf 103916399599773)) (lf 1117024664621449384) (lf 3342667)) (node (node (lf 99517413499043) (lf 9298023799943902789678) (lf 99517413499043) (lf 99517413499043)) (node (lf 811075) (lf 8707655924293503942688) (lf 811075) (lf 811075)) (lf 141303419117745) (lf 954848888547205148))) (node (node (node (lf 9887652997285959254020) (lf 125356808634426) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 846773498580074636) (lf 8559955857719852957704) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1135030266232471708) (lf 8191291214212866113584) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 14093889002893577404478)) (node (node (lf 828750302635278484) (lf 9150341751067296202780) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8120639541) (lf 129751768203276) (lf 8120639541) (lf 8120639541)) (lf 1062977070778040484) (lf 3178773)) (node (node (lf 52229017165839) (lf 7822203205952626606120) (lf 52229017165839) (lf 52229017165839)) (node (lf 4228341807) (lf 122055723565076) (lf 4228341807) (lf 4228341807)) (lf 138554573168812) (lf 3342687)) (node (node (lf 1368103) (lf 8855301948771138011194) (lf 1368103) (lf 1368103)) (node (lf 1712327) (lf 8781650066171335786528) (lf 1712327) (lf 1712327)) (lf 8389599349) (lf 123155772080156))))) (node (node (node (node (node (lf 155653) (lf 139648446742556) (lf 155653) (lf 155653)) (node (lf 11745435815) (lf 9150539925943575281722) (lf 11745435815) (lf 11745435815)) (node (lf 1958087) (lf 114360215797796) (lf 1958087) (lf 1958087)) (lf 8389566549)) (node (node (lf 94568470126724) (lf 139650460008506) (lf 94568470126724) (lf 94568470126724)) (node (lf 8707709976289488437388) (lf 6493974564656153624584) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53332690001951) (lf 8781695110963702595632) (lf 53332690001951) (lf 53332690001951)) (lf 1153061708313116862)) (node (node (lf 32437673631771) (lf 8264916049926136627228) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526453) (lf 8707655913298387664908) (lf 12953526453) (lf 12953526453)) (lf 61029942616135) (lf 3162395)) (node (node (lf 86441664369572614550798358) (lf 8855392010868080934952) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8523341855) (lf 8560181044298291658772) (lf 8523341855) (lf 8523341855)) (lf 69826572574823) (lf 3457383))) (node (node (node (lf 1089541) (lf 105564391079976) (lf 1089541) (lf 1089541)) (node (lf 97318121824421) (lf 9298276011418640646208) (lf 97318121824421) (lf 97318121824421)) (node (lf 134705007206549) (lf 140748495257636) (lf 134705007206549) (lf 134705007206549)) (lf 141303956283625)) (node (node (lf 1220629) (lf 123159664394326) (lf 1220629) (lf 1220629)) (node (lf 62125695688745) (lf 96766150443016) (lf 62125695688745) (lf 62125695688745)) (node (lf 8657838175) (lf 129755660517446) (lf 8657838175) (lf 8657838175)) (lf 70926889525345)) (node (node (lf 51129237069845) (lf 8412553052910864777244) (lf 51129237069845) (lf 51129237069845)) (node (lf 104466222637210) (lf 81373390077966) (lf 104466222637210) (lf 104466222637210)) (lf 66528037642343) (lf 3424553)) (node (node (lf 87046201075363972919820312) (lf 9372062974519473537064) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 96716463925156082222497824) (lf 8191147086930162090010) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 62129856913457) (lf 3539315))) (node (node (node (lf 2617368583) (lf 131952938975276) (lf 2617368583) (lf 2617368583)) (node (lf 6789194545579406164104) (lf 9150666047623862812768) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8120967255) (lf 1818718) (lf 8120967255) (lf 8120967255)) (lf 68727732019293)) (node (node (lf 7822230220957683957892) (lf 139653412798566) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8855301943827497320616) (lf 5682263784414951669772) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 141302345490593) (lf 130856782774366) (lf 141302345490593) (lf 141302345490593)) (lf 141304224751841)) (node (node (lf 88521223397517) (lf 9150611967044938924060) (lf 88521223397517) (lf 88521223397517)) (node (lf 68723839311925) (lf 114358739402766) (lf 68723839311925) (lf 68723839311925)) (lf 136904835916005) (lf 3391803)) (node (node (lf 15235063971) (lf 9371909854331165917228) (lf 15235063971) (lf 15235063971)) (node (lf 141300197695665) (lf 8781650062872800903194) (lf 141300197695665) (lf 141300197695665)) (lf 132507192074417) (lf 3383707))) (node (node (node (lf 92368171745412) (lf 105565196386356) (lf 92368171745412) (lf 92368171745412)) (node (lf 59927477723149) (lf 9372081023002843512934) (lf 59927477723149) (lf 59927477723149)) (node (lf 68725987057693) (lf 140753327095916) (lf 68725987057693) (lf 68725987057693)) (lf 139104664527069)) (node (node (lf 1677893641) (lf 7895918118056491204636) (lf 1677893641) (lf 1677893641)) (node (lf 1396149973103722518) (lf 8117288045344570212364) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 59930430971941) (lf 9445777915210640457808) (lf 59930430971941) (lf 59930430971941)) (lf 3178765)) (node (node (lf 121506572181645) (lf 8855392005370522796062) (lf 121506572181645) (lf 121506572181645)) (node (lf 139101174472877) (lf 8707583860102396117012) (lf 139101174472877) (lf 139101174472877)) (lf 68727060930605) (lf 3342673)) (node (node (lf 125905424130181) (lf 9150666020136072118318) (lf 125905424130181) (lf 125905424130181)) (node (lf 663623) (lf 114359947362336) (lf 663623) (lf 663623)) (lf 1007733) (lf 95667712540696)))) (node (node (node (node (lf 286727) (lf 105563719991326) (lf 286727) (lf 286727)) (node (lf 15503515811) (lf 9298194943326812946490) (lf 15503515811) (lf 15503515811)) (node (lf 1958031) (lf 96768029491236) (lf 1958031) (lf 1958031)) (lf 16712114405)) (node (node (lf 1215997190170861578) (lf 125357211287616) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 61027123585039) (lf 6936714436824497684488) (lf 61027123585039) (lf 61027123585039)) (node (lf 12913288357932669026390) (lf 122058407919676) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 70927023841393)) (node (node (lf 837756402579759250) (lf 9297933718055750565916) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953526441) (lf 108861046964236) (lf 12953526441) (lf 12953526441)) (lf 128108608643271) (lf 3326235)) (node (node (lf 105014166282383) (lf 9298167911833444024360) (lf 105014166282383) (lf 105014166282383)) (node (lf 17114341567) (lf 87971265249306) (lf 17114341567) (lf 17114341567)) (lf 69826438291503) (lf 3260781))) (node (node (node (lf 1409392645) (lf 131952670539816) (lf 1409392645) (lf 1409392645)) (node (lf 128104984289447) (lf 8855464092651374805076) (lf 128104984289447) (lf 128104984289447)) (node (lf 134155184283796) (lf 114361021104176) (lf 134155184283796) (lf 134155184283796)) (lf 140754200461496)) (node (node (lf 83418980840616371656237074) (lf 131956428636256) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 62126769446953) (lf 108860778528776) (lf 62126769446953) (lf 62126769446953)) (node (lf 6510321745) (lf 122059750096976) (lf 6510321745) (lf 6510321745)) (lf 70926621089857)) (node (node (lf 18143888187405) (lf 8412670146501176623132) (lf 18143888187405) (lf 18143888187405)) (node (lf 137451705688218) (lf 90169483231246) (lf 137451705688218) (lf 137451705688218)) (lf 66527500754985) (lf 3211569)) (node (node (lf 106113677910169) (lf 8264952087519248678956) (lf 106113677910169) (lf 106113677910169)) (node (lf 96718788228420168508112928) (lf 8781496940485470027802) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 62129722695761) (lf 3424633))) (node (node (node (lf 11208302727) (lf 98967723868206) (lf 11208302727) (lf 11208302727)) (node (lf 8560118009301034123400) (lf 9372063005305799114848) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8120967253) (lf 2097280) (lf 8120967253) (lf 8120967253)) (lf 68727329366109)) (node (node (lf 5838725143) (lf 138555109113976) (lf 5838725143) (lf 5838725143)) (node (lf 1080969475564863656) (lf 8117234002149041668108) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 141302345375905) (lf 140753058660456) (lf 141302345375905) (lf 141302345375905)) (lf 141303956250817)) (node (node (lf 103914386186389) (lf 9150666010240467468316) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570810925) (lf 130851414065166) (lf 68723570810925) (lf 68723570810925)) (lf 132506789388457) (lf 3408193)) (node (node (lf 29140078370853) (lf 9371954890327439704108) (lf 29140078370853) (lf 29140078370853)) (node (lf 9445602264933595545776) (lf 1310752) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 132507057856689) (lf 3539327))) (node (node (node (lf 106507) (lf 131953475846196) (lf 106507) (lf 106507)) (node (lf 103915728511117) (lf 76974940848136) (lf 103915728511117) (lf 103915728511117)) (node (lf 12839492374438441861148) (lf 120958090969136) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 9445872513900345131196)) (node (node (lf 88520954929289) (lf 6420223628153316507676) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564839) (lf 90169349013516) (lf 1564839) (lf 1564839)) (lf 128108474425509) (lf 3293453)) (node (node (lf 8117414157133615939732) (lf 9298194927933650157598) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9298010295745849426076) (lf 96766955749396) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 13429788193594314407980) (lf 3277149)) (node (node (lf 125906229436549) (lf 7084387492795500675124) (lf 125906229436549) (lf 125906229436549)) (node (lf 7047012361) (lf 129753110380576) (lf 7047012361) (lf 7047012361)) (lf 2007267) (lf 139648178307096)))) (node (node (node (node (lf 548899) (lf 131951999451166) (lf 548899) (lf 548899)) (node (lf 8486285992611741450374) (lf 9150548936441364922432) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16107962577) (lf 8117414159328276348964) (lf 16107962577) (lf 16107962577)) (lf 16980549845)) (node (node (lf 1543675923) (lf 138551351017536) (lf 1543675923) (lf 1543675923)) (node (lf 1071953480082833550) (lf 9445471630853560107016) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 140202833862815) (lf 140750105870396) (lf 140202833862815) (lf 140202833862815)) (lf 70927023808609)) (node (node (lf 102265185853586) (lf 8264925057125391384604) (lf 102265185853586) (lf 102265185853586)) (node (lf 16711622825) (lf 127552744914956) (lf 16711622825) (lf 16711622825)) (lf 1044962122311188646) (lf 3178785)) (node (node (lf 8191210140627843104910) (lf 8855473075661373751336) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819226783) (lf 8191075029336124031002) (lf 12819226783) (lf 12819226783)) (lf 1144046262788341934) (lf 3211631))) (node (node (node (lf 10000343173) (lf 95669054717996) (lf 10000343173) (lf 10000343173)) (node (lf 128104984289445) (lf 9298239993616737894484) (lf 128104984289445) (lf 128104984289445)) (node (lf 122060220809414) (lf 130853695766576) (lf 122060220809414) (lf 122060220809414)) (lf 8523849851)) (node (node (lf 99516339658901) (lf 126459138850916) (lf 99516339658901) (lf 99516339658901)) (node (lf 97318524526761) (lf 127552476479496) (lf 97318524526761) (lf 97318524526761)) (node (lf 53332555735073) (lf 140751448047696) (lf 53332555735073) (lf 53332555735073)) (lf 141304359002361)) (node (node (lf 51129505521677) (lf 8265105201110486532124) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723839311931) (lf 114358739402766) (lf 68723839311931) (lf 68723839311931)) (lf 62129454227497) (lf 3391797)) (node (node (lf 123705863938201) (lf 9150422824656682041388) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115691323553) (lf 122056126218266) (lf 106115691323553) (lf 106115691323553)) (lf 70926084153425) (lf 3187075))) (node (node (node (lf 7305658333200028598407) (lf 123156980039726) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941055082509) (lf 9371981942711529554020) (lf 26941055082509) (lf 26941055082509)) (node (lf 794649) (lf 130855172161606) (lf 794649) (lf 794649)) (lf 114852675792889672658288700)) (node (node (lf 14429659287) (lf 8264898033328603856920) (lf 14429659287) (lf 14429659287)) (node (lf 101716973625493) (lf 6936669403027247153164) (lf 101716973625493) (lf 101716973625493)) (node (lf 1153045214564843680) (lf 8707908146763358076998) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 9482770506747171700928)) (node (node (lf 121508719730843) (lf 9372062967922403770396) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557187741) (lf 6936669407425293664276) (lf 106115557187741) (lf 106115557187741)) (lf 1080992019110461608) (lf 3162443)) (node (node (lf 88253503491431971867082756) (lf 9298276000423524368428) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9445602263833815416992) (lf 7674638256163890004000) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 141303419314385) (lf 12885450816))) (node (node (node (lf 1206980094170578948) (lf 105565599039546) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 130304812884133) (lf 6493920521460625080328) (lf 130304812884133) (lf 130304812884133)) (node (lf 139103322218653) (lf 130853695766576) (lf 139103322218653) (lf 139103322218653)) (lf 9445872510601273245884)) (node (node (lf 101715631349897) (lf 8412471988117571960860) (lf 101715631349897) (lf 101715631349897)) (node (lf 1515577) (lf 1146892) (lf 1515577) (lf 1515577)) (lf 134706081079461) (lf 3260687)) (node (node (lf 18144022454287) (lf 8264916056523206393896) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362592303) (lf 108861583835156) (lf 4362592303) (lf 4362592303)) (lf 138554573168868) (lf 3211615)) (node (node (lf 8412526037914533249156) (lf 9298023803242437673012) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 860169) (lf 8191345248612301635616) (lf 860169) (lf 860169)) (lf 1859795) (lf 98966515908636)))) (node (node (node (node (lf 1204359) (lf 94569274638376) (lf 1204359) (lf 1204359)) (node (lf 57727649128457) (lf 9371954901322555981888) (lf 57727649128457) (lf 57727649128457)) (node (lf 117661972979858) (lf 122056797306916) (lf 117661972979858) (lf 117661972979858)) (lf 16443416757)) (node (node (lf 14161191059) (lf 125358553464916) (lf 14161191059) (lf 14161191059)) (node (lf 1450033) (lf 108860778528776) (lf 1450033) (lf 1450033)) (node (lf 53332690051153) (lf 114362497499206) (lf 53332690051153) (lf 53332690051153)) (lf 70927023611969)) (node (node (lf 33537319477275) (lf 9297942725255005323292) (lf 33537319477275) (lf 33537319477275)) (node (lf 1414197357364863002) (lf 8191345237617185357836) (lf 1414197357364863002) (lf 1414197357364863002)) (lf 62129454243941) (lf 3195173)) (node (node (lf 35736342749213) (lf 9150666016837537234984) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738221944865) (lf 1261594) (lf 35738221944865) (lf 35738221944865)) (lf 62129856946257) (lf 3375473))) (node (node (node (lf 11074183301) (lf 116559775957036) (lf 11074183301) (lf 11074183301)) (node (lf 101716705222793) (lf 9372081013107238862932) (lf 101716705222793) (lf 101716705222793)) (node (lf 999917328870719638) (lf 130854501072956) (lf 999917328870719638) (lf 999917328870719638)) (lf 16980598971)) (node (node (lf 117110136348821) (lf 139653278580836) (lf 117110136348821) (lf 117110136348821)) (node (lf 132503030833321) (lf 8707908112678497615880) (lf 132503030833321) (lf 132503030833321)) (node (lf 123710025212113) (lf 130856648556636) (lf 123710025212113) (lf 123710025212113)) (lf 141304358969537)) (node (node (lf 51131384569877) (lf 9298167905236374257692) (lf 51131384569877) (lf 51131384569877)) (node (lf 33539064438813) (lf 140747018862606) (lf 33539064438813) (lf 33539064438813)) (lf 8121098345) (lf 3424567)) (node (node (lf 1008894837821505688) (lf 9150539918246993887276) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 106115557105825) (lf 140747824168986) (lf 106115557105825) (lf 106115557105825)) (lf 111225898279995991999184944) (lf 3416479))) (node (node (node (lf 92919001325703) (lf 136351119769646) (lf 92919001325703) (lf 92919001325703)) (node (lf 59926672416781) (lf 9150666050922397696102) (lf 59926672416781) (lf 59926672416781)) (node (lf 6376087579) (lf 129757136912476) (lf 6376087579) (lf 6376087579)) (lf 141304224719069)) (node (node (lf 1253401) (lf 9150548914451132366872) (lf 1253401) (lf 1253401)) (node (lf 1098981675520925860) (lf 8559982881516640485388) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 15369789603) (lf 8781641085360360095824) (lf 15369789603) (lf 15369789603)) (lf 3547567)) (node (node (lf 103914654638221) (lf 7895981169550786134046) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100906021037) (lf 6493974571253223391252) (lf 139100906021037) (lf 139100906021037)) (lf 7449976939) (lf 3178833)) (node (node (lf 125906229436579) (lf 9371810776238875213870) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 103364830920736) (lf 1630279) (lf 1630279)) (lf 9445818464107210014896) (lf 1008893184392585246))) (node (node (node (lf 94568470126724) (lf 126456320278586) (lf 94568470126724) (lf 94568470126724)) (node (lf 1062952877965025444) (lf 6051225685288554807304) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 138553499295900) (lf 8781587024572645507120) (lf 138553499295900) (lf 138553499295900)) (lf 14093889002893577273406)) (node (node (lf 828746454143238280) (lf 9297915703657241051164) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362543145) (lf 140746884644876) (lf 4362543145) (lf 4362543145)) (lf 1099005867797004452) (lf 3195157)) (node (node (lf 17044242358287) (lf 9297942731852075089960) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228341791) (lf 127553281785876) (lf 4228341791) (lf 4228341791)) (lf 138554371768492) (lf 3514795)) (node (node (lf 3154452519) (lf 9298023806540972556346) (lf 3154452519) (lf 3154452519)) (node (lf 1827025) (lf 96768029491236) (lf 1827025) (lf 1827025)) (lf 8121131109) (lf 125354795368476))))) (node (node (node (node (node (lf 548869) (lf 92369580261406) (lf 548869) (lf 548869)) (node (lf 11342766215) (lf 9298113878533520130106) (lf 11342766215) (lf 11342766215)) (node (lf 1630351) (lf 120957285662756) (lf 1630351) (lf 1630351)) (lf 7852564565)) (node (node (lf 1171471) (lf 116561118134336) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 87970057289736) (lf 1433647) (lf 1433647)) (node (lf 69825498701855) (lf 108864268189756) (lf 69825498701855) (lf 69825498701855)) (lf 1148555359906676926)) (node (node (lf 85232590831888008332066826) (lf 8412490002516081475612) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416622761) (lf 103363488743436) (lf 12416622761) (lf 12416622761)) (lf 13208364209916567371814) (lf 3195163)) (node (node (lf 88521357615255) (lf 9298113868637915480104) (lf 88521357615255) (lf 88521357615255)) (node (lf 12953575611) (lf 8560226080294565445652) (lf 12953575611) (lf 12953575611)) (lf 62129856897071) (lf 3539303))) (node (node (node (lf 872488965) (lf 123156577386536) (lf 872488965) (lf 872488965)) (node (lf 92919941079177) (lf 9372062987713613070400) (lf 92919941079177) (lf 92919941079177)) (node (lf 134155184283858) (lf 8781650068370359042084) (lf 134155184283858) (lf 134155184283858)) (lf 136905641238713)) (node (node (lf 46732801187861) (lf 138552827412566) (lf 46732801187861) (lf 46732801187861)) (node (lf 62126769446959) (lf 103363220307976) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510338081) (lf 130855172161606) (lf 6510338081) (lf 6510338081)) (lf 70926889525313)) (node (node (lf 33537051025421) (lf 8855274910680699322396) (lf 33537051025421) (lf 33537051025421)) (node (lf 137451705696443) (lf 84671925010446) (lf 137451705696443) (lf 137451705696443)) (lf 7584161895) (lf 3457321)) (node (node (lf 10625756967207516225564) (lf 9372080988917983051816) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 96718788228421268288241712) (lf 103364428267546) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 70926084202577) (lf 3252619))) (node (node (node (lf 4764852231) (lf 136350985551916) (lf 4764852231) (lf 4764852231)) (node (lf 8560118009301034123428) (lf 9298240000213807661152) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 991319) (lf 1900648) (lf 991319) (lf 991319)) (lf 70926889492573)) (node (node (lf 7822230220957885309060) (lf 136355548954736) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1080961229026328744) (lf 5903624713299868942348) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 141302345474257) (lf 140752387571806) (lf 141302345474257) (lf 141302345474257)) (lf 141304224751809)) (node (node (lf 103914654638235) (lf 9298185919634883772444) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738221912093) (lf 122055320911886) (lf 35738221912093) (lf 35738221912093)) (lf 132506789404841) (lf 3522875)) (node (node (lf 15235080355) (lf 8412724198492798189612) (lf 15235080355) (lf 15235080355)) (node (lf 141300197695649) (lf 6936714450018637217824) (lf 141300197695649) (lf 141300197695649)) (lf 141303419363505) (lf 3408255))) (node (node (node (lf 756688309476966532) (lf 123157382692916) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 103915728511141) (lf 9298276037806919712880) (lf 103915728511141) (lf 103915728511141)) (node (lf 68725718556701) (lf 103365904662576) (lf 68725718556701) (lf 68725718556701)) (lf 139104664527037)) (node (node (lf 2214797321) (lf 8264852999531353325596) (lf 2214797321) (lf 2214797321)) (node (lf 1564857) (lf 8560009903114404757516) (lf 1564857) (lf 1564857)) (node (lf 64328745918501) (lf 9445732885811436437596) (lf 64328745918501) (lf 64328745918501)) (lf 3195149)) (node (node (lf 121508719730837) (lf 9150539910550412492830) (lf 121508719730837) (lf 121508719730837)) (node (lf 139100905971885) (lf 90169885884436) (lf 139100905971885) (lf 139100905971885)) (lf 68726792429613) (lf 3178845)) (node (node (lf 99517413499013) (lf 9298239972726016966702) (lf 99517413499013) (lf 99517413499013)) (node (lf 5436399625) (lf 120957017227296) (lf 5436399625) (lf 5436399625)) (lf 958563) (lf 116558433779736)))) (node (node (node (node (lf 548871) (lf 116558836432926) (lf 548871) (lf 548871)) (node (lf 11745419399) (lf 9298239979323086733370) (lf 11745419399) (lf 11745419399)) (node (lf 1071978771065127054) (lf 7305703376888051138596) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 16712114389)) (node (node (lf 9961448981879698046982) (lf 126456722931776) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 91277957943850287122137102) (lf 90169080578056) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12913153249393756520478) (lf 127555966140476) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 70927023841377)) (node (node (lf 86871888846994) (lf 9371720694350722990108) (lf 86871888846994) (lf 86871888846994)) (node (lf 12953526425) (lf 114358605185036) (lf 12953526425) (lf 12953526425)) (lf 128108608413863) (lf 3490077)) (node (node (lf 7010483411371519295630) (lf 8486529186987256873000) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819325103) (lf 6936696432321592819738) (lf 12819325103) (lf 12819325103)) (lf 13503521126143666995246) (lf 3309933))) (node (node (node (lf 2483134469) (lf 136350717116456) (lf 2483134469) (lf 2483134469)) (node (lf 128104447402121) (lf 8855473099850629562452) (lf 128104447402121) (lf 128104447402121)) (node (lf 1761367) (lf 120958090969136) (lf 1761367) (lf 1761367)) (lf 136905574121656)) (node (node (lf 83418980840616371454885892) (lf 136354475212896) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11216124826914795126824) (lf 114358336749576) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 8657838173) (lf 127557308317776) (lf 8657838173) (lf 8657838173)) (lf 70926084087873)) (node (node (lf 33537319477269) (lf 9150539909450900865052) (lf 33537319477269) (lf 33537319477269)) (node (lf 1548349) (lf 103363622961166) (lf 1548349) (lf 1548349)) (lf 7047274537) (lf 3260721)) (node (node (lf 123705863954585) (lf 9297969755648862617644) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115691421873) (lf 108861986488346) (lf 106115691421873) (lf 106115691421873)) (lf 70926084186193) (lf 3449251))) (node (node (node (lf 13355786375) (lf 102266258800686) (lf 13355786375) (lf 13355786375)) (node (lf 8560118009301034107016) (lf 8855473108646722584676) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 991317) (lf 120959567364166) (lf 991317) (lf 991317)) (lf 68726792364093)) (node (node (lf 10268893331) (lf 139654620758136) (lf 10268893331) (lf 10268893331)) (node (lf 33538661720085) (lf 8559955859918876213260) (lf 33538661720085) (lf 33538661720085)) (node (lf 1153045214564942032) (lf 140753327095916) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 141303956119745)) (node (node (lf 121506572230805) (lf 9298239962830412316700) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570745373) (lf 140747018862606) (lf 68723570745373) (lf 68723570745373)) (lf 136904835899561) (lf 3440961)) (node (node (lf 55528357437477) (lf 8486529189186280128556) (lf 55528357437477) (lf 55528357437477)) (node (lf 9445602264933595545760) (lf 120957017227296) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 141303419347153) (lf 3277185))) (node (node (node (lf 122891) (lf 136351522422836) (lf 122891) (lf 122891)) (node (lf 130304812916909) (lf 78074452492296) (lf 130304812916909) (lf 130304812916909)) (node (lf 12839492372788973043740) (lf 122057602613296) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 9445872513900345000124)) (node (node (lf 88520954912905) (lf 6862945485923151052828) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564823) (lf 7305649320498383061004) (lf 1564823) (lf 1564823)) (lf 130307497681061) (lf 3326221)) (node (node (lf 8117414155484147122316) (lf 9298239963929923944478) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9298023808193998979228) (lf 103364025614356) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 139104396091621) (lf 3293533)) (node (node (lf 6641602578041397330052) (lf 8855274923874838855732) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 860241) (lf 130852622024736) (lf 860241) (lf 860241)) (lf 2007251) (lf 92369446043676)))) (node (node (node (node (lf 1106053) (lf 136350046027806) (lf 1106053) (lf 1106053)) (node (lf 1384489) (lf 8855446067257749012544) (lf 1384489) (lf 1384489)) (node (lf 14430150867) (lf 108862657576996) (lf 14430150867) (lf 14430150867)) (lf 16980549813)) (node (node (lf 1812111379) (lf 139650862661696) (lf 1812111379) (lf 1812111379)) (node (lf 1071961176731410574) (lf 96766150443016) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1144037465621446814) (lf 8560181066288524214332) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 70927023808577)) (node (node (lf 1286173) (lf 8412499009715336232988) (lf 1286173) (lf 1286173)) (node (lf 16711622809) (lf 129751768203276) (lf 16711622809) (lf 16711622809)) (lf 1071984270166769830) (lf 3211553)) (node (node (lf 8191210140627843072142) (lf 9150620980841263448104) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325167) (lf 8560009910810986151962) (lf 17114325167) (lf 17114325167)) (lf 1974385) (lf 3285391))) (node (node (node (lf 11074084997) (lf 98967589650476) (lf 11074084997) (lf 11074084997)) (node (lf 101716168319113) (lf 9372026969911710318676) (lf 101716168319113) (lf 101716168319113)) (node (lf 122060220809366) (lf 1540156) (lf 122060220809366) (lf 122060220809366)) (lf 8389615675)) (node (node (lf 117108525703317) (lf 131956697071716) (lf 117108525703317) (lf 117108525703317)) (node (lf 106114751783085) (lf 129751499767816) (lf 106114751783085) (lf 106114751783085)) (node (lf 70925010313249) (lf 122060555403356) (lf 70925010313249) (lf 70925010313249)) (lf 141304359002337)) (node (node (lf 51131384602653) (lf 9371909845535072895004) (lf 51131384602653) (lf 51131384602653)) (node (lf 33539064504365) (lf 120955809267726) (lf 33539064504365) (lf 33539064504365)) (lf 8121032805) (lf 3473717)) (node (node (lf 123708011454621) (lf 9297996777246626889772) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197744817) (lf 127553684439066) (lf 141300197744817) (lf 141300197744817)) (lf 70926084153393) (lf 3219847))) (node (node (node (lf 1122313) (lf 125356003328046) (lf 1122313) (lf 1122313)) (node (lf 59926672416805) (lf 9150666049822886068324) (lf 59926672416805) (lf 59926672416805)) (node (lf 991257) (lf 127557308317776) (lf 991257) (lf 991257)) (lf 141304224768237)) (node (node (lf 14429642899) (lf 8855220865286147522584) (lf 14429642899) (lf 14429642899)) (node (lf 103915996881045) (lf 84671790792716) (lf 103915996881045) (lf 103915996881045)) (node (lf 1153045214430625952) (lf 9445777909713082318918) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 9482770506746634698944)) (node (node (lf 88521223348365) (lf 9372080982320913285148) (lf 88521223348365) (lf 88521223348365)) (node (lf 139101174472891) (lf 84672327663636) (lf 139101174472891) (lf 139101174472891)) (lf 1117020816129425576) (lf 3195211)) (node (node (lf 88255274378863047984037892) (lf 9372080991117006307372) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 581699) (lf 8117360113933724549152) (lf 581699) (lf 581699)) (lf 141303419314353) (lf 16107044875))) (node (node (node (lf 1206988890263601156) (lf 116560715481146) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 130303739076749) (lf 81372987424776) (lf 130303739076749) (lf 130303739076749)) (node (lf 138553499295956) (lf 140749300564016) (lf 138553499295956) (lf 138553499295956)) (lf 2089087)) (node (node (lf 6789122479188201341064) (lf 8486258964412544385052) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4362543157) (lf 120955675049996) (lf 4362543157) (lf 4362543157)) (lf 1099008067021611234) (lf 3293455)) (node (node (lf 52229017165851) (lf 8412490009113151242280) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362592287) (lf 114359142055956) (lf 4362592287) (lf 4362592287)) (lf 1135039063399366828) (lf 3277151)) (node (node (lf 8412526040113556504708) (lf 8855392017465150701620) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 876635) (lf 8560280130087163756576) (lf 876635) (lf 876635)) (lf 137455329886418) (lf 105563585773596)))) (node (node (node (node (lf 1335431) (lf 95668786282536) (lf 1335431) (lf 1335431)) (node (lf 89464347826477860678582308) (lf 9150666030031676768320) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1744981) (lf 127554355527716) (lf 1744981) (lf 1744981)) (lf 2039929)) (node (node (lf 10403111059) (lf 131955623329876) (lf 10403111059) (lf 10403111059)) (node (lf 26941189365801) (lf 114358336749576) (lf 26941189365801) (lf 26941189365801)) (node (lf 70925010329693) (lf 120959567364166) (lf 70925010329693) (lf 70925010329693)) (lf 70926889590897)) (node (node (lf 51129505521691) (lf 9371729701549977747484) (lf 51129505521691) (lf 51129505521691)) (node (lf 105016045559963) (lf 8560280119092047478796) (lf 105016045559963) (lf 105016045559963)) (lf 66527500755045) (lf 3227941)) (node (node (lf 35736342749209) (lf 9298239969427482083368) (lf 35736342749209) (lf 35736342749209)) (node (lf 70922862567473) (lf 129752707727386) (lf 70922862567473) (lf 70922862567473)) (lf 62129856946225) (lf 3441009))) (node (node (node (lf 1105927) (lf 117659287601196) (lf 1105927) (lf 1105927)) (node (lf 128105521225897) (lf 9150593984532266614870) (lf 128105521225897) (lf 128105521225897)) (node (lf 712789) (lf 1622086) (lf 712789) (lf 712789)) (lf 17114816699)) (node (node (lf 6641530511650192507012) (lf 131956831289446) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132504104607917) (lf 9445777875628221857800) (lf 132504104607917) (lf 132504104607917)) (node (lf 123710025212065) (lf 140752253354076) (lf 123710025212065) (lf 123710025212065)) (lf 141304358904001)) (node (node (lf 51131384569869) (lf 9371954881531346681884) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570860077) (lf 96766553096206) (lf 68723570860077) (lf 68723570860077)) (lf 66528037642281) (lf 3473719)) (node (node (lf 1008911880453079196) (lf 9298113870836938735660) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 141300197728433) (lf 8191345245313766752282) (lf 141300197728433) (lf 141300197728433)) (lf 111225898279995991730552880) (lf 3441021))) (node (node (node (lf 92919001325701) (lf 138550143057966) (lf 92919001325701) (lf 92919001325701)) (node (lf 33538124849165) (lf 9298240003512342544486) (lf 33538124849165) (lf 33538124849165)) (node (lf 1810525) (lf 127558247841886) (lf 1810525) (lf 1810525)) (lf 141304224653533)) (node (node (lf 18143619768329) (lf 9150593950447406153752) (lf 18143619768329) (lf 18143619768329)) (node (lf 1098981675520925844) (lf 6493974566855176880140) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 15504007331) (lf 9445723872015111913552) (lf 15504007331) (lf 15504007331)) (lf 3383707)) (node (node (lf 121506840682637) (lf 8264916051025648255006) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115557138605) (lf 6936696429023057936404) (lf 106115557138605) (lf 106115557138605)) (lf 1941613) (lf 3211601)) (node (node (lf 99517413531813) (lf 8265096203806836424750) (lf 99517413531813) (lf 99517413531813)) (node (lf 6912925767) (lf 8117414157129253093408) (lf 6912925767) (lf 6912925767)) (lf 8892402629997261095088) (lf 954858784151855150))) (node (node (node (lf 10470137988) (lf 131953878499386) (lf 10470137988) (lf 10470137988)) (node (lf 1062946280693858444) (lf 8191047997842755108872) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 138553297895580) (lf 8191345257408394657840) (lf 138553297895580) (lf 138553297895580)) (lf 1153061709118554334)) (node (node (lf 828750302635278472) (lf 6420241642551826022428) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8120705081) (lf 96766418878476) (lf 8120705081) (lf 8120705081)) (lf 1099008066820260004) (lf 3227925)) (node (node (lf 52228882915351) (lf 7822257249148155150376) (lf 52228882915351) (lf 52228882915351)) (node (lf 8523341883) (lf 129752305074196) (lf 8523341883) (lf 8523341883)) (lf 1957999) (lf 3391845)) (node (node (lf 6912548903) (lf 8412670162993851039802) (lf 6912548903) (lf 6912548903)) (node (lf 1958097) (lf 103365099356196) (lf 1958097) (lf 1958097)) (lf 8121131093) (lf 131951865233436))))) (node (node (node (node (node (lf 90119) (lf 94568603549726) (lf 90119) (lf 90119)) (node (lf 15503532199) (lf 8486529196882861523002) (lf 15503532199) (lf 15503532199)) (node (lf 1958111) (lf 127554355527716) (lf 1958111) (lf 1958111)) (lf 7852564533)) (node (node (lf 1215988393071165446) (lf 117660629778496) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 61026184060943) (lf 8707583853505326350344) (lf 61026184060943) (lf 61026184060943)) (node (lf 69825364451359) (lf 114361826410556) (lf 69825364451359) (lf 69825364451359)) (lf 2105473)) (node (node (lf 85232590957989897477251082) (lf 8855211860285916020764) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12416622745) (lf 8117414146134136815628) (lf 12416622745) (lf 12416622745)) (lf 13208337187768711561254) (lf 3244315)) (node (node (lf 105014166282395) (lf 9371900844932887904296) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953575599) (lf 8560280123490093989908) (lf 12953575599) (lf 12953575599)) (lf 69826572574767) (lf 3178861))) (node (node (node (lf 1409359877) (lf 125355600674856) (lf 1409359877) (lf 1409359877)) (node (lf 128104447402149) (lf 9372081002112122585152) (lf 128104447402149) (lf 128104447402149)) (node (lf 120960574963860) (lf 103365904662576) (lf 120960574963860) (lf 120960574963860)) (lf 140754200461544)) (node (node (lf 83417800140907063963435012) (lf 139652339056726) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737416605737) (lf 8117414143935113560072) (lf 35737416605737) (lf 35737416605737)) (node (lf 70925010329681) (lf 140750776959046) (lf 70925010329681) (lf 70925010329681)) (lf 70926889394241)) (node (node (lf 51129237069837) (lf 9150422815860589019164) (lf 51129237069837) (lf 51129237069837)) (node (lf 1126004373065261210) (lf 87970459942926) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 62129454243881) (lf 3522863)) (node (node (lf 10625756967207516209176) (lf 6862999537914772619308) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 96718788228421268288176160) (lf 8117414153830718210074) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 70926084202545) (lf 3375481))) (node (node (node (lf 9597689991) (lf 138550008840236) (lf 9597689991) (lf 9597689991)) (node (lf 8560081976655523119240) (lf 9372026976508780085344) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 712729) (lf 1933420) (lf 712729) (lf 712729)) (lf 70926889492541)) (node (node (lf 1237015) (lf 138554572243056) (lf 1237015) (lf 1237015)) (node (lf 1080969475564880044) (lf 6936642381429482881036) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 123709890896033) (lf 129757942218856) (lf 123709890896033) (lf 123709890896033)) (lf 141304224686273)) (node (node (lf 121506840682651) (lf 8855473069064303984668) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723839311917) (lf 127552879132686) (lf 68723839311917) (lf 68723839311917)) (lf 136904835915945) (lf 3350935)) (node (node (lf 124255955353763) (lf 9150593961442522431532) (lf 124255955353763) (lf 124255955353763)) (node (lf 141300197630113) (lf 90170691190816) (lf 141300197630113) (lf 141300197630113)) (lf 141303419347177) (lf 3441023))) (node (node (node (lf 92369178402950) (lf 125356405981236) (lf 92369178402950) (lf 92369178402950)) (node (lf 97318390243469) (lf 9372063014101892137072) (lf 97318390243469) (lf 97318390243469)) (node (lf 12839492374438441861204) (lf 108863462883376) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 139104664395965)) (node (node (lf 88520954929301) (lf 9371657643955939688476) (lf 88520954929301) (lf 88520954929301)) (node (lf 1515687) (lf 8781370831999322030092) (lf 1515687) (lf 1515687)) (node (lf 107598678076773038304280612) (lf 9445777921807710224476) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3244301)) (node (node (lf 121508719730829) (lf 9298113863140357341214) (lf 121508719730829) (lf 121508719730829)) (node (lf 7084401006900703232156) (lf 1212436) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 13429788193594314408036) (lf 3195229)) (node (node (lf 125906229502117) (lf 9298276001523035996206) (lf 125906229502117) (lf 125906229502117)) (node (lf 860231) (lf 122056528871456) (lf 860231) (lf 860231)) (lf 1666398940121808978) (lf 131951596797976)))) (node (node (node (node (lf 286739) (lf 117658348077086) (lf 286739) (lf 286739)) (node (lf 15503581351) (lf 9298276008120105762874) (lf 15503581351) (lf 15503581351)) (node (lf 1712209) (lf 103365099356196) (lf 1712209) (lf 1712209)) (lf 16712114357)) (node (node (lf 96217938911367) (lf 131954281152576) (lf 96217938911367) (lf 96217938911367)) (node (lf 855780697969049742) (lf 8191093033839028895752) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 12913288357932669026334) (lf 129754989428796) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 70927023841345)) (node (node (lf 102265185861787) (lf 6862972507520915324956) (lf 102265185861787) (lf 102265185861787)) (node (lf 16711688377) (lf 120955675049996) (lf 16711688377) (lf 16711688377)) (lf 1071984270166999238) (lf 3522845)) (node (node (lf 8191075032088930599054) (lf 8855464068462118993960) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819325087) (lf 87971265249306) (lf 12819325087) (lf 12819325087)) (lf 13503584177088541573166) (lf 3342701))) (node (node (node (lf 2483200005) (lf 138549740404776) (lf 2483200005) (lf 2483200005)) (node (lf 101716705222821) (lf 9150621005030519259220) (lf 101716705222821) (lf 101716705222821)) (node (lf 6376054855) (lf 127555160834096) (lf 6376054855) (lf 6376054855)) (lf 140754200363192)) (node (node (lf 83418980840616371656237060) (lf 138553498501216) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11216124835161333678124) (lf 120955406614536) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6510321697) (lf 129756331606096) (lf 6510321697) (lf 6510321697)) (lf 116061638510497148659695712)) (node (node (lf 51129505521685) (lf 9298113862040845713436) (lf 51129505521685) (lf 51129505521685)) (node (lf 35738222026805) (lf 1163278) (lf 35738222026805) (lf 35738222026805)) (lf 66528037642341) (lf 3309873)) (node (node (lf 123708011454623) (lf 7084387488397454164012) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691421857) (lf 114359544709146) (lf 106115691421857) (lf 106115691421857)) (lf 70926084186161) (lf 3473785))) (node (node (node (lf 13355901063) (lf 105564793733166) (lf 13355901063) (lf 13355901063)) (node (lf 1417261) (lf 9150621013826612281444) (lf 1417261) (lf 1417261)) (node (lf 696345) (lf 127556637229126) (lf 696345) (lf 696345)) (lf 114852675792889672658419804)) (node (node (lf 10671562903) (lf 139654889193596) (lf 10671562903) (lf 10671562903)) (node (lf 11363716799950966136852) (lf 5903651734897633214476) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1013431976714698912) (lf 140753461313646) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 141303419248833)) (node (node (lf 103914386186381) (lf 9372026939125384740892) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557187765) (lf 8781650056275731136526) (lf 106115557187765) (lf 106115557187765)) (lf 136905372803241) (lf 3522881)) (node (node (lf 55528894308389) (lf 9150611975841031946284) (lf 55528894308389) (lf 55528894308389)) (node (lf 9445602264933595480224) (lf 127554087092256) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 141303419347121) (lf 3309953))) (node (node (node (lf 221195) (lf 138550545711156) (lf 221195) (lf 221195)) (node (lf 130304007577741) (lf 8190993954647226564616) (lf 130304007577741) (lf 130304007577741)) (node (lf 12839492374438441811996) (lf 127555160834096) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 9445872513899808129212)) (node (node (lf 101715631349909) (lf 7822176177757792567324) (lf 101715631349909) (lf 101715631349909)) (node (lf 1368215) (lf 96766418878476) (lf 1368215) (lf 1368215)) (lf 134706081112293) (lf 3162383)) (node (node (lf 8117414157133615890572) (lf 9372080983420424912926) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1564735) (lf 8117414150532183326740) (lf 1564735) (lf 1564735)) (lf 139104396091565) (lf 3342685)) (node (node (lf 8412526040113757855906) (lf 9297996781644673400884) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 663561) (lf 140748226822176) (lf 663561) (lf 663561)) (lf 2056419) (lf 94568469331996)))) (node (node (node (node (lf 1204357) (lf 138549069316126) (lf 1204357) (lf 1204357)) (node (lf 26940786647049) (lf 9150593972437638709312) (lf 26940786647049) (lf 26940786647049)) (node (lf 14295916691) (lf 114360215797796) (lf 14295916691) (lf 14295916691)) (lf 16443547861)) (node (node (lf 10134659219) (lf 117661971955796) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715618958) (lf 103363220307976) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1843297) (lf 8560280145480326545468) (lf 1843297) (lf 1843297)) (lf 70927023743073)) (node (node (lf 18143888236565) (lf 8855220867485170778140) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414197357364871227) (lf 130851279847436) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 1071983720075411622) (lf 3277089)) (node (node (lf 8191210140077751713934) (lf 9298194933431208296488) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325151) (lf 8707583863400931000346) (lf 17114325151) (lf 17114325151)) (lf 62129856946281) (lf 3309935))) (node (node (node (lf 10000375941) (lf 102266124582956) (lf 10000375941) (lf 10000375941)) (node (lf 128105521160357) (lf 9298276022413756923988) (lf 128105521160357) (lf 128105521160357)) (node (lf 118211594469526) (lf 127555966140476) (lf 118211594469526) (lf 118211594469526)) (lf 8523833403)) (node (node (lf 99516071190661) (lf 136354743648356) (lf 99516071190661) (lf 99516071190661)) (node (lf 132504104607919) (lf 130851011411976) (lf 132504104607919) (lf 132504104607919)) (node (lf 8657838161) (lf 127558113624156) (lf 8657838161) (lf 8657838161)) (lf 141304359002305)) (node (node (lf 33537050976269) (lf 8855446047466539712540) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064504349) (lf 122055320911886) (lf 33539064504349) (lf 33539064504349)) (lf 66527500738601) (lf 3506485)) (node (node (lf 123708011454617) (lf 9298023798844391161900) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197744801) (lf 129752707727386) (lf 141300197744801) (lf 141300197744801)) (lf 62129454063665) (lf 3375485))) (node (node (node (lf 2751668233) (lf 126455514972206) (lf 2751668233) (lf 2751668233)) (node (lf 33538393350157) (lf 9298276031209849946212) (lf 33538393350157) (lf 33538393350157)) (node (lf 6376104027) (lf 130855843250256) (lf 6376104027) (lf 6376104027)) (lf 139105067180253)) (node (node (lf 10671546503) (lf 8265096191712208519192) (lf 10671546503) (lf 10671546503)) (node (lf 134702322458773) (lf 8117261023746805940236) (lf 134702322458773) (lf 134702322458773)) (node (lf 6913040483) (lf 8191345275000580702288) (lf 6913040483) (lf 6913040483)) (lf 9482770504547611443392)) (node (node (lf 103914654638229) (lf 7822176178857304195102) (lf 103914654638229) (lf 103914654638229)) (node (lf 103916399665325) (lf 8117261028144852451348) (lf 103916399665325) (lf 103916399665325)) (lf 1117024664621465768) (lf 3260747)) (node (node (lf 99517145063587) (lf 8265006131814288850990) (lf 99517145063587) (lf 99517145063587)) (node (lf 680003) (lf 8191147090228696973344) (lf 680003) (lf 680003)) (lf 132506789224625) (lf 16107044931))) (node (node (node (lf 1206988891270258698) (lf 123157785346106) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 130304812884109) (lf 8191020976244990836744) (lf 130304812884109) (lf 130304812884109)) (node (lf 123160135106716) (lf 8117504237917893689392) (lf 123160135106716) (lf 123160135106716)) (lf 70927023726687)) (node (node (lf 720660063086346376) (lf 8855193845887406506012) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3825639465) (lf 122055186694156) (lf 3825639465) (lf 3825639465)) (lf 9003074085041039229092) (lf 3326223)) (node (node (lf 18144022421519) (lf 8486276985408123666472) (lf 18144022421519) (lf 18144022421519)) (node (lf 8523358271) (lf 120956211920916) (lf 8523358271) (lf 8523358271)) (lf 131957302001836) (lf 3318163)) (node (node (lf 8412526040113757855876) (lf 9298239976024551850036) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1486246157188874250) (lf 8707854082677108604960) (lf 1486246157188874250) (lf 1486246157188874250)) (lf 2007157) (lf 116558702215196)))) (node (node (node (node (lf 1335443) (lf 98967321215016) (lf 1335443) (lf 1335443)) (node (lf 89464347826477860678582280) (lf 9298239982621621616704) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 6241820693) (lf 129753378816036) (lf 6241820693) (lf 6241820693)) (lf 8658034793)) (node (node (lf 14161240211) (lf 138552693194836) (lf 14161240211) (lf 14161240211)) (node (lf 62125695688749) (lf 127552476479496) (lf 62125695688749) (lf 62125695688749)) (node (lf 53332690051105) (lf 122059079008326) (lf 53332690051105) (lf 53332690051105)) (lf 70926889590881)) (node (node (lf 15944730714125) (lf 7822257242551085383708) (lf 15944730714125) (lf 15944730714125)) (node (lf 138001528627387) (lf 8781650055176219508748) (lf 138001528627387) (lf 138001528627387)) (lf 7047274597) (lf 3309861)) (node (node (lf 10625612834976808796184) (lf 9372026945722454507560) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 70922862567457) (lf 96767358402586) (lf 70922862567457) (lf 70922862567457)) (lf 70926084202601) (lf 3457393))) (node (node (node (lf 1006706695) (lf 123156845821996) (lf 1006706695) (lf 1006706695)) (node (lf 128104984289417) (lf 9371954913417183887446) (lf 128104984289417) (lf 128104984289417)) (node (lf 8120885333) (lf 1704016) (lf 8120885333) (lf 8120885333)) (lf 139654890217658)) (node (node (lf 7822122132367603810436) (lf 136354877866086) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132504104607913) (lf 6051171644292049518604) (lf 132504104607913) (lf 132504104607913)) (node (lf 141302345490641) (lf 127558247841886) (lf 141302345490641) (lf 141302345490641)) (lf 141304358772929)) (node (node (lf 85837127663781805736280084) (lf 8486529180390187106332) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570860061) (lf 103363622961166) (lf 68723570860061) (lf 68723570860061)) (lf 7584161833) (lf 3522871)) (node (node (lf 1008911880453062808) (lf 9371900847131911159852) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 141300197728417) (lf 8560280126788628873242) (lf 141300197728417) (lf 141300197728417)) (lf 141303419363565) (lf 3539325))) (node (node (node (lf 756688309476966532) (lf 139649654702126) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 59927477723173) (lf 9372026979807314968678) (lf 59927477723173) (lf 59927477723173)) (node (lf 68725987057749) (lf 129757271130206) (lf 68725987057749) (lf 68725987057749)) (lf 141304224653501)) (node (node (lf 18143619751945) (lf 6420178592157042720796) (lf 18143619751945) (lf 18143619751945)) (node (lf 1098979476296204436) (lf 6936696424625011425292) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 126459139874978) (lf 8781650092559614853200) (lf 126459139874978) (lf 126459139874978)) (lf 3178761)) (node (node (lf 121508719763613) (lf 9371720695450234617886) (lf 121508719763613) (lf 121508719763613)) (node (lf 106115557138589) (lf 87970862596116) (lf 106115557138589) (lf 106115557138589)) (lf 68727060930661) (lf 3260753)) (node (node (lf 125905692598437) (lf 8855392014166615818286) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023044231) (lf 8560136014899087638560) (lf 127008023044231) (lf 127008023044231)) (lf 9445818464107209818288) (lf 1080987063388209219))) (node (node (node (lf 11543879812) (lf 136351925076026) (lf 11543879812) (lf 11543879812)) (node (lf 1062952877965025420) (lf 6051252706886319079432) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1826911) (lf 8781641067768174051376) (lf 1826911) (lf 1826911)) (lf 1153061709118554302)) (node (node (lf 828750302635262088) (lf 6862963500321660567580) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 8120639529) (lf 8117360102938608271372) (lf 8120639529) (lf 8120639529)) (lf 1099008067021611172) (lf 3277077)) (node (node (lf 52228882915343) (lf 9297996775047603634216) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228243487) (lf 130851816718356) (lf 4228243487) (lf 4228243487)) (lf 69826572574827) (lf 3408231)) (node (node (lf 6912598055) (lf 8486457139288823463994) (lf 6912598055) (lf 6912598055)) (node (lf 1712271) (lf 1343524) (lf 1712271) (lf 1712271)) (lf 8121131061) (lf 136349911810076))))))
set_option maxRecDepth 524288 in
private def p20768 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21a6b8c25b1b4503be07380ef05e135b601f80888f9f026405f47cd80ea000404447bb8c7a0e4419247b982fe1d1c3dac009010d1ece00f80bc8f5b156c143858e847708a411d82f08f4700fc3718cff01111e560358d8e8ef700ac6b6475184b2371a3a3c06f1ae104260378108820f01bc083410580de0412045c06d01150236036808c810f01b404343a586e20e92039c06b00e501de035807680f301ac03c47458ea21d12393c7510e4d1c3e3a8870e8e771eb439d470b8e8e1c2a380c7470e011bde3a386f68ea71ed43a9471b8f6a1c6a386c77b0e191e463dd87b88efb1eec3be47438f761d0a3bbc7770f9d1dc63ca87cc8e7b1ecc39e47578f661e423aac7b30ee1179e3d185e687ef1d5c1fb47538eaa0fda39ec75307ed0b8e39e82e28e771cec1714d0580da34125a9c3811b0d106620c8d8c86270c4c5a944ff8a9a13fa3bac7950ee935b6035811f012a35b403c4de9809a341e01a8d069bcf0bc407782d30179379633b8a669bc7187c4624de1847608a43394ddf809a3776076803300c11e5e3bb87969bb719dc2c74dd381da374a6ecc3c11bab01246ea4dd78a02154a6eac04b05e1374e05f801b00bd37460ae8dac97fb09845fe4069847e019e033801500d1373e326846a9b23039425781a683ef00cc6c841ef83ee00640f74dcd860a02f26e5c24105e11cfe17187510e7d36c636a8db10dad1c163da87049b9315642ab84d90a2d188e31186d8971b2e3456f8ad3023a2c1a5c6cb8d023204cc5d34b8d97ba049c5c64dc784b62bc2372c7b50dc92e46644864519252b665c88b1b02522b625c8c125027a2ef24d0c64d0ad5262e4d0898b0d262692260c4c108252b5e6d7847a959f2b3c098811b026a2b5a567cb91027a04a45674b9195c604945c84dc5912a2224349889095f3095c57c419f8e2e067a6e1c39b055d1e063d687808e631d1c3984dc1803a07c26dfc01d03d936f636789068df71ed437d4dbb8dd236e638b81a68f4b038405446fd8f4a1bf238cc7470e3136de1cd81a49b6b00cc0324db3806a03cc11a80689b6318243384daf8c760c926d6c03100f936ae24e846a9b5309fc42146ed8e8e1bb238bc7950e2d1d9e3da87669b4f184c3354da5813204326d1c02500e9368639787609b3f08d403247098f2a1c226cec2191a3d366e67280749b3309941604d978c9a098c09e856b19f201da6cac78d0ed90f161db83c505e1339667c856a99c312ac25c8bf28e5f1ddc3974cdd9b2a337425084ab19c933766ca8cdd093233826cac4a3096e12b466b4d93802e020a6c8c24101e201926c7c02b00f233e42b4478d8eee1e326c6c0d508691ce61c887389b170d6c31d866a86af0d5c16e82db064600ec0ec8d89813200826c3c6330d16161c33c4d8581661bbe18382dc8dbf1bbc3d986de9b070ba417281969b0312f423d4d7f842a01923acc75907ed35f637687470ec5355e1c583ca8dc31e9437047c19aae1f023c4c7b50f1135ee3a582ce9af30c5468846bd87161af41e84d7782060c626bac7490f871f0c3e04d73862618a26b8c45b02fe04126b7c1b5079d35b60828d6b8e061b8a6b4c7710f661d6a3a0c7c30e81359e0938b549acb081c2894d638c220c2c1b081e105b5358627485f48327064c1674d2f8626353a5a9c54d0c511c463088b528307060c1718d2f0e21357e09e8b709abb04ec56b4d5b8c7219f26acc3610606185416e4d578f861e9a3d0cd57043d1c963d087248f571eb43d54d578e4a1e843d74b538ada19aa0c9c7330f51063e0c782ed03251d3e5a9812716dd1b6e36d874e9aab2efc58e811917e9354e26c84f48f071e843c14d518c1e0c24314474d89b2144a3a5c74b0e671eec39947398c7a1a0236ec6dd0e720b8a391c74d0f5a1c8a6a7c6090c511e7e3d0879e9a9b186416f4d4b98e219146354d49986209845774d4784c6309a6a2c635062d0a5631c867e85270a4c17582949a8705640df4d2b8382084a37fc7950dfd342620a84288ce7061c0c282f08cdf19cc2f4866e865318ec19444ff8c1634aa27bc6110ce217bc27b44f985c634243a443d38416137428840ff89f217ac27f40f781fe0ba407b43cf87a60b941e74d419436291c3558a4a943b2874532868f14cd34fe30b84f486230c441254d3d81fa03ec69dc1551a7102d605a8d39806e01f269bc3c3076a0bc269ac275007201fa699c30b049634c617583ca931300dc0b1807c8c5f0c3c31748d391a634a44c44d2f8f5a1cea215c3130c5d109e21385ed085534b62f485f108491456133807e849b081c28a4247848e0b9c1264d2b862618b2694c3150c5d349e18a862c9a4b083c691c4d90a21348630586269a3f00b412980751a3b0ab468dc6e50f6a1caa68cc6e90ed71e543b5471f8eee1c7a68bc3fd07fe0a6268ac0451a270a1c044471d805a1c7403ac06b00e93446304862a811301b40444d0f803a0064686c23f00c5342e2ce85689a131f0c39c4d078462018a682c0450111340e11c80629a031b8c67fc7b30ddd33f607582f08e071ecc3814cfb8e0a1ed43784cf98f1a1ddc375471d83aa1b9c3d2871c99ef117c301865299eb081c1784327872218f41934cf3861a06c407c4cf1841e145a299ccf114b614cc4ca4cf18a3614844cd4cef81a610d2676c23d04560bc21d2c2f5065e0e92675c4d70a09) (ReplayFast.packedGroup 6 0x34ae0168e2e844f089c2868d2a9e7b199c2fa4f3b9c020a1c79cce7d05593cc601c8f309e6f12cc2084f35807209c403f4f33807201f26c8c39b026a3642798c27101053cbe28e882c85b30c1c16c4f2d81c206822c7c58f01113cae20f88509e5317c42f48428829b05346d24dc19c56109405f4015802a37022c7c6f50f2e163a793c54110513c961fc8ca29e4713642874f218ef21bdc0434f1f87ce328a78ec3ed198d3c6e1438d1d00ed3c660a88dac9cbb05cc72e81a4813b02740c2810c9e2f0c1416c4f1582b601ea789c1351b6d3c4616a81ec9e1f055c1df836c9e1b08940e081ec9e17346403b4f0984620b2a783c4f309da17d2782cea91d453c0e24d84109e030be41684eff8c9a156c6724efd860e02e407d450783fa135c2834efb8b36104277cc7c70cf53bde13b8080820b116408e81049deb04c403c4ef384b601d270dc4f10ae91dbe2358e1b0edd390e32f85749c630144718404f809e390a778c7030dc53bbe20385169ddb175c2ac4eeb824a1c0a774ce8108213b9e19281109dcb2ad41f78cae879b04b45be430d861a0f32771c0d3086d3b8617682e501f9393600a8e4c9dbf1ffc22587f89c7b044471e810c9dbb007c0f94edb81c21f9276cc33110c5361e0bf8d86936f097403c49b582ba0202249c493072e1a0a4d7c167010510d621b840108690c0618080c90e7526b6435888f065e21f24d4c2631351196e12b8d471861188e32d86229353097460449a7934e26dc4d6832f1369269e4d389af067226a24d3c3330686269a76bc3ef07d2326a46dc0b911b503461f48ca0819b034406680209dab209c29e88b49d8b057c5a4c66108f11ee62718b128e071c0c67f87b88b7f16fc2bc4a3d9c5a3b1437880031c4523765a48b7d012a2eda46dc61b05bd20f641f8443907a110c42248d98c663a6432987910f891c8e1b982a103f61c8a229c8dd08a6236422888da88a711542298a3c91bb1104222844711b90116022808c9cd317fc7344ed38f561e724a3c52b128d3b463a087b68a4b149429d853f13293b3e09280769d9b00ec05e4ec9812e02f25a4cbb716fa323c6608ec916913b2e04a8ec49d9304847624ec7855e39f46824ec59c5a33ec3a34ec39d863b1429f853113213b16761899b0a722952761c53b0a8214d44c74ec18ab61cf275fc5b108213af612d859d0ad53aee3da81049d73115c3a94eb7855e1cac39486e519fe01d4000808c9d6b046412d80769d4b1b9467f8ea500e53ace0188e629d6319dc2474eaf82ce09ac0404ce599ca01e2163c3bb058d3ab60a3810c9c2b116470a4e07883e381a755c0ed00660ecc1dd83c11c4e375404b8e209d5335f42084e0f9c1e0432753c6eb0dea01d4752c001010d3a8e015813900e5037e06f8117012a02a437c8cff1cbd1c8e17d87229d431a0c33e82e50bd218aa74fc20f0a213a76010820905e11c8e10f872307510e061c0867899f300b42718cf89d3718dc18c4e998c6619e26d5c4571b553a5e016826100e93a5639e87870ad5145601c85149ccb39946d24e93828e11da748c03702c6020a747c0251d1b04cc0394e8b82ba38ca1fbc3f71d131dac2334e87828206246d24e85828e3a12730ce0708ae3982714c65d1c513a160c481bc9d070f1c1654e818dee1d8a67cc56919f201d273fc02b00e9066e0cd82ae9cfb33fc3944e7b860e03e273cccff1ce939de37b87589ce318647384e75808a021a739c037029201f2738c1e705b5396e0728e5a9cdf0a1c0454e39822238e40864e6d82a201f2735c645096a11ba734c2f90c41399e04a8e529ccb0e3c0884e6384de01fa724c179093e3922730c76b07ed397e0b98d869cbb39140454e5b807e392a26ec20b09ba071a685c55b1a15372e1168dca9cb31c043b74e57829a395604c81108bcf1d142f34e5382ea394622d81049c2711640b98e130209393e0788dd49c9b00740f947a5883e1e92725c179094a392671f8e478342391638b86f29c870144178441d883a390604a80a89c7f05e40434e3d871e0c9271dc0871a0201ca71cc38f1b5d38de18380fc9c6b1274233427584ea00e40414e3384de020237fc6ff0dd138c628683e09c5f094c03a40c58c1e03123bdc17f0ef538b60bf808a83af075c0104e2b817a186c05f4e29899211ea6f2c61f1bc9389e05e80bf0c360b6a3bfc095023e1d1a3bec1ed03e213cc16e46df9c021b7c02c44df8386142c26f40c5861218aa060c0c5002e0302273c77f0efa139a708c11f1c2138960bf80869c471b9403c4e218476017a70fc65d0ae5358667e80668f071b6436b863d8c721a121c8c3910c7a1a12277c4ef1ac10b8e3c182e29c3b00c403f47098e120fda67ec0f319f9381e22b8e069c371bb40394e198b9613c42bb4e178072099c03d4e15812a048c0824e138e121bcc0434e11812a0412707c187022238361928daf1c1717c42f4842908f9382600d80609c0f12642344e0599f60232701cdd500bd380601f8d129bff05046d24dfd847e37ee07680669bf308fc1644df7808e37726fac1c100411f2e3a287ca9be704e401580788f9f05043e74df181d608ea6f7c23b00cd379e01d8de69bb303b46ec4ded809a018a6f5c70308b237ac08241098e0611640848deb80221cf26ecc23100cd36d601a823100bd363e1d98dd89b1b03b46da4d87807e)) (q (ReplayFast.packedGroup 6 0x3bb62e585731f963bb2274c5cb058a412c2bc84e91f96417e678855697bb09a45ee505d9d3a08341784bdd8b9608cc2788bdd1c35416e161905785ce415a381c1270e05416613690489af335e47bf81bea0af0b9414c46738ce604327e3c23f0b9609b47e35055898e104a7dbc1591f6d414e3248daaa0a33f746d78572947f10bc2518677147d390e1368e429b6b03b46da8eaaa09f0afc0df4dd789c2375a826c38505913ec620984c507fa3ec46e44bf78132050405e4b9797ee049c5cb504b8b9615da758c45b02fe3ac2824c6690af5411e0bc8e749c9f00cc0318e4f00cd411618a80f8a0870314315860b03e5410625f8412a07f0ef4165503d898a1b5281dc09f0be93716688862b0c1a11f234dc6751b8a1a5434d88aca0730f1c2ea8df89bcf05046f344e78c8e139a6ccc3bb1b3140de32284e68e131dac236406b80d6116c384877ea06b01341f050338cee163a6dacd8f1b6940c6263847a9abf04dc64b4b879abe2e1a817c04d00bd119e22b8466a0530b54814502d8b321914463502b8b32231a6f3c0991bcd40a67fd8f109c2716647094ce58b32156c323813719c9139e2cc84e6a0330eec80c5027837e033c0de50258bb240725d5c2651755408e1a18834a043175480e501f8ab6166c2b545698ab6166c2b4501d8996104a80dc2e70531350e0768d42a03309941654e13827a384a80bc15308f53f8616a8fe0a02b047c0394b4982ca2d227fac147021d025e04b8ff486ab0e141aa8daea027056423c501182721914672500f8742069a7dfc1c3004116be2d78fbe9a3b3474779500d86060bc2805c253181109c601c8270a013038c09180a8a00f026c2124f158ab61632138c2711e2940160ee80c09ac3372c6b050038c9a04a423550018d6e0a527ffcf8d05ba185423c4ffd894222aa6cfc03501e6367a7fdc01f1d993fe636783ce9fc703847f14e9584b2193474a472d8e2e1cb27fbc38b0d053fd604c81909cab00e47fa44e78ab615aa26bc1491ca90b4e26b84e70a0903c607882d29feb09c47f64ff3896631f27f8c6fd014d3fbe0188dad00fe059c13d4fed82c201ea7f5c235044a0bc2211c4230be93fa60a58110891b10bc24642d385a63b326e1c2591b853f9e0ba811b1b6d3f9612c89a088d311642344e958ab6167474a4469823a11a27f1c12d034d12360ba845b09193f8604c814b1d99326616a80f8834b04c40d24bdd83de35641654bc1916622d429188b697570b540ab836d87760db25b0cb61024a04f45e04b619756049c64c4b5d96c204f409c8b5c96c32f7409b8b609fbf0eec1e38c929fbb09b433485749fb709b46ab4e1b8b96386a083c45b02ea041a5e4c0331a192e265e4812717113f6604c814b00760b540614fd7895210427eacea900e53f4e30c82da9fa321a42c188709f9f17a42f784fa9b0319a40af8d809f9b167c77fc677119110c616a81ee81ab03542184e1384c63bfa084c11d1c2501be03781089bd701bc6f54f919ab63e423bdc45b0ef533e61308cf88f5b16743d64d9780d6365a7c2c69d1f093bd60128ef481a30fcc06840df804e037a767c2631d9d196e196865a9a8f096c6a34bfd84c62ff270cc2691c313e661c48f9899d7146c6754f0d806a3c327b3c37d1ecd141e29085069e0317fc7804ec589923b1274dc37d1d353e0e1b08f829f971b0c6bc48db860e236a189c60b06253f2646688950d42233a7e3c3bb0595340e01a8d029f8b033c0ca4fc3828e11ea7e0c1ad1d593efe1d082ae9f7b0e1c14b4df18cd237c27ddc59d0b19370611c80669ad3161c247458988ae126c2c085891e0635a4247443181a610c46e047cf806603b43e74f7b806a3dea7bac0690bae08fc7ba84129f73061c1d981bc9f6f12f423b4f1180763c427dac4b1082137c60a9847c9bdf37bc0308df100c537be025804919fa37ba37dc0090e2a1bec0544ad789762b5a7d9c0ed1b693ec631585eb0c16145c2a94faf862a18aa7d6cf371afa3d1a6e9c0331ba53eae05880209f5300fc71f4e67822e399a720c1171c813e9e30686269f4b0f547ce4f2182f2127c22b8f209f4700dc0414fa18bae104a7cfc41508653e7622b873c9f370a1c7a74f9983560c327cbc401080e143a7cac37d0c6e0c5c3e58678821702640854f9380a237d27c8c6830e720e2c1b446538c6a194a300c6010c6a157c3284f8f8c0e0b3a5c6cacf17193e3630d80b90ddd33ae0ff858519d53e2e2fd85371f130bfc3104f6386fa3d8a7c3c38d051d3e162fc853d0c413e0e1818f818c2a0b6a7bfc6c5061e34427bec0b301f105a605981689ef708c40f84f798c12189a7bbc5870d3218dc1c04f75836e0b2a7b9c3950d0519ee319867a9cbb047472e4f718b8e18aa7b7ce811c593db6208875d0eb61b9467f87cc9ed7198423d4f6985de0a627b3c6370cf53d96182861903c20b7a7b1c637090a19ea7b0c60f1ec1010e02080430e750c2618482dc9ec30c243164f5f8612183c16d4f5d8cba09fa6abc6690af11aee18786bb1aad3d6e1578d1b00f13d6630f88ac9eaf18346934f559e3e331a7a9c3e7198d3c86790848c9ea31bdc3bc4f4f82fe1d1c67d80449e9b12842084f4b811639f41574f49873a19243584f47826601da7a2c41f16f93d0e15682fb055d2be657c8c8e9e8309446e14f3f82ce3cc2717c1510105) (ReplayFast.packedGroup 6 0x3b4c40b417b86460e348264177806e01fc03e805711960ff47d188c707f60ffc1fc8e731a76063c40b817708aa20ba0bbc53b0536103c15982b9049a217444988c106fe0bf435581ff0b0a087202bc03700fe383473185151a763d7c43783fd02ee015c41782bb056613fc463885d11720fe4298824d1182161466440578536015c2ec817b144a22e20bdc539039e307202bc0a3118e14fc02b8ef082ef14547068f5f10de00dc739807f13120a6c69d840f014614642eb83f9118e104c1fd83ff031e205c0bb88b90a9a150c41788c105ee07f40bd885d056a224c1ba84d10d0e1ae44678583043b16f4284879d07ba1cec45280c7087105ee142860b059105de1ff83fb031e205c2eb88c70a320a6c02b882f05660ae42a3885d112623041b982f503fe161467587850e4e1cfc146817b02ee06045c940578c0e0bdc0e782d10e6a1c94110821d00aa015c0fc81fb0fd221747708d16a14302cc3f44fa3806e01fc03e82bb105e175c22ace630a2a150460e845510de073c778c0ff1171115605984550fd13b4e7398d3b07fe435a768c3fb03213b0616d886e84ef058413b4e4185d60b941214d879d8242826a4c389079533ee3bf8cfb1b0d2fee0bc8e7493df038472049eb882e044213bc2771f45272e80781271de114262de85090f021e724e1ced30b79270631a865112bf3b4418c443b8bde17c421d82ef0a2d18f61828f8087570c1417843a7872a18f2170c3ab05c20e9a1a5c34b067a27aa0c9c5ff032639a24aecd4917f5256e4ad89c112ba12244e5495b9386256c240895e9387120c24289c286630cc41a3834113dd2bc63da8af0987338fc7408fd696df04cc0958b6e8cb7196c61c4c2784a6309a2a4c30f0a91399604c8e64a15b0df48564e438b9e390a70dc2691c353e1617f8f84a1bf1bc43728d2aa1bb12846454e8f9a023a3a86dc06d19fe1cf40068e3ea1b3019c7048e2703ba02f278ac59b1e29435e1fd818ea1ab12fc6454fbb8ab63eea084c12702e637ac3718e8d0002000c0844c399a8e30e2869ce87174943460268d02820b1d74082875a83ab09540ea50cf8ba6324a866c3a119253af62ad8ebca197168c6cec2871b394326164804b009234da857c2610b32156c857419f833e1bca863c5d32039382600b8e08a017096c80550c59be62dea861c3e716254306086877b176142fe20f889ca17b2dac20f8c6aa1772e7c636817f1679007664e83e7196d006e00b801b00c5006600e801900c5288e587841f159128767e48a23143a42ec85e4a238d221a643458a22a1771aac34a90baa17b1a443448a1ea1771a84534506584c2096c6055015988e2bf412a8aea9e73311c2718aea939b273429489ce9e5b3ce40444e75894a3cb2724c12f1c9138560bf8e1519f639d2708cea3027241926b5c02b1c2235ac80a50b9828636b285bc277135d42d63ad8f36820b1c1467f81049dcf156c2ce8fe49beb16746e1418983123ab2696c5a908211cde01280788e1b053c79842cf859e04fc38687368a931b2c2a48628949714f4734460b861e182c366862a944b1524690494f884e026407880351baa253c0748df505e1253e21380991a5a3f847734937929e252c34989369437286c5128a170d32292a613c25d184d289634b86ad1449286e35586a90d22286a0fac03b05aa07d2569cb07158e048c56950b399ba228c456843f113142c63448892a15f19146cd50ad8c6e0c5a807c12700e512d625a900ea15720ac41182a510393bde0ad8ef6a15321dc4328339115d20a610c82ac8583148c29e882885230a64160428f8522102c14750a790c621cc19c8892a14b39f46e149ed86860ccc4f650a387ea11b2752c75d1d4a1d6a850c75b1df539e673c86e2a13f0cbc6bd83a4a13b21dc432832f1111426e13b80829e230fbc7885095a12a2baa7f4c3f1197d001e003800d1d810c8604c83211fd111be09a846e9fdb098c2734f1187da2aca3d9c12f161d0f4e1268f2307a607c23b8c7b31e211d7e3b8875e9c1b00dc7f6438f82a239b400b810d02220e3c7064fff860e3ffa84cc0991fd1425e81b8cc4a12b097c5825093827611be326846ea12312fc46b508f883e1f92846c3e915090f6e1ed80d107ce2aca6f9c1391be6419683286e8936f00b44db508b87c630fa2b7c56f08f51c2e3858778a11337ac3b2508797fe0984579508587ce2f82841cb1321030f9c585507f96f641f61f38b728cd717c4335465989c619624e2cc8d07ce32124d5c9ab12e6073c4e2400980120b3405340d381a610e283dc3e3193d41e61f18b0aa0ef30d412e8bfea0eb1014585506da0da41ce202907187c630f2837c3e317c141b61ff8c3ea0d741a4564802f15d541a6016802b16c93fb61358feca0cf05546d650658ed6381a1a9c35302de0432830c2d900cd40fe584811b15c9405e4e689750a56273a794c11f174d2e260998b889b4f369c7948476980f41846034b57878e13240df474f8e9e049409e8b569e7b09b42e7903e86570e3c19547958cd2405a32cc2610ab6165c3ca43598cb23cf21a9c113021a0d4c1ac82caa0c73aa403a4da788ee369c23d47b597fa1ed21b3c15705aa0d9a69fc421013602fa3fac7fd0fea1a6440149a99a7e17cc21447b5935230e2117c22f04460bc2082c1730f6a0412830c25d186d412e17782e701f1))) (q (q (ReplayFast.packedGroup 6 0x816481890b08be2402100c20504020ace05b8faa80ff081403f424d8e8242b211ec027083e4022115c45b1ad508860338e091b9a436210ec17908ae12cc378875d0ee6022c6b48f36834719146d5419d82f2392c37d8e748327189c69086090ae505de0bc8e6e820f077431e40dd8ffe11343fb407f8402008202bc30f1b8901161fc8c4c801f037402b800f0c9a2624620400f9a7600dc73189891ce601fc03e811500ae03740bb8515049e0fec1ff83f9173a314462d8c0918be2ce4324849f02ea318c00780450de61dd4246400f8bb2064c001800f02ea0a1424687730ef21c1438d87190dee041c72f833306722a840d181d301b60854864805e8327394c3828773091905de5f5864d179903767068c3481b32f7c2718bc48197136c0e340c78e121e2a05dc96d12c2161c4b740978a4e2642047c08f012e263c28e8992812f14dc2958a4c811f14f4291852f1319015e739803700fe26247068e630a2a0a6c69d80a300ae19bc19486870bb2023c05d80c70ce218e404b88c511921b0c1fd83ff115621f40c78813090a3d7c645832f10d5025e14d866f0d0e031c33885d901b20acc04b40c78c22182410e887f116e0bd40ce40978cde17bc31c80cb012e0fe406e40978c7218c42f780c707f2025a063c37106e6213204bc687081e05dc0638097119905de110817710b6064c42b4221919a230c0c9c5471ac9037633786870a3213dc6b281930a3621ec42b80dd1185064e43c8855117603761d28d751eed032e31c86310c7a19bc343840f1096032c4388373070203743e383fd07f214643c0824d09ee21a4675886681b30e6433785d905360b240c9809701b221b210ec6090c2a21b20c9c66f0d0e0bd40c986710c22182443f88b7033b0e94197874b1f1d064e33786870c62064c1b883a5065e1d243a083168327025c43f40c78b06037205dc08f0732262470680371cc619bc2ec86871ce60ca428a829b081e028c30e80bb0592064c0ce80c7104214f452587af0f521e7c39985bd1e0215f40e7887909ee18441fc86710bde417a0cec0a30652064c17e819d06e20ddc43088830c2a18e4338419d8cde1a1c20780d9103e14f40ce86710bee17ac31087af0f3e16f42be83fb07f20e9c6788fd0833b103c2f786310c7221c41fe83f901ba33c42c18868832719bc343887d018e21ac06ccf8105ce0b9468b40c785fa031a05dc08f05fa262470680371cc619bc2ec86871ce60ca428a829b014618f405d887d018e21aa05dc5151c1a18f404782fd131200dc731866f0d0e39cc194829b014602ec28c852f09ee21e443380c78bfe427a05dc5151c1a18f401b807f0566023c4c48e630cde17643438e7306520a6c20780a3018e0bf405d80cb03260cbc44185871099032e425858710e102ee2de879d0f361eac3e186211cd2178c425838110e102d60688ab2811f262470680371cc619bc2ec868700fe145414d840f011e0acc15c863d109e223c43180b5112202ec73487af0f3e16f42c38895018f1ad420940bb8a3214bc27b888a816b19bc04bc6c30825023e4c48e0d006e398c33785d91ce60ca403f8515081e025c04782f305fe0bdc7c0886d0d8a218a04bc66f0d0e0a6c411882b10421adc15a86c510622074416837d0c6e161c06e85190a5e13dc413408f9312383401b8e630cde17643438e73065201f428a829b1a76103c05a888f10e60b2406388910a7a02ec3d387af0f861e7c04785bd0d6a0e542be83fb0f05023e4478687081e225436b837d0c6e12fc06e8583111a13747b380cb110e1224405818f0726023c04b80208197106401083df01b210e205dc53d1496188443185fd01762212063c88f0cde1a1c20786b30d8622541fd88891b620ff41ff83f90bde063c678880b111a3d8c2938583019502d64c48e0d006e398c33785d90d0e39cc194807f0a2a34ec35b82b50d923e0c36283c307f60ff41ff818f016a231440a88cd10b622b42c38485169e2f0c0b98bf8816b0fec7398d3b07fe063c05a884d10b22024429884b10be3d8c3e08a4a816b0a6c20780b5110621f443085870a7a270c52540b583f60fec7398d3b07fe063c14d840f06f2031c455881311923d8c3e3830108961f9c05a889c818f0de40fd853d018e18dc0bbc58701bb19e4065c5bd01931e7c3e440c78a7a20644388a4b0f4e1ebc36e8725018e032410f87eb00aa03f202bc03700fe262469d8057119605dc2eb88c701ba032c34386a9051a22ba06ec2fd05fe224c15c882e819705dc2eb88c707f2146402b88cb006e01f4739807f1c1a0a6c69d840f05761e9c3d7879f0b7a15f406e8893056a0ae442e882f02f608842c381fb11022304467837907161b740638ed1102e0fec06586850876229206ec29b081e05dc28c85d7118e00dc03e805711960aec3d7879f0b7a1ec436d87250f4e01fc706819d118216142c1885d119e0acc3dd882f110207f41d283710dba087c43783a901ba42820cec29b081e05dc28c85d7118e00dc03e805711960aec3d7879f0b7a1ec436d83f91ce601fc706851504562174159817b11020e941b8886f075202cc3f4819d043908ae1cc857d118e0a6c14285870592233c115823d0f76145c44085eb074a3b0215dc6211cd217f443780bb113d08860ff858504410a361fd84d0844316f43ce87810f5614142f28620843b) (ReplayFast.packedGroup 6 0xc3416c8cf31ffe00540db8d0701e90c3630c8f8d0c1e18542f582b9057e0af40478097060e02dc05982d71cae26242bd8479036e1b3c18682eb09ea10ec2e185550a2e37b407e44f58fde0e566238bfd21290ae604780971f1a0c1c1ca86150c1e186427a82d901660ae472b89890a0a0372289c901123e0cf4497450588f206dc21d8559047e03f21dac3b511020cec42343b5869a0cfc41b42b9872a186427a82d90166183c047850508260ae41d98eab076a14267888cac876b33b42ac42b98a0a13d416c80b3016e0e5430c860f0c2a023c04b830705720ed4191c4f701f90ae67cc830d02160e2c19182b90ab20b041f28cca86470e2c2ba807b064514161ca861909ea0b6405b80b30c1e185404b85050ab20ae4676857500f60e2c1da832387520c8a282c1b709ea0b641838505001e03f40db84f7076a1352282c4f5011e30740db84970732036c65b8c8d16262fa409e8dbb136d13de11d8e4e89eb0e54307808f09ea31121cac307072a0b741e380c5036e104c07683b3016202dc04782db09ea40347c983a4872b0c1c1ca80fc89eb08cc2ac855703ce1412244c8b1114612244084395860e0b741ca8d8505b6023c7c68c45060e13dc11884f50aae141610782c489ef18ac7bf86cd08f113d611881e71c9e15641da862a887710ec81f8ada887710ec5d48131172910ee092811917bd0f0e5da8c8d024a2c4a1cac30705b60f0c1868387072a10ec13482c489a313c42ac443b812e3614186830705ba0b6c70b83a9018a0e541c5808f08760c8c66581e70ab110ee337843a864719bc191843b887612362468b91191d12363248647197110ee4a689510d222552191c66f192632f4666832316310f9649b83e50d461a2c49e43e592a21aa449d42c185822f7c5d4811d192d0b061608b9502522fd21cac307072a0b6a1e1c30705b60f0c11880fc87870c1c1da82dd1c9e38da1d2cab319420f9465642c1826a046c5df408f8a323d840474249874a14942948541132508be117824911ea148c47b42498a7a251a117c8f91296149c4a440d987120f0a047c0d90492023c21d41db8a52150447a408f845e023c28c84d9091a341c0ed83b31dc1076e0478519045e1364183861905ba07ac0ed82c1057a0dfc1e985c109e91236108900d0a260ecc0268ee0887714a4793422f812e023c16082bd01b209241178f8d002a10ec05b80b303e2070422a88bb091a06dc367830d1a0e3b82246c8a910f21a4c246844b1255123615e8d3719260cec42044558716403221dc30701f60c1c16082bd011e3dec0e0900d076603e2160c2c1011e0924162822f03ce3b5406c42c181b2092415b820f058214f41efc52b11790b06160882a841f0e1c107900c87bb149c45f43a58a4a296c296899a81b3025c43f80d9074a21121e1c11103190ea61c483b302162e321d3c8f90a5a25221d2c3a50ffe0cec61a40d98492023c0f380d8874b08bc6c28619116d092604782311c6e023c0f082bf045e0c1c1d98cf5178108be183822f057e0e941d98cf504910e96117808f072b08c471b4381816633ca192c32507022b0c0948aca870304846ae4325826e1d3a117c5390a6a20b2050c2dd0bda02820e6c13716ed036615e8ec2811f0c1c16d85eb05b202cc05b8f831ebe3f4c28c8097011e403469b838b01b2093c0e683250a223b0c2e0807b15e21ed479c822e864b0e041928a07127e293c5288a5306761a2464943818702324c1ca85211e5d0e5645f8537132e1a244cc43018602147c29c853513290c0618083258a5214b44c84301931a150452741cd860e0b647af8fd30a320afc0e682fd9782092628f85310a6a296a06cc3071ebe3f4c16c851901b20ae40e689cd0a3e14d44e841cd860e092402d81cc81b30c1c7af8fd301b23b0a0e6c4dd0565036615e80d9139e15044ba40d98a72206a047c2d9016e02cc1838fd31ebe02c47c680971f060b6c03f820b011e0af403d82eb0bd20bf40e680d9064a147429b8300864b274c484833f1365036615e80d9036e3aac1e38c93064a323c2e88c87096e25cc29b89c6864b138c1f98a8a81b30af428c830d0d9e173c23c8c8f09c603646098ae9026608120e6c38115e217040e685cf0619073606d81b720260f1c649867f072a07344c585370a4229820e6cc930a32073430f88d30d1a268a0e6c521039a0c9460943958a6a252429088f887030e0419e834d11da14dc493438187020cec47d853712a10e06505852112fd0bf604782bd05fa06dc1e39017070208be117834d067628221c0d017011e324c57885c10cfe0e541c088b2872b296452b868d14810e06295882685fb023c15e830d0d9e173c23c811105fa2bc442042fd959e08be4a28923067a2412105c20b06e9025e1838385045e0bf416d408f811e14cc52a8097149d0dfe183804f05650dd610882b286e711942318898864b11942318a2885a7162c169430191ea25dc1a68996845f0e1419283010bd20c1c16e83c9045e393c07e432384c619344854301835606c418083851b4a0c8a1b8c37106e624cc244893c86e71214241893486e32394471848111cd0c5e255882510a60a8c45587f911321b1c23282d086030c1c1c282dd05fb17a419242f385a21fe422f87f685a3200444f8461115d0aee15d8c730b3631a215dc5b10b3a32c215ac75115f1)) (q (ReplayFast.packedGroup 6 0x23c0298519060e0914188805d00b6075a029c0c9058202cc0b4805302d60c1c30c82dd1ce2023c0fd852303ca032428c82c1016605a402981db1aa6348c2df83cf01da0cf20fdc0c9058202cc0b48053060e08bc0fd8fd2845f3b0c06441e5811e07920fdc51903c208bc3a684d908061442064c307019218540fd86c50c550246023809083f7023c06481e583f6079416080b302d2014c7c687f908961fda0fdc1b70d920f3a0f2c053058202cc0b487fe819307940fd82c1016605a402984551f1a032413f83a9072a24e20ecc52f0fed03260f28f8d012e1154147900d06de0e2402982c1016605a418380c91ce207ec126808f067a0c6c0ec80ed05b60a0c1e785f70da2171c2e6824508f20c9413f838106e22384498892d02fa23ba1c0c8e5127223c40be893c86e3117c5fa84b919b109fe13f892e86370b0405981691f1a07ec029900d060e0c6c07c427f9276112c4a841d983b20acc076804d04fe0f3a19ec2c1016605a47c68053201a0c1c07e831b876e14c213fc6d103ba05a41838e7107120c5c18d8495197e171c13f431b9dc6034c2f984070a2e1554622431788fe034c1b841e583f60c1c0648e71058202cc0b48053201a0e241478455011e3e343078f5f03ca077431583c50d963d8407e8ded0636034c1b8831686370e2424a8ee30be63bbc2a9431788f20c5c668841307c6335a18bc41318da0c5c655424d9222237c487891d1236245448986050c6a1214346845f0cf6112c3e289190f22193c2af89170d9603120fdc2c1016605a4029808f036e0f3c366824c82fb18d40fd82ff1f121e9c3a087c30dba19ec0be831a849b3e3406e40c9858202cc0b48053051e115404780970a7213841268381067a0e9c0db8523079e15d434380c9121625342b08c30819303242b2865b1605032648689070b0e2d4c2af80c90b750e9e7c6851309c211e41d3853308be30b2299c3071216112c4a8860f15de30bc32d8f710ae90cf604b828f00a60b040598169011e115429c824d07023e34289853304ae0a7c19e852308f20e9c57a845f10010cf64a6833d124914ce02982c1016605a43f7424d89c23e342a1854d1216240448688ff121218d43448c93049a1edc67b86010a6515362de85750a9e15322decc651b8e323a2a7c5c7186d153664985499002200c34487fe8a87319427083070c1e1fbc6e38c8f0aea1b2c3154539858202cc0b48053051e115404780970a7231942a1860f1ebe153c0f085490a9a23f447482a3120d153e48a8905053e0a7461b89410a9e23ca2a1cc651f1a0c1c3fd8fd303c2150c2a6cdc7191e13c461b45439216240448688ff121223a43018689049a1e9c7c44539858202cc0b48053201a025c7c685130a8606dc1db83a7018a112c29c4543812e3e3402982c1016605a4289808f079e150c3668449074d150e7c6809700a60b0405981690a26113429cc92712a20cf448445339b7a240a1c0c90f12360cf447e4169836205a2059c381016614cc0db89891ffd14ce05989891cf502ce029808f1f1a02cc1e781b7036214c63fb80c51dbd14be22587fe87531a7c346895281670b041e283a9016636b21d4c307078a03f21d3c921075224ea0edc1db074d05ae3f685410a72250a059c0b302d50b0618382c103623df2292c49f09362f4a291c1b71ff10b0604b900d0712043a029d00d0712025c183811500a606dc160810b01f10b067c6808f00a606dc1e786c90582403408a8dad1dc10b0608a847d1719014e08a900d0712025c7c680530a46042c160847717190b0604b900d07120454291810b00a63e3416084790a49149e2508ce08a4b149c2928be502362ec2293cc89174a04745ed42c18a46262408a808f00a60f3c36386c5012e40341c4852302160b02292c13502522e3a160c115060e02dc03d8e71020e3b0c2ac82c08a47014c73d451f822a3ffc16c810f01420ae404181d90041014e08a900d0712025c029810f022a3ffc16c8f3305710dce08a837305a1146e0928afe8913319409e812915a1014e04b8455201a0e241db851b018a03b47c684890812014a1dac44b1195014e24a80b1016e0c1c20080531dc600842f685f105b619b40ec83b51869122608a810b091234ec28e4489890233bc2f685f10cda122443b8899102222bc0818465067e2e9a244c489090a233422588a089132034241c44b10291206244848310321204407451d95b2322a28dc1151f1a11da282cc931916129c64344838906121445343c39d860f0a147c08f070e0a3a0c8c1ab0712064227ac387041a4032050c3070162028206cc1ab01b10ea619e8902872b1a2449e4325923e249c2258920857b2b6c5848129163907c60e081f085730c9415c874f02723ca215cc32515a5023e04b8f8d060e0ae415e808f05b6361461a84f51c6e06dc1e380c501ba0e5422883a889eb0afc15e8d07002a01342a480dd076a0e5436387110be23b8c2268445112d0ea641f833b10ed0e56422833b10fd0b5e092813d177d03d6105900c811f0ae4307861901ea13d405b82bd016601ec16b80b1057e023c04b839507524034088850504161552282c2b90c3213d416b808f016602dc15e807b07860e563f783950b96301c58944f5857e0af418382d9002a341c07d443b96e22c2409c8c96861b04e45b640f58c320ae415f82bd060e) (q (ReplayFast.packedGroup 6 0x260c101900c840f1b3c2268a328403081c232899d13ca29a45068cf504022972103c98313be28d45008cf5145a08062c58f9483e3013c1b081b702521b3c0f88687040d07c62fe85f914650376027835f044a06dc09480dc8383013c0e083bd06ba0d7c10080b705aa07c207ac0f501f102ee0278361065a0df431b81691d363d9c33c810108fe064405d896d041e160c4b5421b8bfa081a0fdc6370e821f0c0b48e9b1ece07ec4b342078a823e220f8c1f1010606aa0fdc10108fe06420e0c1b7060e070407c41f1836e04a4027836103f5070602780b1016e1afc367822506ba0d3c1b0832d060e02e40f841ab95ea30b41298c0482330464570811d15a905ae13b84fc823304cc0938b8a81b311fc4ad838b0d0102e61c384f51d39016e08c8ae10f662b22029c0531dfa013c1ae805311b602e4183805b035603e202dc0350381014e10d80b7009e0d741af807b02d603641b0805315c206dc059405381b2013c10d80b706ba0d7c03d816b06c20c1c0cc80b300b60ef41d886cd0d9e014c80680fd1626393c10382fc80b70c1c0278361069e0d7c1ae805b01b2086c16a80b702d601ec0cc9099045e0eb4191422f95d62b5458a8b1915fa047412a86451215086e18380f9009e0d7c1b081b7016605ae02780d902d60d741af8081161d046608c8b7702562f9208cc13302722d7a047c02b011d0366183821b036e03f4027836106be0d74117827f043606dc24b822500b60e6406d824d01b20a3408c828f10021fec3ff85650a6a331a147c13302722d6c12d8b62851b41a4146813302722d641308b62851b20043fd80730aca1ba46dc8bea81b3013c1b0835f06ba08bc13f821b036e08940b5805b069e02c416a906d01b2042c06e8133171209845cb427f908e1fbc232883a849b06dc0b5804f077a083614684d480a7014c106422f860e013c1ae8225043609340db816b01f20b54117826118310936422844d1075086e112804f06ba0844027835f06c202cc10d40158462005210dc22502d6016c02783611972086c2b288af08a2232a10dc8a9043622da117c16b00b6316a112c60f009e0c1c7b0862b077e0ec407c80fd201a08b4727421b8896226a102c205044a086c4e4422588ca118c4dc421b88c226f2108c83f108a112c41d420d8ab233d42a84201836e39ea0fdc35f08f905f64198847106e21144038849103617e4344817c831b0e24836818c83e307c44198379106d07c64198843108e211442485870bf21a2c46c416b809e0d841af816b036e04a423e41e5806226ba0ecd015201625720e2d00d1baa071401041d7836e38da0b5c04f06be0d8423c8efd009e0d7c1b0847911b60d7401a816b038308940f8416b809e05ac0d5c3af19f905ae027835f06c204a423c413f8062020a064cd5501922b6c0998b9482530c1c05c80f8819303246aa4015806a005403141198472005468140c9823a049c57240b386e60bca050cbf3163604645de4097895a1264590408f82723a8c37f80ae80bb1254859405b809e0d841ae857a80a706dc36783d0809f0c1c029804f04020b6411280fa809f0c1c047805305d60f240d881ab036e0f2c04b8f8d00b6017430a8f811ab21adc0e080b70162042c0278c65014202cc0648051004102ce5d18129024a31f44c48b00814331940858d391f6e122428d80b2809f0bac1e480ed035606c40e083cb0d8e1b1435b81b7014200840278211019204fc24a84371f6e17c433883fb09a209241d2413f827e042c0698c8b067634e428e8f5d1079032623f80d309010286106802080bb016c183808f00a60bac1e481b1035606dc1e580971f1a11e402e860f1ebe1aec36582dd0216028406481d706e605aa0ebc1c1041a0aca0b5c13f067e2e9c0818809100a0a8c409413f904221f4151884c81930c1c047805305d60f240e081b1036e3e3423c809718ca0cfc15984f50422164c1b9888310fa21342c38c7e81430c1c047805305d60f2404b81ab036206dc7c6847900b6220405082d101910286183808f00a60bac02e860f05ba3d7c0e083cb0d96028441740c98166040c40b40a1816202dc4638021054613d442e405d80ba028404b887f060e023c02982eb079206dc04b844b10ed028602e8307011e014c17583c9036e016c1e58687035603242328603067e18d405087bd0f6e1efc3d587410e1e04fc16e861902d205ac22589591f1625a20b5c08f060e014c17583c9035620520b4c37b1aed04fe0cc80a3027e040c241881081930c1c047805305d60f240db88af076a0172059c10f174101767c6889f060e023c02982eb079206c40db8f8d08f2226402d8307011e014c17583cb0d0e0f240d881ab012e3e34231805d12ca280c1bd8103067e18d418c8ba70e8a042c3df82dd0bee028202ec05b08c60c1c047805305d60f2c34383c9035606dc04b8f8d0bf2017405985370a56032419f8c650432086c6098aa71baa00d4076851e81933e3418389fd13fe186410582dc81671a1c23185f91f121ea43c8887501430cfc329405d92ae25f41bd8103067e18d44af865280b7016c0478053060e0bac1e481b1036e3e340ec87f880b70c1c047805305d60f2c1e481b10c1e3d7c36582dd038202dc0768f6100b60dfc2a9901d1ce213c403d8ed715460ad43f7405b83820dd2029c0c90a323d8406482c10142) (ReplayFast.packedGroup 6 0x13c401a8f10862300d40f184f10ada0c42187c4ed09e23e5a184c03503c613c42b68309061e0c4612483111e220c5e1f98aac86230fe41fe8f22861f00d4278830f07f21422187c03509e202d2185cc9304ae31d2184c65d09e215b40c943079086206c15188328607167412d807b050e000468e42ab8732165415590aa85ff2d741758ac502762b8a17ec617135107b611a803500ce006418381ec85d70bf45b782eb160d0bf65ae8ade85c335ec170410786ca041a110c03304410bce073802085d704bc09a8ac685b709ac70e42d1805a097403a421d88ae01b4259821d1d7216042bf808b1ea2123a082c10508210b061fd82bf87f2327a15bc28718910ace1278e1d03b10a3e04a8f9a851b3dbc781427f8cbe0b541398f0e84e309cc2ba424d8ba2104a125c273209109162559062847b290c52286a1142908be26485d50db108a62648f6a844b183469381be843f3aa4695421b894e084e7798d7d1d7d047e08f8b9a842333fc2ad873d001a344a107cbad041b0f9c5da420b8b92104a103cef31a02344a102c11f02722ec2101c2e905ca06520f9c303061607ca0fac27303e9080622b86451c6907ee17582e5049507e61c4819483e30e7412882ae83d719dc6ed859107ea1404245842d2069076e22b83f683af08c400a801900ce07b430c8d8482d3156c0b441c584b6342c3c3878f19fe1bb468980011de507068658c648357126c782419198ca05f612a821702f9059604d803b02ca0b5421080c2831b3a243c5417d8b3a3cea066c0cd01f105ae1308da282d3165c67c4119861e18a2080c60f061103f620a843481f7356c2bc40dd8b4a3ed206cc23f1bd9032e28c857d0d0e167c33b8d5b14be14a42968a671ae6267a031c063009601246b0406380c2018c1168cfc8193156c3ac40bb859a27da05cc45709361dba053c0ad089e029a05bc095047902ce3ef8752810716646cd407f850a010e3d18da2800f33fc14387ad1a26022c1578f430c660ddc003848700863be203dc2871e59014e437832f11010086010830701fa013e029804f06ba0d7c183807f04e201ec05b8d4c80ff013c1dd80b3004201fc112835d06be0d841838efd01f60b5404140b3804201fc027835f06c23bf423c4021809e014c01080ed060e35340f58f65075e37540314021809e0c1c64c802081630f7c46240a1814223e429f894a8143150429d88f680bb2f5c2928bd48043014c1838d4d11b601fc0278021169201741de822506ba0d7c1b08083816606ac108405d809e0d741af813e8043013c1838c9900a6186404184fb009e0d3c1ae8053060e032405c808306be353406e80b1016e236c02e807f044a0d842f985ef09b2136c84c818d01760e2c1d68021009a3b8c24a80a103b60c5c62e40a188f2032c05040bba01a37541094083860e013c1a7835f00a6353406480b706c20d74112807f00ba236c05c80bb07a242641c4836f0d7a11e404180d901961fba06cc51906c20d741a7817d06be0d8423c81190355028623c820501b20282065c0b3035502ee1d680ba8193013c1a7835f060e014c6a680b106c20d7430c822500fe017446d80b701920eb427b8d4c819311e41e882eb07120e2c085810101ba032c026874d049203241f280b319cd032e17580ca8203155c26c816a80bb014c30c804f06ba0d8418381e102d20404094823f07a201740b5c57909f901761c4804f06be0d8403f88db08f2115420982250be610d402e41298af203fa03fc04f06be0d840db812900fe05aa065c0cb004105ae23e820c82d30bac11483d082030afc2a583d105d6091207ac6891061037613b80fe81770c8c07c40b9870e0adc1e8407f80fe070406e80b908ca040435f804f07620ef434381b7025208941ae834f065a40340fc81d700aa03d42b1816902d602ec4be8a031f0a0bfc29e87a0817706442fc8a3901763a6c5178743041e1f145a989e0832318d432889c10f7a0df43d58a391f0a261a0b5c11d024e048c56e8bd904ee2d6a0b4c2a9053e261c4be8979041e3e542c1898081eb25c44df89bb13623e1417f853d0c6617e41be87a70f5e1ea43e187250f2219e410f859d0ca101fe02780531eca02c405b83b100fd02ee1be85831d361f2c74c40b9809e0ec40db812900a60d8405c80bb130a3d9405b80b100ff01fc80640bb809e0cb41b081b702521a1c06e80b9069e281435f8a3b03f61c841128a3706ba26f408083b1060e0aa417f853d01fa015410f81f9201902e60278361069e02e4112844d141d02e608086bf0d9e013c1d883bd036e02ec806830701f2013c1b0835d13aa0c1c05b80b1041601fc05c8a63134a164c4f48585055230ca05dc10101ba070435f86cf009e0ec4343832d06fa18dc05d87a702d219e43e287431d36047409380f5036e0c1c07c80fd009e0b5405880b70d7e1b3c1d881b700a6186418381c502d602e42c98ae681eb013c1d881b7060e03d20b4c225009e0d842c3858302d2086c4f3820f14c105a60278361060e23041078cf512f502ee3a087c30175040606e81c10d7e1b3c34381b702520894027834f06c20cb410081f10f4e1d043e1810108ca29a405d8a0c820328d450086371d363d9c0b4810108fe06444b1420194ca119451841f181ba070435f86cf009e0ec434381b702520d3c1b0832d060e07c4100820708ca))))) (q (q (q (ReplayFast.packedGroup 6 0x1194766447d873a11f21afc9d90d1a276a0bac175168a2f9c0b98bb282eb0d7c593817516490a7e14f8c74809f03ac0278f0d19f915ee18c8cb28a5f14bc2bd86a50d56232a2bdc8910d3a224a2afcd51085607ba14fc83f053e214a2abcd511ae607ba154c2a9093a12c463c43078aae0c1a154cc7d094e31da14ed0ab060e0a7415488588aaf155c415829d10b1017602e84a91fe514ae2af852a8adb23144648689118d15967888b7516862c345568cab19f62eba2b1ca47148a1a3c50a4561911222ac34c88b08abf1564464868d118d15663548697119914f645588ad0a7a20922abc2a9053e2072295c52b115d15561f68c448a9f43746434333911e21f419988c6854f321c6328c930a9e16e4189888f10860a9c4154547990e319464985050b72151c5218689148d0cbe19785550d561a644664555918a1a544644551861620e481188468a9f321c6328c930b7214be46388c50d42223a1a0c3410a5d0b5e16b847d93f227c419c8a1e887710ec23e8acd02762c722a6c4b1094e32d211ec23d0a9a29243558a188a9b1a94351869d142d152e3568697144d151e6438c650a0a16e452243f199660fc466543179e220c5c28440ab9f9202ac85888908a8706ec6a481be81eb20bc07a882c86170c2c57d453b997e129c665453981da40ba1a0c341066a3b621a0c861068221ca197c88f11221a4444a42d793da27dc1978a0c80a7429c02983330686218215ec2bd05ae2ea40938c968a6f3b0c284453594363504521869514290d1e29a8aa486630cc44d3834713e60cd44fd43f187e22ae2198c3990662269a29ac3f1191914ce6c98eac8a6304dc711452f906a20dc19788388a5b0fc460e452b91561a744564323807e0c8a294c3ed18dd149638a87130e0a33fc75d45238066362226ec03309b9147e1f68cbe89ff3cf427f86d289bb13746c4451d87da2fa228dd08b18cd145e1cd81a48a27100c27a44f787da323227ad08b187904b62db812c89df0fb45a344eb8b66418a26fcc1b09b738445b244d987da2c4a26acc27181a095c60844c399360fb465044b38942418a256c3ed1839039e01d82d502ae039c764439582b203b401a8099013a39940788394892b051c707436b8496051c1b58572891f1f3c0a08dff030e253a244ccfd00d112161f18be287bb1c5c73a435f82f20d7a1b5c6630cae40ec71c43598f2a047a058c0b10a7a0f7218fc3590bea0bc418f836a890708c46cc448185aa055c766447f996e04f4646447d970e04e46af41f582ae07d416a80ed1ff5108e09e8139024e322c8698b6c864303b47f042718cd209c20b2c1651fb20c8421144678936119a23cc4592005119600b8edc88c712dc7ac446196ca2e647438c1a88bf34ac61442c784da0b1a22ac4c91ff9113e15b8088889b12cc0998fd488971e243b3864d1fca04ec85144458b723ed2220c3ef14d510de09e90528307094c01685b90962418a049c093030510d66958bfe879b0f3464744318baa3a0a20ac0ed200a374a203c09d1bcd0fde2468cbc87eb09cc21843e5997616a463543df9cfa3d021e8c39b1fc50e7e1d48c75073e31921e4d0451b910ede135814f027d0ed622b8e77208d0ec668a828721490eb601789ee87530e6c86643a78b5a12dc83143a59e2e41821cacfeb1c050e2e25381f11b4210421abc5c71c3d09e63b480d78dfa000a067c13d1b9d02f61138278806f058c7488099006e135c0868e65032a080c06780d71c560d5c05e40af815e285c2208a12815f11442228a1081571a3c34a88ca800702bc00180aa866f3a040bb430590fa1ff419b886a83c30c140f08fd28703151c6b9437f84923494761437d823e01e21bcc3bf0db10c8e0998322843b05e410e43778eee1ac21bac14f21350d2e6158287166508a60af8228868f0d1c1a5436180560d82113c4eb09bd014602882268233182408c4373871640021b8c02b20210d9609787a486c3098c672435f82fe2e3a1aec35d023e2c140908ad486bb2db45aa812515910d3e8438c46867f18fc277433d87c6319a14ac39705290ade59782b718510cee1738d30865b049c5d2432382f238ea082c4b302090c661f68cca862316dc2d48ce8861f056c03e4309809a012421b42ff826e26da175c5ed0cd5027e04f8e3c85d339146db42dd8182401c05e420580760b5413981570ee1027e04f8f0683c70b9c16e8f0c825b16cc63a40cb840a359c5bb40a18ada00e40f1803b06120ba418c80cb014213c418783228143197c26186c30141032e2b681e306320ba4184803b006a00e418880cb0cbe1b0c05084cb062d02860b780a105fe0bac0988135025a2b2a192c3f916e50c6e1fc8b0a81970c6c18c803509da13c4308856d07f20ff4287832507d62ae455880cb156d0c9664f861107fa143c65380cb19490c6e18882e9092e0c2401d8039004619045868ca916ea0c6c655432383260922188c319004600e401a803b06460fc4320831086470c2401a8aaf07e20c6618c84f106460fec656432385d20c2401d8039004613c43208cb7092e2c4c65f8b7b0637115c09c876e85d313c42b682e90636104c656431b85d20c6601a84f107de2aca188ca6b14ea2ac409c80b882331b1408c42e9861200ec01a84f10c2215b421383110c5a064c17486551e0e0c6418b801707f60fe421c841a8633) (ReplayFast.packedGroup 6 0x27e04f8021018a028405e80150a26356c0618d5906aa11740cc85130ab211c423981af067202c4462886b10fa22d444e8305102617ec17c8103014a0b3a04fc021018a198c33480a1017a005428982931ab613c42b884ed013e02c40f18511065e356442188c910b221ac45e887d0b160cd461d40c58042028405e851305e9030e28980211ab6028419780bd817a030c11c8d11018a160a061cd2f0b0902f601a84f10ae20c4c6a78d5103cd02c6096823c81430054289829302da02c4061803b0042198c32b80150a260a4c6ad80bd01ea041c05085f5044e1032083c107065d03d601d86630cd2195c07a8119014234cc7838536817b02c4061803b0042198c32b8015021602f405085f5044e146a05ec021002a02c4061810b09e2144c6ad832f018a02f42c9410b8cd200ec0ac86630cae144c6ad80f502320d540508d330672395c78383c281eb189c19740c3802a144c149816d004202c433485131ab6030c1aa8f7f0ab211cc0d783391fea0d72061c0f5018600840588669002a144c1498d5b065e040405e810780be08dc68840bd8a2600846ad8015065e13c4058866918ca146c05e836b065226b415c856108e634446c1859081eb030c2788021016219a400a85131ab6042c6ac835503de08dc1e583891fea164c2ac847306ba0ce2061c021016219a400a85130526356c061857101ea31d46598c930622041c08c8d331d863182083c05f020e07ec6d789ac81eb19a42898d5b022604646998536818719a40618c7506160c1c42188331a660a9441c40c38cc619a40618557065e356469981ee818719a4289809f0186046419d8d331a460c1c1248c6e81870cbc6978d51053a0d0463240b1802a00840e480c309e203d4289829302da144c6ad80b10a3230fc7bf85130526356c2ae810f055206a2087c6090b72017c45a88c910b2041c1c0886b117a181c0ff82d281eb030c00a8513052603d4010410b8b260cba07ac4f10a26356c2668cdd0b2622ac2ac829e81870054010810f018609cc2b885131ab603d4089811906aa34cc2ac8ec3036a06bc08582bd0ffa04b4656411383260cba087c0150a26008406182730ae20a4c6ad80f506620cbc3048d2f0cda017c31d811318c9030e00a85130186008207ac29302d9030e1498d5b021e030c08c80b101e9043e1498cad1966077415b885881870a4c06180f581ea31d2061cd5b0a960cba050c1591a7e026c21082f30185013e0a2810e802b0084134801509e208cc2c984d0802b09a4027801500420284027826908560e14027c2690aee00841f8811906aa0b0c13485131ab60284027837f1ac615642388473035e06dc0608ff50ac90dfe1348513058a0dfc28443f1804209a42898d5b05560cba04fc6690cae0ca40a3809e85870b0c1348021070a10ec00ac01507e110ee13480a108570fc4027c3b30782013a1c2c2691e120fc2198c4cd02321562161c0210586144c19843398ffe1ff434888028663046417acd5b01610b0e01085131ab609a40f482ab9a5e416c6a742a199b6127466f423d995a167c65841e999ba133429a41df8b661694664402188ca00820b6cc75196603d666780f510b20a1c59d40f58b52333a02fd0ab00be0aac0b6405f911e0a8442c40218a2610342dd81e9047a144c7fb80210c5e15e402f80f50af5017e026803503be017c0d881b708f5077e0ef857281eb0cec7de8d3301ea14242a0853f056e278a11ec2690af107a62bd82f50a5d079e6df8d9e83c321f4463833910d5013e118804e816313342ac4021804202c20eec59f0b6a31ea096c5b9025a169464140b18a261032010cd350b76144c0f08ff70c5e02c4026857904d2367c66e84cd0796151c1768385004207748544021806a017c01090a88163144c2dd81e10c5e15e41348d3303ce02c476141e79fee31842ac852b0a9206bc15e8dff087502c62bc826903c216ec699833b0a2618bc7fb81e703d2348c1f8855901ea14ac2a481b7016210ec5fb82bc83c315cc28981e105860bd402a8269052606640ef8cdd099a08f44298889104a14f439142f59a4215ca161c2f508560b0a17ac1e104d2144c14985bb06620bd42978ec318ea338c6748b510b520a1c42c42f584d2144c26682f506871a0c33e82e50bd218a217acd5107e2158417a847d05510cc62df82c38a5e0fc2153c88f068621aa0f0c2c30aea13cc2dd82a7066235cc0f0852f0aa10cc62ba84f30662189c29743318586144c63a8293060d0b0e2ba84f30b76144c78482c31ae607841f88a1d07220cc428284cd04790b0e2ba84f309da144c1618f731d3e157c1728629143a170a2afc5130aea0b0c7b98f0909e616f42af45c38492332a295c1b50a5517060ab80ed205116fe27986268b7b406c31445bb84e615e2027c04f1c05157e50e83f08ab3157c2ac88c50d2623222afc8b1115a1a44455437f8a320dfa2a5cd210abd0bd6351854a800f1674003421180da0842170c2f505c1075e01a81d6891b1a1c246422f878e08ba064c06d019111962788572854706cc03341a9899a15820b6c2a3109d044e0808465135a05b408881130352427415cc6ad0d2e22520b6c2b902da1fd22c9c0c51a2208dc0f7459183723f2c0de4585806a35446a78e4d062a017a2c1ce4d1b3d16068378bf088fb14141ce847d143e1ce43468a208aff)) (q (ReplayFast.packedGroup 6 0x3d46c641fb83f6311a110c3371a5907fe0008d1283f731040038c3f0b6207ec1f1845709361f5c3ea8d87187a10142018b4a83f730fc0fd800683fb0fbc54c41fb8b623c0c3ad8457042205561f18c3d0806312209fc0ed02aa088409f41f382b636b20f8c5b104b60f8c64e849b08ae3c0c7d68f05043e084c0e4875d20de2dcc60a8023190a1b9407682d517ee049e03b81271759043e0878d1483df100c61041e383c608420f5caad16863ea45f141e981c62d8a0f3c4c911550796012832283c71eb42438e6e83ab086427181d483bf009410941dd9cca101a0e1c4c902be0efc0e182251d89072609e8f0b019d070e264866106f1013e0c3831d009d05b61f38580820f112c37840f5809601241e240079956147c6368cc11956001c0b680f51ba2041a07accab01ea41ec2018b11168a06d46614007998203d40b68cab020e16c483d804d080643446ee8cc31836109c0038449113906d61818215050e096c0e284e10aa6140478a87930f321b9437b87cc835f12ac1438f6c835312ac10f416d98da05b466041939e821cb41e8416d97ce32ac0d4816d01ea064c0d789890b6203dc3f380e501c229da0d7c1af080616c40da8b4519860a1c60d8f3f0472322c6e1872b0e521e243ab85691bae3c520daccc30972001a0d7c24f04b2079464541a9a0f632aa0b6c16d1981001e12a8efb0eba1d843ad87890e5e1e5c5a28007203d03d607a8caa832731b46628cc1195605b407a907b020e100c86885b11836095442182830cc2231c588825b1a56062e37587970e5e1b8c5a28007198505b665585b102d9060625c821e82db133c29388aa8083096c2ce855b050e07141818d130f5a34547378f430b1a07f4283804107060b8a096c479089211b2056c0ad1cb211b208cc27d1085044e737810f8dee0322085c0ed0901041e1f78ab0818b1d84062875a820723247b9885881eb0f8c2028c9e804341b401040b1880a2aaa048c6831ee6062c04840a185a2346c0f84021987e028459b80b10a2600840508cc30b4a0a1c061c29310b102c60108c6d014302843438015094e02c407a8dd11dee030c0818b2d073a169420887610e5e2ca412882b1042e29b2081cef71ba205742d284a7050e040c20887610eb61cbc67f8e6f1c5a05c4083839d07160abc53d824f0a65041e6e88a9682073ba470040f581620284343801501ea040c77b86770b4a129c20887610eee2cb47a48b3482073bdc14386770b4a040c1c5828719120a347818ba50eb642e467f8e011549040e2538c19181e3c0c3af8f4881eb008459e8021014202c428985a5094e31ac781875b19fe1d547588b9f21722a8c01f844e8163028434380150042144c6398c210b723bdc64882b7071502860588b1100421a1c00a80a10162144c07a8c6d166e16943438513050e306c1298d2b043e1bac39781f1055e141435386690526279207acc81184a2c7c2dc80bd896e087a058c687002a008428980bd0162030c25385a5043e2bca061c021185102c628980210d0e005405080bd0cee169425381991816030c55f80b1050e10441f187610eb62bb4062c7970eaa07aa061cb290b4a129c208875b0eaa33fc3b087970eba1b941f186770d0e144c05882870f9a093c6ab81eb09a902f661084a718e616e410f8b16817312c410f40b19156232434183911fee356c7b9849306de3904447833310b2204c415805f05f60e8c144818109f102862a6851300421a1c00a809f0b4a10443ae86e517fe008422f8af2813f31cc58b8cbb03063082010cc3f00421a1c289826f01f6310c0618c4880432bcc61f8c430a2602c40108fdb0d0e0054253809f0172028411f8c9100d237f416c8b7f059a04dc43282a30fe5027e25380bd0b4a19dc04f802d0b4a129c83b9062813f303c5468025013e104205ec3ef156d02c628980210d0e005462180b11fb6129c05c80a1005a3244664825d09d502e661080a18b4a19dc05040b181623fa455840b1894e077c7ed80b1005a0d1c12e9062816314b4546409f9faa418c3b0834d068a0dda010c09f161a027c0108caa814302f44644021813e1a1c00a8ca9182e00840588c86813f027c28980a1017a2c440618b168143027c34380150a26008405e80b9198616942a68cb51836108c05040b98172030e2d28efe817b1a1c7fb867d1ab63dcc6fc85e90a5e35cc16440b99976308464880b185a2346421b4021813e1a1c7e38020814b3d44758409f987e1a1c00a85130a9a029405885a508221d743b0875b0ece1ddc3aa809f01722c145878b110c92115c33b84670d5e10fc24540b988221d74372802d20ee01d2058ccc3192232ec55b8b171842192409e80290171029657985130d0e00542a680a517fe09b40168fd5022a3e442a686871892310c33b84cd148d029628985a5189102860168fd4813f303c60d8c19086e2baa010c021013e0eec2898d5b03d1027e1dd826d0042144c1554021802a0084289809f0a5e3fdc058856c813f18bc2898015004202c41a1809f099a158a04fc0b105261534150834b13ca1a9c1af40218a2609b41dd85751f9e19f46908a1c802b34d400a80a1006a32cc2bd83e3047237b46534015814200d400a8021013e03b406286570cd2198c0ac8d3f0bea3c1c0e18577082a11c46a181f30a85027e05080350a26027c11c8ded0819) (q (ReplayFast.packedGroup 6 0x101464e409180ca10140328409187e00842ca8df720f20f8c64f81ab16e501966208c3f07c600842ca806515822c2c0488b17050e027c05f85c7163212c422280c5017102fe61f806509b1027e58b83e31616165458a809f01731004588409f9e06115c108875a812330fc14f8065987e00842ca851300ca02440c183e3168200842ca803301da13bc2e38227169a02e45954091987e2d2c0108595188e17742ad8d97167e060c1f18b4102ae02fa032cc3f004201942ca822b16cd01960938513187e00842ca803301da030c2e39071044e02446678065184502462588445013e06d404840c381da00cc61f80210b2a030c838804d02ca09fc2478125045a06a412b84f6835335fc78d416587da0592093cc3f0a2600842ca8c470bba096c09381a9005606bc5bf41a984b60912093c595006603b409381eb044e08541818c21043e126c2008cc2824f096c1f18ca503e2327c0588e87024d060e1158b2282cb06a460e40dd894e08f206ac25b016201d205fc0ed006607ac2a290350802035420c80fd017d02960528e2c8187144c2f040b18dd6059437140918b7212c40c180dd1e0a1d743ad84610dca33fc0ff900e8043030c04880b108020082061c0c3067a030c634413f84ae00ac09b8f5a8187024428980b10042030c20485b907c60a4c42c8b31050e314a061c09101620084204851305262ccc62b82870b4e2162048c0c318e2030c61f8091067a02ee8688528812302440f980b1187e02440618dd11a9616b4343866f18ca302c09f8b6b074a02ea061cc3f01620244061821b080a030c597421b8b723744343821b0812337426681f30d0e12343378a4484370f8c5a040c38b7202148388403017b0adc0614091985230fc04880bd006a0f8c6518f1d047237b205ec091187e02c458a85b9017a307a048c09115e506d614380c4812330fc05885b907c6090c10d8035036a02442028227096e03b4591802b042506d610d803504b641c42018227036a03b45bf802b074d086e12c821b080a16e405e8b2a84b316e412c8403036a02f4610425987c616e405e8c148487155461f421b87c62d0460a8409005a086c64f40918d0e2d04204840b193e024477f8ca4847b0314208423785aa15fa116c3ed1991019614385a91a56347c371821519fe019401e8d12845712ac78240b1987e0f8c05884011879080e1dc83af05e107ee36a86d9064e3d8416b412d8c9a0f5422c873d0eca04b20f5c0330a710616143859d04ae1bc437a87890e5e3af41a482ae821f0f5408740b18a2602c48338dd1187e31042138c2916ce31242d490be81632bcc61f9073000e02c40c28c75099219747e18e2902b231b485d8b9f04562daa0c2cc43187e001c28980b103d616a40c241eb999e132432e8e291f8605640af81cd04ae32420c2c4a11e9a087c3ae86e5030a38a408a815902be01cc03b802b04ae2db20c2c015184502c661f80b103d631b46358b3d07c638446338b6b006603b48178227045a302c016818513962e7a0c2c0ed006606120f5c0b10a5230fa058cc43187e001c28980b103d60f8c01980ed094207ec2d4821f17fe089c61e41fb81da00cc1f18b4b194a32ec113902f184208b469586e30e0606145dc40b1816207ae6208e1116cd02c628981eb09423d3410f875d0eb61b9467f8bff002a123c13f812501623f5403b800104ae344c59f41eb8b5216dc66441859bfe2fdc0c38185075507365a58cc316fe1dec5dc4195832a07346444195827a0c32092c195191204945d84195827a0cb2058cb4b19922ee46618cbb16c216dc0bf8ea51e05017e73c8076800f001c614404788ae126c0e44007988e30fc12c8195008e07ec003805f07de0f8c058405f9312080c5f181eb16ea1bc402f8705046d080e2d8805f0485077e2018c3c832b011c61f8441000e07ec0238c3f04b2065420283e320de2aac25481de832b16c410185b1047a096c421827d032a12a45e5420395c229ac1018ac0853b321409b8b7284b330fc0fd8259000d065e0af84c90cc20efc0de90270daa0e5c0cb42598b62115462541658e5e1e5c67f8040808f30fc1f180470233101461e4047823207ec0238f3f1ba230fc2d8800702ca2f2c2548fd70ec61c6461a8fe71735059661f81fb008e374408c8f3f000e00dc2508ebf16ce1d8c38c8bcb07a230d2023c119187e001c0fd83e304b20a742508195008e41d41f18ebf0eba1b942028164851b2f2c75a8b9a82cb41bc75a8bac808f011c250803502ca0a3214fc3e308062c2a12ecebf0eba1b9413d8b66832b16c4121819515e6096c12e419582a6065214ecc3f07c616c40fd8007053a101422a8ca6853b001c61f829d09422bcc75f875b19fe084c0008b2f1c4a2e6a14ec259023230fc003832109420a3675f875d0dca2d9c579827b84b639fa12ecebf0eb633fc3ae86e5042639fc0008b5f1c7e2c8a12cc23d187d09265a08c85044a2eb211ec2b50b6236a208cc1fb1fde30fc2d8823d0231090e0c78175102508f612a825b15d5059604c8fbf02c908de7338bae844b3bac3718ece844312a41104203807e30e20fcc3dd0de506560ca814c80bf39b401c805e832b39947e28fe080bf39b40a88017010204440868203032a0bbc121827b06a23e1c02f4195832a07e47208224844f08e481742258726017a07ac4c91a86) (ReplayFast.packedGroup 6 0x5c40b9814d173100265e5840f03fa008401180bb020208fc0038fc707c6144c5ff80530012329465d8c9103d60b4409e806916fe1b9c06d841f059a035a004c0530b2a1694625802d081e07f4010823f000e3f1c1f190391d060a141278075188230f461a86e30dce07ac09e8cff0dfa01a45b3808901b60022029c02d081e07f4010823f000e3f1c1f180710a26014c6528c91014207ac168835d177201a45bf86e7012a036c1668ff080a716542d28c4b000e103c0fe8021047e3f1c1e3865d099208bc07a86d500a630d2080c40f0a26046462440538f76040402941198b42311205dc0230176046420781fd0042001c2e58fc7024a00b46fe8427032a22742248fd4824b103c0fe8021047e0f8c60c8c15045607ac5b24119800e103c0fe80210b9608fc4158fc700e22ffc01680691bfa0e9400d80db10d6072c0e7807520c6210c45a86e7092e15c437e849502f611d40f08b6706ba10745d240bb881e144c116802303ae02ec20781fd004207b408c84cd1156049401690631faa093c08a819701da413c1334197822a103c26681ed03fa00840038513032a0eec0e481bf116234a434d8c4a824b103c2898c1b183a308c33b84631d4222c208cc1ed023200b45ff4119881e07f401083c7000e173c28990631faa093c08a8e8303fe04940ca8de11bfd02ee256802d0232065c7ea811520c6093c20781fd0042001c28980bb18960eec33481c906da3d84055419787da14ea08cc007081e07f401081190942310a08cc5cf03cd02ee83b9063096e0c62011c0bb081e144c5f68023017607f40038ae11d6616a45e840c3881e144c58b85a1162502ee00381fd081e00847598af28047030c5e580bb03fa001c20780211d662bac08c8fc70b9601a46fe8b05084e288c16c8023159102ee0fe8119000e02ec2078021014237f47e38eb315d62c44090cb051592029c56a40c38802030a08cc1fd000e103c0108eb309b1030e83780bb881e07f401080071d6641e2023c1a10b0e111c2484007800e311a011c2cd13e9001e003906d165d001e003802304b616c40238fad017612e40fe840f0536008475f82130eba1d6c00086e519fe021c0b88c41029a0a3205dc023008e12e4003825d0045011e0fe829b081e0a82011c1fd004641c405d802320e237a40fe4023881e07f4011802120e2001c5e88c0b20ca00b420182bb0972418a011d071000e09ec08c8023008e030c74b86e50eba100c25c819681870f8c60d81df0952166c090404783863a5c372875d0dd61e340168403010a0e9c02380c3032f3bec62440c383fa12840f68cc517ce02842ea8196808f0e9c0fe8403047e02140618efb19862fb464881eb008e07340508cba818707f4201823f081e125c25081ed0a9e030c6628be70b36407c2ea83c70c4607ac03486ef054d070e0fe823f07c6306c5e381df03d6166c83484b28047046413d9071000e008c0e18c1b183a12a42d58120838700b425c82908047001c838827b023207f4026851d004612b401683a707da32fc66584a103de070c6ee90c5196d008e0fe804d004600b41f68cbf09420a4620181ee804707f46078c1b183a011c11284a10b5630645cc9063028e008c834809d01da399471041efa0c6166c1164119800e01c41a74007800e0f8c08c8b2e83bf07bc60a40078522021413d80d9000e0f8c15281791fae1d6c67f808b03be0ada152c0d9081e07f4150c02117950a7e67f82b701150a4613d8c4281b32bcc06c855481e319dc57d40bf82b203c2050c06901d608fc0a380bf01423ee4286848884cf37ec0fe41a39912068c64941d58e3607520f6c4ab094232d20ebc40f07c6100426140cd84ce385c118803103da075c03380191c1a033206cc1fd00620364838427f883e424a13dc40120e109e61768f6884b312f474241c38b8a070a0d5c41f059a03840d541fb9f8607ea122c11f0cb1090e2d48c66847b14947894237895612e4571422794de049c53b41e399fe078a10dc0b11ae1084633485cb0af107fe13681c90cbe173c27f8e4283ef144c136829083e7063485a40158b96386c32e8014824330e40009062814f025401782cd02421d1c38386fd014d07c60b98e471cbd07a6014802716c907261c88f910cbe0da2003c40f0b2a16b4003418d99fe05e40e4818c83b3415c82e41c98b12022a0dac0e503d106be13181c8835704bc13c846e82b709ac0ad80808353351432586430bcd063622b90da8307167477382870f1e1cc46e14135826a127c0c1418b8b3a0ec20c1c17905d205da032c15700c905960c28076824f02c413d4021804230a207ec17f012a3ac43858e50804300841218c3f01bb0f8c8688c3c8173095c61a40a1a06a03f423b406581da08da010c06500423744579402189ea1014597802109ea019461f8403056e165405c81270b8e31245ff8c4b01ba02846218d811869049e6248bff1b3a311205cc02109ea01946e88c3f0806177462381d90bbe08a405c40c58a26329205cc6871ba2165405c906b00ea418c20086e319fe1bac3cb878d0186084480f87ad1cde121c0c540c38942330a05cc401017102fe033801b1f8102e6026803301da05640fb81eb1c4e151420c903480cb01948398c3e80cb01942899067084e0a4c15b88511882027e20f8b66812319340c68fe480cb30fc032809107c6)))) (q (q (ReplayFast.packedGroup 6 0x2f6c5af80a717cd07fe04584c707f209340eb8cc7191a097c5bd8bb503fb1dec1fd8cbe83af41f408f86591e3d059e2f989eb09f64142057cc1d016a0fe40f0403787fa144a011c11115e606640b3808b004605440578e91006e135c73284bb08f60d6c56b40af8116075c0cc80f7015e07f454c40af815e07ce1f481ef87f23052057c1ef0afa2a2414982870fc5008e0e78167011607cc0078023015e07f607281f9805230a2057c1671531008e748824f001e2a340728c0b050e38040fe8c0f00461bd413b872f0f2e307c2ce85af0f5a3d2c6118675073202ba08bc11701bd07ce045819901ee07e2014c029007e085c36f40df81ca07cc06f41fd82362e620fcc19907f6063c0fc80e502ea1f820fcca7501c21f840bc817314f907ce22481f083df03940708a7082cf073c0cc857d01160fe46d68e1d1e32014c4c483fb02ce093c0f785c908260a4c2628d6f073e067c143884e83df067c0f5c2870332063c0ba88dd0b3a3d2c40985d30751067e6328b9f18162dac0538c6c826307ac5a381eb0261046e1cd81730236067a0f6c3fb006d07ae79f8515011634d41fc81c918de331c627818b1919067e0cf8e6e826304c41fc83e71681079e1f38c6683c30f9c60041df82f207e40bb41d79d5e003c1c741d5983a0fcc54641cf811607361fc81cb988a07261f38c3c8387175c11980351bd2343c6868dc10826012c25f8dc9208618947d740c381f6030a0cbcafd162a2c440cb8b18837f37a411880350bae34346e0804b02b906c66f49082815f1984057407b87423b1a005c2190b460954005800100f5002e10c82870b460954005415d9b920c547d84121a1860c6a088c017188101d655783f907d23272023c5d71b5a08fc1518412802f011c00b8075011b0fe406e407595c2023403a8b26815f174c81e407580fa01d41fd89891b5a3c6408a8b8f17c22f445af828f17cd023657080750afa014c03ed08d17c1014e2eb800f006208fc0298d0c80eb12142c0405380ce012602580490791005e02380531ba2057404584c71a760fec03e89b50826005c23b90310ba617243098d8b1b4e04441b181be80a7011c06284c71582082c02380c500a60fe40ca8a6a80a70fe426384130bae2bf414383fb218e2c540578aeb047200d46818dc11b66006401e804b009203b4069904300ea057c10181bd02e2023437a879700a502be1fc83fb1622131c20985d7218e15f4057815f08ee064c7cf8b19147e2c2a057c0af02b203b403382410a8502be6d381470241014e02987ac80eb369c0d88075015d06fe0de81c3037d071e1ce85a7055d070e8138d831a79065e143855b206506561f48b0a8327131c818829506e606f2002c005190d06360028b84830300146344155800a32ba0a6c005195504c60028b42824b00145b44119800a2eba080c00518a903c60028c58816b001460140759632040457e4047808e310202ec59f1bc5011e5e580750afa131c0788d3b1ba205747998047048e104c1fc847708f6017405a82fd0c26176c21486c1020b17cc2878300808f34ec745804682030e7458240f596260fcc53540a589460292078cb1300ea0fe48404075814201d406ec00517c501d603a80c481b30fcc06bc0051539002e03d82ad0016075439540c5800a2c32061c54b0177167c6f240a1800a32a203acdd10a120fcc03a408b800a30fa004c159001101d60028dd1155901764da815d098e15bc209405381e22bda023c15d098e3abc8128da6800b41b40028b2e801336d46a1400583fa001406e8554800f173c741400582aa103c03a804700120664267800700a616a402e83e3010a144c0fe83e518da090c0bc821d031a0134002800d00221f6c37c8f2106ca063c2168b6b09ba0f8203ac053000e0f8c2008242800f09ec003800900ea00b40458e8d0dc60634621408b808e310203ac27b000e011c02980091832306c10e818d000a1b8c746400783fa001c75980090332011c11b840f00a6021458780c320f2013420084cf162205e410e818d000a003400887db0df23c841b2818f085a2b2471883e10a46142c0e3404780a616a461480a104f6001c029800909722ffc01681191886011c1368210808f00240bc805320ee30d403a81310dc61ba467f87550e2e011c04540a18142001c02985a903fa3acc61440a180a616a406c8afc80a7035c05080530176031405080530012021420780070a2607f465d8b171842041479b803117721d841ba872f19220adc7a040c5818a035e050805301ae02ea062c00900a6028406280bb010a103c003851303fa2c5c6108cc3006242dc0bc8c910736094415b8f4a81af0284004840f0a26060461040c5814210041f1840f018902ee207851318e502860508053001209ec05d8221188502ee63581f318d9028600480a117fe12e4029821f1851028602980090332021420780070a2607f405080bb01ae100407a8031216e12e414982b702020f3c1cf84d313ad040620780070a26171c05e40f595fa088458840d7800e07f406b83ed162631bc65f8031216e0a1c0bb83df1919035e20080bb87c6001c0fe8b0b18ce00c485b84b9050e32140c9898916e50286029800907c6305460582210141014e06c8007001215542e58bff005a11346208009097200b40039063049e014a050c4011835014e6ab90768047) (ReplayFast.packedGroup 6 0x2f2a009cae10013022c004801300d201840518af301920a1c0318bff04a6010c54c4063850e431c0318d2b0dc633fc68a8d13007a377415f8e110649018e60d8c231c2202945b28b99006637fc0c3806281933064016828701aa32e42e48cb50afa431c65e85a70cee040a051c013185101e61fc8c6680c330a40308c29024201e405190cb1a561b8c67f8d15197e32847088ddf16f5028e03c8c1d1836067c26d4079996e432c60c406987f6022a030c0f503aa094c14390cb00862aca009c08b00122bcc0e680c9188215f400983f900c22a641f48c3c80c30fe42eb8dfd1eea431c7e3823f00d2006c2138413054606dc0d68eed01a637e4086857108363dcc0bd833e8027175c03c80cb01462ffc621849900c2311c22b802d053601b42ad826102d642bc0d780430dd61b8c7ef82850e3e3e7416480130fa6085438e81d309ca0b82030c499156a09847d084cb00c22ae2065c079084e41a426f80cb1c222df47d090af09962e02065cab116f204e420f80e30fee1f940d98fa080f3175c6fe8f75218e08fc034801b20d2104c12782a3035a125c08680cb00f21bac374878d0ed604fc22b8df308d62df43228b80827f425c66040eb8bae37f411f806900362ddc20982a3035a4302064c1cd0bae1302043c0fb1f9901be1fc8c3c80c319dc81b84570f0e1e2c3aa876b091610f4100404187aa19140ed40178ab6107c05b84590df21bf438080c900de37ac3b483d907ae0dec0d4846c801301040458009002e2f2a02bc5d70066343411f83f900960574033401788ba005c0ac80d900ae01841fc80eb07f230a412982171e760fa42d38e29194d018622e801701b2015c0308c2902fa0fa47924061804a04fa02bc057151a0fe45518aab21be345202bc4c702b200cc0768d43218e018469f80570612114a004c08b0012059c5f440098116010422e8017001204040a98a99098e056401980ed1bbe34fc714808707f610cc229419f9bbe07820a9c153005a067c55181b901aa2aea0dcc00b1569067e263815901da377c6a181bb073205c40c4828704a63adc2ce85a3198d06260f38c6e82a72a346ef809c80130024080c3f901a1002600483db031900262638008817b008406b40879aa23e9c06040418082022c0438a7507d20c92043c08b0202021c07181f903e5021e22e801720d2022c0808041010e054c54180d5017a2a1a0a9d069151a131c5518153154206240c6c3f9155506261298d150de21b9417f807906b22a920a9cef30dd61b8c3cb81e307f6089a08fc0e300510406043808b01b22f2a075c3e918290106043845d002e0404150804116be131c20985c920d22dac06a8c468083117400b808702020a840208bca817b17242be8413098a2fbc2d380bc8083131c86383fb082617240a9804102be40c423b86671af2342421485f309fa03ac08f87f908a21ffa075c4c702be11dc86390311af2114c46d80eb082617240278dcb04fa0acc22189aa82d331b451f8c66808300ac6138283074a369c08a8147033e01e441a86eb0dc60b34397879719fe01046474153898e104c2e4802b027f302c06a8c1e8203021c2be808b011b08fc04640d9898e3e82046c5d707f2019c209815d098e412a043c08d010e036460e8189153e038c0148c2e81b3021c046845d002e03641f98a71219629ca06cc3f308ba005c046808701b2040409f8a81048e15f4263815302be1e5408f8aa3050e086414988ea82a7070461382ff0dd61cbc54a82870b4620a209fca8914fe0a1c2d184c7027e36043ca8a8f023e3b2c53d413f898e2a2c09f8399073a2a4c32e85cd03f504061f9802b020205a45504101951203545484087810e054c08080af179d054e043808d02a60fcc0578a8482a7023418b4087811a075404381530313063453c83f907d22e0a0a9c45d002e05a45be4087811a075422e801702a606245e781b907f2131c1dd815f037a05c454f803f010e0fa43788cd30dca05aa0dcc3f90372075c1f48cd283af0fa48128c9506c233520dccabb15520d848128abc831307540a9845d002e0fe40c483eb02d231420c4c3e71535054e22e8017020205a40aa40af898e0932046c45d002e02340578bcb005a008405384c7039231bc1298153189e34545bd86f101e61b943ca837c82a7094c0168ca1025334546468b7b020b14c437840f381aa331a057cc1d03c22f1c053c3f9004102760f08c1c811b023405380af0cd209b404e80dd0ba204a47ee409d84da37c4334815307760274027903106da08ec30d81f705ce0b7a057c0ff1796054c2be83bb013a09640578101098e0fe48188229194210e46ad8ccb147e32fa057c3bb02a615f404584c707f240c474981bd0452199c7bc8de1020a10a2053c08d015e029c0798be901ba059e1fc908481e7022c0a384c70ba240c47498fb90cc6059c21440a788ba005c0798be917b62fac0538b5e81e715f40b6810101e604920b6c147098e40c474986130852105c4f582eb03120e441e385d916ae3d5c36b40f3800a0554053c1370cb1023605780a703ae03cc5e7808d04da19a40ff816c81e709b433483bb02be0db41b48e0b065606e40798d4d20b103f60a680f101fa04620ebc45d002e075c0808cc716f62ed413081fc83af075c1fc8125048a05520ffc5d10af1029e057845d002e07fc5c780dd07f6)) (q (ReplayFast.packedGroup 6 0xc4139810b05aa039c0fa820502ae026c78680c109da13cc11a831f084900c607680850062123c04c81411c7240c2018cc41098e05640dd8e291b06150a010c00d0332021408880710012001c017801f0afa0fe401a802104e60f4c0c482870526215c61e8503188900be86385c909e208e46d984d11a2215ca010c57d010a00340cc811100e200240088007003e0a4c1fc8021050e02e4017804707ce00c40158b7a808f327414e81470fe100c61f38128805f0a1c038835d147a083a010c3f90311007e2be801584d217441188f0920320b141e083b3002a363c7d94015846209a401a80c90ef9001e0088199010a04440388009001a01a42be80a1004237641348231002a001c2a580f1094600bc0268d9f003e19a41dd815f1f2202aa00fc021046209a40038125006a00143be8137003e125407e402f810a1032008c00d00d2053465a83f9098e327c1f3820b197d00366238085033200bc038811108ba022c69d800d0afa109c00880311e6a0a4c15b8a991e56017a018c085033201c40888d3b00d201b42be8031009e115c24c80471e66045414982b7009630d2023c55b00da07a402f8063008d017e5b2817d16d5013e6458c6d16f21674700841f020d00c62ad8ab1154a2a8c53a845709321674018401187f2056c28a8085033201c4088855b1a7601a4036801103d2013c22b83e9190a018c5b9404f80d2310a025c45708ba109c2ad864d08d61db43b2878d1f3a3b9c85e87dc808f06446074031883e0242008c55b15622a9453a8a8d0c9a0042017cc47005e00c40068a99043630a2017c031005e156c0cc8085001a022c034806d02222c445358afd08ae126401f8e010b3a065c37884cb0ba602ca018c02f03320214004800d011601a411985d72032011c025845d00620094027866f00be115c24c81af205a324a02fcc8b1c263312018c06915624084018404b808e022c0cc8085001200bc11985d72032156c006804b004a013c06c8c89197a0fdc1318082809f0f1c21882c9049e01fa025c5d720aa2aba023c08b03320214004802f0466175c80c8111160a11743269025163219bc815404187e632fa018cab9154a10dc6ca8fec805f022c1fc800d00330f6c0688aaa801b0064006808b217202140cc8071022234ec03483f919822df45db8e1519450066045800d1b5a0454018830f217202140cc80710222374469d806900da156c00c90c707f2011c0178457093201040258c8516e6107c063404b88ae156c03683d51f4a3a543b281a2805f01b464f8bb3025a322a00cc085033200340388111011600c4187806907f2156c70e824f1b5a04540368c4308ae12644e2864d08d61db43b2878d1f4a15ac2cb8c4e801b01a40cc80850012013c0068b15198238445be80ed1bbe37047aa400d801a013c0cc8085001200d4045806900da15f42ad802f0472431c8688dc11a0600646d980ed0096410c6e4859500be019422b84990082043c04740418ab6117463390bd008231d2032cc6d198a2de412d837080bf156c22e8b111616288c58c8097008100be04583f9009e00340cc80850012420c0c480a9012500360cc80850012022c2be8de9005e00347aa402f846237a401a805e801b022c02780650ab606640428009046237a422e806900da028c2418265050a170483f8427083e04e4017800d1c0e083c3b281450fb23e72051c08b009e01942ad8199010a00246f4806900da00bc22b8499138a033c3b687650f1a3e940518c4e805f00bc64f40658332021400482311bd200d42be8b0b07ce2c4c02fd0c71a1a343c2eb8db30096410c6e4404f988e013c0428199001200d404580690afa156c1fc805f1886019411c90c71b82340c00c8db301a600f402590431b92165405282870b1e19dc62540a58afa31ac63a84c702be064c0b44065833202140048111009e022c02f83f903120714181809309c20854032405f83320214004811107f200d4034857d1a8e02940538239218e370468180191b6603b401e804b208637242ca805f18ca049c5b6405f8ab602b4143808f021e34142c78185090e017a056cb6b06c231d2053c199010a002405380ad072a123a056c0930311029e053845b041d029e0428189021e0922052cd4718da322c05382870162327c0b28d04809f311c0cc8085001208c40458de90222156c05680a5090609941428f750b8241fc006820f006a013c6f740a5810a066404580091bd215f405f8c89190a06fc05240bf811602b40428199022200246f4857d04c603ac06a80f31f66123c0a08099009602fc33940d5811606640428111015a089406a40eb837e03aa079c08b0afa05b400e40d5833202140048de90afa2ec45d681bf041902b60cc8085001237a4034857d196a327c0df802f87ce32fa008c49908ae107c09d802f059a076c00880ac80d70554062821b01ad00360bf806b0efe003470240cb824a047c05a40c984120a62063cee70c9a031a02cc059024900de01b84e8816f05040ee40a98ab60714181859d1b2e138410a8065138902961f38c8c8127157404783e716f600ac079408f824e2dca02cc025007e107c09c80e31c223a8c71d808f0dc61b9c67f86e10dfa35b402c80b701520a2414582f70125028e2ad859704c62682031c41f01c60186326813b08da1d943b4873d0dfa004405440438012) (q (ReplayFast.packedGroup 6 0x14004803f00aa001c22e84af0032364401280f7084e0054798870d022a2d5472d84b5083e2ecc8488bba802b117421384af16da04bc724841f096a005446b40259caa30d200dc01701ca00a45ff401780560012004c3e9000a005c18d4005800e037407280550006001c00b857d030203141438e0100521bd405a872f1a6a3b9415d8dc3000a3cfc72a8008802f006c00b80268037039400d80270006009401f83e9005a081c70086f31e4a00a438b81ef02020fec1fc85c909e2327c13884a502f20d5c642839f034900b6013802b80060fa403c4027800e0374072801b00aa000c0388181062e01ac70080290de202d437284f1049602e477a80048037009c00d801780aa001c00b402787d2006c02281e5058100860018c28803f174c820401b800e2f2c001818101423a3c700400380062a6404583e900dd00361fd8c428013028407b802080070154004808b006a000c007857d003604cc00681c31a1a370401e80db1c96310a00dc08b0afa00340df8c40801b37a40e54009803e009c0458a990006003c00380850afa310409984af188a175c11f806701b600240168e8d0dc61ba467f8717034e0e64164828520ae09e404480f9007a2f22004cc410006003c622823f00ce036c2eb8413095e04cc0048c1f07f20fec01b824f1e8e1ba438b81a102f2306a004c23f00ce036c2eb801b0006003c0388007010a15f42ae855b021200ac0198e4f01d20024140800d173100ae257813300e241a474686e90e2e06840b883531731009e2be808b039e2a6402b808c803f07241fc808a802f0fe403e4009858a0b2c1c381d88007002400f826f0006003c0458081022a396c1f482c0801f001c5e5400980060154003801f0116145400780f7001206d400b845d1e8a109c3f24017810a008c65c4009800e000c02a801f0116003c07b801701ca002422e8427013e1f92004c01f0a2a002200bc55b000e000c00f808b00da02140888027005600bc1358081029e005c5c7402f800e2f6a015c00f000e2d7a013c00f0a2a07a45af806308ae0fec5f34021884e423c092401781c6009c20f855b00da11640918061002d007e06283f9032a000a00cc11d03e1005686a8c928007000c045800f15e5004e1ea806d0769004608e8173211211a2006c14b1cc9000e001800d0a2a29ac003857d006a08c46f480110bae34340248dc0802314540d8400d8006035c00380cd0189000e003800908ba003400180f7084e2a1453a841f1db5000e003857d00063acc1fc82db00222f2c04e907f095e004c65181ab1909004e7a984af035630d2008c3f900a5000e22e8427000e288c02d80030ba20fe45859083047e104c1fd8067006e2c44069826d085e05bc4944003810a010c56480e1095e2bac22e8a23084e001c2be8b150356000c5828b190bb20ef4008823f00ce0b2482b827901f1004658a8aeb01fe2c4c3dc85971455003600480d7000e031409280dd016a3acc20f812f095e05542ad81ab000a0edc08c8173075a37ac37c4003825e156c2cc86451cd61db43b4878d0dfa40dc2b381d10005002604280231881001e0098199010a00440388009000e15f415b800d004a35b437886e51d46403c5b3829307d230f41f98c451736014405b400d95320664042801100e2004c05e8009001a0fe401781ca8027003404585d1033202140088071001209a400a803b000e117400983bb17560b540ab82c720320d9c33282dd04460e340774013801a001c0cc8085002201c4004808b00263864812802500d21744134854b003215f407d801f00e61ba43b58c4b086e30d200fc45d027a11fc05d8c92803332fc02e8cc4802b00340cc8085002201c4004826900d215f400980150ba2386481280fb0022001c03480411c222dec7e68b80802b004c003801103320162009c57d001a00440cc808500e2002404580151531004600680190056004469a83e906350046008800708ba00340cc80850afa004c69d8ef70526109c00f814300420a1c04f885080431174213857d18ca42f414982b700622daa00fc021010a00640cc80131a760fe400f402b801a00ac69a802b14d6003400c83f9005e420a015c02100562a62018c13b122100ae04280190332004c69d83f92172007e00f8006804315f400880850332004c0348d3b000e1174213829316f20adc7954019801a00640108011018a34ec0658180804302f4008c00d0022015401085151c3203d2010c00d0116001c0348199010a004c69d8e3302860fe4621801f987a2d9c70a8b9a803334d406240118022003404280190a2a007c5354019801a066404280131d662a62008c00d018a3acc06b400783320214088807100120034034800701160084008802b003201d40cc808500e2002400684f10b9215f415b815904e20fe47148031008e35b437a872f07d232146538257038d011e5528aab1572095c1ce85a71d8d00ae13480af1c3217442be9025196e021c65e40218116001c0cc8085022201c4004800d00d20044010801900ea066404280710012003427885c90afa0adc13883f9006200ac6b686f10dca0fa414e8c8504ae1cda015ca7515562a940158d1504ae0412018caa307d2319a00cc00701160fe400c40218afa09a42e88bdd015e409465b80c31979001e0cc8085022201c4004800d00d2001c00f802101da) (ReplayFast.packedGroup 5 0x1160ffc597808b07fa31240078085002a01c4001800108ba34d401140018012022c0108b6707f60002001c01500e2022c0048085001a000c22e81cf00463cfc0028e1d1e32093c1fd81ea800b00140458015001a000c22e8071010a008c79f8ab5154a062c0c64003801a0a1c00a808b0012001400180070afa021400880e10002004c1fc8e1d049e002c65c801d193a167400f8ec7074232f2009c0e10afa002c557400181c20a1c00a8009000a000c003857d010a00046d681150016077c65a4001955e00045584011801a0a1c00a808b0012001453a8b7d16ee0fe470e855b0b3a41fc5b9824f1d8e004c1d08b79003e2e02006c0150116002400280030afa02145518c7116d60fe46d68c67022a003478c8b9f07f6025415b8f4f18d90036001808b002a00240028aa307f2319c1ea8dad022a3874127855b16d615f4036808518d6109c85e84af1cc200446368b9f029e319413f876d0f1a0a4c15b84e7001a277200ac08b07f62bcc00b80150256077c62140178116000c00b83fb18d9005e0428af3000600245b5812b0afa05e45fd829f0e2500560048b668017117420f842710a2002c3f24001883e04bc0708e49000203840ce400d897e31d2005d04b052e0bb417280f88013002c00280150012022c0058021000a000c00383fb04ee0a1c2be8085001a36b40a4829302ea063c404400d954a04d4558400b839e2bcc04580090042001400584f1153208e41fa800d094a05e40bb86f30e2e145c61a400b81160034579802102ee1bc4372843480130084002800900162ad46d68115029205840b18bb7191e32e40b98459095e08f2005c009000a002c00aca991b5a058c620400b811600240108287000a000c2be8085095e060c0058e55154a36b40a48293174a1f440b984590225002e0c1859d050e2a646d6814902c22e94607817308b239740058113075232342e987d68013022c0108c4715e60a1c2ce825b038a0c0c00484e1042a3eec2808521188a0fe42a985d3187a01ec62540098f261e643cb86e50e623a9c0cd8076800b001c5e5800507d2002400a801b04ea045472d82c0802b005c70086f50e5e001400483e901ca006c00a802700323cfc798870d16ee045406f8bb08033001c02a800501ca0fa400480171c021bd4397801b002a009c07b82870006021400c81310052009408d811716d900a601c857d02a238bc127829311a20f342ce85af1b86433c46a4027850e001c0428e55003207b4012811b07f23212012cba51bea2eda00cccb91bea322200ac01b002e3804379871701ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20768 : (runProg 6 (evenMask 217) (s20768,get4 s20768 0) p20768).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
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
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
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
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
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
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6409 := (m.poolC false [20, 33] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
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
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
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
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h34 h36 h38 h44 h72 h85 h98 h103 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6409 u21 21) u34 34) u85 85) u98 98)
  have u89 := (R (R (R (R Z6410 u21 21) u34 34) u85 85) u98 98)
  have u59 := (R (R (R (R Z6411 u21 21) u34 34) u85 85) u98 98)
  have u123 := (R (R (R (R Z6412 u21 21) u34 34) u85 85) u98 98)
  have good : Claims4 f s20768 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4766 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z964 91),Z5676,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u103 (R u101 Z1995 101) 103),(R (R Z7492 u21 21) u85 85),(R u103 (R u101 Z1995 101) 103),(R u103 (R u101 Z1995 101) 103)⟩,(R u57 Z2951 57)⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z4847 u8 8) u72 72),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R Z1146 u85 85),(R (R Z6780 u21 21) u85 85),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2388,Z7680,Z2388,Z2388⟩,(R Z3260 u123 123)⟩,⟨⟨Z618,Z5093,Z618,Z618⟩,⟨(R u27 Z1404 27),Z6977,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2594,Z3420⟩,⟨⟨Z742,Z5385,Z742,Z742⟩,⟨(R u27 Z1571 27),(R (R Z7256 u34 34) u98 98),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2810,Z3787⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z4787 u8 8) u72 72),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1015,Z5749,Z1015,Z1015⟩,⟨Z2150,(R (R Z7529 u34 34) u98 98),Z2150,Z2150⟩,(R Z3074 u59 59)⟩,⟨⟨(R Z455 u89 89),(R (R Z4875 u8 8) u72 72),(R Z455 u89 89),(R Z455 u89 89)⟩,⟨Z1206,(R (R Z6815 u21 21) u85 85),Z1206,Z1206⟩,⟨(R u44 Z2440 44),(R (R Z7737 u34 34) u98 98),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3277⟩,⟨⟨Z677,Z5131,Z677,Z677⟩,⟨Z1483,Z7030,Z1483,Z1483⟩,Z2651,Z3508⟩,⟨⟨(R Z799 u8 8),Z5415,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1626,Z7337,Z1626,Z1626⟩,Z2865,Z3830⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4807 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1035,Z5840,Z1035,Z1035⟩,⟨(R u44 (R u36 Z2228 36) 44),(R (R (R (R Z7591 u21 21) u34 34) u85 85) u98 98),(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,Z3158⟩,⟨⟨Z508,(R (R Z4896 u8 8) u72 72),Z508,Z508⟩,⟨(R Z1248 u72 72),(R (R Z6891 u34 34) u98 98),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2470,(R (R Z7760 u34 34) u98 98),Z2470,Z2470⟩,Z3301⟩,⟨⟨Z698,Z5179,Z698,Z698⟩,⟨Z1511,(R (R Z7128 u34 34) u98 98),Z1511,Z1511⟩,(R u36 Z2667 36),Z3589⟩,⟨⟨(R u65 Z859 65),Z5481,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1649,Z7386,Z1649,Z1649⟩,Z2889,Z3880⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R (R Z4826 u8 8) u72 72),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1114,Z5866,Z1114,Z1114⟩,⟨Z2342,(R (R Z7629 u21 21) u85 85),Z2342,Z2342⟩,Z3200⟩,⟨⟨(R u44 Z578 44),Z5064,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u27 Z1363 27),(R (R Z6936 u34 34) u98 98),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2541,Z7811,Z2541,Z2541⟩,Z3353⟩,⟨⟨Z714,Z5233,Z714,Z714⟩,⟨Z1539,Z7196,Z1539,Z1539⟩,Z2766,Z3694⟩,⟨⟨Z924,Z5556,Z924,Z924⟩,⟨(R (R Z1815 u97 97) u100 100),(R (R Z7444 u34 34) u98 98),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,Z2910,(R (R Z4734 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4770 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z973 91),Z5696,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u103 (R u101 Z1999 101) 103),(R (R Z7498 u21 21) u85 85),(R u103 (R u101 Z1999 101) 103),(R u103 (R u101 Z1999 101) 103)⟩,(R u121 Z2973 121)⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4852 u8 8) u72 72),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1167,Z6794,Z1167,Z1167⟩,⟨Z2401,(R (R Z7691 u34 34) u98 98),Z2401,Z2401⟩,Z3265⟩,⟨⟨Z643,Z5099,Z643,Z643⟩,⟨(R u91 Z1424 91),Z6988,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R Z2619 u59 59),Z3446⟩,⟨⟨Z754,Z5400,Z754,Z754⟩,⟨(R u91 Z1585 91),Z7293,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2821,Z3811⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4794 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1021,Z5797,Z1021,Z1021⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R (R (R Z7568 u21 21) u34 34) u85 85) u98 98),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,(R Z3100 u123 123)⟩,⟨⟨Z481,(R (R Z4883 u8 8) u72 72),Z481,Z481⟩,⟨Z1214,Z6835,Z1214,Z1214⟩,⟨Z2444,(R (R Z7742 u34 34) u98 98),Z2444,Z2444⟩,Z3281⟩,⟨⟨Z681,Z5157,Z681,Z681⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R Z7082 u21 21) u85 85),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,(R u36 Z2655 36),Z3545⟩,⟨⟨Z807,Z5432,Z807,Z807⟩,⟨Z1631,Z7349,Z1631,Z1631⟩,Z2869,Z3859⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4812 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1039,Z5850,Z1039,Z1039⟩,⟨(R u44 (R u36 Z2234 36) 44),(R (R (R (R Z7595 u21 21) u34 34) u85 85) u98 98),(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,Z3174⟩,⟨⟨(R u27 Z518 27),(R (R Z4900 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1252 u72 72),(R (R Z6907 u34 34) u98 98),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2477,(R (R Z7764 u34 34) u98 98),Z2477,Z2477⟩,Z3306⟩,⟨⟨Z702,Z5184,Z702,Z702⟩,⟨Z1516,(R (R Z7134 u34 34) u98 98),Z1516,Z1516⟩,Z2684,Z3614⟩,⟨⟨Z883,Z5492,Z883,Z883⟩,⟨Z1653,Z7405,Z1653,Z1653⟩,Z2897,Z3884⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),(R (R Z4833 u8 8) u72 72),(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨Z1134,Z5871,Z1134,Z1134⟩,⟨(R Z2351 u38 38),(R (R Z7644 u34 34) u98 98),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3204⟩,⟨⟨Z593,Z5073,Z593,Z593⟩,⟨(R u91 Z1381 91),Z6948,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2568,Z7851,Z2568,Z2568⟩,Z3376⟩,⟨⟨Z718,Z5292,Z718,Z718⟩,⟨Z1550,(R (R Z7219 u21 21) u85 85),Z1550,Z1550⟩,(R Z2776 u38 38),Z3745⟩,⟨⟨Z928,Z5586,Z928,Z928⟩,⟨(R u44 (R u36 Z1827 36) 44),(R (R Z7449 u34 34) u98 98),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,(R u121 Z2931 121),(R (R Z4749 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4777 u8 8) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z982 91),Z5725,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u39 39),Z7513,(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R (R Z2035 u8 8) u38 38) u39 39)⟩,(R u121 Z2977 121)⟩,⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z4856 u8 8) u72 72),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R Z1196 u85 85),Z6803,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2407 u39 39),(R (R Z7695 u34 34) u98 98),(R Z2407 u39 39),(R Z2407 u39 39)⟩,Z3269⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z5106,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u91 Z1428 91),(R (R Z6996 u34 34) u98 98),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R Z2642 u123 123),Z3463⟩,⟨⟨Z773,Z5405,Z773,Z773⟩,⟨(R u91 Z1592 91),Z7301,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2831 u39 39),Z3818⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4798 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1027,Z5811,Z1027,Z1027⟩,⟨Z2211,(R (R Z7575 u21 21) u85 85),Z2211,Z2211⟩,Z3105⟩,⟨⟨Z488,(R (R Z4888 u8 8) u72 72),Z488,Z488⟩,⟨(R Z1227 u8 8),(R (R Z6843 u34 34) u98 98),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2449,(R (R Z7746 u34 34) u98 98),Z2449,Z2449⟩,Z3288⟩,⟨⟨Z685,Z5164,Z685,Z685⟩,⟨Z1502,(R (R Z7098 u21 21) u85 85),Z1502,Z1502⟩,(R u36 Z2659 36),Z3551⟩,⟨⟨Z815,Z5445,Z815,Z815⟩,⟨Z1636,(R (R Z7356 u34 34) u98 98),Z1636,Z1636⟩,Z2875,Z3864⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4817 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1106,Z5855,Z1106,Z1106⟩,⟨(R u44 (R u36 Z2240 36) 44),(R (R Z7602 u21 21) u85 85),(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,Z3180⟩,⟨⟨(R u91 Z546 91),Z4907,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1331 u25 25),Z6920,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R Z2484 u108 108),Z7782,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3311⟩,⟨⟨Z706,Z5190,Z706,Z706⟩,⟨Z1528,Z7169,Z1528,Z1528⟩,(R Z2694 u100 100),Z3620⟩,⟨⟨Z901,Z5500,Z901,Z901⟩,⟨Z1657,(R (R Z7424 u34 34) u98 98),Z1657,Z1657⟩,Z2901,(R (R Z3995 u8 8) u72 72)⟩⟩,⟨⟨⟨Z247,(R (R Z4837 u8 8) u72 72),Z247,Z247⟩,⟨Z1138,Z6750,Z1138,Z1138⟩,⟨Z2367,(R (R Z7649 u34 34) u98 98),Z2367,Z2367⟩,Z3209⟩,⟨⟨Z605,Z5081,Z605,Z605⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z6960 u21 21) u85 85),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,Z2580,Z3384⟩,⟨⟨Z724,Z5318,Z724,Z724⟩,⟨(R u27 Z1554 27),Z7244,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2797,Z3750⟩,⟨⟨Z932,Z5604,Z932,Z932⟩,⟨(R u36 Z1837 36),Z7453,(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R u121 Z2940 121),(R (R Z4754 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4783 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1002,Z5736,Z1002,Z1002⟩,⟨(R u121 Z2106 121),(R (R Z7525 u34 34) u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u65 Z437 65),(R (R Z4869 u8 8) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1200 u85 85),(R (R (R (R Z6808 u21 21) u34 34) u85 85) u98 98),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u44 Z2436 44),Z7721,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3273⟩,⟨⟨Z673,Z5112,Z673,Z673⟩,⟨(R Z1470 u25 25),(R (R Z7000 u34 34) u98 98),(R Z1470 u25 25),(R Z1470 u25 25)⟩,Z2647,Z3475⟩,⟨⟨Z777,Z5411,Z777,Z777⟩,⟨Z1606,(R (R Z7310 u34 34) u98 98),Z1606,Z1606⟩,Z2861,Z3825⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4802 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1031,Z5815,Z1031,Z1031⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z7585 u21 21) u85 85),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,(R u121 Z3132 121)⟩,⟨⟨Z501,(R (R Z4892 u8 8) u72 72),Z501,Z501⟩,⟨Z1238,(R (R Z6847 u34 34) u98 98),Z1238,Z1238⟩,⟨(R u44 Z2453 44),(R (R Z7756 u34 34) u98 98),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3296⟩,⟨⟨Z689,Z5175,Z689,Z689⟩,⟨Z1507,(R (R Z7104 u21 21) u85 85),Z1507,Z1507⟩,(R u36 Z2663 36),Z3572⟩,⟨⟨(R Z824 u72 72),Z5474,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1644,(R (R Z7360 u34 34) u98 98),Z1644,Z1644⟩,Z2879,Z3874⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4822 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1110,Z5861,Z1110,Z1110⟩,⟨(R u37 Z2285 37),(R (R Z7611 u21 21) u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3194⟩,⟨⟨(R u91 Z558 91),Z5029,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1354 u89 89),Z6927,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u121 Z2516 121),Z7804,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3316⟩,⟨⟨Z710,Z5201,Z710,Z710⟩,⟨Z1534,Z7188,Z1534,Z1534⟩,(R Z2699 u100 100),Z3670⟩,⟨⟨Z914,Z5540,Z914,Z914⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7431,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2905,Z4155⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R Z4843 u8 8) u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1142 u85 85),Z6760,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z2378 u109 109),Z7662,(R Z2378 u109 109),(R Z2378 u109 109)⟩,(R Z3233 u59 59)⟩,⟨⟨(R Z614 u108 108),Z5085,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1398 27),(R (R Z6968 u21 21) u85 85),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R Z2590 u98 98),Z3412⟩,⟨⟨Z733,Z5331,Z733,Z733⟩,⟨(R u27 Z1564 27),(R (R Z7252 u34 34) u98 98),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R (R Z2803 u102 102) u117 117),Z3757⟩,⟨⟨Z936,Z5659,Z936,Z936⟩,⟨(R u103 (R u101 Z1985 101) 103),Z7481,(R u103 (R u101 Z1985 101) 103),(R u103 (R u101 Z1985 101) 103)⟩,(R u57 Z2947 57),(R (R Z4761 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4767 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z967 91),Z5677,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u103 (R u101 Z1996 101) 103),(R (R Z7493 u21 21) u85 85),(R u103 (R u101 Z1996 101) 103),(R u103 (R u101 Z1996 101) 103)⟩,(R u57 Z2952 57)⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z4848 u8 8) u72 72),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1147,Z6781,Z1147,Z1147⟩,⟨Z2389,Z7683,Z2389,Z2389⟩,(R Z3262 u123 123)⟩,⟨⟨Z621,Z5095,Z621,Z621⟩,⟨(R u91 Z1421 91),Z6979,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2600,Z3441⟩,⟨⟨Z747,Z5386,Z747,Z747⟩,⟨(R u27 Z1572 27),Z7261,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2811,Z3789⟩⟩,⟨⟨⟨Z35,(R (R Z4788 u8 8) u72 72),Z35,Z35⟩,⟨Z1016,Z5750,Z1016,Z1016⟩,⟨Z2162,(R (R Z7530 u34 34) u98 98),Z2162,Z2162⟩,Z3089⟩,⟨⟨Z459,(R (R Z4876 u8 8) u72 72),Z459,Z459⟩,⟨Z1208,(R (R Z6819 u34 34) u98 98),Z1208,Z1208⟩,⟨(R u44 Z2441 44),(R (R Z7738 u34 34) u98 98),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3278⟩,⟨⟨Z678,Z5132,Z678,Z678⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R Z7043 u34 34) u98 98),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,Z2652,Z3510⟩,⟨⟨Z800,Z5416,Z800,Z800⟩,⟨Z1627,Z7338,Z1627,Z1627⟩,Z2866,Z3841⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4809 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1036,Z5847,Z1036,Z1036⟩,⟨(R u44 Z2229 44),(R (R (R (R Z7592 u21 21) u34 34) u85 85) u98 98),(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3166⟩,⟨⟨Z510,(R (R Z4897 u8 8) u72 72),Z510,Z510⟩,⟨Z1249,Z6901,Z1249,Z1249⟩,⟨Z2471,(R (R Z7761 u34 34) u98 98),Z2471,Z2471⟩,Z3302⟩,⟨⟨Z699,Z5180,Z699,Z699⟩,⟨Z1513,(R (R Z7129 u34 34) u98 98),Z1513,Z1513⟩,Z2675,Z3591⟩,⟨⟨(R u65 Z866 65),Z5487,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1650,Z7390,Z1650,Z1650⟩,Z2892,Z3881⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R (R Z4827 u8 8) u72 72),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1115,Z5868,Z1115,Z1115⟩,⟨Z2345,(R (R Z7631 u21 21) u85 85),Z2345,Z2345⟩,Z3201⟩,⟨⟨(R u44 Z580 44),Z5065,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z6940,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2554,Z7814,Z2554,Z2554⟩,Z3372⟩,⟨⟨Z715,Z5281,Z715,Z715⟩,⟨Z1541,Z7199,Z1541,Z1541⟩,Z2768,Z3696⟩,⟨⟨Z925,Z5581,Z925,Z925⟩,⟨(R u44 (R u36 Z1823 36) 44),(R (R Z7445 u34 34) u98 98),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,(R u57 Z2915 57),(R (R Z4737 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4773 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z977 91),Z5700,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u103 (R u101 Z2000 101) 103),(R (R Z7502 u34 34) u98 98),(R u103 (R u101 Z2000 101) 103),(R u103 (R u101 Z2000 101) 103)⟩,(R u121 Z2974 121)⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R (R Z4853 u8 8) u72 72),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1168,Z6795,Z1168,Z1168⟩,⟨(R Z2403 u39 39),(R (R Z7692 u34 34) u98 98),(R Z2403 u39 39),(R Z2403 u39 39)⟩,Z3266⟩,⟨⟨(R Z665 u69 69),Z5100,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1425 91),(R (R Z6992 u34 34) u98 98),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2623,Z3449⟩,⟨⟨Z758,Z5401,Z758,Z758⟩,⟨(R u91 Z1586 91),(R (R Z7294 u21 21) u85 85),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2824,Z3814⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4795 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1022,Z5803,Z1022,Z1022⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z7570 u21 21) u85 85),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨Z482,(R (R Z4885 u8 8) u72 72),Z482,Z482⟩,⟨Z1219,(R (R Z6839 u34 34) u98 98),Z1219,Z1219⟩,⟨(R u44 Z2446 44),(R (R Z7743 u34 34) u98 98),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3282⟩,⟨⟨Z682,Z5159,Z682,Z682⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z7085 u34 34) u98 98),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,Z2656,Z3546⟩,⟨⟨Z809,Z5436,Z809,Z809⟩,⟨Z1632,Z7351,Z1632,Z1632⟩,Z2871,Z3860⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4813 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1040,Z5851,Z1040,Z1040⟩,⟨(R u44 Z2235 44),(R (R (R (R Z7596 u21 21) u34 34) u85 85) u98 98),(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3175⟩,⟨⟨(R u27 Z531 27),(R (R Z4901 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1253 u72 72),Z6911,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2481,(R (R Z7765 u34 34) u98 98),Z2481,Z2481⟩,Z3308⟩,⟨⟨Z703,Z5187,Z703,Z703⟩,⟨Z1518,(R (R Z7135 u34 34) u98 98),Z1518,Z1518⟩,Z2686,Z3615⟩,⟨⟨Z894,Z5493,Z894,Z894⟩,⟨Z1654,(R (R (R (R Z7413 u21 21) u34 34) u85 85) u98 98),Z1654,Z1654⟩,Z2898,Z3886⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z4834 u8 8) u72 72),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1135,(R (R Z6721 u34 34) u98 98),Z1135,Z1135⟩,⟨(R Z2353 u38 38),(R (R Z7646 u34 34) u98 98),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3206⟩,⟨⟨Z596,Z5074,Z596,Z596⟩,⟨(R u91 Z1387 91),(R (R Z6949 u34 34) u98 98),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2571,Z3378⟩,⟨⟨Z720,Z5305,Z720,Z720⟩,⟨Z1551,(R (R Z7228 u34 34) u98 98),Z1551,Z1551⟩,(R Z2777 u38 38),Z3746⟩,⟨⟨Z929,Z5587,Z929,Z929⟩,⟨(R u36 Z1828 36),(R (R Z7450 u34 34) u98 98),(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u121 Z2932 121),(R (R Z4750 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4780 u8 8) u72 72),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z985,Z5729,Z985,Z985⟩,⟨(R (R (R Z2063 u72 72) u100 100) u102 102),Z7516,(R (R (R Z2063 u72 72) u100 100) u102 102),(R (R (R Z2063 u72 72) u100 100) u102 102)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u1 Z408 1),(R (R Z4857 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1197 u85 85),Z6805,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2418,(R (R Z7696 u34 34) u98 98),Z2418,Z2418⟩,Z3270⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z5108,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u91 Z1429 91),(R (R Z6997 u34 34) u98 98),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R Z2644 u123 123),Z3469⟩,⟨⟨Z774,Z5408,Z774,Z774⟩,⟨(R u91 Z1596 91),Z7302,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R Z2854 u117 117),Z3820⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4799 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1028,Z5812,Z1028,Z1028⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z7576 u21 21) u85 85),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,(R u57 Z3106 57)⟩,⟨⟨Z497,(R (R Z4889 u8 8) u72 72),Z497,Z497⟩,⟨Z1228,(R (R Z6844 u34 34) u98 98),Z1228,Z1228⟩,⟨Z2450,(R (R Z7747 u34 34) u98 98),Z2450,Z2450⟩,Z3291⟩,⟨⟨Z686,Z5165,Z686,Z686⟩,⟨Z1504,(R (R Z7099 u21 21) u85 85),Z1504,Z1504⟩,Z2660,Z3564⟩,⟨⟨Z816,Z5451,Z816,Z816⟩,⟨Z1640,(R (R Z7357 u34 34) u98 98),Z1640,Z1640⟩,Z2876,Z3866⟩⟩,⟨⟨⟨Z139,(R (R Z4819 u8 8) u72 72),Z139,Z139⟩,⟨Z1107,Z5856,Z1107,Z1107⟩,⟨(R u44 (R u36 Z2241 36) 44),(R (R Z7603 u21 21) u85 85),(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,Z3181⟩,⟨⟨(R u91 Z548 91),Z4945,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1347,Z6921,Z1347,Z1347⟩,⟨(R Z2486 u108 108),Z7791,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3312⟩,⟨⟨Z707,Z5191,Z707,Z707⟩,⟨Z1529,Z7177,Z1529,Z1529⟩,(R Z2696 u100 100),Z3661⟩,⟨⟨Z904,Z5506,Z904,Z904⟩,⟨Z1658,Z7426,Z1658,Z1658⟩,Z2902,(R (R Z4007 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4838 u8 8) u72 72),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1139,Z6752,Z1139,Z1139⟩,⟨Z2371,(R (R Z7650 u34 34) u98 98),Z2371,Z2371⟩,Z3210⟩,⟨⟨Z608,Z5082,Z608,Z608⟩,⟨Z1394,(R (R (R (R Z6961 u21 21) u34 34) u85 85) u98 98),Z1394,Z1394⟩,Z2585,Z3386⟩,⟨⟨Z726,Z5320,Z726,Z726⟩,⟨(R u27 Z1558 27),(R (R Z7248 u34 34) u98 98),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R (R Z2800 u102 102) u117 117),Z3752⟩,⟨⟨Z933,Z5606,Z933,Z933⟩,⟨(R u44 (R u36 Z1838 36) 44),Z7474,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,(R u121 Z2942 121),(R (R Z4755 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4784 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1008,Z5737,Z1008,Z1008⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R Z7526 u34 34) u98 98),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u65 Z441 65),(R (R Z4870 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1201,(R (R Z6809 u21 21) u85 85),Z1201,Z1201⟩,⟨Z2437,(R (R Z7733 u34 34) u98 98),Z2437,Z2437⟩,Z3274⟩,⟨⟨Z674,Z5113,Z674,Z674⟩,⟨(R (R Z1473 u21 21) u25 25),Z7022,(R (R Z1473 u21 21) u25 25),(R (R Z1473 u21 21) u25 25)⟩,Z2648,Z3489⟩,⟨⟨Z780,Z5412,Z780,Z780⟩,⟨Z1620,(R (R (R (R Z7322 u21 21) u34 34) u85 85) u98 98),Z1620,Z1620⟩,Z2862,Z3826⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4804 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1032,Z5816,Z1032,Z1032⟩,⟨(R Z2222 u123 123),(R (R Z7586 u21 21) u85 85),(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R u121 Z3138 121)⟩,⟨⟨Z504,(R (R Z4893 u8 8) u72 72),Z504,Z504⟩,⟨Z1240,Z6878,Z1240,Z1240⟩,⟨Z2463,(R (R Z7757 u34 34) u98 98),Z2463,Z2463⟩,Z3297⟩,⟨⟨Z690,Z5176,Z690,Z690⟩,⟨Z1508,(R (R Z7106 u21 21) u85 85),Z1508,Z1508⟩,(R u36 Z2664 36),Z3575⟩,⟨⟨(R Z825 u72 72),Z5478,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1646,(R (R Z7361 u34 34) u98 98),Z1646,Z1646⟩,Z2881,Z3875⟩⟩,⟨⟨⟨Z175,(R (R Z4823 u8 8) u72 72),Z175,Z175⟩,⟨Z1111,Z5863,Z1111,Z1111⟩,⟨(R u37 Z2291 37),(R (R Z7620 u21 21) u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3196⟩,⟨⟨Z565,Z5033,Z565,Z565⟩,⟨(R Z1355 u89 89),Z6928,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u121 Z2523 121),Z7806,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3339⟩,⟨⟨Z711,Z5214,Z711,Z711⟩,⟨Z1535,Z7190,Z1535,Z1535⟩,(R u37 Z2703 37),Z3689⟩,⟨⟨Z918,Z5541,Z918,Z918⟩,⟨Z1765,(R (R Z7434 u34 34) u98 98),Z1765,Z1765⟩,Z2907,Z4227⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4844 u8 8) u72 72),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1143 u85 85),Z6765,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R Z2379 u102 102) u109 109),Z7665,(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,(R Z3234 u59 59)⟩,⟨⟨(R Z615 u108 108),Z5086,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u27 Z1399 27),(R (R Z6970 u21 21) u85 85),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R Z2591 u98 98),Z3413⟩,⟨⟨Z735,Z5338,Z735,Z735⟩,⟨(R u27 Z1565 27),(R (R Z7253 u34 34) u98 98),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R (R Z2804 u102 102) u117 117),Z3763⟩,⟨⟨(R u27 Z941 27),Z5661,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u103 (R u101 Z1986 101) 103),(R (R Z7489 u21 21) u85 85),(R u103 (R u101 Z1986 101) 103),(R u103 (R u101 Z1986 101) 103)⟩,(R u57 Z2948 57),(R (R Z4762 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4768 u8 8) u72 72),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z970 91),Z5678,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u103 (R u101 Z1997 101) 103),(R (R Z7495 u21 21) u85 85),(R u103 (R u101 Z1997 101) 103),(R u103 (R u101 Z1997 101) 103)⟩,(R u57 Z2954 57)⟩,⟨⟨Z300,(R (R Z4850 u8 8) u72 72),Z300,Z300⟩,⟨Z1148,(R (R Z6783 u34 34) u98 98),Z1148,Z1148⟩,⟨Z2392,(R (R Z7688 u34 34) u98 98),Z2392,Z2392⟩,(R Z3263 u123 123)⟩,⟨⟨Z640,Z5096,Z640,Z640⟩,⟨(R u91 Z1422 91),(R (R Z6982 u34 34) u98 98),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R Z2616 u59 59),Z3443⟩,⟨⟨Z751,Z5388,Z751,Z751⟩,⟨(R u91 Z1580 91),Z7268,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2813,Z3792⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4792 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1018,Z5751,Z1018,Z1018⟩,⟨(R (R Z2164 u98 98) u108 108),Z7559,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,Z3093⟩,⟨⟨Z478,(R (R Z4881 u8 8) u72 72),Z478,Z478⟩,⟨Z1210,(R (R Z6829 u34 34) u98 98),Z1210,Z1210⟩,⟨(R u44 Z2442 44),(R (R Z7739 u34 34) u98 98),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3279⟩,⟨⟨Z679,Z5134,Z679,Z679⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z7058 u34 34) u98 98),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,(R u36 Z2653 36),Z3512⟩,⟨⟨(R Z801 u8 8),Z5417,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1628,(R (R Z7343 u34 34) u98 98),Z1628,Z1628⟩,Z2867,Z3854⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4810 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1037,Z5848,Z1037,Z1037⟩,⟨(R u44 (R u36 Z2231 36) 44),(R (R (R (R Z7593 u21 21) u34 34) u85 85) u98 98),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,Z3172⟩,⟨⟨Z511,(R (R Z4898 u8 8) u72 72),Z511,Z511⟩,⟨(R Z1250 u72 72),Z6902,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2475,(R (R Z7762 u34 34) u98 98),Z2475,Z2475⟩,Z3303⟩,⟨⟨Z700,Z5181,Z700,Z700⟩,⟨Z1514,(R (R Z7132 u34 34) u98 98),Z1514,Z1514⟩,Z2680,Z3596⟩,⟨⟨(R u65 Z872 65),Z5488,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1651,Z7400,Z1651,Z1651⟩,Z2894,Z3882⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R Z4831 u8 8) u72 72),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1132,Z5869,Z1132,Z1132⟩,⟨Z2348,(R (R Z7633 u34 34) u98 98),Z2348,Z2348⟩,Z3202⟩,⟨⟨(R u44 Z583 44),Z5066,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1379 91),Z6942,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2559,Z7836,Z2559,Z2559⟩,Z3373⟩,⟨⟨Z716,Z5282,Z716,Z716⟩,⟨Z1544,(R (R Z7205 u34 34) u98 98),Z1544,Z1544⟩,Z2771,Z3742⟩,⟨⟨Z926,Z5582,Z926,Z926⟩,⟨(R u36 Z1825 36),(R (R Z7447 u34 34) u98 98),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u57 Z2916 57),(R (R Z4742 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4775 u8 8) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z979 91),Z5703,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u103 Z2009 103),Z7503,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u121 Z2975 121)⟩,⟨⟨(R Z326 u39 39),(R (R Z4854 u8 8) u72 72),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1173,(R (R Z6796 u34 34) u98 98),Z1173,Z1173⟩,⟨(R Z2404 u39 39),(R (R Z7693 u34 34) u98 98),(R Z2404 u39 39),(R Z2404 u39 39)⟩,Z3267⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z5101,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u91 Z1426 91),(R (R Z6993 u34 34) u98 98),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2630,Z3456⟩,⟨⟨Z771,Z5403,Z771,Z771⟩,⟨(R u91 Z1590 91),Z7296,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z2829 u39 39),Z3816⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4796 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1025,Z5807,Z1025,Z1025⟩,⟨Z2170,(R (R Z7572 u21 21) u85 85),Z2170,Z2170⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨Z484,(R (R Z4886 u8 8) u72 72),Z484,Z484⟩,⟨(R Z1224 u8 8),(R (R Z6840 u34 34) u98 98),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 Z2447 44),(R (R Z7744 u34 34) u98 98),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3284⟩,⟨⟨Z683,Z5162,Z683,Z683⟩,⟨Z1500,(R (R Z7096 u21 21) u85 85),Z1500,Z1500⟩,(R u36 Z2657 36),Z3548⟩,⟨⟨Z810,Z5441,Z810,Z810⟩,⟨Z1634,(R (R Z7353 u34 34) u98 98),Z1634,Z1634⟩,Z2873,Z3861⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4814 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1041,Z5853,Z1041,Z1041⟩,⟨(R u44 (R u36 Z2237 36) 44),(R (R Z7599 u21 21) u85 85),(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,Z3178⟩,⟨⟨(R u91 Z541 91),(R (R Z4902 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1324,Z6913,Z1324,Z1324⟩,⟨(R Z2482 u108 108),(R (R Z7767 u34 34) u98 98),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3309⟩,⟨⟨Z704,Z5188,Z704,Z704⟩,⟨Z1520,(R (R Z7136 u34 34) u98 98),Z1520,Z1520⟩,Z2688,Z3616⟩,⟨⟨Z896,Z5494,Z896,Z896⟩,⟨Z1655,(R (R Z7417 u21 21) u85 85),Z1655,Z1655⟩,Z2899,Z3890⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4835 u8 8) u72 72),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1136,(R (R Z6735 u21 21) u85 85),Z1136,Z1136⟩,⟨(R Z2354 u38 38),(R (R Z7647 u34 34) u98 98),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3207⟩,⟨⟨Z602,Z5076,Z602,Z602⟩,⟨(R u91 Z1388 91),Z6950,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2574,Z3380⟩,⟨⟨Z722,Z5308,Z722,Z722⟩,⟨Z1552,(R (R Z7238 u34 34) u98 98),Z1552,Z1552⟩,Z2790,Z3747⟩,⟨⟨Z930,Z5594,Z930,Z930⟩,⟨(R u44 (R u36 Z1835 36) 44),(R (R Z7451 u34 34) u98 98),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,(R u121 Z2933 121),(R (R Z4752 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4781 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z989,Z5734,Z989,Z989⟩,⟨(R u121 Z2093 121),(R (R Z7522 u34 34) u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u1 Z411 1),(R (R Z4858 u8 8) u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1198 u85 85),(R (R Z6806 u21 21) u85 85),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2431 u109 109),Z7701,(R Z2431 u109 109),(R Z2431 u109 109)⟩,Z3271⟩,⟨⟨Z671,Z5109,Z671,Z671⟩,⟨(R u91 Z1430 91),(R (R Z6998 u34 34) u98 98),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R Z2645 u123 123),Z3470⟩,⟨⟨Z775,Z5409,Z775,Z775⟩,⟨(R u91 Z1597 91),Z7303,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2859,Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4800 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1029,Z5813,Z1029,Z1029⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R (R (R Z7578 u21 21) u34 34) u85 85) u98 98),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,(R u57 Z3112 57)⟩,⟨⟨Z498,(R (R Z4890 u8 8) u72 72),Z498,Z498⟩,⟨Z1229,(R (R Z6845 u34 34) u98 98),Z1229,Z1229⟩,⟨Z2451,(R (R Z7754 u34 34) u98 98),Z2451,Z2451⟩,Z3293⟩,⟨⟨Z687,Z5171,Z687,Z687⟩,⟨Z1505,(R (R Z7101 u21 21) u85 85),Z1505,Z1505⟩,(R u36 Z2661 36),Z3568⟩,⟨⟨Z819,Z5452,Z819,Z819⟩,⟨Z1641,(R (R Z7358 u34 34) u98 98),Z1641,Z1641⟩,Z2877,Z3868⟩⟩,⟨⟨⟨Z141,(R (R Z4820 u8 8) u72 72),Z141,Z141⟩,⟨Z1108,Z5857,Z1108,Z1108⟩,⟨(R u44 (R u36 Z2243 36) 44),(R (R Z7608 u21 21) u85 85),(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,Z3186⟩,⟨⟨(R u91 Z554 91),Z4975,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1350,(R (R Z6922 u34 34) u98 98),Z1350,Z1350⟩,⟨(R Z2487 u108 108),Z7793,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3314⟩,⟨⟨Z708,Z5192,Z708,Z708⟩,⟨Z1530,(R (R Z7178 u34 34) u98 98),Z1530,Z1530⟩,(R Z2697 u100 100),Z3663⟩,⟨⟨Z906,Z5508,Z906,Z906⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7428,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2903,(R (R Z4033 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4840 u8 8) u72 72),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1140,(R (R Z6754 u34 34) u98 98),Z1140,Z1140⟩,⟨(R (R Z2376 u102 102) u109 109),(R (R Z7651 u34 34) u98 98),(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,Z3211⟩,⟨⟨Z612,Z5083,Z612,Z612⟩,⟨(R u27 Z1395 27),(R (R Z6965 u21 21) u85 85),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R Z2588 u98 98),Z3388⟩,⟨⟨Z728,Z5321,Z728,Z728⟩,⟨(R u27 Z1559 27),(R (R Z7249 u34 34) u98 98),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R Z2801 u117 117),Z3754⟩,⟨⟨Z934,Z5621,Z934,Z934⟩,⟨(R u37 Z1885 37),Z7475,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z4757 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4785 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1011,Z5747,Z1011,Z1011⟩,⟨Z2117,(R (R Z7527 u34 34) u98 98),Z2117,Z2117⟩,Z3052⟩,⟨⟨(R u65 Z443 65),(R (R Z4872 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1202,(R (R Z6810 u21 21) u85 85),Z1202,Z1202⟩,⟨Z2438,(R (R Z7735 u34 34) u98 98),Z2438,Z2438⟩,Z3275⟩,⟨⟨Z675,Z5114,Z675,Z675⟩,⟨Z1476,Z7023,Z1476,Z1476⟩,Z2649,Z3491⟩,⟨⟨Z783,Z5413,Z783,Z783⟩,⟨Z1621,(R (R Z7329 u21 21) u85 85),Z1621,Z1621⟩,Z2863,Z3828⟩⟩,⟨⟨⟨Z88,(R (R Z4805 u8 8) u72 72),Z88,Z88⟩,⟨Z1033,Z5820,Z1033,Z1033⟩,⟨(R u44 (R u36 Z2225 36) 44),(R (R (R (R Z7588 u21 21) u34 34) u85 85) u98 98),(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,(R u121 Z3144 121)⟩,⟨⟨Z506,(R (R Z4894 u8 8) u72 72),Z506,Z506⟩,⟨Z1242,Z6880,Z1242,Z1242⟩,⟨Z2465,(R (R Z7758 u34 34) u98 98),Z2465,Z2465⟩,Z3299⟩,⟨⟨Z691,Z5177,Z691,Z691⟩,⟨Z1509,(R (R Z7108 u34 34) u98 98),Z1509,Z1509⟩,Z2665,Z3577⟩,⟨⟨(R Z827 u72 72),Z5479,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1647,Z7383,Z1647,Z1647⟩,Z2884,Z3876⟩⟩,⟨⟨⟨Z181,(R (R Z4824 u8 8) u72 72),Z181,Z181⟩,⟨Z1112,Z5864,Z1112,Z1112⟩,⟨Z2329,(R (R Z7623 u21 21) u85 85),Z2329,Z2329⟩,Z3198⟩,⟨⟨Z570,Z5039,Z570,Z570⟩,⟨(R Z1356 u89 89),Z6934,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u121 Z2529 121),Z7807,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3341⟩,⟨⟨Z712,Z5215,Z712,Z712⟩,⟨Z1537,Z7191,Z1537,Z1537⟩,Z2753,Z3690⟩,⟨⟨Z920,Z5552,Z920,Z920⟩,⟨(R u36 Z1773 36),Z7438,(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2908,Z4387⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z4845 u8 8) u72 72),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R Z1144 u85 85),Z6774,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R Z2380 u102 102) u109 109),Z7673,(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,(R Z3258 u123 123)⟩,⟨⟨(R Z616 u108 108),Z5088,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1401 27),(R (R Z6972 u34 34) u98 98),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R Z2592 u98 98),Z3415⟩,⟨⟨Z737,Z5354,Z737,Z737⟩,⟨(R u27 Z1566 27),(R (R Z7254 u34 34) u98 98),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2806,Z3776⟩,⟨⟨(R u27 Z945 27),Z5674,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u103 (R u101 Z1987 101) 103),(R (R Z7490 u21 21) u85 85),(R u103 (R u101 Z1987 101) 103),(R u103 (R u101 Z1987 101) 103)⟩,(R u57 Z2949 57),(R (R Z4764 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4769 u8 8) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z971 91),Z5693,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u103 (R u101 Z1998 101) 103),(R (R Z7497 u21 21) u85 85),(R u103 (R u101 Z1998 101) 103),(R u103 (R u101 Z1998 101) 103)⟩,(R u57 Z2955 57)⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z4851 u8 8) u72 72),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1158,Z6790,Z1158,Z1158⟩,⟨Z2398,(R (R Z7689 u34 34) u98 98),Z2398,Z2398⟩,Z3264⟩,⟨⟨Z642,Z5098,Z642,Z642⟩,⟨(R u91 Z1423 91),Z6986,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R Z2618 u59 59),Z3445⟩,⟨⟨Z753,Z5389,Z753,Z753⟩,⟨(R u91 Z1584 91),Z7279,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2815,Z3810⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4793 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1019,Z5752,Z1019,Z1019⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R Z7567 u21 21) u85 85),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,(R (R Z3099 u108 108) u123 123)⟩,⟨⟨Z480,(R (R Z4882 u8 8) u72 72),Z480,Z480⟩,⟨Z1212,Z6833,Z1212,Z1212⟩,⟨Z2443,(R (R Z7740 u34 34) u98 98),Z2443,Z2443⟩,Z3280⟩,⟨⟨Z680,Z5135,Z680,Z680⟩,⟨(R Z1496 u89 89),(R (R Z7072 u34 34) u98 98),(R Z1496 u89 89),(R Z1496 u89 89)⟩,Z2654,Z3543⟩,⟨⟨(R Z803 u8 8),Z5431,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1630,Z7347,Z1630,Z1630⟩,Z2868,Z3858⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4811 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1038,Z5849,Z1038,Z1038⟩,⟨(R u44 (R u36 Z2232 36) 44),(R (R (R (R Z7594 u21 21) u34 34) u85 85) u98 98),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,Z3173⟩,⟨⟨Z512,(R (R Z4899 u8 8) u72 72),Z512,Z512⟩,⟨(R Z1251 u72 72),Z6906,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2476,(R (R Z7763 u34 34) u98 98),Z2476,Z2476⟩,Z3305⟩,⟨⟨Z701,Z5183,Z701,Z701⟩,⟨Z1515,(R (R Z7133 u34 34) u98 98),Z1515,Z1515⟩,Z2682,Z3613⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z5491,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1652,(R (R Z7401 u34 34) u98 98),Z1652,Z1652⟩,Z2896,Z3883⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),(R (R Z4832 u8 8) u72 72),(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨Z1133,Z5870,Z1133,Z1133⟩,⟨(R Z2350 u38 38),(R (R Z7643 u34 34) u98 98),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3203⟩,⟨⟨Z592,Z5072,Z592,Z592⟩,⟨(R u91 Z1380 91),Z6944,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2563,Z7839,Z2563,Z2563⟩,Z3375⟩,⟨⟨Z717,Z5283,Z717,Z717⟩,⟨Z1547,(R (R (R (R Z7217 u21 21) u34 34) u85 85) u98 98),Z1547,Z1547⟩,(R Z2774 u38 38),Z3743⟩,⟨⟨Z927,Z5584,Z927,Z927⟩,⟨(R u44 (R u36 Z1826 36) 44),(R (R Z7448 u34 34) u98 98),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z4747 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4776 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z980 91),Z5705,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2011,(R (R Z7512 u34 34) u98 98),Z2011,Z2011⟩,(R u121 Z2976 121)⟩,⟨⟨Z343,(R (R Z4855 u8 8) u72 72),Z343,Z343⟩,⟨(R Z1195 u85 85),Z6801,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2406 u39 39),(R (R Z7694 u34 34) u98 98),(R Z2406 u39 39),(R Z2406 u39 39)⟩,Z3268⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z5103,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u91 Z1427 91),(R (R Z6995 u34 34) u98 98),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R Z2641 u123 123),Z3458⟩,⟨⟨Z772,Z5404,Z772,Z772⟩,⟨(R u91 Z1591 91),(R (R Z7297 u34 34) u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2830 u39 39),Z3817⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4797 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1026,Z5808,Z1026,Z1026⟩,⟨(R u44 Z2175 44),(R (R Z7574 u21 21) u85 85),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z485,(R (R Z4887 u8 8) u72 72),Z485,Z485⟩,⟨(R Z1225 u8 8),(R (R Z6842 u34 34) u98 98),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 Z2448 44),(R (R Z7745 u34 34) u98 98),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3285⟩,⟨⟨Z684,Z5163,Z684,Z684⟩,⟨Z1501,(R (R (R (R Z7097 u21 21) u34 34) u85 85) u98 98),Z1501,Z1501⟩,Z2658,Z3550⟩,⟨⟨Z813,Z5443,Z813,Z813⟩,⟨Z1635,(R (R Z7354 u34 34) u98 98),Z1635,Z1635⟩,Z2874,Z3862⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4815 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1095,Z5854,Z1095,Z1095⟩,⟨(R u44 (R u36 Z2238 36) 44),(R (R Z7601 u21 21) u85 85),(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,Z3179⟩,⟨⟨(R u91 Z544 91),(R (R Z4903 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1330 u25 25),Z6917,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R Z2483 u108 108),(R (R Z7768 u34 34) u98 98),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3310⟩,⟨⟨Z705,Z5189,Z705,Z705⟩,⟨Z1527,Z7165,Z1527,Z1527⟩,Z2691,Z3619⟩,⟨⟨Z898,Z5496,Z898,Z898⟩,⟨Z1656,(R (R Z7419 u21 21) u85 85),Z1656,Z1656⟩,Z2900,Z3891⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4836 u8 8) u72 72),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1137,Z6743,Z1137,Z1137⟩,⟨(R Z2355 u38 38),(R (R Z7648 u34 34) u98 98),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3208⟩,⟨⟨Z603,Z5079,Z603,Z603⟩,⟨(R u91 Z1390 91),(R (R Z6959 u21 21) u85 85),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2578,Z3382⟩,⟨⟨Z723,Z5312,Z723,Z723⟩,⟨Z1553,Z7242,Z1553,Z1553⟩,Z2794,Z3749⟩,⟨⟨Z931,Z5596,Z931,Z931⟩,⟨(R u44 (R u36 Z1836 36) 44),(R (R Z7452 u34 34) u98 98),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,(R u121 Z2939 121),(R (R Z4753 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4782 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1001,Z5735,Z1001,Z1001⟩,⟨(R u121 Z2100 121),(R (R Z7523 u34 34) u98 98),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u65 Z434 65),(R (R Z4868 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1199,(R (R Z6807 u21 21) u85 85),Z1199,Z1199⟩,⟨Z2435,Z7719,Z2435,Z2435⟩,Z3272⟩,⟨⟨Z672,Z5111,Z672,Z672⟩,⟨(R (R Z1469 u21 21) u25 25),(R (R Z6999 u34 34) u98 98),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,(R Z2646 u123 123),Z3472⟩,⟨⟨Z776,Z5410,Z776,Z776⟩,⟨(R u91 Z1598 91),Z7304,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2860,Z3824⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4801 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1030,Z5814,Z1030,Z1030⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z7584 u21 21) u85 85),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R u57 Z3118 57)⟩,⟨⟨Z499,(R (R Z4891 u8 8) u72 72),Z499,Z499⟩,⟨Z1236,(R (R Z6846 u34 34) u98 98),Z1236,Z1236⟩,⟨(R u44 Z2452 44),(R (R Z7755 u34 34) u98 98),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3294⟩,⟨⟨Z688,Z5174,Z688,Z688⟩,⟨Z1506,(R (R Z7102 u21 21) u85 85),Z1506,Z1506⟩,Z2662,Z3569⟩,⟨⟨Z822,Z5462,Z822,Z822⟩,⟨Z1642,(R (R Z7359 u34 34) u98 98),Z1642,Z1642⟩,Z2878,Z3873⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4821 u8 8) u72 72),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1109,Z5860,Z1109,Z1109⟩,⟨(R u37 Z2278 37),(R (R Z7610 u21 21) u85 85),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3192⟩,⟨⟨(R u91 Z555 91),Z5022,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1353,Z6926,Z1353,Z1353⟩,⟨(R u57 Z2490 57),Z7803,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3315⟩,⟨⟨Z709,Z5199,Z709,Z709⟩,⟨Z1531,Z7182,Z1531,Z1531⟩,(R Z2698 u100 100),Z3666⟩,⟨⟨Z911,Z5535,Z911,Z911⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7429,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2904,(R (R Z4035 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z4842 u8 8) u72 72),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1141,Z6759,Z1141,Z1141⟩,⟨(R (R Z2377 u102 102) u109 109),Z7661,(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,Z3219⟩,⟨⟨(R Z613 u108 108),Z5084,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u27 Z1396 27),(R (R Z6966 u21 21) u85 85),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2589,Z3390⟩,⟨⟨Z729,Z5322,Z729,Z729⟩,⟨(R u27 Z1560 27),(R (R Z7251 u34 34) u98 98),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R (R Z2802 u102 102) u117 117),Z3756⟩,⟨⟨Z935,Z5648,Z935,Z935⟩,⟨(R (R (R u37 Z1888 37) u38 38) u39 39),Z7476,(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R (R u37 Z1888 37) u38 38) u39 39)⟩,Z2946,(R (R Z4759 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4786 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1014,Z5748,Z1014,Z1014⟩,⟨(R u44 Z2130 44),(R (R Z7528 u34 34) u98 98),(R u44 Z2130 44),(R u44 Z2130 44)⟩,(R u44 Z3069 44)⟩,⟨⟨(R u65 Z450 65),(R (R Z4874 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1205,(R (R Z6814 u21 21) u85 85),Z1205,Z1205⟩,⟨Z2439,(R (R Z7736 u34 34) u98 98),Z2439,Z2439⟩,Z3276⟩,⟨⟨Z676,Z5129,Z676,Z676⟩,⟨Z1477,Z7029,Z1477,Z1477⟩,(R u36 Z2650 36),Z3495⟩,⟨⟨(R Z798 u8 8),Z5414,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1622,(R (R Z7333 u34 34) u98 98),Z1622,Z1622⟩,Z2864,Z3829⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4806 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1034,Z5822,Z1034,Z1034⟩,⟨(R u44 Z2226 44),(R (R (R (R Z7589 u21 21) u34 34) u85 85) u98 98),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R (R Z3155 u109 109) u117 117)⟩,⟨⟨Z507,(R (R Z4895 u8 8) u72 72),Z507,Z507⟩,⟨Z1245,Z6887,Z1245,Z1245⟩,⟨Z2469,(R (R Z7759 u34 34) u98 98),Z2469,Z2469⟩,Z3300⟩,⟨⟨Z694,Z5178,Z694,Z694⟩,⟨Z1510,(R (R Z7118 u34 34) u98 98),Z1510,Z1510⟩,(R u36 Z2666 36),Z3579⟩,⟨⟨(R Z829 u72 72),Z5480,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1648,Z7384,Z1648,Z1648⟩,Z2887,Z3879⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4825 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1113,Z5865,Z1113,Z1113⟩,⟨Z2341,(R (R Z7624 u21 21) u85 85),Z2341,Z2341⟩,Z3199⟩,⟨⟨Z576,Z5059,Z576,Z576⟩,⟨(R Z1357 u89 89),Z6935,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R (R Z2537 u97 97) u117 117),Z7810,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3351⟩,⟨⟨Z713,Z5221,Z713,Z713⟩,⟨Z1538,(R (R Z7192 u34 34) u98 98),Z1538,Z1538⟩,Z2764,Z3692⟩,⟨⟨Z922,Z5555,Z922,Z922⟩,⟨Z1811,Z7440,Z1811,Z1811⟩,Z2909,Z4659⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z4846 u8 8) u72 72),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R Z1145 u85 85),Z6779,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2382,Z7676,Z2382,Z2382⟩,(R Z3259 u123 123)⟩,⟨⟨(R Z617 u108 108),Z5090,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u27 Z1403 27),Z6976,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R Z2593 u98 98),Z3417⟩,⟨⟨Z739,Z5361,Z739,Z739⟩,⟨(R u27 Z1570 27),(R (R Z7255 u34 34) u98 98),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2808,Z3786⟩,⟨⟨(R u27 Z954 27),Z5675,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u103 (R u101 Z1988 101) 103),(R (R (R (R Z7491 u21 21) u34 34) u85 85) u98 98),(R u103 (R u101 Z1988 101) 103),(R u103 (R u101 Z1988 101) 103)⟩,(R u57 Z2950 57),(R (R Z4765 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20768 ok20768)
