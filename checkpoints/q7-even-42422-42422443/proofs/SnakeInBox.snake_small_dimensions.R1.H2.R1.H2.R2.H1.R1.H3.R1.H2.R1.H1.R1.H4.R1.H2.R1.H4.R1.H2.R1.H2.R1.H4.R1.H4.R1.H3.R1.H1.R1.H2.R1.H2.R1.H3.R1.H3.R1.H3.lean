import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s37014 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408169) (lf 8560027921910960783380) (lf 57349)) (node (lf 88255274414894044227608580) (lf 107214061568046) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4228243487) (lf 9150620974244193681436) (lf 4228243487) (lf 4228243487)) (node (lf 136355080077480) (lf 1112518861070893088) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 11342520453) (lf 3342687) (lf 972862188082102298) (lf 11342520453)) (node (lf 96218878664867) (lf 125357412614216) (lf 96218878664867) (lf 96218878664867)) (node (lf 12101532535098123534344) (lf 1035920280117641256) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 111830139851395718072385586) (lf 8191120055436793167880) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10268893331) (lf 1026904287253135384) (lf 8191246171619522560036) (lf 10268893331)) (node (lf 62126769446953) (lf 5829873772398985314328) (lf 62126769446953) (lf 62126769446953)) (node (lf 66526426865737) (lf 1135001672419770412) (lf 66526426865737) (lf 66526426865737)) (node (lf 9187586568371679461560) (lf 765699900402040844) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 52229017165851) (lf 1144001176099864606) (lf 127550328897604) (lf 52229017165851)) (node (lf 8120639541) (lf 6862945485923151052828) (lf 8120639541) (lf 8120639541)) (node (lf 57731139018789) (lf 126451354222664) (lf 57731139018789) (lf 57731139018789)) (node (lf 141304359002361) (lf 1071978764487606284) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1335435) (lf 3391797) (lf 1071938082557165588) (lf 1335435)) (node (lf 3154452519) (lf 1026927929504596020) (lf 3154452519) (lf 3154452519)) (node (lf 35737953509409) (lf 774706004842872862) (lf 35737953509409) (lf 35737953509409)) (node (lf 139104127639781) (lf 12013240388) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 11745353871) (lf 3457393) (lf 765699902146953248) (lf 11745353871)) (node (lf 59926672416805) (lf 116557561593940) (lf 59926672416805) (lf 59926672416805)) (node (lf 14430150867) (lf 1134999473396514856) (lf 14430150867) (lf 14430150867)) (node (lf 2007157) (lf 891787499184635912) (lf 2007157) (lf 2007157))) (node (node (lf 84628054252200188107210772) (lf 783712106397941788) (lf 93464662933546) (lf 84628054252200188107210772)) (node (lf 434227) (lf 6420241640352802766872) (lf 434227) (lf 434227)) (node (lf 136903762026649) (lf 9298194936729743179822) (lf 136903762026649) (lf 136903762026649)) (node (lf 2072701) (lf 999889283538255884) (lf 2072701) (lf 2072701))) (node (node (lf 8191210140627843104918) (lf 1026913083346157608) (lf 8781623065464292442182) (lf 8191210140627843104918)) (node (lf 16711622809) (lf 8486276978811053899804) (lf 16711622809) (lf 16711622809)) (node (lf 1099008066820260004) (lf 9298276022413756923988) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3449251) (lf 720654010268516366) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074084997) (lf 3375425) (lf 6493974574551758274586) (lf 11074084997)) (node (lf 26940786647049) (lf 1026922978950807610) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630403) (lf 9298194927933650157598) (lf 1630403) (lf 1630403)) (node (lf 13503584177088541540398) (lf 693629111150673928) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 14161240211) (lf 3391869) (lf 1153009474127560736) (lf 14161240211)) (node (lf 61026184060971) (lf 1135024766928781398) (lf 61026184060971) (lf 61026184060971)) (node (lf 119311307530389) (lf 7822257251347178405932) (lf 119311307530389) (lf 119311307530389)) (node (lf 16980549845) (lf 78069889089548) (lf 16980549845) (lf 16980549845))) (node (node (lf 7969714099905612644488) (lf 1035935127148740636) (lf 999895880608284720) (lf 7969714099905612644488)) (node (lf 12416622741) (lf 9297942723055982067736) (lf 12416622741) (lf 12416622741)) (node (lf 192422991355934) (lf 9298122885732774887482) (lf 192422991355934) (lf 192422991355934)) (node (lf 16980549869) (lf 972874282441244684) (lf 16980549869) (lf 16980549869))) (node (node (lf 10805829789) (lf 864785695783780396) (lf 8707908156658962727000) (lf 10805829789)) (node (lf 12953542813) (lf 810733699665920028) (lf 12953542813) (lf 12953542813)) (node (lf 9076843046387410583718) (lf 9372081032898448162936) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211535) (lf 999877188910612494) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11208351879) (lf 3490133) (lf 792718201376342042) (lf 11208351879)) (node (lf 101716168319113) (lf 1026927930309902400) (lf 101716168319113) (lf 101716168319113)) (node (lf 126458200121538) (lf 783718698971414568) (lf 126458200121538) (lf 126458200121538)) (node (lf 70926084186217) (lf 8191020976244990836744) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 99516339658901) (lf 756688309610414104) (lf 8781695102167609573408) (lf 99516339658901)) (node (lf 7010555477762724118670) (lf 1117019164512288870) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311441649815) (lf 1144008871808401452) (lf 119311441649815) (lf 119311441649815)) (node (lf 70926621024345) (lf 1071938082556772364) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 18143888236565) (lf 864777999202385950) (lf 8707908134668730171440) (lf 18143888236565)) (node (lf 1515671) (lf 963853890657894424) (lf 1515671) (lf 1515671)) (node (lf 1826977) (lf 1135012667536048192) (lf 1826977) (lf 1826977)) (node (lf 9445881521099734106334) (lf 108857825738764) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 2885984291) (lf 1144021519279570988) (lf 2885984291) (lf 2885984291)) (node (lf 16980025501) (lf 963856087936204828) (lf 16980025501) (lf 16980025501)) (node (lf 62129454227497) (lf 7986708492) (lf 62129454227497) (lf 62129454227497)) (node (lf 3195163) (lf 8191048004439824875540) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 286727) (lf 3162411) (lf 9445498659048394145812) (lf 286727)) (node (lf 125905692598437) (lf 1135014320159031342) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575599) (lf 1144000075715706908) (lf 12953575599) (lf 12953575599)) (node (lf 15906726059) (lf 135800692637732) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171595) (lf 3457381) (lf 1071941381092245530) (lf 1171595)) (node (lf 8633859947400709554314) (lf 136348770959432) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1925339) (lf 8486457129393218813992) (lf 1925339) (lf 1925339)) (node (lf 2007251) (lf 792708305771692040) (lf 2007251) (lf 2007251))) (node (node (lf 10671546515) (lf 107212585173016) (lf 1062939679261425700) (lf 10671546515)) (node (lf 11216124835161333661736) (lf 7822122132363240767512) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 12691760790363645214744) (lf 9372080991117006307372) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 8389615675) (lf 972865486348091404) (lf 8389615675) (lf 8389615675))) (node (node (lf 52228882915351) (lf 878297596123529256) (lf 1044957166320730180) (lf 52228882915351)) (node (lf 3825541145) (lf 8412471988117571960860) (lf 3825541145) (lf 3825541145)) (node (lf 107598382910851810972958756) (lf 138546787516488) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 141304358969537) (lf 1071986461069115404) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1597603) (lf 3522869) (lf 8781541973183208931348) (lf 1597603)) (node (lf 11745435815) (lf 107214464221236) (lf 11745435815) (lf 11745435815)) (node (lf 11806492703664705568800) (lf 7084333437505344225310) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 138554371817700) (lf 122053777408068) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1319055) (lf 3424627) (lf 8707628902695739670560) (lf 1319055)) (node (lf 11879686315) (lf 1135023663659057236) (lf 11879686315) (lf 11879686315)) (node (lf 14698569875) (lf 9372080988917983051816) (lf 14698569875) (lf 14698569875)) (node (lf 8121131061) (lf 8781541966586139164680) (lf 8121131061) (lf 8121131061))) (node (node (lf 84122774184073) (lf 837755301926486044) (lf 1153014971685699626) (lf 84122774184073)) (node (lf 1482931) (lf 774702703623634968) (lf 1482931) (lf 1482931)) (node (lf 16846151899) (lf 9372080992216517935150) (lf 16846151899) (lf 16846151899)) (node (lf 114852675792889672658419804) (lf 1153011673150554124) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1318945) (lf 107213658914856) (lf 1071965570348056646) (lf 1318945)) (node (lf 11585104751532957909034) (lf 9371720694350722990108) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 61029808136231) (lf 9372081014206750490710) (lf 61029808136231) (lf 61029808136231)) (node (lf 3383707) (lf 7969732108252646506510) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1006706695) (lf 3522881) (lf 720660608948895770) (lf 1006706695)) (node (lf 57728186064937) (lf 1116994971498381370) (lf 57728186064937) (lf 57728186064937)) (node (lf 6778593349) (lf 6420241649148895789096) (lf 6778593349) (lf 6778593349)) (node (lf 140203773452463) (lf 972852292208394248) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 29139004497941) (lf 3539325) (lf 8707755003485306273824) (lf 29139004497941)) (node (lf 91277957943850287122137102) (lf 1035953271707844708) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1098997070630109332) (lf 9297996777246626889772) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16443416757) (lf 693635708220506124) (lf 16443416757) (lf 16443416757))) (node (node (lf 7969822190145161560200) (lf 1116999920441557020) (lf 1153018270220582960) (lf 7969822190145161560200)) (node (lf 16443154597) (lf 810731503327019032) (lf 16443154597) (lf 16443154597)) (node (lf 17114587351) (lf 9372080998813587701818) (lf 17114587351) (lf 17114587351)) (node (lf 115457138711704186634747998) (lf 1062946276330831884) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 12953329823) (lf 954870334929666092) (lf 1071978764487606364) (lf 12953329823)) (node (lf 16980074677) (lf 8486340029205837201436) (lf 16980074677) (lf 16980074677)) (node (lf 62129454243941) (lf 98415820259340) (lf 62129454243941) (lf 62129454243941)) (node (lf 3326223) (lf 7969885230639977381902) (lf 3326223) (lf 3326223)))) (node (node (node (lf 7305658333200028598407) (lf 3473751) (lf 8560081968405024210970) (lf 7305658333200028598407)) (node (lf 128105521225897) (lf 107215269527616) (lf 128105521225897) (lf 128105521225897)) (node (lf 1035945575395639430) (lf 810740299420041256) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13577380161132323242088) (lf 8559982879317617229832) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 117110136316053) (lf 783709907374686232) (lf 8707628904894762926116) (lf 117110136316053)) (node (lf 8781505959783715618958) (lf 136348770959472) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9076798002144061571270) (lf 954857686519414828) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643491687329514818043960) (lf 765696601867108364) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 51129237069845) (lf 954849991749959710) (lf 108857825738820) (lf 51129237069845)) (node (lf 1466519) (lf 1143997876692451352) (lf 1466519) (lf 1466519)) (node (lf 2105505) (lf 9372081002112122585152) (lf 2105505) (lf 2105505)) (node (lf 9408965512754617893054) (lf 1071965570347876364) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11476983971) (lf 864786795295408174) (lf 11476983971) (lf 11476983971)) (node (lf 1135012671697354908) (lf 1116978477548503068) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 66528037642313) (lf 98415820701710) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326235) (lf 6051252713483388846100) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 1204357) (lf 3326251) (lf 8560081965106489327636) (lf 1204357)) (node (lf 125906229436549) (lf 864790093830291508) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819325087) (lf 6346436652957855711262) (lf 12819325087) (lf 12819325087)) (node (lf 15772442795) (lf 98418102403120) (lf 15772442795) (lf 15772442795))) (node (node (lf 1206988891270258692) (lf 3457383) (lf 6272631663363885400096) (lf 1206988891270258692)) (node (lf 1417261) (lf 139647305891912) (lf 1417261) (lf 1417261)) (node (lf 761925) (lf 9371900844932887904296) (lf 761925) (lf 761925)) (node (lf 2023635) (lf 891787497708224520) (lf 2023635) (lf 2023635))) (node (node (lf 14429642887) (lf 1135014318682636312) (lf 9445795905419894161444) (lf 14429642887)) (node (lf 106114751783081) (lf 7822131139562495524888) (lf 106114751783081) (lf 106114751783081)) (node (lf 14564384981) (lf 864786793483468846) (lf 14564384981) (lf 14564384981)) (node (lf 16980599003) (lf 1062937480237678604) (lf 16980599003) (lf 16980599003))) (node (node (lf 87421577519247) (lf 864783496760524840) (lf 1071984262045827140) (lf 87421577519247)) (node (lf 12416622761) (lf 9297915703657241051164) (lf 12416622761) (lf 12416622761)) (node (lf 134706081112293) (lf 1144052852273938504) (lf 134706081112293) (lf 134706081112293)) (node (lf 17249050817) (lf 666610814739972110) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2483101701) (lf 3473719) (lf 1044916484390486036) (lf 2483101701)) (node (lf 15503515811) (lf 1135014320561684532) (lf 15503515811) (lf 15503515811)) (node (lf 12953575585) (lf 864777997390446622) (lf 12953575585) (lf 12953575585)) (node (lf 138554371768492) (lf 130853897093188) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 1450121) (lf 3424633) (lf 8560081971703559094304) (lf 1450121)) (node (lf 15906218155) (lf 1026938372113596502) (lf 15906218155) (lf 15906218155)) (node (lf 64327672078421) (lf 783720900679024684) (lf 64327672078421) (lf 64327672078421)) (node (lf 7852564565) (lf 8560262102494514708488) (lf 7852564565) (lf 7852564565))) (node (node (lf 101715631349909) (lf 85771235688476) (lf 1044928579018391594) (lf 101715631349909)) (node (lf 1482805) (lf 8486276976612030644248) (lf 1482805) (lf 1482805)) (node (lf 1126021967331868826) (lf 1116991671688364084) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 14020088513050675347548) (lf 972870983906312204) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 35736342732825) (lf 1135014319756378152) (lf 8707908146763358076998) (lf 35736342732825)) (node (lf 16845889723) (lf 7822203199355556839452) (lf 16845889723) (lf 16845889723)) (node (lf 128108608643271) (lf 1117019159479058534) (lf 128108608643271) (lf 128108608643271)) (node (lf 3260681) (lf 8707628892800135020558) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1543626759) (lf 3162439) (lf 738675005847797786) (lf 1543626759)) (node (lf 89464347790445215167578120) (lf 1144021520219095098) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1630279) (lf 774711499716657192) (lf 1630279) (lf 1630279)) (node (lf 139654017630382) (lf 1152996279987568648) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 83417800140907063963435012) (lf 3441023) (lf 8707836068278599090208) (lf 83417800140907063963435012)) (node (lf 131403519221927) (lf 1117018065000661092) (lf 131403519221927) (lf 131403519221927)) (node (lf 52232775721031) (lf 864785693971841068) (lf 52232775721031) (lf 52232775721031)) (node (lf 974951) (lf 792714901499052044) (lf 974951) (lf 974951))) (node (node (lf 1270046982769180699) (lf 1144021518205829148) (lf 972874282710007856) (lf 1270046982769180699)) (node (lf 466983) (lf 9298023787849274884120) (lf 466983) (lf 466983)) (node (lf 122610245099679) (lf 1135012667535720512) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304358985967) (lf 118753161936908) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 106113677893785) (lf 1035935128222482476) (lf 8781713156148537688168) (lf 106113677893785)) (node (lf 12953493677) (lf 9371783744745506291740) (lf 12953493677) (lf 12953493677)) (node (lf 66528037642343) (lf 12013043724) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277077) (lf 8781623034677966864398) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9740205143286557491204) (lf 3277145) (lf 999883785980379162) (lf 9740205143286557491204)) (node (lf 8560081976655523119240) (lf 1135014321366990912) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57730333745223) (lf 7822284270745919422504) (lf 57730333745223) (lf 57730333745223)) (node (lf 13577380161132323209264) (lf 8560009900915381501960) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 7822230220957885309074) (lf 864774700667502616) (lf 891802890871013412) (lf 7822230220957885309074)) (node (lf 35737416622125) (lf 139647305891952) (lf 35737416622125) (lf 35737416622125)) (node (lf 9076798001593970114710) (lf 963864885774172204) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641238745) (lf 972862187813158924) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 51129505521677) (lf 1026907585788018718) (lf 1071965570347876420) (lf 51129505521677)) (node (lf 1368215) (lf 6346391615862070296604) (lf 1368215) (lf 1368215)) (node (lf 15504023779) (lf 1135023662652096584) (lf 15504023779) (lf 15504023779)) (node (lf 70927023841345) (lf 1071975465952673804) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1351717) (lf 954858787842981934) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 954848890426392604) (lf 1564735) (lf 1564735)) (node (lf 136904835916005) (lf 98416223354900) (lf 136904835916005) (lf 136904835916005)) (node (lf 3211553) (lf 7969714097152671875092) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1204359) (lf 3211569) (lf 81370035027988) (lf 1204359)) (node (lf 8412526037914533249156) (lf 954862086377865268) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325151) (lf 756691606333358110) (lf 17114325151) (lf 17114325151)) (node (lf 62129722662957) (lf 108863664209988) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 148437157003279) (lf 3342703) (lf 738678305993293856) (lf 148437157003279)) (node (lf 24741897609229) (lf 1026937272601968724) (lf 24741897609229) (lf 24741897609229)) (node (lf 761869) (lf 1035920280788975656) (lf 761869) (lf 761869)) (node (lf 1859795) (lf 1062924286098440200) (lf 1859795) (lf 1859795))) (node (node (lf 48930482233365) (lf 756690508633669660) (lf 792726999079977002) (lf 48930482233365)) (node (lf 11879686313) (lf 8486258962213521129496) (lf 11879686313) (lf 11879686313)) (node (lf 14564384921) (lf 95665028399150) (lf 14564384921) (lf 14564384921)) (node (lf 17114816699) (lf 792723697592205324) (lf 17114816699) (lf 17114816699))) (node (node (lf 122606218043535) (lf 954855489308098600) (lf 972886377337913414) (lf 122606218043535)) (node (lf 12953526425) (lf 774704902646890524) (lf 12953526425) (lf 12953526425)) (node (lf 1099008067021611234) (lf 9298194957620464107604) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3195139) (lf 6493947546356924235790) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483200005) (lf 3391803) (lf 8560289130689348747284) (lf 2483200005)) (node (lf 8486285992611741450374) (lf 878307492936286266) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953460897) (lf 1116979577060130846) (lf 12953460897) (lf 12953460897)) (node (lf 69826572574767) (lf 135804182298712) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1812111379) (lf 3539321) (lf 999887084515262496) (lf 1812111379)) (node (lf 15906218149) (lf 117660831318102) (lf 15906218149) (lf 15906218149)) (node (lf 51132995510293) (lf 7084360466799689891884) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712114405) (lf 1044909887320719368) (lf 16712114405) (lf 16712114405))) (node (node (lf 119309428007061) (lf 963856091493089308) (lf 9445795908718429044778) (lf 119309428007061)) (node (lf 11363716797751741530132) (lf 783709902878392344) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1826911) (lf 1144016568389795898) (lf 1826911) (lf 1826911)) (node (lf 16980599021) (lf 1062942977795899404) (lf 16980599021) (lf 16980599021))) (node (node (lf 1297071879269629976) (lf 878297596391964716) (lf 1071975465952706648) (lf 1297071879269629976)) (node (lf 105015911211163) (lf 9150368772665060474908) (lf 105015911211163) (lf 105015911211163)) (node (lf 131407143526599) (lf 9372081023002843512934) (lf 131407143526599) (lf 131407143526599)) (node (lf 3244301) (lf 8191147080333092323342) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134560903) (lf 3342663) (lf 7969759136447480545306) (lf 10134560903)) (node (lf 97318121824393) (lf 954870336271843392) (lf 97318121824393) (lf 97318121824393)) (node (lf 1468220762355195910) (lf 9150359772062875484200) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 62129856946225) (lf 5903624711100845686792) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 86321931657363) (lf 702645114081869848) (lf 1044923081460252704) (lf 86321931657363)) (node (lf 131404458746027) (lf 1144039662764933220) (lf 131404458746027) (lf 131404458746027)) (node (lf 122610110882003) (lf 963864884029227052) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023655) (lf 81370034634764) (lf 2023655) (lf 2023655))) (node (node (lf 8043618172539944263818) (lf 783713205909569566) (lf 999895880608481328) (lf 8043618172539944263818)) (node (lf 93696104730989123072213014) (lf 1116976278525247512) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1827033) (lf 9371900858127027437632) (lf 1827033) (lf 1827033)) (node (lf 141304358887615) (lf 129749620391948) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12953329817) (lf 1116999921515298860) (lf 12953329817) (lf 12953329817)) (node (lf 16980123821) (lf 8412580074508629049372) (lf 16980123821) (lf 16980123821)) (node (lf 66527500754985) (lf 118759269007372) (lf 66527500754985) (lf 66527500754985)) (node (lf 3473689) (lf 6493947549655459119124) (lf 3473689) (lf 3473689)))) (node (node (node (lf 10268778631) (lf 3162463) (lf 891797394789285914) (lf 10268778631)) (node (lf 32438747504683) (lf 116561319460936) (lf 32438747504683) (lf 32438747504683)) (node (lf 48933166948361) (lf 9298023796645367906344) (lf 48933166948361) (lf 48933166948361)) (node (lf 958547) (lf 738665111853760520) (lf 958547) (lf 958547))) (node (node (lf 1237015) (lf 954846693215076376) (lf 1044925280483311652) (lf 1237015)) (node (lf 62126769446959) (lf 1144050654123114616) (lf 62126769446959) (lf 62126769446959)) (node (lf 48934106603545) (lf 9371972904725949218860) (lf 48934106603545) (lf 48934106603545)) (node (lf 136904835801273) (lf 1062934181702746124) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10805813397) (lf 1116979578335592478) (lf 1044953867785797700) (lf 10805813397)) (node (lf 1515577) (lf 9150296715071022415900) (lf 1515577) (lf 1515577)) (node (lf 8634112179769926238370) (lf 1035953265466703944) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70926889590897) (lf 129749620588556) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 55528894341157) (lf 1026927929101942830) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523358271) (lf 1026906484464451612) (lf 8523358271) (lf 8523358271)) (node (lf 136355080093924) (lf 1112485875721568288) (lf 136355080093924) (lf 136355080093924)) (node (lf 3178789) (lf 8707583860102396117012) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 155653) (lf 3424553) (lf 765693305077186580) (lf 155653)) (node (lf 99517145063587) (lf 1116988374428614702) (lf 99517145063587) (lf 99517145063587)) (node (lf 8523341871) (lf 9298194926834138529820) (lf 8523341871) (lf 8523341871)) (node (lf 16040960235) (lf 98417297096740) (lf 16040960235) (lf 16040960235))) (node (node (lf 92919001325701) (lf 3514795) (lf 999883785980575770) (lf 92919001325701)) (node (lf 102816082665643) (lf 126456924258376) (lf 102816082665643) (lf 102816082665643)) (node (lf 12101532535098123517960) (lf 92366493515816) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 2023669) (lf 8560054936911655288840) (lf 2023669) (lf 2023669))) (node (node (lf 10671562903) (lf 1026927927625547800) (lf 8707836070477622345764) (lf 10671562903)) (node (lf 11215908654132681343016) (lf 6346382606463792283672) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 48933972287513) (lf 1144008871808729132) (lf 48933972287513) (lf 48933972287513)) (node (lf 9445854497302006923448) (lf 792721498568917004) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 34636831121423) (lf 774711504212951080) (lf 129749620588612) (lf 34636831121423)) (node (lf 4362543145) (lf 7084306414808068325404) (lf 4362543145) (lf 4362543145)) (node (lf 59930162274341) (lf 1117019159478976584) (lf 59930162274341) (lf 59930162274341)) (node (lf 17249067261) (lf 1062977062656868364) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1597579) (lf 3424565) (lf 1153002877057794068) (lf 1597579)) (node (lf 6912548903) (lf 1035926879670681652) (lf 6912548903) (lf 6912548903)) (node (lf 70922862469153) (lf 9150359766565317345310) (lf 70922862469153) (lf 70922862469153)) (node (lf 130307900350637) (lf 16576643140) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 783713206178758790) (lf 3482023) (lf 7969759139746015428640) (lf 783713206178758790)) (node (lf 59926672416781) (lf 116561319690324) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698586323) (lf 1144006672785473576) (lf 14698586323) (lf 14698586323)) (node (lf 8389599349) (lf 8191246156226359771144) (lf 8389599349) (lf 8389599349))) (node (node (lf 84628054252196339615170568) (lf 878297595318222876) (lf 1044928579018194986) (lf 84628054252196339615170568)) (node (lf 483379) (lf 6641602569237720039448) (lf 483379) (lf 483379)) (node (lf 16711884953) (lf 1116988373153480750) (lf 16711884953) (lf 16711884953)) (node (lf 68727732019293) (lf 1044925280483049484) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 8191210140627843104910) (lf 1026927928699289640) (lf 9445705852119044259910) (lf 8191210140627843104910)) (node (lf 9150449853405299277976) (lf 774704905331245084) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1099008067021611172) (lf 9372062998708729348180) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3482023) (lf 7969714093854136991758) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074183301) (lf 3408193) (lf 720660607338283034) (lf 11074183301)) (node (lf 57727649128485) (lf 1026927929907249210) (lf 57727649128485) (lf 57727649128485)) (node (lf 1728707) (lf 1116979577060458526) (lf 1728707) (lf 1728707)) (node (lf 140203773485287) (lf 792708304429219848) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 7748434236364146507923) (lf 3416479) (lf 7969885240535582031904) (lf 7748434236364146507923)) (node (lf 61026184060943) (lf 1144031962425442390) (lf 61026184060943) (lf 61026184060943)) (node (lf 134704738771093) (lf 7896044227642150830124) (lf 134704738771093) (lf 134704738771093)) (node (lf 16980549813) (lf 972855590743293964) (lf 16980549813) (lf 16980549813))) (node (node (lf 7969822190145161576596) (lf 85771236016156) (lf 1044931877553078320) (lf 7969822190145161576596)) (node (lf 101716973625493) (lf 9371729699350954491928) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967070935) (lf 9298194943326812946490) (lf 14967070935) (lf 14967070935)) (node (lf 1153060609606975724) (lf 96763197653004) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10805829785) (lf 878307491996762156) (lf 8781695132953935151192) (lf 10805829785)) (node (lf 16980123835) (lf 810733702350274588) (lf 16980123835) (lf 16980123835)) (node (lf 9076870068535266164902) (lf 98415417589768) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244303) (lf 1044913185855406094) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13355835527) (lf 3539285) (lf 7969786158045244817434) (lf 13355835527)) (node (lf 128105521160357) (lf 1035933476740448320) (lf 128105521160357) (lf 128105521160357)) (node (lf 117661100425350) (lf 7822203205952626606120) (lf 117661100425350) (lf 117661100425350)) (node (lf 62129722695729) (lf 8559955857719852957704) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 117108525703317) (lf 878294296514854936) (lf 6494019616045590200356) (lf 117108525703317)) (node (lf 8781505959783715651750) (lf 1135033563021803622) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122609976631495) (lf 7896161321232462676012) (lf 122609976631495) (lf 122609976631495)) (node (lf 113643749955258445950943320) (lf 1153002877057400844) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 18143888236557) (lf 878307491057238046) (lf 8781695110963702595632) (lf 18143888236557)) (node (lf 2023609) (lf 1026904285441196056) (lf 2023609) (lf 2023609)) (node (lf 17248805025) (lf 1144019866925006912) (lf 17248805025) (lf 17248805025)) (node (lf 9445881521099734106302) (lf 999907975236206604) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 11208532131) (lf 810743599766863918) (lf 11208532131) (lf 11208532131)) (node (lf 16979959965) (lf 1026906483658915868) (lf 16979959965) (lf 16979959965)) (node (lf 66527500738633) (lf 16576643084) (lf 66527500738633) (lf 66527500738633)) (node (lf 3244315) (lf 8559982885914686996500) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1161947396767268868) (lf 3195179) (lf 792714902841458708) (lf 1161947396767268868)) (node (lf 125906229469349) (lf 1144009972192886830) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575583) (lf 9298275991627431346204) (lf 12953575583) (lf 12953575583)) (node (lf 16040943843) (lf 98417699749930) (lf 16040943843) (lf 16040943843))) (node (node (lf 1269899) (lf 3359079) (lf 8781650062872800903194) (lf 1269899)) (node (lf 8633913991695816810634) (lf 136352529055816) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1794187) (lf 954855487496159272) (lf 1794187) (lf 1794187)) (node (lf 2007219) (lf 7305703361494888349704) (lf 2007219) (lf 2007219))) (node (node (lf 14429642899) (lf 1116976279800709144) (lf 1071946878650384420) (lf 14429642899)) (node (lf 97318524526761) (lf 702645112269930520) (lf 97318524526761) (lf 97318524526761)) (node (lf 12691900403601495457816) (lf 9297996778346138517550) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 8523833403) (lf 87967104499724) (lf 8523833403) (lf 8523833403))) (node (node (lf 52228882915343) (lf 810740301231980584) (lf 1062971565098647620) (lf 52228882915343)) (node (lf 8120639529) (lf 8486258964412544385052) (lf 8120639529) (lf 8120639529)) (node (lf 107598678076773038304034852) (lf 139646433361992) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 17249067201) (lf 1153051255569743884) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 7158066364012550996100) (lf 3359031) (lf 972858889547218964) (lf 7158066364012550996100)) (node (lf 11342766215) (lf 1116991672963498036) (lf 11342766215) (lf 11342766215)) (node (lf 11806492703664705503264) (lf 783713204097630238) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 130307833233580) (lf 127555362160708) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1450127) (lf 3252619) (lf 792721499911225376) (lf 1450127)) (node (lf 130304007577771) (lf 1135023667417153620) (lf 130304007577771) (lf 130304007577771)) (node (lf 8043744303020015894674) (lf 7084333445201925619756) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389566565) (lf 9445624753240890982408) (lf 8389566565) (lf 8389566565))) (node (node (lf 119307280507029) (lf 878304192388087836) (lf 891806190882308138) (lf 119307280507029)) (node (lf 1532083) (lf 7822194189957278826520) (lf 1532083) (lf 1532083)) (node (lf 14967070875) (lf 7822284277342989189172) (lf 14967070875) (lf 14967070875)) (node (lf 14020102025499227619436) (lf 792726996127137804) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 18144022470681) (lf 1116985075893731368) (lf 8560289158177139441734) (lf 18144022470681)) (node (lf 11585104751532957909018) (lf 6862972507520915324956) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 108203214782563847118798886) (lf 1035953266137808996) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178761) (lf 8707601871202370748430) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1543577607) (lf 3547567) (lf 8560009910810986151962) (lf 1543577607)) (node (lf 57727649128457) (lf 1116999922454822970) (lf 57727649128457) (lf 57727649128457)) (node (lf 55531042054213) (lf 6641602578033813061672) (lf 55531042054213) (lf 55531042054213)) (node (lf 139654017663206) (lf 74772964802568) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 46731190542357) (lf 3359103) (lf 972865486616985632) (lf 46731190542357)) (node (lf 97318524510375) (lf 125353654616164) (lf 97318524510375) (lf 97318524510375)) (node (lf 134154714497172) (lf 9371783753541599313964) (lf 134154714497172) (lf 134154714497172)) (node (lf 9298276040562678857908) (lf 720657306387382284) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1269787) (lf 1134992877333479452) (lf 7969885249331675054128) (lf 1269787)) (node (lf 16443154581) (lf 864774696171208728) (lf 16443154581) (lf 16443154581)) (node (lf 14967038111) (lf 954868679756546112) (lf 14967038111) (lf 14967038111)) (node (lf 115457138711704186634747966) (lf 1071953475719790604) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1319071) (lf 963877534184423468) (lf 1062977062656868444) (lf 1319071)) (node (lf 12550774941) (lf 837755300114546716) (lf 12550774941) (lf 12550774941)) (node (lf 66527500755045) (lf 98416222961676) (lf 66527500755045) (lf 66527500755045)) (node (lf 3178773) (lf 8560181040999756775438) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1122313) (lf 3490135) (lf 8781442897289941483546) (lf 1122313)) (node (lf 128105521160329) (lf 1116998270033264704) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933166964805) (lf 7822257249148155150376) (lf 48933166964805) (lf 48933166964805)) (node (lf 111225898279995991999184944) (lf 9445426594857286320136) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 117110136348821) (lf 810731505138958360) (lf 9445498667844487168036) (lf 117110136348821)) (node (lf 8781505959233624260750) (lf 136352529055856) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798002144061571222) (lf 9150539918246993887276) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643749955258445145505848) (lf 792718200033984524) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 51129237069837) (lf 954870333990141982) (lf 999907975236206660) (lf 51129237069837)) (node (lf 1564839) (lf 9298275989428408090648) (lf 1564839) (lf 1564839)) (node (lf 140752388292768) (lf 1035944469373550664) (lf 140752388292768) (lf 140752388292768)) (node (lf 2105473) (lf 118753430536204) (lf 2105473) (lf 2105473))) (node (node (lf 15235080355) (lf 878307492130979886) (lf 15235080355) (lf 15235080355)) (node (lf 1135012671697289372) (lf 1134992876326420508) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 66528037642281) (lf 135799216046094) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440927) (lf 6272613642368306118676) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335429) (lf 3359023) (lf 8781442893991406600212) (lf 1335429)) (node (lf 6641602578041397330052) (lf 878307492533633076) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325179) (lf 6420223629252828135454) (lf 17114325179) (lf 17114325179)) (node (lf 16846250155) (lf 135801497747504) (lf 16846250155) (lf 16846250155))) (node (node (lf 1171471) (lf 3539303) (lf 738678304382681120) (lf 1171471)) (node (lf 26941055131685) (lf 139651063988296) (lf 26941055131685) (lf 26941055131685)) (node (lf 892997) (lf 8486529186987256873000) (lf 892997) (lf 892997)) (node (lf 2056419) (lf 74772965261320) (lf 2056419) (lf 2056419))) (node (node (lf 7895918115861830975622) (lf 1143997877564981272) (lf 792726997469364266) (lf 7895918115861830975622)) (node (lf 11879702697) (lf 7895918115857467949080) (lf 11879702697) (lf 11879702697)) (node (lf 136903762043093) (lf 9150449847353957941294) (lf 136903762043093) (lf 136903762043093)) (node (lf 16980598971) (lf 1071944679626637324) (lf 16980598971) (lf 16980598971))) (node (node (lf 105014032031887) (lf 878307491728326696) (lf 1153049056546455620) (lf 105014032031887)) (node (lf 12416622745) (lf 9371702679952213475356) (lf 12416622745) (lf 12416622745)) (node (lf 130307766132901) (lf 963886876006727764) (lf 130307766132901) (lf 130307766132901)) (node (lf 17249018049) (lf 7969660050658608447502) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4630585349) (lf 3506487) (lf 1062930883168403476) (lf 4630585349)) (node (lf 11745419399) (lf 1144013270727770164) (lf 11745419399) (lf 11745419399)) (node (lf 17248559295) (lf 954849988058873886) (lf 17248559295) (lf 17248559295)) (node (lf 1957999) (lf 135805658841156) (lf 1957999) (lf 1957999))) (node (node (lf 1450145) (lf 3449251) (lf 891800691847757856) (lf 1450145)) (node (lf 11879686309) (lf 1026938375871692886) (lf 11879686309) (lf 11879686309)) (node (lf 51133264076821) (lf 9150368781461153497132) (lf 51133264076821) (lf 51133264076821)) (node (lf 7852564533) (lf 8707836055084459556872) (lf 7852564533) (lf 7852564533))) (node (node (lf 119307817394325) (lf 107212853280796) (lf 1062942977796309034) (lf 119307817394325)) (node (lf 64324987297813) (lf 774702706307989528) (lf 64324987297813) (lf 64324987297813)) (node (lf 8389369941) (lf 864793390553235514) (lf 8389369941) (lf 8389369941)) (node (lf 14020102025498824900700) (lf 93464662720524) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 10625612834976808796184) (lf 1144006673658003496) (lf 8781713137456840015942) (lf 10625612834976808796184)) (node (lf 12550758555) (lf 7895990175650529263644) (lf 12550758555) (lf 12550758555)) (node (lf 131407277777095) (lf 1135033558256975974) (lf 131407277777095) (lf 131407277777095)) (node (lf 3293449) (lf 792711604306575374) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617368583) (lf 3227975) (lf 8707601877799440515098) (lf 2617368583)) (node (lf 89464347826474012186542088) (lf 105562444988480) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 56630687899719) (lf 7822194198753371848744) (lf 56630687899719) (lf 56630687899719)) (node (lf 1144045712696983726) (lf 5460875831733246869512) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 83418980732527781374738436) (lf 3473791) (lf 8781623044573571514400) (lf 83418980732527781374738436)) (node (lf 131404458762415) (lf 1135032459752079460) (lf 131404458762415) (lf 131404458762415)) (node (lf 103367511432038939215151174) (lf 9150449846254446313516) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974935) (lf 81368424022028) (lf 974935) (lf 974935))) (node (node (lf 102815008792731) (lf 756691608145297438) (lf 8560262124484747264048) (lf 102815008792731)) (node (lf 466967) (lf 9371810764144247308312) (lf 466967) (lf 466967)) (node (lf 140202699612319) (lf 1144019866924679232) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304358985951) (lf 6174572556) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 10805813401) (lf 94567329038380) (lf 9445804952201567518828) (lf 10805813401)) (node (lf 12953493661) (lf 864776895194464284) (lf 12953493661) (lf 12953493661)) (node (lf 62129454243913) (lf 16576446476) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375385) (lf 9445705821332718682126) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9740205152082650513412) (lf 3178845) (lf 1044919782925172762) (lf 9740205152082650513412)) (node (lf 8560118009301034123400) (lf 1144019867797536832) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 48933166964745) (lf 8412580081105698816040) (lf 48933166964745) (lf 48933166964745)) (node (lf 13577380161132188991536) (lf 8707583853505326350344) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 7822230218758660702340) (lf 878307490654584856) (lf 972867685371641892) (lf 7822230218758660702340)) (node (lf 62125695688749) (lf 139651063988336) (lf 62125695688749) (lf 62125695688749)) (node (lf 1777753) (lf 9150548925446248644652) (lf 1777753) (lf 1777753)) (node (lf 136905641107641) (lf 84668569567244) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 51129237020685) (lf 1026927928028200990) (lf 1153030364848504900) (lf 51129237020685)) (node (lf 2023591) (lf 6420178592157042720796) (lf 2023591) (lf 2023591)) (node (lf 15369789603) (lf 1144030862041055304) (lf 15369789603) (lf 15369789603)) (node (lf 70927023808625) (lf 1153040260453302284) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 29140078370853) (lf 954870335063883822) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592315) (lf 9150539909450900865052) (lf 4362592315) (lf 4362592315)) (node (lf 128108608659625) (lf 1112485875318915098) (lf 128108608659625) (lf 128108608659625)) (node (lf 3244321) (lf 720657310414012436) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1335431) (lf 3244337) (lf 999880487445495828) (lf 1335431)) (node (lf 8412526040113556504708) (lf 954870335466537012) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9371810785588751483038) (lf 6641602572536254922782) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 68727060930605) (lf 135802974158916) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1215997190170861574) (lf 3375473) (lf 8560027928508030550048) (lf 1215997190170861574)) (node (lf 59926403964965) (lf 1026937276360065108) (lf 59926403964965) (lf 59926403964965)) (node (lf 892941) (lf 9150620980841263448104) (lf 892941) (lf 892941)) (node (lf 1859763) (lf 1071931485487398920) (lf 1859763) (lf 1859763))) (node (node (lf 48929945329673) (lf 878294296783290396) (lf 8191147095726255112234) (lf 48929945329673)) (node (lf 12953460909) (lf 756688307798474776) (lf 12953460909) (lf 12953460909)) (node (lf 136903762043033) (lf 1144009971320029230) (lf 136903762043033) (lf 136903762043033)) (node (lf 16846250171) (lf 90164517175308) (lf 16846250171) (lf 16846250171))) (node (node (lf 122608365592719) (lf 954870334661230632) (lf 8191327255104513048646) (lf 122608365592719)) (node (lf 16711688377) (lf 7822194192156302082076) (lf 16711688377) (lf 16711688377)) (node (lf 9003074085041039229092) (lf 1117009263874408532) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3219847) (lf 693632412504244238) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 3440955) (lf 8781650059574266019860) (lf 4630683653)) (node (lf 1384489) (lf 107214866546746) (lf 1384489) (lf 1384489)) (node (lf 17248559281) (lf 1144001175227007006) (lf 17248559281) (lf 17248559281)) (node (lf 69826438291503) (lf 135805256138844) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10134659219) (lf 3187075) (lf 1044923081460056096) (lf 10134659219)) (node (lf 1062946280693907620) (lf 1117010364661170262) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 102762974726248130400632900) (lf 7822230229749414133804) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712114389) (lf 8781713103371979554824) (lf 16712114389) (lf 16712114389))) (node (node (lf 119307817394313) (lf 1026906486276390940) (lf 891809487940780080) (lf 119307817394313)) (node (lf 93091568007182266614972436) (lf 7822203197156533583896) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 69825364418591) (lf 954865383100809274) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224719085) (lf 1153014971685486604) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1297071879269613592) (lf 810742500255236140) (lf 8560289168072744091736) (lf 1297071879269613592)) (node (lf 9224227823600260169882) (lf 9297942725255005323292) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 131407143297191) (lf 1135043453861691504) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260685) (lf 8707655914397899292686) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11208302727) (lf 3490121) (lf 765696605222682650) (lf 11208302727)) (node (lf 128104984289447) (lf 963875882702389312) (lf 128104984289447) (lf 128104984289447)) (node (lf 1468229558448218118) (lf 9297933724652820332584) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 70926084202601) (lf 6051198663690790535176) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 99516071190675) (lf 878287699444989976) (lf 1062937480238170144) (lf 99516071190675)) (node (lf 131403384971407) (lf 126453166243942) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311441748167) (lf 94565516771372) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023639) (lf 999880487445102604) (lf 2023639) (lf 2023639))) (node (node (lf 8043618171440365453450) (lf 810734803673841694) (lf 1044931877553274928) (lf 8043618171440365453450)) (node (lf 1515699) (lf 1134990677303164952) (lf 1515699) (lf 1515699)) (node (lf 17248805081) (lf 963875880890449984) (lf 17248805081) (lf 17248805081)) (node (lf 140204578824415) (lf 130849266237452) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1319065) (lf 1135001673426501676) (lf 1319065) (lf 1319065)) (node (lf 16980123805) (lf 864776897878818844) (lf 16980123805) (lf 16980123805)) (node (lf 57731273269289) (lf 118755242475532) (lf 57731273269289) (lf 57731273269289)) (node (lf 3490073) (lf 693635711039127572) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11342520455) (lf 3244383) (lf 8560181047596826542106) (lf 11342520455)) (node (lf 1342097980676988962) (lf 117657073008712) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 57729259970569) (lf 9371810772940340330536) (lf 57729259970569) (lf 57729259970569)) (node (lf 974947) (lf 8560027915313891016712) (lf 974947) (lf 974947))) (node (node (lf 2080579607) (lf 954870333587488792) (lf 1062939679261229092) (lf 2080579607)) (node (lf 35737416605737) (lf 1144050657881211000) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526426882121) (lf 9150620983040286703660) (lf 66526426882121) (lf 66526426882121)) (node (lf 9445854497302812360920) (lf 1071941381091704844) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 87971467575444) (lf 1116999920575774750) (lf 1062968266563715140) (lf 87971467575444)) (node (lf 4362543157) (lf 9297870667660967264284) (lf 4362543157) (lf 4362543157)) (node (lf 1876069) (lf 125351842578504) (lf 1876069) (lf 1876069)) (node (lf 70926889590849) (lf 130849266434060) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 88255274414894044227608610) (lf 1035923581135798318) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4228341807) (lf 9150611967044938924060) (lf 4228341807) (lf 4228341807)) (node (lf 1117020816129425576) (lf 98417028661280) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3195173) (lf 8781370836397368541204) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 286725) (lf 3457321) (lf 765693306687799316) (lf 286725)) (node (lf 125906229436579) (lf 1116999921649516590) (lf 125906229436579) (lf 125906229436579)) (node (lf 8523341855) (lf 1116978477548830748) (lf 8523341855) (lf 8523341855)) (node (lf 15906726115) (lf 135800692441124) (lf 15906726115) (lf 15906726115))) (node (node (lf 11342651529) (lf 3375461) (lf 1044919782925369370) (lf 11342651529)) (node (lf 129205167055019) (lf 9329049672) (lf 129205167055019) (lf 129205167055019)) (node (lf 1794243) (lf 1116985074618269736) (lf 1794243) (lf 1794243)) (node (lf 2056437) (lf 8707628889501600137224) (lf 2056437) (lf 2056437))) (node (node (lf 10268893319) (lf 1035911486507892760) (lf 999889283538714660) (lf 10268893319)) (node (lf 11216124826914795126824) (lf 7084252369413516525592) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 66526426865689) (lf 9298276000423524368428) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056315) (lf 87965493886988) (lf 2056315) (lf 2056315))) (node (node (lf 52229017165839) (lf 878296496611885096) (lf 130849266434116) (lf 52229017165839)) (node (lf 4362543129) (lf 756690504137375772) (lf 4362543129) (lf 4362543129)) (node (lf 107598678076773038304280644) (lf 1144040757645852744) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 141304359002305) (lf 1071984262045827084) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1335443) (lf 3473717) (lf 7969885233938512265236) (lf 1335443)) (node (lf 6912598055) (lf 1035935128759353396) (lf 6912598055) (lf 6912598055)) (node (lf 11806208975238511067168) (lf 9297933719155262193694) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 139104127639725) (lf 122052099473459) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11879440521) (lf 3539313) (lf 765699903757565984) (lf 11879440521)) (node (lf 59926403915789) (lf 1117009265149542484) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698602707) (lf 9298275998224501112872) (lf 14698602707) (lf 14698602707)) (node (lf 8121131109) (lf 8560181037701221892104) (lf 8121131109) (lf 8121131109))) (node (node (lf 84628054252200188107210760) (lf 810733704162213916) (lf 1062942977796112426) (lf 84628054252200188107210760)) (node (lf 417827) (lf 6862963498122637312024) (lf 417827) (lf 417827)) (node (lf 1117012018962530456) (lf 1135002771931398190) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 70926889558109) (lf 1062939679260966924) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 8191210140627843072142) (lf 1035935127954047016) (lf 1044943972181180486) (lf 8191210140627843072142)) (node (lf 1531963) (lf 9150359765465805717532) (lf 1531963) (lf 1531963)) (node (lf 1892455) (lf 9372081013107238862932) (lf 1892455) (lf 1892455)) (node (lf 3514795) (lf 9445453619753585475598) (lf 3514795) (lf 3514795)))) (node (node (node (lf 90169886703749) (lf 3440961) (lf 7305631313796454940698) (lf 90169886703749)) (node (lf 57727112224777) (lf 102263910432826) (lf 57727112224777) (lf 57727112224777)) (node (lf 1859779) (lf 1134993975838375966) (lf 1859779) (lf 1859779)) (node (lf 131407411994799) (lf 74771354189832) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1220629) (lf 3441021) (lf 891800693324169248) (lf 1220629)) (node (lf 61026049810447) (lf 1144031966183538774) (lf 61026049810447) (lf 61026049810447)) (node (lf 134154915848402) (lf 837764096207568940) (lf 134154915848402) (lf 134154915848402)) (node (lf 16443547861) (lf 78071499702284) (lf 16443547861) (lf 16443547861))) (node (node (lf 7969822186296669536392) (lf 107212853608476) (lf 1062946276330995760) (lf 7969822186296669536392)) (node (lf 134702591025317) (lf 7084360455804573614104) (lf 134702591025317) (lf 134702591025317)) (node (lf 17114587355) (lf 1135009369001164858) (lf 17114587355) (lf 17114587355)) (node (lf 2089087) (lf 999895880608120844) (lf 2089087) (lf 2089087))) (node (node (lf 106113677910169) (lf 94567328710700) (lf 8781713147352444665944) (lf 106113677910169)) (node (lf 12550840493) (lf 837755297430192156) (lf 12550840493) (lf 12550840493)) (node (lf 9076870067985174806694) (lf 98415418048520) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260687) (lf 1071934784022282254) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13355901063) (lf 3359063) (lf 792718202986954778) (lf 13355901063)) (node (lf 128104447385737) (lf 1035935129564659776) (lf 128104447385737) (lf 128104447385737)) (node (lf 126457193447558) (lf 783718701655769128) (lf 126457193447558) (lf 126457193447558)) (node (lf 70926084186161) (lf 8707529810309797806088) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 99516071190661) (lf 774702708119928856) (lf 765702101170208804) (lf 99516071190661)) (node (lf 8781442908838841073806) (lf 1144040758518464614) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 118211661586583) (lf 8412670155297269645356) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445950943288) (lf 720660604922314764) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 51129505521691) (lf 86870747316254) (lf 8781713125362212110384) (lf 51129505521691)) (node (lf 1564851) (lf 1116976278525575192) (lf 1564851) (lf 1564851)) (node (lf 2105561) (lf 9298276011418640646208) (lf 2105561) (lf 2105561)) (node (lf 9445881521099733975230) (lf 1044943972181000204) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 11476967587) (lf 878300895061114926) (lf 11476967587) (lf 11476967587)) (node (lf 864793395117523100) (lf 1035913683047874588) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 66527500738601) (lf 122057803939852) (lf 66527500738601) (lf 66527500738601)) (node (lf 3277083) (lf 8781343814799604269076) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1106053) (lf 3260715) (lf 7969786154746709934100) (lf 1106053)) (node (lf 125905424130181) (lf 1144021519413788718) (lf 125905424130181) (lf 125905424130181)) (node (lf 17114341567) (lf 9372062967922403770396) (lf 17114341567) (lf 17114341567)) (node (lf 16846282987) (lf 135801095094314) (lf 16846282987) (lf 16846282987))) (node (node (lf 1400971) (lf 3408231) (lf 9445777885523826507802) (lf 1400971)) (node (lf 8633913990596238000266) (lf 138547794247752) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1925259) (lf 9150539916047970631720) (lf 1925259) (lf 1925259)) (node (lf 2056439) (lf 7969786148149640167432) (lf 2056439) (lf 2056439))) (node (node (lf 10671546503) (lf 1116999920173121560) (lf 1153011673151012900) (lf 10671546503)) (node (lf 106114751783085) (lf 6346391613663047041048) (lf 106114751783085) (lf 106114751783085)) (node (lf 12691900403601495359512) (lf 864786790799114286) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 17114833147) (lf 999887084514967564) (lf 17114833147) (lf 17114833147))) (node (node (lf 86441664369572614550765582) (lf 878300894658461736) (lf 1153043558988234820) (lf 86441664369572614550765582)) (node (lf 8120639513) (lf 756690506821730332) (lf 8120639513) (lf 8120639513)) (node (lf 130307766132963) (lf 1135043453861691464) (lf 130307766132963) (lf 130307766132963)) (node (lf 17249050873) (lf 5682263785514463297550) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 872488965) (lf 3408183) (lf 8707836061681529323540) (lf 872488965)) (node (lf 15503532199) (lf 1116999922052169780) (lf 15503532199) (lf 15503532199)) (node (lf 11806492703664302850080) (lf 9297942726354516951070) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 138554371817644) (lf 135805256138820) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 11879587977) (lf 3375481) (lf 7969786161343779700768) (lf 11879587977)) (node (lf 11611234469) (lf 1144030862913814612) (lf 11611234469) (lf 11611234469)) (node (lf 1744981) (lf 783720897994670124) (lf 1744981) (lf 1744981)) (node (lf 8389566549) (lf 972852292477452296) (lf 8389566549) (lf 8389566549))) (node (node (lf 119307817394327) (lf 864776899690758172) (lf 8707755008982864412714) (lf 119307817394327)) (node (lf 1466531) (lf 7895981166252251250712) (lf 1466531) (lf 1466531)) (node (lf 14698569883) (lf 864790092018352180) (lf 14698569883) (lf 14698569883)) (node (lf 14020102025499227619420) (lf 93463052107788) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 35736342749213) (lf 1116999921246863400) (lf 8707863110767084290118) (lf 35736342749213)) (node (lf 12819325099) (lf 7084333436405832597532) (lf 12819325099) (lf 12819325099)) (node (lf 108203214782563847118569510) (lf 9150621013826612281444) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3211529) (lf 765690006542303246) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617319431) (lf 3178821) (lf 8707583863400931000346) (lf 2617319431)) (node (lf 89462576903014139050622984) (lf 1135009370007896122) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 6778691653) (lf 6862963506918730334248) (lf 6778691653) (lf 6778691653)) (node (lf 131407344877742) (lf 1044909887320064008) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 46732801155093) (lf 3383707) (lf 8191327234213792120864) (lf 46732801155093)) (node (lf 105015240155307) (lf 125357412712548) (lf 105015240155307) (lf 105015240155307)) (node (lf 134154915848340) (lf 864785691287486508) (lf 134154915848340) (lf 134154915848340)) (node (lf 991351) (lf 738671705165299724) (lf 991351) (lf 991351))) (node (node (lf 32437673631771) (lf 1135014318951071772) (lf 891809489417191472) (lf 32437673631771)) (node (lf 9002839869819446395028) (lf 7822284261949826400280) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 17114587295) (lf 105560633049152) (lf 17114587295) (lf 17114587295)) (node (lf 115457138711704186634616894) (lf 1153018270220419084) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 12953329823) (lf 1026915282369413164) (lf 1071984262045827164) (lf 12953329823)) (node (lf 16980074669) (lf 9150422815860589019164) (lf 16980074669) (lf 16980074669)) (node (lf 57731273498697) (lf 98416625664012) (lf 57731273498697) (lf 57731273498697)) (node (lf 3195157) (lf 8191327224318187470862) (lf 3195157) (lf 3195157)))) (node (node (node (lf 40134926082057) (lf 3178841) (lf 891797393312874522) (lf 40134926082057)) (node (lf 6789194545579406164104) (lf 1116999922857476160) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 57729259987013) (lf 9297996775047603634216) (lf 57729259987013) (lf 57729259987013)) (node (lf 13577312605488510992432) (lf 720650711733633032) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 6641530511650192507012) (lf 878300893584719896) (lf 792723700545093668) (lf 6641530511650192507012)) (node (lf 1450033) (lf 138547794247792) (lf 1450033) (lf 1450033)) (node (lf 9076770979996205891734) (lf 9298113870836938735660) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141303956283625) (lf 84666958954508) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 18143888187405) (lf 963857191004717086) (lf 1044943972181000260) (lf 18143888187405)) (node (lf 1564823) (lf 9372062965723380514840) (lf 1564823) (lf 1564823)) (node (lf 1859683) (lf 116555749425224) (lf 1859683) (lf 1859683)) (node (lf 70927023841401) (lf 999917870841004044) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 15235113123) (lf 95666840338478) (lf 15235113123) (lf 15235113123)) (node (lf 1135009372759752860) (lf 1144000075715379228) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 62129453998121) (lf 1112477078823108628) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490079) (lf 6493974571253223391252) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597573) (lf 3440943) (lf 891794094777991188) (lf 1597573)) (node (lf 8412526040113757855906) (lf 98965375221812) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819226783) (lf 7084306415907579953182) (lf 12819226783) (lf 12819226783)) (node (lf 1941613) (lf 98418102599728) (lf 1941613) (lf 1941613))) (node (node (lf 148436083138566) (lf 3285391) (lf 7305649331493499338784) (lf 148436083138566)) (node (lf 26941055131661) (lf 963886877818667092) (lf 26941055131661) (lf 26941055131661)) (node (lf 565261) (lf 1026913081534218280) (lf 565261) (lf 565261)) (node (lf 2056403) (lf 999873890375729160) (lf 2056403) (lf 2056403))) (node (node (lf 1253401) (lf 1144021517937393688) (lf 7305703380186586021930) (lf 1253401)) (node (lf 12953460911) (lf 711652311524687896) (lf 12953460911) (lf 12953460911)) (node (lf 119311441764505) (lf 9298023799943902789678) (lf 119311441764505) (lf 119311441764505)) (node (lf 17114816747) (lf 1153009474127265804) (lf 17114816747) (lf 17114816747))) (node (node (lf 122606218076303) (lf 92368305455144) (lf 1071986461069115460) (lf 122606218076303)) (node (lf 16711622837) (lf 6420241642551826022428) (lf 16711622837) (lf 16711622837)) (node (lf 134705812644005) (lf 1035944470044786772) (lf 134705812644005) (lf 134705812644005)) (node (lf 1157564759124410560) (lf 8559955861018387841038) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 1409392645) (lf 3522871) (lf 1071938082557362196) (lf 1409392645)) (node (lf 15503581351) (lf 1144021519816441908) (lf 15503581351) (lf 15503581351)) (node (lf 12953526433) (lf 963857187447832606) (lf 12953526433) (lf 12953526433)) (node (lf 69826572574823) (lf 1112507868504588358) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 96767761825928) (lf 3473785) (lf 972865486348386336) (lf 96767761825928)) (node (lf 130304007577765) (lf 1035945575126450262) (lf 130304007577765) (lf 130304007577765)) (node (lf 64327403610181) (lf 9297942734051098345516) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852433461) (lf 9445705818034183798792) (lf 7852433461) (lf 7852433461))) (node (node (lf 101715094446217) (lf 954848892238331932) (lf 8707908131370195288106) (lf 101715094446217)) (node (lf 11363446580124630417428) (lf 9297933715856727310360) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 68725718556701) (lf 102262098165818) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224768237) (lf 999892582073188364) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1297054836638056472) (lf 1144021519011135528) (lf 1044953867785830488) (lf 1297054836638056472)) (node (lf 16845856939) (lf 8486285986010308657180) (lf 16845856939) (lf 16845856939)) (node (lf 131407277777063) (lf 1144040757645934694) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178765) (lf 7969786151448175050766) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764852231) (lf 3260743) (lf 6494019610548032061466) (lf 4764852231)) (node (lf 89464347826477860678582280) (lf 107215269199936) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 47833655336967) (lf 8412490009113151242280) (lf 47833655336967) (lf 47833655336967)) (node (lf 62129856946281) (lf 639585918440816648) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 83418980840616371656237074) (lf 3506559) (lf 9445705831228323332128) (lf 83418980840616371656237074)) (node (lf 96218744414351) (lf 1135032463510175844) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038939215151126) (lf 9371810775139363586092) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2040055) (lf 891794094777597964) (lf 2040055) (lf 2040055))) (node (node (lf 6862900449933387776138) (lf 774706006654812190) (lf 8707836077074692112432) (lf 6862900449933387776138)) (node (lf 516135) (lf 954846689523990552) (lf 516135) (lf 516135)) (node (lf 140202699579551) (lf 954868681635692608) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304358985919) (lf 122052099473420) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 1319069) (lf 107213927350316) (lf 1319069) (lf 1319069)) (node (lf 16980123829) (lf 7822284264148849655836) (lf 16980123829) (lf 16980123829)) (node (lf 62129454243881) (lf 108863664209932) (lf 62129454243881) (lf 62129454243881)) (node (lf 3408153) (lf 9445795893325266255886) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9740205152083657170950) (lf 3195229) (lf 1062934181703090202) (lf 9740205152083657170950)) (node (lf 8560118009301034107016) (lf 1144021520621748288) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57729259986953) (lf 864783494948585512) (lf 57729259986953) (lf 57729259986953)) (node (lf 1007733) (lf 9445453616455050592264) (lf 1007733) (lf 1007733))) (node (node (lf 7822230220957683957892) (lf 83572212432920) (lf 90166128050212) (lf 7822230220957683957892)) (node (lf 35737416622121) (lf 1135043454868357240) (lf 35737416622121) (lf 35737416622121)) (node (lf 48934106603593) (lf 9298122878036193493036) (lf 48934106603593) (lf 48934106603593)) (node (lf 141303956185305) (lf 999883785980035084) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10805813403) (lf 86870747643934) (lf 118753430536260) (lf 10805813403)) (node (lf 2023575) (lf 7822131141761518780444) (lf 2023575) (lf 2023575)) (node (lf 15772475619) (lf 117655261069384) (lf 15772475619) (lf 15772475619)) (node (lf 70927023808577) (lf 122052099670028) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 55528357437477) (lf 963877534318641198) (lf 55528357437477) (lf 55528357437477)) (node (lf 4362592303) (lf 9298113862040845713436) (lf 4362592303) (lf 4362592303)) (node (lf 136904835915945) (lf 98416626008090) (lf 136904835915945) (lf 136904835915945)) (node (lf 3277089) (lf 8191075026037589147668) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1597575) (lf 3309873) (lf 1044916484390289428) (lf 1597575)) (node (lf 8412526040113757855876) (lf 963869285632622644) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1581121) (lf 6862963501421172195358) (lf 1581121) (lf 1581121)) (node (lf 68726792429613) (lf 118759269007428) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10671480967) (lf 3408241) (lf 8707601881097975398432) (lf 10671480967)) (node (lf 59926403964941) (lf 1035944471856726100) (lf 59926403964941) (lf 59926403964941)) (node (lf 1728595) (lf 9298194933431208296488) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 1152996279988027400) (lf 1728691) (lf 1728691))) (node (node (lf 48930482233353) (lf 774704907143184412) (lf 8707655929791062081578) (lf 48930482233353)) (node (lf 12953460905) (lf 9297915701458217795608) (lf 12953460905) (lf 12953460905)) (node (lf 16711885013) (lf 954858786031042606) (lf 16711885013) (lf 16711885013)) (node (lf 16846119099) (lf 972867685371379724) (lf 16846119099) (lf 16846119099))) (node (node (lf 7010483411371519295630) (lf 963862688562855976) (lf 8560262136579375169606) (lf 7010483411371519295630)) (node (lf 12416524441) (lf 7895981168451274506268) (lf 12416524441) (lf 12416524441)) (node (lf 1062977070778040484) (lf 1135023662652325972) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3318163) (lf 7969687072256372719630) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 3522875) (lf 9445795896623801139220) (lf 4630814725)) (node (lf 26940786663433) (lf 954865384912748602) (lf 26940786663433) (lf 26940786663433)) (node (lf 17248559265) (lf 954849989938020382) (lf 17248559265) (lf 17248559265)) (node (lf 1648379043718676526) (lf 135805524607068) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 10403094675) (lf 3219847) (lf 1062937480237973536) (lf 10403094675)) (node (lf 1433647) (lf 1117010368419266646) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632852) (lf 9150395803058917769260) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712114357) (lf 738668406630367244) (lf 16712114357) (lf 16712114357))) (node (node (lf 119309428072601) (lf 1026927927893983260) (lf 972874282441408560) (lf 119309428072601)) (node (lf 11363716796102272647188) (lf 783709905562746904) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 192422991355990) (lf 9150539925943575281722) (lf 192422991355990) (lf 192422991355990)) (node (lf 17249050869) (lf 96761587040268) (lf 17249050869) (lf 17249050869))) (node (node (lf 88521357631641) (lf 878300894926897196) (lf 8707863120662688940120) (lf 88521357631641)) (node (lf 12953542837) (lf 9371729701549977747484) (lf 12953542837) (lf 12953542837)) (node (lf 9076870068535266394310) (lf 1144050653250650224) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293453) (lf 972855590743736334) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355786375) (lf 3391829) (lf 8707628899397204787226) (lf 13355786375)) (node (lf 128104447402121) (lf 963877535526600768) (lf 128104447402121) (lf 128104447402121)) (node (lf 1468229559387742214) (lf 9371720700947792756776) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 62129856913457) (lf 666607516205088776) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117108257235091) (lf 711652313336627224) (lf 1071944679627128864) (lf 117108257235091)) (node (lf 131403384938639) (lf 126456924340326) (lf 131403384938639) (lf 131403384938639)) (node (lf 122610110881991) (lf 1116987273641525292) (lf 122610110881991) (lf 122610110881991)) (node (lf 2039929) (lf 1044916484389896204) (lf 2039929) (lf 2039929))) (node (node (lf 8043618172539877081226) (lf 837756401438113822) (lf 1062946276331192368) (lf 8043618172539877081226)) (node (lf 1564857) (lf 1143997876692123672) (lf 1564857) (lf 1564857)) (node (lf 14967054497) (lf 1026926275673751616) (lf 14967054497) (lf 14967054497)) (node (lf 140204578824383) (lf 140746078846988) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 12953329817) (lf 1135014320024813612) (lf 12953329817) (lf 12953329817)) (node (lf 12148121757) (lf 9150449837458353291292) (lf 12148121757) (lf 12148121757)) (node (lf 66528037642341) (lf 6174433292) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522841) (lf 7969687075554907602964) (lf 3522841) (lf 3522841)))) (node (node (node (lf 92919001325703) (lf 3277151) (lf 8781541976481743814682) (lf 92919001325703)) (node (lf 1342104577880981547) (lf 117660831105096) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 57730333745161) (lf 954855485617012776) (lf 57730333745161) (lf 57730333745161)) (node (lf 1007715) (lf 8781388844198808289288) (lf 1007715) (lf 1007715))) (node (node (lf 5838675991) (lf 963853892469833752) (lf 1153011673150816292) (lf 5838675991)) (node (lf 62125695672361) (lf 1144052853146370172) (lf 62125695672361) (lf 62125695672361)) (node (lf 48934106505241) (lf 9298194935630231552044) (lf 48934106505241) (lf 48934106505241)) (node (lf 9445854497302812360888) (lf 1153006175592333324) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1302559) (lf 1134993976845107230) (lf 1071975465952673860) (lf 1302559)) (node (lf 3825639465) (lf 6346436651858344083484) (lf 3825639465) (lf 3825639465)) (node (lf 59930430971973) (lf 1117018059967332424) (lf 59930430971973) (lf 59930430971973)) (node (lf 70926889525313) (lf 140746079043596) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 88255274378863047984037892) (lf 1035935128356700206) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228341791) (lf 9298185919634883772444) (lf 4228341791) (lf 4228341791)) (node (lf 128108541542568) (lf 135800424005664) (lf 128108541542568) (lf 128108541542568)) (node (lf 3227941) (lf 9445453623052120358932) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 155655) (lf 3506473) (lf 8781415872393642328084) (lf 155655)) (node (lf 99517413531813) (lf 1135002772938129454) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575611) (lf 1134992876326748188) (lf 12953575611) (lf 12953575611)) (node (lf 16846266603) (lf 891811143516471332) (lf 16846266603) (lf 16846266603))) (node (node (lf 756688309476966532) (lf 3391845) (lf 1062934181703286810) (lf 756688309476966532)) (node (lf 6862972516324592599178) (lf 13087146056) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1925315) (lf 1144006672785145896) (lf 1925315) (lf 1925315)) (node (lf 2007267) (lf 8781415865796572561416) (lf 2007267) (lf 2007267))) (node (node (lf 14429659287) (lf 83572212760600) (lf 1044925280483508260) (lf 14429659287)) (node (lf 11216124835161333678124) (lf 702645109585575960) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 66526426767385) (lf 9372062976718496792620) (lf 66526426767385) (lf 66526426767385)) (node (lf 8523849851) (lf 891800691847462924) (lf 8523849851) (lf 8523849851))) (node (node (lf 17044242358287) (lf 783718703467708456) (lf 140746079043652) (lf 17044242358287)) (node (lf 8120705081) (lf 7822176177757792567324) (lf 8120705081) (lf 8120705081)) (node (lf 107598678076773038304280612) (lf 136347495825480) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 17249067257) (lf 1153049056546455564) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1597587) (lf 3506485) (lf 891794096254402580) (lf 1597587)) (node (lf 11342766243) (lf 98965375549492) (lf 11342766243) (lf 11342766243)) (node (lf 11806492703664705568816) (lf 9371720695450234617886) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 139104127590573) (lf 122057803939908) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1171593) (lf 3359091) (lf 8560054950105794822176) (lf 1171593)) (node (lf 97318390292645) (lf 1117009268907638868) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134419) (lf 9372062974519473537064) (lf 14430134419) (lf 14430134419)) (node (lf 8121131093) (lf 8707754990291166740488) (lf 8121131093) (lf 8121131093))) (node (node (lf 84628054252200188107194376) (lf 878300893853155356) (lf 1071950177185071146) (lf 84628054252200188107194376)) (node (lf 417811) (lf 7084324427007554584600) (lf 417811) (lf 417811)) (node (lf 14967070931) (lf 9298276001523035996206) (lf 14967070931) (lf 14967070931)) (node (lf 70926889492573) (lf 1071946878649925644) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 8191210140077751713934) (lf 92368305782824) (lf 1062958370959097926) (lf 8191210140077751713934)) (node (lf 67623924883483) (lf 9297933718055750565916) (lf 67623924883483) (lf 67623924883483)) (node (lf 61029942616135) (lf 1117010363386036310) (lf 61029942616135) (lf 61029942616135)) (node (lf 3547567) (lf 6272631653468280750094) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3473729) (lf 7969714100451206758426) (lf 1105927)) (node (lf 31339370061833) (lf 107214866874426) (lf 31339370061833) (lf 31339370061833)) (node (lf 5704851525) (lf 9372080983420424912926) (lf 5704851525) (lf 5704851525)) (node (lf 140203773485231) (lf 891787497707765768) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 15944596496403) (lf 3473789) (lf 8560181050895361425440) (lf 15944596496403)) (node (lf 91277957943850287122169894) (lf 1035953267949748324) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 118761551708308) (lf 9150422824656682041388) (lf 118761551708308) (lf 118761551708308)) (node (lf 16443547829) (lf 1152999578522468364) (lf 16443547829) (lf 16443547829))) (node (node (lf 7969822190145161576584) (lf 1116978478823964700) (lf 1071953475719954480) (lf 7969822190145161576584)) (node (lf 12148056213) (lf 810731500642664472) (lf 12148056213) (lf 12148056213)) (node (lf 14967070879) (lf 9298276008120105762874) (lf 14967070879) (lf 14967070879)) (node (lf 70927023726687) (lf 1044931877552914444) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 10805829785) (lf 107213927022636) (lf 1044957166320730204) (lf 10805829785)) (node (lf 12550840477) (lf 7822257242551085383708) (lf 12550840477) (lf 12550840477)) (node (lf 1908841) (lf 135798813392904) (lf 1908841) (lf 1908841)) (node (lf 3293455) (lf 1152999578522910734) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13356032135) (lf 3408215) (lf 8191147086930162090010) (lf 13356032135)) (node (lf 101716705222793) (lf 105562445316160) (lf 101716705222793) (lf 101716705222793)) (node (lf 1035945575395639430) (lf 9297942731852075089960) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 70926084153393) (lf 693629113969360904) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 117108257235077) (lf 878296495538143256) (lf 765702102780821540) (lf 117108257235077)) (node (lf 8781505959783715651726) (lf 1144040762276560998) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122609976533143) (lf 8486457131592242069548) (lf 122609976533143) (lf 122609976533143)) (node (lf 113643749955258445950812216) (lf 738675003700232204) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 15944730714125) (lf 107212987498526) (lf 972886377069330500) (lf 15944730714125)) (node (lf 1466535) (lf 1134990677303492632) (lf 1466535) (lf 1466535)) (node (lf 1777825) (lf 9372062987713613070400) (lf 1777825) (lf 1777825)) (node (lf 9445881518900173848766) (lf 1062958370958917644) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 15235063971) (lf 878304193596047406) (lf 15235063971) (lf 15235063971)) (node (lf 1135012671697354924) (lf 85769423749148) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 57731139051561) (lf 135805256138764) (lf 57731139051561) (lf 57731139051561)) (node (lf 3293467) (lf 9445426601454356086804) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1138821) (lf 3309867) (lf 792714904452071444) (lf 1138821)) (node (lf 125906229502117) (lf 878304193998700596) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819325103) (lf 9372080982320913285148) (lf 12819325103) (lf 12819325103)) (node (lf 16040943787) (lf 891811143919124522) (lf 16040943787) (lf 16040943787))) (node (node (lf 3020136461) (lf 3424615) (lf 9445795899922336022554) (lf 3020136461)) (node (lf 8633913991695749628042) (lf 138551552344136) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 128657491771530) (lf 9298113868637915480104) (lf 128657491771530) (lf 128657491771530)) (node (lf 2023651) (lf 792708307382304776) (lf 2023651) (lf 2023651))) (node (node (lf 14429708439) (lf 1134990678310223896) (lf 8781713118765142343716) (lf 14429708439)) (node (lf 11879702701) (lf 7084261376612771282968) (lf 11879702701) (lf 11879702701)) (node (lf 12691900403601361141784) (lf 7822284274044454305838) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 16980599019) (lf 1044923081459761164) (lf 16980599019) (lf 16980599019))) (node (node (lf 122606352326811) (lf 878304193193394216) (lf 1062977062656868420) (lf 122606352326811)) (node (lf 12953526453) (lf 9150341751067296202780) (lf 12953526453) (lf 12953526453)) (node (lf 130307497681061) (lf 1144050653250650184) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304224751809) (lf 5903624714399380570126) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1409359877) (lf 3424567) (lf 999880487445692436) (lf 1409359877)) (node (lf 11745419427) (lf 1135006071473012788) (lf 11745419427) (lf 11745419427)) (node (lf 12953575601) (lf 9371729702649489375262) (lf 12953575601) (lf 12953575601)) (node (lf 1135037413930598572) (lf 129754385449028) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1319049) (lf 3408249) (lf 792721501521838112) (lf 1319049)) (node (lf 130303739125925) (lf 1144030866671910996) (lf 130303739125925) (lf 130303739125925)) (node (lf 51133264076869) (lf 7822203208151649861676) (lf 51133264076869) (lf 51133264076869)) (node (lf 8389566517) (lf 8191327221019652587528) (lf 8389566517) (lf 8389566517))) (node (node (lf 119307280507017) (lf 878307490923020316) (lf 999892582073597994) (lf 119307280507017)) (node (lf 1466515) (lf 8412490000317058220056) (lf 1466515) (lf 1466515)) (node (lf 16846119067) (lf 1144013269854912564) (lf 16846119067) (lf 16846119067)) (node (lf 14020102025499227553884) (lf 891806189405683724) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 35736342749209) (lf 1134999474403246120) (lf 9445732873716808532038) (lf 35736342749209)) (node (lf 12819325083) (lf 783712101901647900) (lf 12819325083) (lf 12819325083)) (node (lf 131407277777123) (lf 1117018059967430756) (lf 131407277777123) (lf 131407277777123)) (node (lf 3227913) (lf 7969759129850410778638) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4764803079) (lf 3195205) (lf 6272631660065350516762) (lf 4764803079)) (node (lf 89464347826477860678582308) (lf 1135014320964337722) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 11953940565910847266820) (lf 7084324435803647606824) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 139654017663150) (lf 1071931485486940168) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 46732801187861) (lf 3408255) (lf 8560262115688654241824) (lf 46732801187861)) (node (lf 131403519221931) (lf 1117018061242564708) (lf 131403519221931) (lf 131403519221931)) (node (lf 1761367) (lf 7822284272944942678060) (lf 1761367) (lf 1761367)) (node (lf 1040503) (lf 765693303332175884) (lf 1040503) (lf 1040503))) (node (node (lf 1270031589472165906) (lf 1144000076588236828) (lf 8560181059691454447664) (lf 1270031589472165906)) (node (lf 516153) (lf 864774698855563288) (lf 516153) (lf 516153)) (node (lf 140202699612375) (lf 1116998268757803072) (lf 140202699612375) (lf 140202699612375)) (node (lf 115457101795695841518534718) (lf 108856349327372) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10805813401) (lf 1026927928967725100) (lf 1071986461069115484) (lf 10805813401)) (node (lf 16980074653) (lf 9297996768450533867548) (lf 16980074653) (lf 16980074653)) (node (lf 57731273498665) (lf 135800423710732) (lf 57731273498665) (lf 57731273498665)) (node (lf 3227925) (lf 8560262105793049591822) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9740061028098481635332) (lf 3227993) (lf 84668569911322) (lf 9740061028098481635332)) (node (lf 8560118009301034123428) (lf 1135012668542779456) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 40136939708425) (lf 864783492264230952) (lf 40136939708425) (lf 40136939708425)) (node (lf 13577380161132323242032) (lf 7305631303900850290696) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 7822122132367603810436) (lf 878304192119652376) (lf 8707655926492527198244) (lf 7822122132367603810436)) (node (lf 26941189365801) (lf 138551552344176) (lf 26941189365801) (lf 26941189365801)) (node (lf 9076798002144061472918) (lf 9371900847131911159852) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956283609) (lf 891797393312530444) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 51129505521685) (lf 963877533244899358) (lf 1062958370958917700) (lf 51129505521685)) (node (lf 2023615) (lf 9372080980121890029592) (lf 2023615) (lf 2023615)) (node (lf 6913040483) (lf 1117009263874179144) (lf 6913040483) (lf 6913040483)) (node (lf 70927023841393) (lf 1062968266563715084) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 8338730055520019054755) (lf 107214061240366) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1135012671294636188) (lf 8412670146501176623132) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 66527500509225) (lf 1112485874916261908) (lf 66527500509225) (lf 66527500509225)) (node (lf 3178785) (lf 720657308803399700) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1138823) (lf 3178801) (lf 972858889278619668) (lf 1138823)) (node (lf 8412490009117514285188) (lf 107214463893556) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325167) (lf 756691603649003550) (lf 17114325167) (lf 17114325167)) (node (lf 68727060930661) (lf 1112518862144634928) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 148437156880390) (lf 3309935) (lf 7969732118148251156512) (lf 148437156880390)) (node (lf 59926672416811) (lf 963886881576763476) (lf 59926672416811) (lf 59926672416811)) (node (lf 893021) (lf 9150611973642008690728) (lf 893021) (lf 893021)) (node (lf 2056371) (lf 1044909887320522760) (lf 2056371) (lf 2056371))) (node (node (lf 18143619751945) (lf 711654512359882780) (lf 7969786166841337839658) (lf 18143619751945)) (node (lf 106114751766697) (lf 9150296712871999160344) (lf 106114751766697) (lf 106114751766697)) (node (lf 16711885015) (lf 954858784151896110) (lf 16711885015) (lf 16711885015)) (node (lf 17114816731) (lf 765702099425329164) (lf 17114816731) (lf 17114816731))) (node (node (lf 122608365592731) (lf 107213658587176) (lf 1153051255569743940) (lf 122608365592731)) (node (lf 12953526441) (lf 6862963500321660567580) (lf 12953526441) (lf 12953526441)) (node (lf 134706081079461) (lf 9150621005030519259220) (lf 134706081079461) (lf 134706081079461)) (node (lf 3162371) (lf 8781316789903305113614) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483134469) (lf 3359035) (lf 1153002877057990676) (lf 2483134469)) (node (lf 15503515783) (lf 864793392365174842) (lf 15503515783) (lf 15503515783)) (node (lf 17248559289) (lf 86868935376926) (lf 17248559289) (lf 17248559289)) (node (lf 62129856897071) (lf 135802974339142) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1204243) (lf 3506553) (lf 87967104794656) (lf 1204243)) (node (lf 15906250925) (lf 117657073221718) (lf 15906250925) (lf 15906250925)) (node (lf 48933972254741) (lf 6862999537914772619308) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980582645) (lf 999873890375925768) (lf 16980582645) (lf 16980582645))) (node (node (lf 119307280490633) (lf 954870333855924252) (lf 8781713122063677227050) (lf 119307280490633)) (node (lf 11363716797751741530148) (lf 9371720692151699734552) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1567320846287667228) (lf 1135009369000837178) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 17249050875) (lf 1044928579017981964) (lf 17249050875) (lf 17249050875))) (node (node (lf 1297071879269629980) (lf 783720902490964012) (lf 1062968266563747928) (lf 1297071879269629980)) (node (lf 16845856923) (lf 783712104586002460) (lf 16845856923) (lf 16845856923)) (node (lf 128108608413863) (lf 9298276032309361573990) (lf 128108608413863) (lf 128108608413863)) (node (lf 3195149) (lf 792711605917188110) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9597689991) (lf 3293511) (lf 765696603612069914) (lf 9597689991)) (node (lf 128104447402149) (lf 954868683447631936) (lf 128104447402149) (lf 128104447402149)) (node (lf 56629748359175) (lf 774711502401011752) (lf 56629748359175) (lf 56629748359175)) (node (lf 70926084202605) (lf 5682263782215928414216) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 83418980840616371656237060) (lf 3539327) (lf 999887084515459104) (lf 83418980840616371656237060)) (node (lf 105015105904783) (lf 1144039659006836836) (lf 105015105904783) (lf 105015105904783)) (node (lf 103367511405016791359471638) (lf 954857684640268332) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2089207) (lf 972858889278226444) (lf 2089207) (lf 2089207))) (node (node (lf 8043492070650799079562) (lf 878296495940796446) (lf 8781623053369664536624) (lf 8043492070650799079562)) (node (lf 319511) (lf 83570400493592) (lf 319511) (lf 319511)) (node (lf 1144036915530088606) (lf 9298113881832055013440) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 141304358887647) (lf 127550328700940) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 12953329821) (lf 1116987274916986924) (lf 12953329821) (lf 12953329821)) (node (lf 12953428125) (lf 7896071240443822080028) (lf 12953428125) (lf 12953428125)) (node (lf 66527500755017) (lf 118753161797644) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424537) (lf 5903651739295679725588) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9740205152083657170948) (lf 3244381) (lf 1153006175592677402) (lf 9740205152083657170948)) (node (lf 1400875) (lf 116557561364552) (lf 1400875) (lf 1400875)) (node (lf 57730333745221) (lf 9150449844055423057960) (lf 57730333745221) (lf 57730333745221)) (node (lf 958563) (lf 7305649318299359805448) (lf 958563) (lf 958563))) (node (node (lf 7822230220957885309060) (lf 107212584845336) (lf 999889283538518052) (lf 7822230220957885309060)) (node (lf 62125695688745) (lf 1135043458626453624) (lf 62125695688745) (lf 62125695688745)) (node (lf 66526426882133) (lf 9298185928430976794668) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303956185273) (lf 1044919782924828684) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10537361557) (lf 107212987826206) (lf 999917870841004100) (lf 10537361557)) (node (lf 9076653869361316282518) (lf 711654510547943452) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15504007331) (lf 1144031961552699464) (lf 15504007331) (lf 15504007331)) (node (lf 70927023743041) (lf 127550328897548) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 55528894308389) (lf 1026916381881040942) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362592287) (lf 8486466129995403804700) (lf 4362592287) (lf 4362592287)) (node (lf 136904835899561) (lf 135800021352474) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326241) (lf 8560009907512451268628) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1204363) (lf 3375413) (lf 1062930883168206868) (lf 1204363)) (node (lf 1368103) (lf 1026919680415924276) (lf 1368103) (lf 1368103)) (node (lf 35738356162593) (lf 7822194193255813709854) (lf 35738356162593) (lf 35738356162593)) (node (lf 7315693613) (lf 6174572595) (lf 7315693613) (lf 7315693613))) (node (node (lf 11745222791) (lf 3441009) (lf 6494019613846566944800) (lf 11745222791)) (node (lf 26941055082509) (lf 1035944475614822484) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839167571) (lf 1116985074618597416) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056518695862450) (lf 7969885227341442498568) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 84628054144109948558278664) (lf 878296495806578716) (lf 8781442906086034505770) (lf 84628054144109948558278664)) (node (lf 864788446912544936) (lf 9371702677753190219800) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14564368537) (lf 9150539919346505515054) (lf 14564368537) (lf 14564368537)) (node (lf 9372081034554964132026) (lf 90166127788044) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8191075032088930599054) (lf 963877533915988008) (lf 8707836089169320017990) (lf 8191075032088930599054)) (node (lf 16711622825) (lf 8412490002516081475612) (lf 16711622825) (lf 16711622825)) (node (lf 1099005867797004452) (lf 1144030862041284692) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3416479) (lf 9445426598155821203470) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 6051252716781923729434) (lf 10000343173)) (node (lf 57727112241161) (lf 954870335869190202) (lf 57727112241161) (lf 57727112241161)) (node (lf 9445602264933327044768) (lf 9298113863140357341214) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1648386740367253550) (lf 666607512983797768) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 14161191059) (lf 3375485) (lf 1071944679626932256) (lf 14161191059)) (node (lf 26941189349391) (lf 1135024763170685014) (lf 26941189349391) (lf 26941189349391)) (node (lf 102762974708232082422267924) (lf 9371756731943835041836) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16980549861) (lf 792711602964119564) (lf 16980549861) (lf 16980549861))) (node (node (lf 6789122479188201341064) (lf 1035913685531148316) (lf 96763197816880) (lf 6789122479188201341064)) (node (lf 12416622757) (lf 9150368770466037219352) (lf 12416622757) (lf 12416622757)) (node (lf 192420910907422) (lf 9298113878533520130106) (lf 192420910907422) (lf 192420910907422)) (node (lf 17249050861) (lf 891809487940616204) (lf 17249050861) (lf 17249050861))) (node (node (lf 10805829789) (lf 837764098019508268) (lf 8781650096957661364312) (lf 10805829789)) (node (lf 12953542829) (lf 7084360458003596869660) (lf 12953542829) (lf 12953542829)) (node (lf 9076870068535266394278) (lf 1144052852273938544) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162383) (lf 78071500144654) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10134610055) (lf 3424597) (lf 9445498662346929029146) (lf 10134610055)) (node (lf 128104984289445) (lf 1026926277485690944) (lf 128104984289445) (lf 128104984289445)) (node (lf 127008023044231) (lf 7084333443002902364200) (lf 127008023044231) (lf 127008023044231)) (node (lf 70926084202545) (lf 7305577260705321746440) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 86321931657349) (lf 878288798956634136) (lf 8707908125872637149216) (lf 86321931657349)) (node (lf 131404458745999) (lf 1117019160754192486) (lf 131404458745999) (lf 131404458745999)) (node (lf 122610110881943) (lf 1135001672419442732) (lf 122610110881943) (lf 122610110881943)) (node (lf 66528306077785) (lf 1062930883167813644) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1286173) (lf 878304192522305566) (lf 1071953475720151088) (lf 1286173)) (node (lf 1515687) (lf 954846691403137048) (lf 1515687) (lf 1515687)) (node (lf 2105567) (lf 1116998268758130752) (lf 2105567) (lf 2105567)) (node (lf 140203773386943) (lf 972886377069330444) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1581217) (lf 1144008872681259052) (lf 1581217) (lf 1581217)) (node (lf 16980025517) (lf 954848888547246108) (lf 16980025517) (lf 16980025517)) (node (lf 62129454227529) (lf 12013240332) (lf 62129454227529) (lf 62129454227529)) (node (lf 3162395) (lf 693635712649740308) (lf 3162395) (lf 3162395)))) (node (node (node (lf 10268778629) (lf 3318163) (lf 9445624763136495632410) (lf 10268778629)) (node (lf 1342104577880973346) (lf 125353654517832) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 12101460469257547055112) (lf 1026913080728682536) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1007699) (lf 765686708007419912) (lf 1007699) (lf 1007699))) (node (node (lf 5838725143) (lf 963877532842246168) (lf 7969885242734605287460) (lf 5838725143)) (node (lf 62126769446957) (lf 1144052856904466556) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526426882073) (lf 1116987273641852972) (lf 66526426882073) (lf 66526426882073)) (node (lf 9445854497302812229816) (lf 738678302235164684) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 18144022454287) (lf 1135014319085289502) (lf 122052099670084) (lf 18144022454287)) (node (lf 3825639449) (lf 6420223628153316507676) (lf 3825639449) (lf 3825639449)) (node (lf 59930430971941) (lf 1144039658134208584) (lf 59930430971941) (lf 59930430971941)) (node (lf 70926621089857) (lf 1044957166320730124) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 88255274414894044026257412) (lf 95666840666158) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341883) (lf 1035913683719208988) (lf 8523341883) (lf 8523341883)) (node (lf 136355080093864) (lf 1062947929088426016) (lf 136355080093864) (lf 136355080093864)) (node (lf 3375401) (lf 738671707312914452) (lf 3375401) (lf 3375401)))))))
set_option maxRecDepth 524288 in
private def p37014 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d943b3869705a20dda727c4170dae1d9434b926091371c3415b874288ab026c2e385670ab211542ff86010db2393c7438a6b06021df457a870d0d7e1d843a187650c66192430a862707e2104c501866d13ae2924110889b04f21ea440982c69d0f17fc36c8a89091a02340448017001e103491f87670d2e1c6438685b50c92292457a8a031d0e021c48580b500da0c6c4eb862d0c3609e47424e8795ea1234046808b073210fc1bb831b0256275c316817b0c3609e44a3905d226605ac79c4e4f813611542ff86010ae21b642b3848d0916008c00f801715f21ddc3b78a6b15ea393c28f8519073212ac2318e87087e0dac204864f0b893a1e35f85710db21234010800f062a0c6c32785c506ce1a7c39c83d51cfb084c2d04e4f95f22a24300848d011a022400b800f010e242c05a806d062a0c6c501864f13ae18e47278e87053a0a6475d85931cf911562ac85670112007c00b800f09e61b5437c86f10a46147428b8087016a115418a926311d2497c07980ef06520f849309265a4ca1df43b78a72a4cb29bc3bb8afca4c3022c044801f002e105c3b381a305a2044c1bb525f811605ec930925e91d323c43be8777121e23a4489526394ae1df43bb8aa911d22ab2930c08b24c2032c0368e4114a606c47eb525f925a1df43bb894b129e23a638684170ec91156044800f002e021c05a82ed011649740bd925f08aa27b447489f1124201b4930c0cb0901497e36a808b0112008400f8017001e0df41c1838911d623c4194834d063610bc10b81a30be2044c11c8376a4bb007c00780f301de0f741e9831e88ab005c0118463011605ec22a88f514ee24c492dc0cb1c823f7c72ccfd702e23b22720c7a31d96059476c47a382d6058c7f944818116395c92d8e5888ab08842e3808b08aa24d447c8a9500da03f412a88050f461f64091812502c205b472044558442171c246845509020954127806d03e223f41a688eb03ee033c48085f10c9a241431b880788a640a2240c2210b8e022c3ff88010f521e7c445885d090201b447e849f090624142f889010d62112c25f84bb02e605a477644838da618dc22985ac8903201c3d2885b100a1e8c3ec85c70902120c225925d120223f42f884531209497604580cb024e395c92dc1631c7d11562e388d9127201b436980fd093e09543ff88070f521e94432885b09ae120c229844b127e17c449d409b8b8e022c279809b08aa0bb454289a715d227fc05985230a3a145c110890715422adc1c4806d01fa095440287a30fb2048c06280cb02f6250a92cc7a50fb515562aa81a6a4af0cac36b87190d3d26ee4dd81f503e6287a4ddc9cd03ee26ea1a6c329069949568a28727227d494e558844b1529494600b800f026e021a72ac08d1caa4476927911d054a3caa927c29905363d22877caf515f21dc45354e7f87f609e438483a986460ea272ac08d15b743bc78c829d21c5026e04d84549017114c7484455802e003c57484550112159c05a409ba49e269c574809b150a01b429189068f371c343b2409b950a269c17686330b8e026c2f88adb0da2088c18a8a67070609543ff87a9111616b42298517156d026e37886f905a20b4c00b800f0bfa19242d985af01361156291808681370af456580230daa1234245808d0112007c00b85230a3a145c5508ab70956112c7488e451b8a395473f845506ee1a7c089817d01361f043cd880b24a21c84314871f1d320e9414e827ca4a33914576873909363a62927c48b011a022400b800f150a493c11a82eb082e10544d38ae915e225d42f88acb0a46147428b8087120e2a8455b855700da112c29d8e94a49f023404482e505da171c27989a715d22b6c11186d1062a299c1c185230a3a145c4838aa1156e01b407e8453093e095426b87ff249b233443242e78e1a1d8a172c2e506d60b9a925c609249302340f282888fa322543e852478db6041c25084eaa48b1b5435c9232a45b1a4c2cd45a38daa48b22cec6d9046215dc2df41498b3a1a1c2d1414182920d840a052439abe36ec3b88dbca4831b142cc523f8f1610343b2523d873a09ca91dc399038a051a26ec4dd08c548e61cd8702a46f0b241ac8815116620ba232c44108c9133636a839f0e05131e2638689099948d63428695098909d61ce8107028d09c6138835f04e948ce1cf8700a46303a4264522f87421c0a916c3a10e0148ae11a85710b7d48a635c86faa42311d490852278f36202c13d522580aa0252407c6bf0d3d1e763ce880ea44700a401092218c06123a90fc5270d3d4876301862aa43722f440552198092025a90bc055242b0b0c04b51f5a3ea202a909c52b091d48460278072a41f0b0413d520d873e482e35b86fea41300f4121858103f9481e1cc843e90a322ec428520586b2207c901c8cd1055468e23791a2a403202445d87b4a3ff015404b51ef88321c348f751fd856a18aa8fdc8bb0f7d47e645d87dea3ef1f848fac8bd0f811ff645587fca3e70fcc1918279075147c624f84d4a3df1b5c2a687830ec947b606c80df005547ae36c822d06ed47a61cc81d9028d479e36b864923cb08d42e251e3a3c636c42f08c9aa3c717242e78c9ea3c317242e68d86a3bf08b42df51dd8b9215bc2c351db86f6476619081f9066d09a608384ea84b709a412d8376a3af0dec21351d58ade16aa371c6cd0dc5) (ReplayFast.packedGroup 6 0x3b944ba8a850c660c8c13c83fb0bde01b47409237030a1f6293bc08b011215340cf526f811a022c1958719077549a6934809a945f026c934800f003e0f441eb80ed013628bc937927592961de44a14a2f945e1de451352738bde24c2938c0c90fa949be06481df0fa949b64d78779134d49a64878779120d49464ff8779140d155607e80fb157e15544be522d908a411645988b09fc7023404582ef04f2446482a816b1e553b965268779148939ee12a86e91cb7201445188b49cb30e2c36683210d5207cc4d5c6e9066e069e11f88ae8347102c0ce419f833e0db40d1412fa096410c23690448137069c0978a2b011648b47f1809b02f6251c3ea80c90a3e242a3cdc79b02e623a60b48ee48fab022c72c88e881373f8c0d3812f145626ac04d8021001e2a2492887d524d2038c1f1890b13ae084c03681f31cb639ea934c12f1fc6007c00792688fab28ac00f800f15ea1abc3ea92698a3e03b23eac0c506fa0c8427980e312160ce403688210f3e1f5409180fd0a222aea7f1c1a7025e28ac91689ab06fa026c5448e5b001e2a245158aa50d6a0c8400f8fe3018a03cc19c88270f4a218422384f3097e127c28c8aba9fc7022c0bd8947019e39047f1525b8d261d0a916c1a7013626ac097922c8aab10642aa522d835228ac1be832103aa251c0ed890b0192496c3ea879f10420cd419c81f103e607dc35086af13ae2b3c57a8627245a1d0a92dc4f3024e01b4544504183aa05ea741c7a7109104be0d3812f1511398e14e8ff891d3022c4744e599c823962474ce411fbd1e6e0458f0b1fe6059c8244697881a10fa097c1a7013626ac4748e8312161a5c097813b24a22a940458089016215640bd819f15d2251c4bc85ed24b614d457a83d507920f7c5358a4913ae0bec0d6814d20811a5e0d3809b135623a4741890b154a022c731879b026603844a3869715d22bd42f6853524bb42147bb816321b11a5e47481a7013626ac741890b1cc61e6c0448133016a04ac1c9855915d20f541ef8a6b063e1ddc34b8af88f370e4c0078021240a4974361834d07aa0f7c10b848d011a022401180170a3215640ed8463027e02d41b6837106ea0c7c51e82eb0f36192a92ec947154a022c57a853524b611ec8378f5302ce406292dc08b206242140b38f76a40b022c738c1cf02f5398e7388e6307a60f84734ca6b15ea1df45744e638116251c72d8e691c9a059c73150398ae21662738c13301c2251c72d808b1cd239340b18e709d07003c5528017022a01b40438e5b1d2e3ae481c84b9128e398c726808d1d060f741a389d7053239ea3ebc8b30fad23a60d389ab0136005c007851f12162a24043920511d140e60459038a40b01b404583d3128e396c81cce691c9a05ac75c4e5b8bda2ba2474c1a714d623a457c877715d123a6279809b1356069c28f890b1512144400b802308c62aec07e800f010e01b44748adf14d6396c36c8ae90efa2bd43868e5d8ab21d9272dc06d082e1064501897915d20bdc11081af0bda1f622aac08b0112043c2aa41a78a3a026c0d38e5b1cba26aa448c8a31121397647c8a19099e008c00b800f0a46021c23188eb142a01b44748a232002397450f50018daa1ae451e835f0df939762f3844b1d2d23e636a86bd072a1bf20d3ce5b099e1b544d5809b0046008400f8017001e0cc40d386fd0d721aec10c852301e6021c23188f92002240472e8a7ea00307dc81c88f5019a40042f08a84a073179c22590f89f2b394c09048a78f52229c3404e5fa49a1f4a729c23f0fa9069e28e81a6947b15c42e048e98bb6114c75241a79cb6005c00783a1010e1bcc1cd89ab06621b5404d8089003e03cc0d388f10ab2159c05a89070eee23a448949f1908608fe4618820834f008c267801708c60d7c1ae837d06421b4c27980fd034e29dc52b806d047e27c409287d30f5220ac1ac83f907e60fdc5568a3d12d21534727c7190ec927c61b0835d011602240d481af033a25a211fc22304422a744f885c30c922a843bb8aac834f03f426780170046118c1b0835d06fa1b4c045808909e61ad40668e4f14a6394c2ac81a712ca0fdc11f90391f2a062c7f1423f86fa0c84122823f240a0cea72bc7a910560d62729c0fd06c20d74369808b0112048c7298e570fa61ea443291f10a72062c0d389649cb71b544d5809b0046007c00b800f1cb61bf41d083950a3a145c0798a95143a23f42318a7b010e39760668e4e900722cc401488b919a222a72dc6bd1cb6145c50e4e5b8a2e396a47cc8f9153229dc0fb806d0bce39ea72dc9ab0d722ac40fb86bb152a008435e800f0432007c00b852301e623f40438a7b019a01b472d4e4f80da398c72e846d1cbd26ae04d89ab134e1b542ac8e4f13220e6c37e86850d6e48fc4d7876f1365393e36a877d0eee26bc4d986b70e1a1bf41ae876488ab1adc37e409b8136115472789aa9143228c4504e4fa4d21be404580890ace1564291851d0a2e23849308999016a393c92e817b24b62462935c1711fad49a6246808b011226cc3bb89910a46147447092611332077c05a83150c9e261c92e817b0c72246406592679c823f923ecc38904aa049440288a30fb1498e386869ea4c3005c0078086a4bf1b1c1a64e8791361a5c18f48e98dae23c4474877d063e226c4874e61811602247298e610316395a34bc6d7082e)) (q (ReplayFast.packedGroup 6 0x4f607f91f0825b28cc0678aac824b1e6c3ea409b824a026c045812d03a604f40bd47d3844239ea3d3c41324dd04f604581d3011215640cf85190a3e13cc06280e1026e04f435386a9143104f609e86cd01161e9c4cc8995133a262c4a9849f01fe1e843cf8867115e47c426b86e908ea11b473381811cd91e8619087a08f4f04f400b802308c61b3404487a712b6286450a8a1d01fe17bc24f86e9115a22bc3d4879f10ca21748f884d7097e14ec2378453089628cc5118a1f0ae2479c4f182211cf60bb405a47a78d9a0c8419c88210f3e22bc93e86e88f43208419c44d386421aa437481a70671061e3d38828827b0e2c1c0898a82770c8419c412d824a146428f809b0d9a13cc0c38919126a24c449c838b0d4e17bc37488ad0f52219409685390aba47c445b80ff122d04b609e84f30f42049428f8187126a146449c809b0d4e24641c586cd126217bc37488ad0f52219409d812d02663982096c5191272147c49a812d0fb504f604d818712320e2c092851f126a1a9c36684f3126217bc37488ad0f52219428c8939027a0e6426987d2825b13cc07c812d020647c448b882b1f1d1f6e3ed893e8277026c092851f030e24d435384f30a3224e448c838b0d9a24c42f786e9115a1ea4432813b1cc3134c93a493f827e39840e389168fb701ac2b3813e830f04940ed87a1024a146428f809b0112007c00784f3030e1f6c3ea812b027204dc07a86c3127e156474080b51fea49f41c58e8701fe1b344d786a70dd222b43d4886523e214ec539877f15e13b9636b870d0ec13a0652d89b38efe2ada49fc09b0ab224fa4d7caad0eea295a49fc08b0112067c7eb47db8f421f6c3ea492581163e3c4158edb02c63f82415c08b011206140c08f8c8fb704940c3851f001e007c240c3d501e9061e3d081250a3e026c00f800f0faa03d4740809b24f2026c09287d524da1464279818709021a9c1c586cd15fa2a4456185350bde127c37484bd115e0b26461885c830f026c3538125025604e4194926d07161b3427986d724ee10349378377087e087c1e882ed0ab226bc91f876724fa3b941fd87050c661ba419188ad0f52204c415883705920b1c1ac83ab04f2061c4aa47a1824a1e843ed89188f43049428c851f01361b34279838b0f421f6c49a893112721a9c2f786e9115a1ea443281db09a7127c36684d308a624fc36c88b7122e03fc8f885390a76253c386923f11c324b43bf8942916f022c044819f020615340ce894f08161dd449644d38116022426b84d301fe14e40cf89168fb7076c3cd47a1824a026c0ed87a08fa7252c3bd892c8f4349d43cdc0c501161e6c04589248cf305a4821412581361e84092867915fa1de4578467981360494240c7730eda2bb2092c7a1013604944898773120d049609287a101364a1c0369282824b3f8c00f800f07b604940d1c3d501d904967f184f301360e3433c87d307b6022c04483d5024a048c07c80fb0902068c48b4481802e003c0438480824b3f8c279809b071a19e43e983db0f42022c04487db0816067407c83d911c2049445b892582da05840b78ef2916f13cc492891d24e639623edc38d09e61f6c4a7877312851f6e064895b01f606ac09247d38352075c0e68127024a03ec1ea89170192256a33cc09b071a1e8436684f30fb61e9445b86790d4e1ba43e987730bd626ca3e9d27d134d19e67f192850cf20f6c00f800f01de24d41ea9271143119e694292870fb61e9445b809b071a3f8c3d086cd09e619e43b985eb0dd21aa41ea8a328cf32bc428884f30fb61e9445b87d30f5221941c686cd0116022493e8ab70dd203f433c84d50a7214ec0cf8974a50f1e8404d89b30ee6269a942c1df1fc54a0e5488773150949f62f585ef15093f8e2b38fe2a0ab032c066927c9fc71e8404d8fe3018a4a0482a877f0eea2bc282aca7311e241544c85281803e003c07783e101e541561c686cd01160224279851114a6296c2f7806d01fa048c3e987db0f521e9443288b70dd219e426a85390a76067c4b04fe3811602247f188f1223625842ac819e9fc7022c0bd87751226253c0d890548f43026c3d084f30ab23f8a470c8e1003e003c1ed83d51232262c0769270a237022c0bd892d035641563cd87d49fc71c3436b923f0eca1d841f884130832105c3198fd71fea3f8c478877f120d3fd64c8877f134d3f8e07d838d0d9a02340458ff50d7e1d0c313831f1fc61dfc52289ff13a60c8c11082f504f248dc82a818b22353f8e51b89e914ce27042f58fe31cb249f649683e114213fd6366927d0efe17ac51b89e914be0c8c1108ff4a4fb1b3452289ff15960c8c11085e51feb1a9493e4fd792c21dfc4ba4f8f811602247c78ff503163f5a72ec6d71cb949fe36b8559247d49f61ac86e9105649ee46688ac8f431e8404d9279a4f21dec3bc8a66a4f32bb43bf8a6ea4d306a40d7927712f939ee1c586cd1cf528be72d8254900b228c40247a1813628bc3d089db24a31de44e947a1881a026c3d089ae9d032aa43bc8aa0935f077c9288815811a022418a87d9887e0d7c17047a1881a49bc04d9269071a1b5c36687d90ef20bcc77289af0aaa0c8c13c83fb04420d6441787a1102a0b1c31985590ecd1f6693481df24ee269c4ba80fb05de08840ef9277081a49bc04d838d0dae1b340468017001e13cc04385590ece) (q (ReplayFast.packedGroup 6 0x492185c9470ee6253a096c5c7013604f41ed801f001e13cc1858773129e2ab456b833903ba4a0c225848101160f54096849d9fde3b4c0b18fda86732ab4353894f0d9a244c1ea838d019628cc56f86e886170f6c246848b011a022400f800f093a05f4269864b10ba0ce407783d5100e145c2ab88b710ca2a645568a7706162a5245bc48d0c960f6c49d8931129e0c2c49c486590ca159c49248658196033c4754807803e003c077808b01122be4552894712162b0c43280cb1fca3e5c0c5903a89a7003c1ed808b0112007c2fa8aa5159e251c544844b09a603bc4858ac30196406c7ed818b1f21134e57c817d0916022c28c81dd1576155c29d90711eaa058c85c449d8116022424e85f512f20734205819f033a040c561449d801e0f6c246808d0112007c325833910ba03bc1ea88071416244c5198aad15ae2b9431b80cd093a134a403c3db003e003c42e80ef07aa005c43284d308ca17e428b88b70616287c5638a991202033440348b7803e003c07788fd12722a5492980cb2041219631c863513f5217629185f889a70f6c1ea801f001e03bc0458a1514ee24c44b288f5019a073493344699dc2058c7f2430b8046005c2678469001e0f6c00f85f90a4603bc1ea84d308a618d418544d393f6288c54e89050c72033424ec44b20410ce618882e48617022c7b4917120fa40a42258167126904f619c809b091a008c00b813d061625848f78a730ee629ac2fa851d0a2e17dc529846314c6192c52b8a5b14be114c31a844b22e10c2e09e833901361234245808d0112008c010801f002e05f424e8a6b0bea147428b85f714a6118c5318a5714b60c2c52f845314e6155c225853b22d5127609e85c70672026c24684f30d9a1dcc53986d70e1a1274360851f0e8623c41c684d30aba20842f98a5f0c561a941ef83e30dd2284449688af01921e7c3d044d38a22296c00b802308c6294c28f88f10d821d0c246801f001e446c26084d31c1e18ac1ef80ec89a717cc31385930b1a298c4e0869f08a622da24ec70d0dae171c246848b0046007c2798a57093a296c25580ff09a614e4414838114221b0c3a183df0c560ca43d4c58d0d3d134e52b849d14b6127c011801f091612ac35386dd0d9a171c04584f3104228742f986c314be294c2928a1108960e0437488af0f3e217425f80c5019e39c4496449d8d4e1c3436b86cd0b8e13cc28c854914a623c43b28ee510420e341b685b30be61ba42788a5f115e1274225879f10ba415425f413d8672026c00f800f09e6115453586cd0ee629cc36b870d23de258426986870d421b0436186bf14ae284452f83810bba1ba445687a910ca04f43b2882106d6170422886b114b6146452988f101e6112c066901c8d6303fc24f84d6827b14e42a4813d14b5134e8f789610f4e28dc38686d708aa29ac358835d0eca134c2f48a528d631e9c51b870d0dae1154535848d14a617a4269876510420d941b58f8e89a71b3404584f30aba1ac4496817b07c20314508838109a52b7e0d3813a8d63022c0a6904b1dee05c484244558daa115219cc09b0efe0ce43584ac3811615749408ac286731b5c19c84550e1a123456f822d1d0215743b2835d06ca10644bc8e871f1f1d0c7c6862b0572226c1374f8d8046005c2b88a3d0d3e136c2314e879512022c04486c10d7e2a9456785df089641cc7e1818b23113a0656f8a890f4e292438686d70046007c00b800f24ee25e474084dd08c61d9477285110a32136c1b285b9154a242c34f81af0d8628ac07980cd1f1d3a0604585c1147a1a1c56785df1c1e251c0d6814d2095383e24687431c0f0f8c3154adf904215742a4854d15bd11561cf845495bf005c232808b01122a2456f8abb12f2174c22990c720f605fc7e543398e1a1b5c245808b0046007c00b83390d7e17dc2f98a8915be1194410855d0a921d0c55d86270b26163422989d7116e1a7c25584c11587049474048b7811a381c6ea82991c1d208638686d7091a22da19cc48d0916023404480230042007c00b830b0bea2a2419c84dd0b663b9219cc7a714920fcc1918acf0e1a2b0c34386890d421b0436191e7154a28ac501844b05f20ce436b85490eca0db4278433986f62a9404584f31576127c19c8821104e1e7c3d2884310c2109425d84bf035205bc0628e8182f6251a19cc37b23b60ce44eb80cf07c6251a561cacf0e1a12342798ac30a3e1444485874315760e1407e862b07be0f8c51589470d6606c40648e619f2a04ea561cacf0e1a1b5c2458023003e2a942258ac30eca287420b84ab1406146417c8aa5091a007c00787430c560f7c15b83e301e628ac80580cf128d2b0e246801f001e15743a1862b07be0f8c07a8125128d287638686d70eca3b941b285af0d3d0c2e38685f90d6e147428b84ab06161d0a358c7770efe026c246801709e62be436a839f0d6e1bf42fa85230a3a145c4f185c7152211943258ae512262ab45618ad70da215bc358849f08a603f422584d722e2219432b87a9110a161250cc22906220b824f1c6d50bee1bf24d5c6d508a92676057843e93330e74042813e932b102c21f498b84520b8249fc6cd070226aa45bc7651dca20ae20b864c86171b5c1cf86fd0bea17dc2bc862b0d3e0d941b387630c9a0c2c17048298d9a1a9c8f886e924f621923edc35924061ffa3eac6c30699) (ReplayFast.packedGroup 6 0x2bc43ba8ae894171ddc55249e9a4ca2bb24adc6d5241523c60d48913153a022c044819f025a22c45378a7312b623c4081819d06de157c2ac885d1416050a4adc1a9122623ac4f4808b0112067c2a58a5b025a12343278a5309fa156455048eb8116023404488ea922704b445881a90916022c4ad885d122629bc4b08a731432155c36d8a33125a05ec505c12f011202d4533877314d639c4505491390ba22c42458a57035e28642ab86db152a2bf4489812f1ce22bc4552c77f15f12a5636d87750eee15644838aed1ce22ba252bc9810eee25d24adcae5116202344ad8a57035e06c42b2896512fa245c3c6897907c61cfc28389551e82445c14e915492b71dac45881a90116157c50c8a33152a25f453189170f1a05ec4bc80c501c603844b4895b084e1a9c546c9f10275295e56188dc825b22c40968a570f062a945374a57835249dc09688b114ae2a34552d269121d2a360968a570352383c04480b510ba1b5c0978a8d1fae48344bc4a8d90ba04bc0d4808b035e06b448388d90efe05ec4858a0b94164a0252bc12d10ba22c453788f112c2294c0978a191d0e152427e8a5a825b06a493b88b1025a1e0c2af89b3943225f2096c1a924ee1b5c458885d025a25f493c8a1915ea15642a483a10dfe3a1c55f86bb151a13d4554412d90ba06a493b86d7025e39c40968fd712f104b609681ad14323a1c2a48a5713662aea52bc1a90116295c4a3817b1512038c27a8aa494af1dfc27d8a84825b06a493b86d71162022c537896114ce1e0c50c885d025a15247388e8714b629ac27b8a3314ae24b4071817a9ce30e849054ab783e6438a550c08d0112445c7da82c522ad22c67388aa114322adc42e88b10e4206a40458559146624b40bd8eeb1d0d3e3631482ba9dd7294c53392650a92296c27e84f511e2038c52b4e87811602247da817f20c539c65198e6115422adc0d4843f081a022c738817f1d03419404584991dd539c642e872101123edc3938fbb1ce2253c3b789429ce312341eb862c9cc30e5c1cc81a91c1f003c00b8089010e02d2550cab710ba2a8445881a912c225d43b78779130225e4206839b087d1f66046808908121f6255bcaa111622adc572c9611587157c50c4ab7954206a404487930abe28644ba8979016a25942f48a33122e25d4390848d0042003c1eb83d312aa18b430d8e5522c209941094a33811628cc775817120c90eae191814d07552ab619183aa954306a40458089033e157c0d4927711621c8442e890524ca299a54ec08b011228761b0835d033924160458089120922c60d488b110ba1df43b88a1d24ee2bc250ec8b110ba1df450e8974916328740d4808b01121dac2af819f14c621244c088b1084e2a5604580890abe067c1c1838512a6237404280b491631c1c367808b035202242af819f14c61dac0468841119a232c3a5863305ca256431c89749093298c3b5808d0f4e1e1c4ae897512f21c2436683870d46109c42288491166212c45888c90dca1cac2f585dd0c2a186c4a9897112aa082415d4a6387e60fe44ae87a7130128ce0b181651e85289e46688ca943b28642af8a1c944727c42134a1d943206b40d7841d0e4206a4246808b0042003c046808910ba1df43b8877b0ab202d44a1890715d22bc40bd80850daa0e843d380e10dfe0f9c35c862904320aea50cc08b01122864833817f1f7128660458089030206147cc4a118daa0e7c37e4a0b801e005c35d86ff073e021a4fdc18b029d24961b6843e909f22f4427481588122052482c40b087e0d840ce48eb882a0b841b8819c90cf214c45587c290bb3d3424a9148906f3e7c15f905e9047212442588c8904322cc4114807819a04ea3d2c8cd106d1e8611482e106ba09ba3cfc41505c1120624089de8abb05ac7ed448193821dd44eb4339845a1702097c09b091a022c279812d0672299c3cf851d0d82147c2888ae9120e2adc1c6877501fa2bc438691ef0e8625d40d7812f07c20f8c513862b0d5212042ae817b018a3982240c70d0dae1d94410836506d617cc7c6412f8a3e241c19c8a6723de25d40d787a7148a2a144a1814d09021b0438687430dae144400b802308c6147c246808b003e003c26080ed06520f7c34f862b0b1a15c4097855d10411e7e0968aa10672299c04584f3100e1e7c0bd81a90382074c1f08975120e289c1c280fb0d6a0334730479f900e04b419c8a67018a2a84279928107c2148c28c8a2715d22a1455b837b0d6a04ec3668775093e1e844138af10f3e1e948f78867115e21844ba86b10dd211b425f4807825a0ce4533848d0916022c011801f002e003c4a18567024a03bc07a85230a320ca43618ae908c62a14255877515e21b5c38687a723de1d0c34f8a4512ea0f7c315858d029a06b40974455803e003c09980ee867311541ed8943003e003c1ea80f5067111561ed8943003e003c28f8806827b03b4265412d8136123404680890046005c09e812d0a3a1b0428f851108c6115442e48b788122862432c6c1099521761ed830b003e003c403c3d503be134e076812488ab1b5c386840d0e86286417383d90c5619342f9822d147904b604d813d072e04b436b870d081a48fc2ae831d087d04b604d813d025a11541ea801f001e0f6c07a830b0903159c092412d827a0f6c04d801f001e04b42fb83d501ea0f6c185833983be)))) (q (q (ReplayFast.packedGroup 6 0x493c048527b8f6a024293cc4a50a9e13aa93ac4130e321da23d4c5910f5149ce15f91fea4e30b1490c482f912220ba937c4a109d549b62738112a4d3164c315526783ca0a32932c53f10fa2152929c8510f55493e002827a8e7b1cf43e28094a4971b14265524783c209ea922c6990b4148fe2d98460a4771eac4288458a463012490a51f1858a09ea8f0c8391085475e41e88d6a3ab16d43264e878b4e116a42bc45b0c7a21fc42b4a19817a055a4c0c5b30c9925f60248094927f018c05148cd86ee16d411c48c384ca021a460c18b13f6001c04a42678b66119212cc25904ce0dda45ec6a9127d20a627b88288907174c24148bb811a3a1a459c08d130122ae01f8a188d631b4c35848a98da225f2451c293249d1e8e0b387a2912b1b2491848898da247522d6c6d10b5916ae36885aa89ab1b4c26a48838da647c2373c6cd0dcd1bae36686ea8dcb1b3437246e98d9a1ba226bc6d309ad1d36367874c8e931b3c3a4474f8d9e1d3a3a5c6cf0e95217e2e591e0867b0c8419e433586420cd219bc321066d0cee190833a90970fcc8eb483d909620f23eec84b0fb91a064598680905b22cc416483f9166217a408c83f10211fa641f87e88f9320fc3e4400b917a002a3fdc8bd0ff521ae441886a90c3220c430485b9106216a443c8a3111121e646188c090e3230c4434839918620e2409c8cd102521be44a887090a722ac43748339156214a3cbc8bb0f2d20c645d88788d0322a4340435990660d62417c83106b120b641783588f3320b41ac400b8f32002a3cbc797001548e60458089033d39c636a8e7088ab100c22a43398db20ce2465c4a711950b9e36b82e693c70e7c4f150018be2400251ec6d9147948ce36b923ea45f1b5491752298daa48a2915c6d52471483636a9232a4171b649154159811605620aac08b02a9056e045815a82bb022c0ae428d811a0a32143c08d050d118622084608147022405147618dae1d821ddc32b07751da636b87688ec71b5c3b1428b811a0a2a147c08d051d0a26046828882af022c0ab44ab888612aa380c6d50e011bf636a86fc8df71b5437d47678dae1d9a061c32f01851bfe36a86fe8b831b642e051e58db247922e2c6d90b8916f636c85bca3bf1b648ef45bf8db216fa2e1c6d90b85119e220846688c711042314579888a15e20f7c32d03dd09a636d826889d31b6c27444f18db613c2275c6db09d513be36d84ee8c230234308412f8ed604ba531c3f714c5026e3b5809a8a2b14549235203855e492a8edc5f7248921f644a887c912f01040f2802a90ff21fc44b51618e8e18fa02dc05900b60dda82ac02f023601c210ec04f20a9085610e80130429455e2518530a2ab06441bb4fc384d60dda3f3c79d0fcd20d61ac884b10691f8645e87e09f330b6c7e147f59f321fd2730c02501e518463088e60a23718042ff85710b8943be02082650439438e12580748f6f22f43db50678846353282ac11d08e601c252dc08b14b5412e38b8764a0770b5c1bb4ff5823a01c27f1c98513860bd44dc44ed8db613b23efc7df01a622ec3e54fe18c261a7a447c8b3111d3ede0068fb69faf128434f4fc38c1e193a7ddc103082a06727dcc01b042d3ede00d82129d0f0b6c3078e868fdb220c3f64bd789fe2f5a7ccc8950f613e5e1258f95823a01d23e6c11d03691ebe45e87cc80ef22ac3d7807580ee000403a4f91820648ea7c7c6cb0d3d1f3e45587ce836706cc775c7df11761fba3fbc83f0fed3afe306860b0d3d3a1e147801b01453a0608b802f01720342734c027091d39860f6828e9c9f1d5c3274e0f888a1a7a57ac60f091d2bb608e81ba95cb07941094ac3912a1fd2404c8091176205a43ac8bd10e92a9616d860f2491296e05e852b02ad295e36d86d70aad292601680728fcb03bc1e980f28e7b22543f247378e6e1cf434f4a37855a079410b4a33865e0cb4015481d90fe207250cc26b026a021a4c0c609091d25f611191d492bb0e740a348cb821613aa424c6d70826393a3b2c6d70ec9115638386cf0ede18e43a54131801e007c044815f146611541a080ed026204d405a4455916204b40468089154a11543b58a1912c225f4531842b10822334465884912ea260436787070e9618cc31c895c9433115450c812d14b602242b18a3702d63edc0c59158946f022475f818b1e8911565528a191162217422a8a57029a29cc3d38a37149a1dec5244a73a1de2b0c537876d14e51156519815f001e007c36a84550dfe0d2c35d80f488ab28cc50c815f025a296c28e845495871dd43bd8afc957f49e47344aa5825a28640e58a5a9543025454ac0710f7f1efc45d87aa94b73c0c0b590ae946728645198ed102d23d0a52bc96112fa1dec4bc4a33943205ac0b3900e9433022c74048b183be22c2185c30b12b1282e0468089116d27a603989b391561eba4aec2e512b11c0e36a870292270b8411a864a916304b4781849521550c2e4aa827912b904b609681a911620f6c3c8885d025e3984519843f12b6250c206830a916322c448981a9025a12342af87d91cc21a5c32748b1922602240d4812d116202341728a070abe2bb45198e61129610fc1eb83c1081a276c5268afd04f218e488f4913916206a40458089033e26ca478d27b119504b60d48913153a022c044819f025a22c4478855f0ab221744f4895b1416) (ReplayFast.packedGroup 6 0x3d629f1c11b27c54fae1d983af05c54d3e0bb934ea73f012c9cf53e98932460a9f3c33f04c6084a9f2c11d27c711f403a53e1a4620b0c40bc817060925f695e897c8ca7121c32953df873a09b29eec17d27b7133c29f53d986e209b2913c1e1244d4f5e0f7802aa44f0c1491388188c7f18fc04b53d5995201b45b753d387720a1a9e8c48700554f3e291922ea79b4a9426280ee9f7300347dc463f8f8e21fc31f48998036167423248118c7a204444c53cb80ba11929e4c5710b794f1e44087c901294f1624c8f58a46f0fd491b53c3a56e1d1c0c293c18f8a21f42a05211809e11d490892531d0d4efe0bf92e1036d4ef61a38212a777018c1334a5b82ee296a9dcc179087a0fba9dbc0bb025203ca9dac2b90c124eba9d9c5970b1e1a7a41ac32307fa20d29d8c3b3051539a6045852f076e39a2978c2af24cd4a7602a91fb10a24a7404b4859a6ba0154978885888b311cc02784d124ca11629d7c1e507660a3222dc04f08b54eb621181baa757079414353a98a2213aa9d3c5930c614c9606084aa91071cfc318435386fe4c92093c0ff1105047e0938353023d1d263838748a74b0e0437352b980ca4ae29d1c19502b94e860e781409adf1b8423b8d6e80e3013c2378070a73f013472b4e618086398410d539d83ca086a695c49f09792efe988833a968b2efc5a280cb019234aa5a2cb4516092d36220848e968b2d140678b4ca737018c2314bd997a62f542258bd8a733041c2765299809e4a62734ce6902b54b2e00692caa72f069c19d53958bd639ea9c9c04301e6009410c4bbf960a2efc0668bd4a723062c4be538f8a0a1a9c373538d8d821d0a9c5c5231ce14e262a684190ecd4dde23284ec81bb039c06e802a990b4ddc64285d119014e1e15a931ea33f45ec8cf846f1d654e0e0749382820b11e4239916c82030414080802a952b012454a8096912f12142458896a3f3160c2bf8f56918347e48fd88c0a70b4a9c8fb87c100061edc04853838d920d32791cf230b063e0a9b3c707265e1cb443c88cea6cb4d9c9b25381966a2ccc30b8b2ea56b1aa495a537f830e23229bed045113d4dee2ec8bfea6f31e9445f53778bd617546c14c9b8ba617a42f68c9aa6eb12249b9c6d90dae192a9b8c04900e54dbe0328464a6db010c076536b890a122c1b4806914650c1e183881723fd34d669a8be7029a30da8fbd2a713f747dc4fd5369892a45ea9b3d36726d217b42ef8c96a6d34d9c64f85e71b5d4d9e2f485ef0bc632529b2d36526ce35ec2f28d86a6cf17842f58d7ca6cb320c64285dd18fd4d8e02e8462a6c3015422d4af5811a2bd2973c2c325cd4d7e3a38540a6bb13449adc05508b14d66304828ca1f3124487c4135826a4d5e1a080eca6ab056c9a9c02505194d460278458a69f02f49a6c3b302b54d2e19d8e5302454d2611a85bea68f01b42f785071cf54d16386854924654d0e2958158a6831524919869504d108be0158a33045e0dda387c70f0e22123a99fc1c30142069299ec4030e954cee006801b04354ce602e8266a66f1c343c18742a66b1aa437453338e162ab2998c6ad0a6a1cb2997c7070e954cb63568385100d4cae85b872721794ca61fc84288d230fdc21444c98d061a44264532781f61414992c0cd02414c8e1fb93218ef60e1c373922d08514c7e301862ca63b1c343b2531b88321da298cc4ab25414c5e390862ca62b12ac95153138c0618a2988c80510494bb69768a18a61b093c9868586a61f1224315530d90e22002985c6e5261348b421352a18c6218ac38792a0a60f1224314400b83c2002a0fec1e103f94c16952869e902f47ec40b5303830a0262980c5b706ed4bfe00c8086a5fb14ac0d252fb8c1e484a97cc6030c9d296e0ca8a5aa52b183c94a421d88e6087297bc5710d3d4bd62948613091d4bce41a88b8a5e31f2495b52ef823a4b7a966c2c30131137602e84dca56b0e0437247cb82fe015405c92cc829f02e401d92b50f9647e40a744dd88821372967c0b9259d104e38c84130ec54bb6208815aa5d720c429f52e990f21caa42ac86f10a91fd63fa81b4a5cf05fc04c863d25cb21fc3e352e382fe25f2970d2bd01314b7e02492c0a5bb043c2774fc384ba3f0a96dc44b14c14b6616e82df06ed40ee16a903aa5af06640cd8376a477129c276421d843a013c268923aa5ab081401552d3903e0cda968c35d03414b3e0c0814ea2ab017c03083768327064c8aa4eeb82fe053c77581b4a59b1cf40a752cb80360862964c13902560dda963c2c5253647d404c4ff588f23fd2962c44124414b0e0c281b4a583061495b92bf836a4af656187c4a5771eac8fd92b6a56b12dc95a52b980ce0dda95bc18501294ad608c80d289b3136425552b38c06484e0459212a56304740248070a55f08a417152ad85120a34114840f05d14aae15f80968fa31f443dd52a98d7a0e5437f52a783160262952c0ed0d9203ba951c6072543181434f529f83da167a94ec45b057a1694326529b853247c294cc4d108b147c60f091f0a52f178c5c7529585b60a3a949d2310f7e01ba948c0bf09554a3e012821681ef116c43391fe81e303dc00880f0a51b0a44315528b8c42123a944c52d0d3d4a1e16d9202a50b22344388586a3fb180c8fe52838316025293ec511098d480601b81e101224804907524f857e49cc3e087b72436)) (q (ReplayFast.packedGroup 6 0x3c424ebc08b01123eea4e2d09d053a42424dfc6a92749258635b86fa92ab289c99749538c721ddc385933c929f1c24556491d882e1d9a48cc7070e99243e20783ba91c3023472a82bb13991f463be842c8ac7008400792a9099a08622aacf71093246e2240c165277d03464a9830112e902b62b1815f0aaa418c06883dd1f260f4c47089db11ca27041f984811e124c840bc89d7072a1af4380834d0fa23d0412f80ad1306392403689c48fa303442aa856320c60f7447283d313820e1424088e107e6057c7c989db2642275c35e83950dfe1dac2148841144e022c7788f0902f23b5c05c80891d86023479882ed057e26dc1728633265e277c3ab91f71ed912062aa856320c60f741e9808b1de2022476181a902fe25540cf92770902243a2b1c5550116418c77880891d86158c48e87d1035205fc48b819f2102243e2af8f728fa3158c2aa891d20c6023479880891d86034446c87d112960f4449683c512520fcc1c29321128e0e5435e86ff0ed610a44208a27121e3d0415f892105ca18cc9978943129e0c0420b898b1231243e068856311b2155448e90630fa2252c1e8892d078a24a41f99321128e1af41ca8f0905660d3406289608fa3158c2aa8f928c7f14e484b45638ac6155483180d10c7e1f441ef8f0911ca06c44e047d18792155404590631de20f7c4df814d12aa47bc24085691ee512063b592a9090118fe1ea85638116418c77880891d86034431f8f730fa2243c2b18f6b1eda05a40c58961039623724b0c08920c63b0c0458ef10c7e3dcc2b18f6d0316375c6ed81cb035225845318385085221143eb8fb5024203f49e3490f8116418c7788fa31e111f46831808b1de23dcc2aa80d1077a1e4c1e8843d13b623944eb89bf1e120e34351870902ca1b9c396872590f222ba31fc5550ed64aa455f83d113b649444eb4555a0c61c9476b808b1de215547b992a90fa2155495490631ee602347988f1d1ede0a5c7a087251dae022c7788abf07a610e49fc81611e11155683187251dae022c77893fb1fa6418c0468f311e3a3dbc14b8f4108761dac0458ef10e4a3b5c05c80891d86375c6ed80d127f20f1c2aa890714ce29141c283f304f2109c42288411f6a289c8fb8f6d212e2bc43ab863f1ee115568318f1d1ede3f4c9fc83c7011a3cc414b8f4108761dac0458ef10e4a3b5c05c80891d86375c6ed80d10c3629bc4878a4d070a0fcc13c8427140e21144208a2723ee3db484b8afd0eae105c2aa82eb043e20b29fcc9430c36252a7e9d063011a3cc478e8f6f052e3d0421d876b01163bc43928ed70172022476180d107920f847b58169125224b446c83f304f20e142138841144e47dc84b8783129d3c76148848d0c5a1cfc95490631ee61c9476b829101163bc4246862d0fa30f541f093fb0fa11c96831808d1e623c747b793f905221234316872507c20f547e98f729e3b0a6c1a38f1ca7f3418c9fc8f09011a3cc41a38f1d052602cc7a053f98116418c7d18ef0a6431a8c9905323892a45d2902c4952169445e20b931ca147126481550978e161d32840c3d10ed64aa41ef8abea0c7125482cc49922e9411e1c886c704160d327e9c92d12861dfc95489469f9b1af47d44fb580a2014c4164faf811602240df819e9f530e543804f9d891a18a27c9c3e107be2472470c3dd078e26fa3e8c8e1128d1c96246830b8e7e18b2068c0d101c20e4c045808d01120c2c08187251f3a3bc482c81db033a051c8238415210205c43e889208e4b0c2c3928f9303863c227c9cf930e4a0c2c0b581c321953e4e392830b02060344070808b0112070c0cf819d1f5e1064205894b129e24b43b8855f21a91c96185810301a203841c9808b011206a40ce8147082a1064205872502c624844968f93011a02c4042911705ea24627c9c30b0116022408181a9033a102c06880e1082a10640cf872502c624b44a789210726051c3e88f9312961dc42af8fd28fa30afc058812c8e4b123404680891e623b0c7b5816512420b143278f7086170344070808906161c943e88ec302fe245c7d1c1651ed51f4639281db06160344070839301121f440b190cd122e3e8c2af8fd31f26252c1a583470dfe3ea44a382990ef63ed27c9c0d101c202241a383df1f263ea2392c1db06163c24392816b21951c9604681db21463c2418580d101c20e4c04489171f46157c86590d51f5e252c392834b068e1bfc84b894705324c8c7dac91d07a224b27d7c08d21463c2406880e1068e0f7c84b8f9385322472185c08b1de2126484040d183b648141858393022a0cc40a1814106da0dc4081906301621f44046808905c203423e8c08d0112428c8668fae81a302247e68f931f6a00d405c8167052a03443e880909f9b43347f890ad02ce3f32866c16302fe245a831c08b011a02247ce8fdd20b2411c0b680b120c60b847e6c2bf12413e8e8668fa303023f32866c18b02fe4332185c393011602340448ed71e623b0c77893f902860504784836d06e2040c0b0817f122e0f1c1ee830b01620b829fcc08b1de23b5c9fc93fb82d23daa9fcc08b1de2022476181cf0ac2071c7b6818b122d05160568144a49f0a5492753f782d23bc29fac44108864e629f9c78112b5485e11a82e890cf485c02a88671d0d4f1e9e3853e8f931f2444053f183c2483a9f7c37720760eb414353eda7d2) (q (ReplayFast.packedGroup 6 0x2b3c2128ad30ef610a415d813110423f4c565479b85f22b2a214cf9d084b10f452f8563159e0e1c07580ad011a02241e68a41084a10a41ef8acb143e1dfc354885d05f227dc11487a105c2171c20b86e515ae22b45138f6c8853158c567843d14be0e1c0f880ad01d610941038a1f1d8608fc42183cd14820fcc1f1893b15961dfc42e842905f206a40d689f70c7f23ac4b84563887a297c07580ad0116003c046801f01124aa450f856312b639c41f1835f06ba0e7c480893b01da0b844d080c913ee0bd48078fd902d63b422b1cad3015a03ac954843d14be1234010800f011a022456586290efa0aec09882190ac63e8c13281d5016910f605683d1087a2b3c75e839b0dfe1aec54c8ad3143e022c007801f077e0f5c520893b01ea14d406781251fbe07240a68970887b03ac056808b011a02241ec83bf07ae2b4c4588a411276077c48287d912e227dc565814d0ef220da212c9a115960bae180877f10b903ae0758ad30636297c18789f707ea2b2c18c89a105da0f7c1f18a1f127610941758ace884b0e0c2f586a90efe4c2a175c9f707ea08841c180ad0d6e39c437d89010b8e06c4212884514fe200c0a2c06d04a903ae18d8a5f061e27dc1fa831913420e0c56582ed015a1c843be8427108a21044109045144e4fec22a8acf15ae4aa43d38a1f0d5e04ec1f480c503aa375a056c76b1e3a02b452087a715ae03ac1e68ad302620c6c1878a5f13ee2b2c1fc845511ae3a0c7b941318f4e2b5c1e68ad30e0e023415d83bf07960f140f88a5f1276287c1fc813106f61abc19b881f030e289c464932f0e56196456540eb939a02b452087a715ae3c743b5808d011203ac176843b14be0fe40a283c915a610f44d08383084e2104513932f0c6618fc2078acb05d618d411a8ac68c7f05140568a411e3a03ac21d89cd063e10f60568a4107922b4c3d38ad71e3a123404683131596193c3ca89f70c361af47d48639226e3e2412f8299221d05160568a410f4e2b5c78e80eb0876297c1fc82ed0ed6022c0468a1f06f6109c42288411042289c21e8313159627dc22a863915a64cf438983cf0cea0eec49d813b06da0d74064879b018a0514480443d85da297c3d38ad707f21dac50f837b084e2114410808b011a26844dd83370d5e2b4c38983bb081e0c7a075c9cd0042003c21e821b11c203ac010800f139a10f410d88e1011a02242698a5f116e18fa269c2ff159510f6046808907920ef41e38a5f127604c417d82f1134227dc1148275881e0b82056c0ad14be10f41e889cd087609d4458443d815a297c78e8021001e023400f808912a60c6c15d843d07ae086405a893b010a134a4a9c0ad14be3c74010800f139a086c21d88e104eb09d431fc9f709630bcc5654275941603ae4d082fd159502b61d28f1d083a262c05680eb120209d40ea83e484eb12c40d881af127625c42af8fae81d70084007898b015a086c50f89cd1e3a1dac04681db01d612c44b881ad127618fc4a989bb134202149fc827502820c4c55880e313ee29fc54c827909ea3cc24a9c08b0112291231fc08b011218fc4a9829d20a605fc7d54953811602340448fa702fe413a31fc08b011a022415282991f6205fc82e44b1939a02344ef89c481d70dec1f9808b011248e454e853913ae395408189f700d602140a1819d05e226840628419109608845378ad6815b262c4e683f30ed602b44a989a107060bec213884110861e94513887907e61dac04591f70c7e25c40a6893b03aa0f8456987091596186c6ed872b02f612c40758a988c7f072c93b92390c7e2b5a8fbd33323ee2ab24a9c953015a29fc9fe89010a0e140c27e8acf15322ac435e93ff894213129fec391015a02149c181db153209d427a8ab0a1034e0c48049539316003c01082171dfe42044e683f30ed62b2c17f842710821e9451393f9062627dc4a991f323ef2b5c38491f69dff0e440568265010a29fc48085071dfe2b3a9fcc0890ad202d2840c089070e0e1456789010d7a02142d1825f03b602d24c5c98b15953bfe35e870093173c7477f898b108a208482293f915a60e943b59081063226841c193fb0f0e2b3a9fdc6a30bd61b92840c08d21020aea9fcc76b011a1e04567838707be287c35492b5066e17ac0f889a106320aea928c221049d47de3c18ad293170fcc1d2876b0042003c04680891ee60aec3c18fa307ba287c10c884b05f227dc20b898aa10307c47e983df0f02287c567837b1d853f4e0f88ad31f460f7450f8fbb86f63ed635783369f47107449d813107d20c0410389a09dff0fcc3b58ad71eda233c11f88391dfe3e8c49d9333029a25c42af92389f4710741d283e315a60f746eb8a1f018a0dec7c9c6af02753dce1768319084e0e0c4d04eff8ed62b5c7b688d71d06233c41c8eff03520fcc9998429029a0e144b881c312013db638583f3011a02244a9874b13ee18cc18782e49e3b123439f86289dff075449d4823870e1a8c384842910461caa778ca410f4e2b5a761c6a9066d3af63c7839b12b5229674188a49cab2a7472a49c58042003c10d8eff0042003c04689cd0436271272ac103028d376e30d877d0e5d375e0458af182f60fa2537c845108220844018a270276095484b86a90b8e1dac3818ace94c7040c0ce4a459d7a05fc77349df93be0a94503c2992151277e0468f010536) (ReplayFast.packedGroup 6 0x40fa7fac17d1fb31d142a04fd5817a05dc021834701e93f4e297928894df18245374fc780860d1c9ce4fb189b61a7a7d7c0150052084a7d5c33f04293ea605e815c9f4f1a14349859e9f4b1b6c08783769f470f9c0a983ee9f3f1cfc98e4f9d8c56167c35f862c9f1b040c0a14f73868e0852272c10b09c93db61bf934a9dd7059477543a78d560e9a411c77b10453cc61bf93269e3b0a549004eff80663fd20a7c161029d19be1c0866e9de31aac8ec4c9b8ef24fea082c47d0209321664d8c84826b00fc09a4ec786ce4daa761c415267d3a1e032926c9cab0ad493448bd864222f2241c2250905034e15880d2884b17242124e0f807e4eda6edc3811d85375e1ff9096968f0ab49d74ad78a324d02569c38126692b3e1ff933289b3149c26c48a98b9e22a2565c19b082e028a563c60925e12ac63c6938a953b0e4c9c148cb8db6232a4f1c6b913c52a6608181a494ff10241744a6f87664d4c0aa44e5820e138427293cc94bf04e49ab4a458d8e1662520c2b90c5520ae415864a943f023497a47978ae217cc8ef432780864ef2192c327064a1e5a0c7c18f0a5605d40ab40d38c120eb41454007800e1fc43d780d29417134429f49f78b26085a4efc6870d7217142fe49d7823206d24e6d0451075271606d802a937702f40ca852b0aae057405184170e3219243b149a180924ada4c5c4431c1d25c602492bb1fe9254e25b8b54929f0584967493b819e2d1a489c60f0515241635d86fa8ffb1ff440d49018a9a1d92470c60905111f66120804900621f640394837830a4f1a3ecc7ab23f64aaa3ebc4a109d11e9e23a8e868f370ffc38583a923ae1d2a337cec3034e4ad231fc0bd02a9158e323848e89a71c2439644b18d561c2430b872a887b1acc09d44298d664762212c2250c6e22221d3c61d0e5506c635285e502630e2c3724121871a4e3a056c38b0bd61baa010c0ad0aca008204dc48d011a022448982e4804302b4010812f15a6026c0908ad6813702b4010809b02620e5c20681b10667077c21f41b1815a008404d831d026302b4010812f15a6297c3be8aca82431dbc5654021811602241d3802102423b1c7cf81631f49048601083a70242217409882bf13ee1f644758a5f12e206b478a8495218100861d3812110ba04c401089cd091a023449d83dd07c60f5c50f8ad314be0dec3578425057e27dc475897103620cdc0f88f8c83630f2c52083f307ba287c1bd881f047e1e94421833303621a42212c0891d8e12547e343a78ace02b2175c49520ed06c60d4817f0c7d048601089cd056600844e681210636297a090c12107e60fe47784121804227341758a1f02420f7449d4121884a0bac50f8131004227347b9884510861f5c43c80ad09e60f7c1e28ad314820e9c0a6897126622a6436481b126422b3c1ca85210a260d344808ab1018a0e1409041b1835206c454e9080884b00844e6808b08490bae01089cd01160bac212cefd056e126c847433387960f8c520894f15a50bae176837b084e210c43c8845208a20840988021139a0bac79482b71f160ccc49d83cb07c6290456983a70d5e125c3964333815a13cc0af833302764e9406780c9159e2a64290890086670cc4056800f003e1aa435a8333159e2a64771852101d9048607e812085d70bb41bd8427108e22840988021139a022418789f715960bac15b849b1fa90bae162849b0cdd04c60468f3b092a44a2075c7a5103d0086148808d00423cec246862b093644e2010c291091a18ac148808b0042003c25884250436085c0758f8b211e0a5442e8347207a059c49d8313078e27dc13c8a4081d7008400782910436085c14b885d01d62b4c1e48a4104f20c4c4fb40eb8c362b2a056c48d0042003c05680eb139a04c41758acf0852268418e831314be2b2c31589f70efe10f413c84b1148210943d3821b15ae193c1e4863915a6186c8e9443d85d62b3c098842913420c7452f8acb0efe1234075862b139a02b40458021001e023479d905f2272186c1528ad3084a086c1a383e12012059c49d442981d62734056848d011a10a421e862b09623cec152913889630a6414d8f8a887b10a4075800f004208ec10b89cd015a12343158424885303ac246862b15960bac567838b015a1dfc3bc85eb0ee6297c5698ad7268a47bc206870d263a2ac44b8938d0a7203fc4148a9885d703ac4e680ad091a008400792a904362b2c31582eb15a63af435b895b14be0e7c4d089bb084a1ddc99b8ad6884b023488890eb053a3ca2175c48d01d618ac5658131139a02b430d82eb084a268418e83130bea297c4fb8ac70c9a1df431b91d2884b0bac2e380eb139a2b2c30d80ad2552287c357848d0c560084007821b02620bb41be89bb066e4444412877d100a297c1278315044227da175c0eb139a2b2c30d848d0c56008400780ad2552086c266922b1342297c4dd877d222104c6075848d0c5603ac010800f011204c452f82eb0436085c77f81df01690bae0988a5f015a0bac4fb81df0fb10bae47080eb09622732098c0eb139a02b4010800f02622b3c954821b09a62382098c1310efe2b2a098c0eb139a02b4269885c81d702b4046808901d610f452f8563159e1094569877b10ba10a40988a4107e61e6c4fb82e50c6620dc468932f15ae105c56582e105d608a44d0483781d6023421e8a5f0ac6))))) (q (q (q (ReplayFast.packedGroup 6 0x464a7e7c18b24c93f267e4846d1f9d5296830914103163eca96ad2d5042d528e20b8762a9430fbc14183e8a93f1afc92d85a0a20314ec880549d853e0a8c884549ba9323d4c2598ed2a93312dc2578ed8a92f0b94207828ca92b52449219493a92252526b2cd6524865244a494d658ee61ddc3b78d64a92b1df46e054918efe1dd4a4854938ee61db46b054918ef636fa8a8d13d22a212e4806548f86d21a7427547d58ee61ddc669443186ba10c420787d4a91b3d3c02a8ec09e473c8ca45c57d0b023c9240bc817012d52260b792c0a4a70614550404f88e6013c94c925320a91916322823528b50ede29783b6a20f14ac0458b4ca1f343e488352f18e7e4c7a2a7c54f25e1521e0168090a6b708c42bb85c0a4cb1344932935aa90b148c954548387361ae43c986fea9031dec337547f835e1a42a3ec1dd0732041c0a15103842a18c4881547b86fe033419d54798d3a1a2c262505380860d1c10d45798c0a15e2818d03120a63c3a818d4791eee05b4818547982de05c476e54778e160ea23e6c545091d129e0c087cc8187129c08580c2a8eb1aec37f547380c61192099c68b0d3a0ca419780ed01ea04cc2625471856a097c2c98214a41f16cc2ff4dcda41e0b04404c809060937266e4817f1b9951be15c83e6a6b30ac4196c32d06564d62877c2b90b2643ba6f2c2650b3137360be832b065e37246e6818502ba14ac6f252fd86ca0da4195832f02aa4bf481e546d82fa3ea2a33c5f10a49389e195832f02fa05fc0c28df528ce389aa35c32d06560aac9ac546986f62a3442554678a560572a32c6af0e12211442088210f4a04ec55680c5029605eaa31c0ef072603d2a30c2b704be164c9d383e104294f5e031844101124e6c23288cb0b6e4f5aa2fc16320f116d6031844101124e6c44c85b48feb1fd403a52ab8fde06d21dbc0bd076e4aaaa2ec10f09d5516e2ba85bea8b31b1c34f5457836a4bae97587eea8ab05bc7a94345868a165410a5453892a42f2a28c16320dd513e0ca80a28f4f013c3d3544d8a5606540ab521180624842a25c0bd255548461229210a893126ca23c4971ea551161c5824ea88712447b55441892e4062a1fc68909d51fa63f4894ea87b15ec0fe543ba31e125c8c047e9a3ee1fa444048119022491aa1cd4391e360a748725439854a0a6c7965437937a07dc4e75435820e13baa19c3bf02b550c62c091ca9bc712446f14f9d888a121c7ce542f89223deaa16c4911e3d504631686310c0a167a844c171282140260b890089c03058c8444dff9bfe38041bb50cba4be0f9a7f8d0cb1fe146c68e0846b236150ae2a584eaa85307dc45e542785520a22a12c3990285508e5f38be50ba22fa2a10cc851b0e36042ec8c82a83f1b1426286990b3d50765f385e11709506e97e815aa8330f7407953d3859a4f4aa0bc37106be050aa0ac0c102b5254e08d8952a76f085486c930f276d504e15b86310e824a82a08c163210d413686d816b20994c160f6810326094c669879318a26744cc14c9108940f281c84e540fa61e14b43d447358e6a1a7aa06c2bd04760c7aa05c18b26bd50261d085230285501e95486ff0d720862a00c40d0c9d0b461689400943305dc50c54058db21b542ff540386520cb4109540185a60dda9fec2a926a14fee12f926ca6970ca49a553f982be056a9a8d34f09124ec28d1c78d2551466e42893509d6b11e42358ea89d473a8c23c846f23353ab6756847908de4662755d1a31d6a11ac75551a388f2468a758ceb108ee11b48cc4eb1a36a11ac8d24e9fa7f23ac423b846d1d3d3ac69fc8eb108d63a929fcc47b08f211bc8ce53cd8b6648fc9b7864b105613ac34a87648fab0fac3ea83e488cf017423353c78d2a1d0a9dec5050dd12a860248aa0a76f0f240ad53af804a004c07a52e5a5ca45829d4c32906560f921a1c34325714e9635d85210b454e7e7e9815c9fe73abc35f86009d5f18042ff85710b413a8e757846b1d453ab6756846b1d413fc67f884af1fe544e61a391389c6f41dc71b4fe1851e18447f0539d82c606d29c7c4ab1d7d425e2959096a71747042c09102a707092c908536b832624fa9abc42303710e8e16d80a2867f0cfc1d153538c260a229a5c38f06ed4d1614f829521d14d0605f84c4a67f1be42ff53358c9217ea999c78505cd4c9e114826ea5a74e7c96941b3830206cc4a753218d8a1312985c5af0c954c0625084eca5eb10343b350cb897212dc865475b8eb61c7a978c64908cd4a162b792850b554b561ee82189187010446152cf86da0dc4171509b8b0615f484d52bb86be0b8a05dc03f025202ec07752ab82ee056a947c10306ed49b60f2926ca4ef04a405d8112a4db0ab41934aa5855a2a92935c8ab26021192934c40f05c53f1e1568fc6a4730b7c49f45b5919600aa0dbc423036d097612e85b50bfd480615682868fbf045c4a7816101721f7a8fbc1810a7d1e6641c8798a3b3108c68851d38e8e358a89cc0bd02ee4db27d4c52b1f5144de25c9366a223108c18447a38f4644440b68173209144463d1926b1fbd43ae10892d4a1b300449475097832a423e051801902b94206244862ca0ef1b6436d905f80c6119a289c51327fd417630482ab0c55137e02f819909be02ec0958112a0a743640b98ff6a09f1b64233503f89424ea281ec32f0656056a804d09902d6) (ReplayFast.packedGroup 6 0x54ac1528e3d2266542c9a5552b9c1244249a5829d2a16439aa4ed15d053a0a9488c8a3721d9260e7bc84931ea508ce4c181e904660a1a9e8d49d1ef20a8478f5289a8960edc9444f17852e3c5a4c1c1e9091a0a32458c8b10136260a118c34b01b603941e883bd07aa0ca436c94f7269608c4a94848d0e3e262ca7a89831161123624693d0aa53122c242802aaa4f18048f585f8aa4b021430040a5881602940ce41cd88160734052c0a5087d4d169a28986aa471114194934b00b607ac0155521a97610fa4e2c34703de2712074c39301d2147c0a1551f9e1654762488f04a8a3514485b54f187aa0f44318525d892a406278cd4f11eed3bde92e8f191dee12548394f1982ca05ac78742459c863d1c1228f18a06f40dc0b581691dc540de7be8167206d546e24a90b6a7ef3b5c9fb8f6a875712647aa420387fa0eaa041c5c7072609bc91e808300fa082c10195172a32178c4a489470055546649e80210055545e498893300554cf631c933caa2b22843345297810a051a469c61711a619aa6bec6a70d5a302a5fcc5eb02612f8e3c986009713140437145e797122f8c2f68bf88bbf177c2f38b8c97f735f45fd85e7252d2fee5fd85ef1711544e2e385c1192d35f66be8be29af315940a1485f90be35e20e2c1c52a23102c0d0550f881208cc9a551e3838a478aa86d189092a3dfaa85c08d059607a49e8828eaa1350843bc876d1811541e0f18216aa0b125483755038a02251a093c53b024d54067918f56a9ff112c8c754fda30212647ab54fb8162051aa67c5930c0150866038c0b0ee6303a6c1cf75092a45fa64cc565028d3216a679421190a175c2f78c9897cb2f946c1537b8bd64dea98ac62d21024c528f1c40b23c52f965f285d70bde2e2a5f2cb850bb22f925e4cbc50bae2f22a7cc6d7081a4d2a126c38b049a396c37354f788121b6411a934aa99f50846428db10bb6327a8f1d41b0339360e5f48b8f0bb6300242fc85f29ee360c2ee8d809b5b15eca6791e29afb2e142f28be89af335e46be8dab0bd236b26bec5d70ba636ba6bccd7d1af217446bd54f78bbe178c6d8541ba8360552a7ac23129e9533e2f285dd1351478e4d68aeb0bc22b4264bd4cf23c636bc64b8daca9eb08dc4e254f389263de2a78c4911ead4a16a2286a3250953be7bb8c93892a4602640cc81193217346414c818b9e179c6c04c7f990231fc2ea85ed1af131fe6408c7f0ba6324a640c5c90bc2177c64052859cb61b8a8f9c6372509271607289c4845708ac8f954ed8e160a84149872b26f249da974c70907fe4cbc3cd88cf052e4ba29ecc39d133202149ec51e187ea4782a75c6f50bfd4aae0bf88c12555191e24485570c8e105c2af8762800f0614960800713ad53a6235885881ef015407b54e78df648a435b8628a59b061496651f3844e00aa8f0c2f123e6478421354e58ae2167aa71c1bb0fe2538643a8536a9bf032421e54dd8e2a1d82a6dc22905d1488604492208213212420c819f034a412c084815aa9671aa495a873ba5d222ba39ac73525461cec2c886308e6b18ac31685910b1a1cd2100c03100dd07ee100800503f53a3e74790ed296639e2747ce8f22b6090475c4e8f8486091474754d98b0615fc8c054d7994a1dcc654509da13a42ea2b9c57303dd53262a592dc8d271a643498530a137426c84e90de988f1a14a644c2d988a30b431c8c46a9ab1a6434384c4a9a7040ca68c54d0341325e2ea8c96a99f533ca688c950b963262a68c5e50bb236aa56dcadb0dc9533e2f585d10bba324a84ed4cf213a160485e54cf8afa15fc84954cd8bea0ce2a65c6352981532634985a0a98f18cc8f254c59d3e45e40828e968223232c015845f022213baa61c63929831d2c33888d39142234a2bbc2310aee07baa5fc5e7297b07dc87c4ea988a63aa2a5dc36b06ba09b2a5cc64f0c9608d42e054b7805a08725e0c18513ad24ee5e080cb12752f0658380cd17815246235935ca6fb00940ae511d85be028a56dd37d0ce11cce384872b26f22ab2397c5e503ee5202216c6930d2a13c41b885c488571cbc33a8732839b102c0e681a4869f10b41a7842a95772ef417b8c0893ff27fc54484ff14f527fe28384fd1575274e3548adf256926de213922d2569269e3ba8777193d261e88e8ada9307260c4db898705e6269a4dbc2fd05de27fa4c1c9d313060bdc4db52439aca490ca488d62a96b0904a59c24b21f151fe2c190f89acb1d146b2547d870a51fa3efc02f0fbd29be1588a6e90470fcc41153f185264fc2a3dc51928f94bb605e92eca8ef1ad4a3d527787fe51da1a2c2630689016602c92768a271aec28954a7856a4e9a64dc38b19353b0e0818ec2a477043ca53410b821648ea94cc715091d01de3e1824b00ed49ae239929890cf11c4433414f82fe053a07bc64f0c960af42d280f69f53017493543b9832e0ee47d454b1806209040394dcd8cba3732a57c64b1056412a888c66722214cfe237929c9303099c2d9898100ca0c4c99f82d0a95b108c5ec54ab88f6438aa54c46126de40faa53c54b207d35666b68b5f0a0e366a6abd4a71aae35643be8da49aaf1dbc3bb8d56a94f36746aa87711b3d4d161519344a4cf0ab49335265896e12bc813519799ae337427b8cd8a32713fc5ab5149a292463c8cb8667228945268c991430cc245228c9c6650cc6)) (q (ReplayFast.packedGroup 6 0x1b3419187a5144e342c93b8acf1bae1d2c5db8277029614e431981c505c62ddc10f822903122e341c58e5697170ca41c983d5077a0f4c1e88ec903ba03a43b584330f162f145c58ba517362e9c5d486a30e120ffc5e388ad144e1d2c22a8635172a53dc5d04bc7974a2fe45be91eb17322f1c5c44b8b97160ca41c983d5077a0f4c1e88ec903ba03a43b584330f162f145e88c0b17ea303c6be8be5115a30045c891eb178e2e245f54be58e160ffc3d28a271a161d2c5dd863529ee300a5e8c7090c361cac6be86a317e52e2e194839307aa0ef41e983d11d920774074876b08661e2c5e288c5117e231c82287a511422e2c11d8bc918021c2464d8d0b177253dc5f28bd098031dac0ee80e91d920f4c1ea8c0b1af22fd25e8c2fd1936186c6008c0d0c6a19aa5e4cba519362e9a5c5c8bf144e0ca41c983d5077a0f4c1e88ec903ba03a43b584330f162f145e48b8b17522df41ff932f23d618d45d04bc99722303c8f583ff0e161d2c31a8c02971722fc51387a506520e4c1ea83bd07a60f4476481dd01d21dac219878b178a2f245c98c4507fe4cbca7b863517152f2645f8a2706520e4c1ea83bd07a60f4476481dd01d21dac219878b178a47ac5e48c01181a0ffc31a932e9793231482286a3178e1b8c2799296978f17a4a114bc5972e2f2c5e78bd1178e2f3430d87071afa1cac462904519362e048f58bc517922e22622cb93188a2dfa685c27907f60ea2622c27924ed310617e85eb1af222b445a8813100a22846208d0b29ee350c31a8670988317ac17e86390442100c163866b05365112616c3d507fe1c2c1018acf1bae1d2c0a58539038a30b462294f70c6a31026bcc3d50d4e2fe409885ef1b1130fe38587a5144e080c5678dd71af230fa71ccacf1bae35e60a58539038901e60ee839300f235e2145c6ad051501e61a380db01ca1e2c219843b03ba3b2401d86c707a20e4c71c84f3028e021403c88b1046217fc6428e3b2a46167a788d3f517f538e61a38393140e1e2c219843b03ba159476483930652051c71c805b046217fc64291b49d931e4ca424dff9bfe3c7c7a182931e6537fe6ff829f052a439a6ffd0ed053244626f3c6c70b4133de862945f1ec1332ea288f5297fb10343b2422f8812543c1174bfb888a4c542d04bef881a1e2421f4be39c7a3c14a2a8ed291d31e8c4748ef31db205847854b9f8e2e487a51bceed1ea605a476946799e9a1c9c7a4403b8076076407442cb89323d1212cc2590cf23fba12cc16502de3f6a01dcbef00760d1c06d825929e20f441e983bd07aa0e4c1948a0717f628dca428be305964d947c142cb940e07645cf842f26ca0b2c7c38ef70e4e2ff25cfd3651f0e3d1c87c8727054233da51bc43b08661e4c9b295271e8e3e0c87c8f57054228dc6728535173d2fee1c9803b068e281c12c94f117f63c6c7ac8be323f12feea78803b068e09647918393140e2f8e5f194850c012fbe12c94f11ef2124c12c8f52946f337c676844b19ed23a651b88e91d9528de0b781651d91261e4c382a11e2d1fce7bc81e789223d6201dc1e703b20964a78841d022a0cc47888f791eb23b7c25c803b02de035c3e787f30375079e1c981d9027e01e403f899904b20f445fd8ccb17de0dac219842f11f2379c10b8a3703ce51ec23195131e8e0a5c79b4de791f24d9487c82a11e8d2fbe5fd839303b204fc03f899904b253c41e8900926ca0f441e98de71eee3b747ab9031269612e4a83950117dd332e5fd839303b204fc03f899904b20f4466584331bfe402636a86bd2a564d2a6ffcbfb03b2266412c83d107a64d947bb8edd1eae40c425c8b9a999723e49b28f1897f70764a0481d913321802145c4d326621c1c6654259a9e209640ec828b1bfe266424d8bfa9c7b38f480c816d216d38f60b881731fdd2fee1e883d30c022fea704d03302da436a5fdd36520622fea6ffc28b04b253c41e883d3077a0e4c07280db068e281c24d860103b22fec6f6863f2896478c050809d26a254a42bb8c9721be05c48e54bfb97322e7c5cd8bfb29fd37b6844904c940f0764042831d19325482165c0ab28350a2e24c825905160764a7883d307260ca41658999027e2fec03f8a0705460a9414e949d085e549c87c8a372261281e1e98bfb0c02472a165d4f1077a039406d834727a2281c884915d059610bc00d950a940f0f441de82a5053a37b2145c1d929e20f441de839306520a2c71e82a3054a0a7450380e501b60d1c6f6d52d1c12439c21782332695281e0ec8999027e01fca4e842f2a4e4d94818428b83b253c41e8839302e205cc1458999027e421c6f68ff900fe10bc9a582a52a0e3fa2145c17103b253c41e883d3077a0e4c07280db068e402431f944b0816478c2448a0701420a9414e828b2121281e6ff8233140d421e0b881731fda0a8c7fc500982e24024152904c9c7b53c41e983bd21b647a40b1816d0816421c31f903285970f441de81f1053e0a948998e3d22ba0a1c21782cb269554b69e890eca3d353c41e883bd1c7a436c9a5816d2066039406d8347046644ca7e6c70904064de4269425984b2148c8f4425984b207647e642598d7a1b541e88393065210ec217825925524d2c09b807f2a57541c1a64fcd8d7a0e4c2918fcd0dfe050c2198789010a01e411885fc99f7461c24a8f7c996732cca7b8cfaaa17) (q (ReplayFast.packedGroup 6 0x33bc3b6808303122b3c0b2816b1e29062641d8839208a233c0c48dd7045f14e42b540a583ba03a41de83d119820c8c7648ceb0d9a01e41c994f915ae071410f8ce3183e0ff410180ff0f31020e0ee80e9077a0f4466087091d9233ac351807907a60f541c984d3118a22fc82287a50312080c0a18147183e036c0e680a514b6478a03ec07903ba03a476483d107a60ef41c9808300fa08bc6298ceb1982326c351877904631c94269422f87260ef41e983d11d9207740748079010601f401d86ad045e1034a7c8ad7087e087c17681c504621de41198c9b071617ac45a88af100a0b2443c824f09a607c4661925f09ee03146954233989a3f346084231845e53e410f86ad1d9200ec1e883bd072631646638cf306461c24369849f1846080c41d883d10061a04464856d09a61cc433086150462497c09f81f100d60942118c6c7068e16820e2c40d03ba15340e68765038a0edc09f422f8d5a3b241e883bd045e331c683876f07fe4d9c31c8635196508be3bc828b118a22fc82287a5144e326c62e8c4d0e0e38e41018c10810707740748ec907a20ef41ea8c5b1a0a33b4664838b0bd61a9c0418d090ee62e2c45686e481070f540ee80e907a233b47648d050d4e17ac1c589dd13b601e41c986d7081a53e456b843f043e33d417684f71cf61ba403588ad027e222c07280db29ea337c1178cfd090632d203ec1dd0a6a314c6758cc119361de438488ad0f4a289c1018c1f081610fc71c8cef0a9a02ac084407983ba03a476483d1077a1dac21d878b00f2020c5c4807d0a6a08cc11886d9046e314c6778ceb1982339c64d83ff0c6a255445642378a6a0f441de83d50c361e6c6fc8e17116205bc8408df3289637ba118c23300f2020c03e853517121e2c219843b0ed607740748ec907a20ef49a5821f046e01ac233861b0f3622c41188c6b1a7a326c1c585eb145d08c64e286a31b4608c45678d97107253dc46784551a3d2716384872b0e6623141ff90451b46326c64848b182ca05ac781479b85fa0bcc6468c9118d6318c35194f725d218d4644446798a633bc6758cc119360e2c2f587070d460ffc45688b5115e289c40288790e960954126c6590e5508de219934b07aa0f443c5843b046622c403c808300fa14d45c481dd01d23b2401d86c707260ca40a3813f0a32039406d834717f608bca7a86510bfe321411b8c53195e33bc17b863922c508de29a823705fa0bcc6314237a16205c47a3423383ba0e4c0428c9884630ffc31a8acf23ae4cba03ecb890f1610cc21d876b03ba03a401d83bd07aa0e4c194823115522aac69f8da50466323c8f5820b208e366407280db0c6a08ac3cd934b04da09dc347807d138908ce1ea81dd01d21dac0418231077a34fc3c58da5187e22b43ff8ec91b420f446768b8908660e4c0c482fd071617ac0a3806b04aa087c111934b0db23662118cb890f161dac76483d1077a0f541188cc91a8e35241198c4118d908ce1ea83bd0462293c7648d47149a10cc21d803b07260ca48f5820b208e350c07280db1a6e08ac280934b04da1b6c09b8467049a3502118cb890f1610cc21d876b03ba3b2401d86c707aa0e4c1188dc10d4e08cc9a586db0db21a3c6d48db909ee08dc1a3859f280a09b46c88467026e09362298e34846f3b241ea8dc107a2342401d839324be411c09f81f1195201ac17e8223049908ce76483d51b820f44684803b0726087c1199047027e050c654806b09e60bf49ca423386e60f5457e8aff07a234241de839301ca036ca7a822b045e08cc6dc8ca90ca234a431b82fd04f2447a118cb89010601e43c5843308761dac0ee83ff0e162e2c4568b9b0f361d2c4678839159e080c0a5816502d605a41188dcf269608dc1148ba0846f0f541e8878b086610ec45881dd1d920e4c1b98237068e2f1c0a3855b0bfe32140e290f921620a4c6124bc7868e036c072878b03ba03a401d86c707a20f541c98329026e3c441178ba18ca23c4a11bc13f1ff609746428ff68463020c03c81690f1610cc21d81dd07260ca436c91eb269608dc1188e4097373b241ea86390c6a2e6c6bc8d2729ee36da5cdc03b07aa0e4c5cd8d21193a082c114808504d92e6e19494f723d6319a5c5c7a5144e30b25c4c08300f21e2c3b581dd01d23b241de83d517162e2445687a5144e2e6c29a8dbf185a35125cdcd9f1a761c2c5678dd70406052c29c81c518792e2e6dd85351b352e2604180790f1610cc3b581dd01d20f441de83d507260ca44a18b89171653dc5cd8535191636541148d6d2696175c36d86e309f6364a5cdc9430ed636746d98d890a02175c3714b8b973614d46808ca11a4a36fc6a291eb04f22e2c6d94b9b99d2322c68e8d9f1a7647ac13c8d95171718ec3cd4b8987aa07740748943010601e43b581310bde2e2429a8d6c97131dac0ee80e907aa35e46ce49438d4e1a8c6ce4189871613cc37386eb0d4e1a8c2f78d7081071e2c219843b0ed607740748ec907a20f4c1de83d507260ca45e28b8b180a250c5d18c07181225143518709031222b40418bb704f21e6c31d8bff0db247ac9a58b8d29ea0e2c0a184f30dcd020e1e9876b087610cc194839307aa0ef41e88ec903ba03a43c58bc5171630145d18c09180e1c240c488ad0d462fc401d94f717362e34823822901b62f9c0418b8897374dec098418987fe) (ReplayFast.packedGroup 6 0x4ea0e0c35d06c207040a981a097a350640774bcf8e7e0ac498f4bcd871e0e5c10c4bcb8572414a4e9c38113a52f265e2862c978f121c3164bc58e721d044c54bbf83d20b544704811852620425dec24100622e2a5dcc36b06ba09ca5dac58103f915462a8945c9113088417b94449027089431d888889770b2443c881309752ece28e91a2975f180ca734bab8a56055a5d3d1a3299d2e6e2a082bd0e8a193a5cac05d010d080e3848202968f0e5c114826c912f27ec9c847e1a1b6124485e461385461f84a2943b58c260ed493347e185222e6c1968609011a2e5414f8495212649242c98ac70b2e0af485d83a51bfa2d1c1da8b812766262c5d090b9091e12a425290b70fc23e8494390bf2416225c736802d2706417c859489780ae225a3f0c16b254e062c3e087e102a12e86293848e96e716445b9862c973b12949d94b9b852a2e6a5cac295172a2e6e24c90a4972f136c271856a972b18249464b8f8cba092c9f0491d8e8e346448e8d8a8c830b0c3a3864080cf019c2dd846490230b0440847bf8f7e025a404c80927e12e065c09042971701249b887bf24292e262d994a8820304040a14b81892241225b9c7390d3d2dc63c0931c8d2306b43484afd87361bf2554c39b0f26229a526c40d209528be20a928e93b7127c06684be920b147448249cd8d760e8429086fe938b51dc729835292fb0e749ec8085133207c41b8866f0b8e09ca093c53b080a049c48c886b11a907161d081c492ab054c4a1c0a1033d22fe35e8395069922c64438824914f1aec28e86fe833b0a0c1dd410d821a054c208837700c20672091c0fd093e033426b8e5f0245227635981f7177e094a250c4a126ed20f6356813b104e061c43088c9097a204e33f872c8f375374772862c8f330d1c07947258b8e18cc3b5865b0e8e3b946c58db50bae176c6de8a1119450816059820488b711bc22d46b181723baa340c4950922377a2cdc25f042915b62338dd0891b37642358dd488cf1264710445f92fa06d21fec32b065e14ac9d142c78ace10fa152d3d51b210a2e6b294951ad109462d085fc846f21e444e42059c22124470a41cda53647d493841c58a461bfa074c9cd0dd103960728b8f17d217b460240e581ca2e142f48b8c81cb17bc2f58be681b7036c889829d1e79036e14b82a31e59020e2228487053501e610882050d8e0ca4875848d2a521c7c4c5403b872600ec03c820b140d01f6295944a80f30e4c01d80db24be01f42c983d107aa42040ee814307a601e409f80831d920ef4474903102b232140e281cd29ee137497c93c880fb0e4c0ee80db07a201e401d925f010601f41de80e501d202949d540e981d208dc14e8e08846f40140b690a481d305c40b98e631fd503961c981dd00f2036c09f808311d2050c0728559039903961c981dd00f200ec36383d3077a0ca40ac852d0a5e029412886d925ed036e1a3807903ba00ec3638393054a10fc204828b0ae2168401d839300f207741ea83bd07a21b1c76480e901060d1c11b82a5087e10241458571081a0dac06d80e50652034c97c85730c5a4c542e2845f091908de36c868f280a321411b859a854b0e4c0ee82a50a3253ea145c347010601f40ee8ec900761b1c1e883bd07aa0a2a152c34701b607740748ec900761b1c1e883d506520a9498a940528210a2e1458250854b3abc0a4429b8c5a1682145c5ff190a43e411b82a50532166c308913484a3020c03e81dd1d9200ec1e883bd07aa17fc64290310d8e0d1c87c82371f06166c14d86111e6d08de840944b1ded020e1c981dd00f2029403e83d301062dfc5d783d507a62eec1de8bab0e123b245dc86a303ba03a45d880790726062445688af0f4a21e411b82ed087e0fc420683a9177a0a5c3b6872a846f077407483d317623b245dc83d517761a8c0c488af10f20b2445a8805115a493428085ef07161b341de8bab0e120c8c03c803b0d8e0e4c11b8e7b049e01ac0f88147027e14640628bb3093e229c25f856d08de1684358861516e61cac0e2876d177908de1ea83d31776087c11194f9176a2ef436c876d269610bc42e408380fa01e40ee80e91d920f441e983bd07aa0e4c19481dd010610fc2068237180a2e34a8482ef10b908de179885d2a125084119c76f1819020e176842f046e08cc6058bcf17ea2e446be822101062fac4568188810709e41fd87a51026342c93b82c70e0a020c60742338c3608cc5f98bcd1afa1c2473f883d119214cc39842338ef208cc5c08e7f26f22f42119c233193508de6028bf1180e2e344a18be7031208ce35188ad116a22bc3d288a110f239fc5e587790bd6186c5e2872b0cd61c14041c6330ec501f603c81dd1d920f441e983bd07aa0e4c03e8ba5174e2e5c5be86cd071602945ca8ba31792020c45640a588120c5421f4083944e0c8c22a83fb04422ea472b8ad7038a2e7407f8b7080fb0f441ea807d1a0201f476483d119fe01f41e883bd198a020c03e83d118ae1c2419186cd0d5a14d41e8838b014a0ff4101883b107a2324269876d046653e456b821f105a03fc678423387a2340a0c4c38b0a0217bc37440a58d5a14d41e88189046602946814233907a2324269876d1a05062603c83d10726071461040a58e121db499888bf144e38e4610408380f207740748ec907a20ef41ea8c5319d633041c58709014a)))) (q (q (ReplayFast.packedGroup 6 0x161c9d94675802a003c31087cc8b130dac2e0882a8b0f105c1b58015001e2e843cd85870b8219322c3c00f001a118c25292c489ab1b6c3888b9c896302142ff444d8eee0dec213884510822084513813b0cea1d3221ecc811af632542ed8daa85b30b6430783ad051d10a63048628880302144ae43a783563cc21a9c1f50c3a1aac2f281b1116a22bc44388790b0e19f41d3434fa45a0fd2102c2050d0237ea19dced102de3d0a19acf01052e3c0a18bca090ef62812186c3930425080e25184c483a32a341a741c38d4e4ef2086c39b03be1e4c19a810d1a361024186843e821b0cd4086879315fa171c0ef81d116ba0e6c18b8c871b16088417b838907b20f5c1df83d11b222fb469c8d2f019225bc40f88250f4a2014101824f1876102c0e1843e862f0cd4086879315fa077c0e88b5d07360c5c4f185f51b1610fc6bf8d85077e0f4420586d1044a109469c8d2f1876224c1bf8c24866b04343c98afd0b8e077c0e88b5d0736338419a89e30bea362c6bf8d8506a6346c212833b111a364411f83d51a5e0dfc214435388120c4421f433b8d561864112842523e622340fc88391a5e39fc19d433583a22d7464383890736077c3c98ce1021a1bfc2798afd0b8e029468d83351b220cf469783d3077a2fb469c8e7f10762aa428b883f1ae635dc3568535019634aa19ec6af03e60cf419b433587120f6c1ea8bed1a5e03240f98335067b4c44636433b877a34e2117c14b155907661888b4683a304340de41c3863a0c6c64381f319c106f63c981c4830f0cdc45891dc821b362c0c38c870d421af469786b91afe1bbc11783a1021a354c0e1922f0b8e1adc6c8861703ee0df419081d9014a346c17b8221049e4c343ff88010cf6100411f8143018a0cea0c3c10d1aa608bc0ec86bb1ae61af469781bd17da033c117810d1aa60e8435c8d7f0d42061c19e81f103f2338418b81d1010a54820e8c10d1aa61ae46bf86bd1a5e08bc35086bb1ae606f45f680cf030e0cf40fc8ce1062e07c4376808504e106f635e8d2f045e04346a986ef0d7235fc35081d1087a33840fc818706a60cf20c3c81f104a061c44588871192070c0de443d821a0f5c6a941c3821a1e4c6a941bd821a354c11783a10dde1ae46bf922f0bea16246c58d85062e109421f84091a35043611786ef0d7235fc35e8d2f0d7635cc35b8d910d420dec086843d1f6a2f9406281f717da321c0e193a0821b06f461d86ef045e043491786b71b221af4697837b0d7235fc412823f030e221c42188c90b12362c3be84b10d2234e41e58bec83a71df418084268387021411741bd8dde08bc086922f0b8e1af4697837b07421ae46bf868b0daa040c0e18f8d028e031403581bd1912321a0deca2f1139043611783a10dde1af469786bb1ae6043406280cf17da074c61d81bd1f19074e1fb86bb1ae61af4697810d019e2fb43b586b71b220dec11786ef0d7235fc0e98d8b06a6321c0fb830114463ed21a9c0c5191d0436376876b0d7a34bc1bd822f0d4204ec11f8843021a30ec1fb842705da362c17c83011a36321c04282292479043635086b71b221af4697837b0276061c464876b0d7235fc0868c910855043611781030ed60e8437786b91afe1aec6b986b71b221a1434586d515262a4429a8bed038e3e346c584b11a7210440a9810d06ee0eec0f491ec845f1bbc35e8d2f0d7235fc35d8d730d6e3644350868916ba08bc3b584d51aa64cb41a98827035e218461d8caf1aee13e422689da89ab1e4c1174353a65a209c11f925910860d4ca3e8d77195e30ea117c7311aa62d7464e822f193230ea117c6bd1a5e1aec6b986b71b224cb440f924d0dde1a246578d7709f2127c07e822f09a90d4e27c80fd06a532be087942a993b2d743988d531932072c61d4c998d7a34bc35d8d730d6e3644996823f108651f43be8d8a8e631af46978b5d0d7635cc06686ef0d7235fc35b8d910d4248ac4b78825030e221c464858907ae0efc5f68d390a6a1c243988c918c2e362a2c4c5c70dde1ae46bf86bd1a5e1aec6b986b71b221a84670861d03f2161c2c4867d0ade1cc46c284af0bea440a377c6bb1ae61adc64886ef0de24f3a648c6bd1a5e36443568b5d019a0dfc09d882710c2145c27986ad1aee14cc6954c8f810a0502644c39d1911323635286e4880303e408184011cad0fd61fa8426991717ac0f9866e945f087c1108a2f1a35322608181c3252d10062008c3a98db0bbc9284c6b8446176c1294bf78da21b4c5fb4c67803e003c0764c639fce059c77e4c459fbe059c7794bf3a7ee059c5f94c41a2aa028a4b7c37f1f2523b606780cb11d9237e4b7897b09fe237a61fd1b5092245e224ec49d02ce3c140b08eec987b4bcc3724c2d83b2481a612c0fb10692b7e56f8ad298471b6411a83769843192c11a864e98234d6c2e084450055303e301864a981b0f2c1474677a306536487a458b853e0a4c79645898b1219dc2c54c0b807a07f22bec57d28fd2ed601e8bb4930f0afc16191269147261c9a28f3911463c92417c37f105d261e9a28986980f124ca2442cf859e509a601c73f068e0ae49dc4bcb868e4ebc5e543ef868e0ae41f74c018b724f2a5ffc4951ccd2fee14f82bf244d2fe636d86d908c105ce239906c82cf059c0b9950497eb26cc9f14bf3a05605ac7ee4beb86c20d740d24be5819e) (q (ReplayFast.packedGroup 6 0x5431585930be636145e283671c22382c70181331be209b414984b11925361636b8e131c0a38341498d209aff121c2fb862a9afb0dbc1b28bc499c333844da8d7d1a3e121c014801d13523514204840b080e4be44c480a3051e18e43774ce199c2347c00a86d7178a0f64708832d1c16500c7018293130935f66708d7186c6350e1ad8bc499c3347c67489b113521de43b789ad136a0e6c0ef8bee8ca733a43298ce11a8610741cd839719db34fc67689b09a8733a467e8d7f1a8326a44c9877d136134fe4d4839714d1194e6708d3f03ae347c8a18ce9090e350c316862919fa35141b58d410ca5351668f83328cfb121c014867c839300740e480a28cfb0ac41444653934a121c014801d081210342058407131226d432980a3051e18ec33e4d3f888a110419c85c106be33844d88ce91352350c676c779135933860eb8cc99c5638b45e246f3888a110453283391325196e24c913e8bb711142208ac90672268a2ecc015004e03d454d8a21127a13540678ed28b9f145c2a484e883af173c2e38d1f19d2121c222844119c21764333865b1c22451c0eb94e71a860d7c1cd86f30b82262c3258a650e1a1df457141d79a3e33a42ec86671c22171c67081d7178a33f22c4cae10bba2b220ebc5c71a3e33a42ec86670cb6451c0ee8ce10b9e111422081d706be0e5c2e08cc915c107762438445088216220ebcd1f1c2233a42428015004e10fc5e28bc91e7a0f441df83d703ae07740ad80ed09a917662e385cf1a3e11142208add067217041af836b1a8636b4676833314d1173e2e785db1afa33a42e38ce10b9e176c2ec85a51a3e121c69f86670ba238446b88a6d15a219341cb822917923506104826e9a7f173c2ed8aeb0bae2a1a670c4871a7d176667085d915d5176e2e38d431afe0e6c53485d51325173e2e38ce9090e361436a88f929ce35046a18d7f0de635142e785db0baa1df44d186271361176e4d485db150d173e2e485cf135136166768d7d8b9617245754ced883a347c6748d7d19d935fe1cf8d4299db171c2218aeb19fa2b443338d050c4e38447098cec9afb10742e38ce908861b743bf86e10eea33f45668af30c4e1b5c3868f9d27660d9472e8e1c9af31b5c6bbc70d131535ce0668ffe862f0c5c4f54d718882451c2d3913a9ad71ae42cf4d698052005447c89e3042535265758add0bb317644d44d47940228143bc8a089a8b11142218faf0b3e4a826a1c48713561bf435c86289a830d6c34586fc9a772a2c2f589969a3f347c67484871a7634fe7168d3f26e638ca69fc4411c361b642d3865b15b934f6229916c9a3f33a42438e551a3e34ee2b68c909a3f121c15b862d0daa1b5c7028d211a3e34e66828af315d61dd45344d1f8786347c70682991ba534de3868d0499fb33f45778aeb0ef629a2697c94d128a34ae3bc89489a532a4c547876f150d349e3868d259a0a2bcc3ba8aea9a4327844ea877313b1347e243802905560a32682cd050eee1dfc57d4d1b9a361ddc3be8afe9a372bcc3b88aee9a1301b44844d0594ea1dcc5364d0180da244267eccf514e21de45364cf58efe1df457b41d799ea1de43be894903ae29b267ac94d15ee075c3bf8a7099e712648904cf1893242da676cf9d0e1a4eca5e4c487179133ae1cb80a499d315746748586973b12145ce4ce9892a1572673c4850aae14649fa455d8aba3d72671c7a90c512a560168a9499c317442ea89ac999317ac4d24cc5892a45ca661c22d0b8932d696d8a589967038c28f84c6993b2b344d185eb15a1326625988fa9927239c48f80c91379324624382b71791323e53e93f511ed321e35386e299030be442e4c3ba30e12cc811492586c2249242ac8550a1121b6284919b10d9309630483b305624df41464b9d804e055c1e5815c968f0ecc1589354951b138c323893e946f0ad43164a2f81e24d040764a238b263c6249dc4911eed23262488f50913b12447ad479b89324602392c49922fd19d624c91848b1f1264749458789223df22aec499230d136651b84d582ce157480c42119bc6374a106c20d002a003c00685930c422324108873f09aa0d6c1b389ab190a28f4247854308c5135639c820d1192084439f889d0022164c31093b30f363214a73851d09b1084639f8211119201042c3858f1c8a374423a84d51e9d163e464804108f611b46e184d51c8d161e24a82111192161c020858f0b26188435f893b12ba16f433a84751d3a3a543928e9a8ceb19d48b5493b88ce135233ac6bf12ba16f48b9872522e1084633a893b042220963408dd084230054007870f0c42123c10688c9113a161c10880430b1e164c26a93b312ba16f42969041104924ee0218ed909223b4a33ac49508ce0834464889d0b0e08440218015001e163c2c9862109aa25742de8c8529ce14749e78567091e1c3c9d984990a5a40640bd8674904b3214a73851d279e24ec412495d984228f432548c98b26232226ac00f001a188426a8b4c91933c64458c4991925227636c86d51909224e24c8e44911b461424a8f7a907f406424a8ed89073126476948259ad631f42ea8d6c8f371b6400a800f0c42123c387852727651d3624c8f5089ab135423147318a524eca388c5c118424f22377d1470cfb261c7e2467ba452321233ac16712762f7a2c3c7830cea1c3436b858f0b261884313876506ca) (ReplayFast.packedGroup 6 0x33a49e78c2d15d610343b68af2839350ec099cd1f03920a0c2048c2d03ae0b1c26a81331c5638b411d8015003a2f2415c94b5010e3a5a141c2c703920a0c2438445088207743268d4506be1702141c2c70506135467481d72322197c33e84b122450a0e0e48d1f081216ac14182e306be02a421f4283886a16ac14181c903ae0b1c26a8133047600541de8ae5296a029c74b45ab83ae0b1c7158e2d1a3e121c1728bc50adf0ac43164435890e00a4158828c86a3102417142c78392347c243856f0c5216441a8839b0dfe10d41b282c6886b121c2b786290b220d440e4839b0dfe1b543168d1f090a262c1df871f0ace2fba1a8c4870ade18a42c885930c5a072426a8d1f19d2110c21a83510b561ea415889f686a307240998d1f06ca26741a849f7890e0dbc1b98e0d26e638cc17182c11a8d16ae243862d077e121438f840d066510d6243862d039233a400a802706c60d6c1cc838f13160f5c21a8e690b0b03b424e8d2e8adf04cc11d856f13ee35c40e483d509aa04cc2c289d5145207cc7018e051789161617e82f71372077c052456f87b2072626a81c9026608ec6748bc70b5615bc4c386d714d233f417b865f178a189c4f593351c6115be36a8bc705620ae426a81c90266347c53482f713d62fec5e2856f06ca0d9c2c24bfb839216ac5e382b909aa04cc11d8487002a007422086290b22295443881c521e2021c1208e908b57075c6748e2d1c562f142d58cfc978f13540e48bc7026527de014801513ed2f1e4e182fd14d1238e24c90f489ab121c26a86291a3e384c7088bc48ca750dc0f981f51441135668f8e131c222f1468f8e1103ae450c70984430f52110489d81c909aa194c438ca7119d2110c2208cfd14d240043b78a6514ea114c2e78a5c8ca7347c32990ab090e1214013862d07ae0efc79e815b0e3e41842068163087e25141cd887089ab33a40e481d71a3e450c52a8e111c26110c3d48591090e12142228029002a0074013862d150e34a492b8871155206f41eb80ef1e7a545c0ad84d490e3347c674848703be0f5c8558e691e7a41840b18d2b1299194e220913b0ace44f405784731d1107260e484870c52075c68f8653228616440e48133047633a400a801d10e2021c74488850efa342454348859a022a3a438cce9039210740e28cfc8ca7072420e8133047633a400a801d0846194c4388bc70b26164484982411cda33f40e2808690e307246748d1b0ca604cc18081c90476121c2428445002a110c00e80270c52164492b8a87148e07540e581db128a055c4bb8909010e05340368e668ca733a40e4841d19fa07242d5c487088a18b431482b91ad507260eb8cc90266347c0e48329083a08ec243802907be0f245e2828d0db20dbc1b986d71c26303c17d82e31fc50726099823b1a3e33a40e4856f015e16ac5e28e11084637ea2d5ce13084637f22b7c351178a384c6e382411c090d5e24c8f3c86a338446e282411c05072601480150b260862099cd1f0ca607245fd813306a214742d586d50ade0d5c4cd85f514f22a7c2298517152d16ae36a832917890d5e36a86f906ae35fc1148bc505724d641b2826d0b0b029c170456f888238645e243578daa0054013898d1562238c07980cd1be22f121a8cbfb02661b546a1895a82670724329844508820d5c09991e70bf104ce1a881331a4a33a21abc351026633a46928bfb0c4e194c2c883510392347c6748487088a00a422186d7082e1c3492b87a9051a0d9c70882e1084602a46fd435197f604cc3298d1f19d2121c221899306a235fc4e189870dae1c3431585930f52380c708832d0526382a1a8c13313262fec3298ce9088229a41a88d0514ea0e7c2fa8a5512b6303c53286350a2e45c42298a5c86a304cc5fd899307be284c3138a610d6607240eb8615088a11048f3841714ca0b9c98e856f0c6616144428871111622bc2d5835106ae3614536839f1b2715644ad4d858a72110c56984f30a9229744148a591aef1b042624d4195f61dc457b4bfb97f6194c67481331b092fee0998d4119d107260998ce90392264c5fd8ce91a3e04cc0e489931b261b544c486b713521ddc17c89b51c2235da6c9cd931325365605186ee9b2726a43bf89ac97f726c43be89a8839319f40e449879a0a29a218bc77515e50726099865319d207244f58bfb130e0c5a5fdcce917f6283436b8487178a0d941738a010c9a1dfc2fa8a0497f71ddc50041c98266347c674848703922fec69c86d5178a193c7088e0b058238c25fdcd1f003a1b5c5fd8bc50146384470582bf1bd12fee24386d71b262f14326836717f5364e20c82e6839304cc3298d1f19d200740e489870dde028c6c98d9515ee1dd49c48afe9b2b33a43bd877127122bea6c9cce914e229b43b6938914e9361667e8987890e17dc31446ef8dde36144c382c5222536167d682c11f6535f689f9121057e3efa671c9d90efe2752670c77f1289324e32f93e097f7111422085c523de4be25e3c4870c5112c61608a008393121c32685f30c5104ce0e4865319c204cc5e383bf072e347c24384850886077c21f8365081a1c7c67141c999c204cc5e382b105720e5c68f8ce90db20dbc1b986d71c2610fc6078e330cbe381470682e31ba607245fd8dea826733841cb86531a3e33a424380291afa10fc1e183db07aa0f641468d7f090e))) (q (ReplayFast.packedGroup 6 0x21861cf844308821c0c9cc85f515822a3c57184f508a6459a359ca3102660bec56a86b3088611044d881f710c2273455581c513b64e648798ac109ea2a3a4edc6f11339218622189110c3e144c35d84cb1582131406280fd09e622147b6461f922200540138aab17a235ca17dc44513ed061e00a801d030e278c35c89b115de0c040e28885010e0acc744418783e200a400a802715aa0f7451882190d660e7c4538aab151e061c48880f3019a51dc2818827202e218428b89db1581061e54786b306f607c4674844308824f3c291825f0bea4e645778ae31582061c22986652275093e24e8133005200544ee861f049e2b5410d821711f2097c57782ff0c324512127c1f113ba33a42228029002a110c2208d6913c6400435c85c71362084c5718d1b07060bec11192a90da2495c1278a4f0ffe0c8c1f981c50a2e395c48880fd1581187e24e89dd03ae04cc22288cd0c3e27de35c85a0919b121c01483c70ca70a345fd461f893a2b544ee8133146207e430f90fa893b075c0998ce90d6e0f841f18585093a1ddc566877707c228a43bb83e107c600a400a86b70b0a086c2ec861f13a9176687d81f913a912760eb813307c20f8c01480150d6e161410d87430e1a278451a849d15b218644fe4585888a16642d085f71f5d127635b81330e861c34579442f8d6e0a0e386874283af06f44978ce9085e0a0c49381d712921af40de892f026633a499b89510eee2512141c1d7129204cc00a8443004e0cc424e88db01da0a0c4a686b7099624dc0669441203d0a0e0de892f050633a224ec1d7129206f44978ce9156210be4a682838efa25120ebc1bd125e338467441bd83be06f20e4caeb15e61db457740db81b6451489282951eb106f60e481330b0a06f418d84870052075c18a828883af0c744ea8c9913aa12140148027077a0f4c0ad894517f60c9c24e41bd83ae06f42c281c9026633a424384850052005401383d907860f6c1ea8bc9051a056c5fd8d21123e1c3424e938d01e9075e0de8585039204cc243802907361adc1ec8743014a0c741ed83d5179239a45548ab10512527c2ec86530c320a0a0dec1bd071e0ca42c281c9090e1214014801d004e075c36a86bd2552262c2ac80ab014a0c7421783bd07a6521428b815b0e3e067c18881131199075e0de8585039204cc222831d0c021b1c1e985a1068e27da0dec585039204cc67481d7037a121c01483d7078227141468c9997922feea1c91251eb20a6487d4bc984be3eba32bc4870b371024a0041bd837a0e6c0eb8585039204cc2438445005200542cd8bc90de2195c18d80a5063a0a2410985a105052f261cd8015004e51d40798487090a009c2b580a502f6193c1e0854d02b9195e2cd839b0b0a121c014801508820c6c052831d05121934109900128720b3c4ee459b83ae06f41cd86d5039204cc67483110b362f24378898b1c5e195c7184bc9826633a400a802728ea03cc5e490bd2306407c8bd811919312f2632b918522fa408485f8727023224422cdc487090a0f0438f4311873610343b192f50d0a156437f41bd83ae0f5c1e0848700520a342c281c9026606f435c859b062228c44ee8ad5287227f60fc90fa86234fb4a1c82cf8c2e273a0ebc015004e27f4167831103ae273407a4311859e27f4242802702ae16144fb81dd01623e42167c58519d227f400a8027179203d44e68d2f0622121c01492350ad610bc0588f9119ce1d8c16783bb06360fb25e4c58513ee2f1e29180b1028127f60998ce9002a009c07689f703ae12744a6892711b62aa449b80cd20321c9c80f41d78daa04cc24384850052005400e8027207a056c73483bf13161ae45f1894d123e075ca8c49f799d22f8c697458599d2121400a802713ee0f5c1e883bf07b2056c4fe843f07360e642c249fd890e00a400e8409081a102c147864f01461bbc5008a0d0ede28224fbc13319d2121c2228029003a11044fb843f06d61024206840b0512193c05186ef0b8a280450689fd0c6a451c332919493ef07240998ce9005200541cd8399071e4f9c4fb848700520f0c14688a30ca527de4e284870052005401388a3051a0f041d98584938b27744a0c9d90ef2275233ece5905fa2baa330c14d03562e02329c015004e0f6c48f80ed17c503ee07d89c489ab1534424431189b2077600a802701da147c07a41d78052005410d84870c3a3d6487d8653053e0a640fc9145224a26341889426839304cc6748487005200740e481df03ae0f5c1ed83c107a60a3433e91490cc20e5c21f80a50816077426a46618266452467484b11f5e19844a0499d93622a3c56a94bf146125068a290fb048626a233ec48700520a3418e831509623ebc330912521f6194c4c2898f04f22622330c66113aa0b1e566861d15dd0a0e7d78f59224a43ec32982991309075e0ef81c90266005401381d705060b1c18e84b10b5623e457e86bb01ea2f8a2d5cdad193912c62228029002a05242cc834904250b1e0eb81df039204cc2438029003a452416384b1087e029420581dd051213566ca8a0089631114220835f072e17046a442c791f20e6c4d583ed080e10fa141c1c902660a0c18e8945123617542f085eb128224f44a486b920710a0e8a4894483af04cc18d9149128a04cc18d9149004e12141df815b07b20f440ef801515de075c076849c83af) (q (ReplayFast.packedGroup 6 0x32c27c9027097a218c3ee8a5508de047a405c1df0a6518762788abc8bc327645168029002a26b410982ef156d01e61de807884b3110c40541c999d209643a281c90ee61dbc57b42598e8a04cc67482590b9a218432985e114622254a41861d15a92256099844109e6145c2918ac1151e2444225837f15aa278c80089b110d62b8a329c3290ca51786674876f0b9a218409984411452178427985170a462ae45438909037a0dfc4f1900113522b74435c06d08a6048a2f0cce90b9a1dbc12c813329061782430caab0ede2a8a3ffc4f508a64682379c45315651ace2e68a788ca71b5424384850d7a262c1de871e84b3063c12c8ce8831f33a40c787451a35187e555844b15a9063e674841d19fa063c57f84450886110430f89e30d7240044d8925715c62bbc1c183010446293c36885d50b9e071419183f31582244407e8e570ffe221412a461f831e04cc56a85cd155618762258a8e831f063c2e6861d19d21df42f081328c3b33a43be8445088611044f186b92002071468d8aa31352242456e85cf24ae0e0c36882231572291c24f80fd09f20c8c1f9835910d6135c2298a868bcb400432645e1837a2a1a2ecca9315b2112c55745cd88861aec28e84c4862f27e422589f2840b25cc225896a838f10640e394d283af106448041bd959a112c551418f99d2107467e418791da286c06488fa826733a40c781bd03ae1adc102818702be04cc24387431cd21362102c31703ae061c0af8015004e081218bc1d7030e057c2428027062e0f240ad84d9002a009c5588bb301dd1276a4280ee862f33a40c781bd9a36063c0de8ce914ea0966538876f14d1081607a89cd01d9063e0c3815f002a081401381d7031e273407a84d509b1063e0c3815f040a005401380ed031e061a102c1d7030e057c24284450886009c35e925702b6075c1ca818702be00540139485114e03bc26c41d7837a33a467e81870b9a075c5258317004e057c242815b23de25ec0a68df51af21b0c12c41d783ae0c5c24e861d0bb20ca43618d7883af06f46748cfd037a29b418b81d7030e04cc674861d040a35e435f86c314c217842f285cb0de51876329861e862f33a40de8d0514d233a40de8d05062e33a40de8d0515d509660af844304b21b0430e84ca8b9b061c0af81bd026633a400a80270b9a341443086b30e260f249c680f50bb22baa430cce9037a261c2e6c719030e057c0998015004e135424e83c9271a17320ebc1bd19d2075c67e480b8a3e225226ac485004e056c26a81568d6735043bd877515fd075e2e381d70bc2194c013818702be12141e4815b09b1194e09983c9037a33a4243802907be0d1c329828d17f61dd44e1465386521b0c6bc848700520f7c1a3828d17f627822f0c5e10c3f061c0af8015004e03d436084430c3b077426245e1830e06f422185d914260e0435485e1115e08fc5f2886514b117861c08ad309e6131c52c81c309ee23cc9fa8a5c840b057c2428e2f207a37c46fa8a6902c2199410245d999d2110c3ba8865030e17842ec818f97c6061c0af8485004e13640ad818f109117860c384d90266407c0c3815f090a009c0ad83b3075e0f348018be31da6063c14e931d13c1176655780cf1469075e0c3815f0266121c01484430bb21b04262938d09961c4c0ee83df068e075a2ecc13319d2061c0de815f090a00540138aeb1a0a4cdc8f786c302ae173607a84d884b32a9c0af8015004e28b407a80cf2032057c242802702b6292c7ed8259029a072c4bd453399fa33a2127c4451489075e32989d8830f075c0de813319d200a400a8187049e29c41f083e30a66084c10d86bf13c61d0c69b8a688a67121c0de824f14e204cc1e7802907c60a345fd89c2849f06f40998ce90a66093c0a48a610cee1c9c8c78a690b921784379424f99d204cc29986b30bb206f412782fb14c218744c981f703ea173230ec5f514d2299452a876f08a629d42e78a5c8b9b270c1ee8a128a6733a439081bd19fa33a409985d90e4206f42218a690ede29d42e78a5d0b9a0f741a483471386132c30d8a590a66460a2e6c1bd14d204cc01480150b9a45241598d690435173652a8029002a21c422982190bea29920c3c1d7026633a40c385cd07ba093c30e82b324aa108c0ea932a8c3b33a409986b30bb21df4390844508820bec68d8acd1452173c55c81f71352187c54383390c391ace87d872721e9187e2fa8a870c3b114c56e45d9888245bc39391688b9f110c22085ce8b9b33a43be81330b9a093c17d89d5159a233430e85d91451173667481330efa1c840de8029002a173496a84b1150e33f401480150426007422092a9200226a456e94850a2e24244618ab900da202a2e6cce902661df42438029002a093c4f1821b11f20f1c12f89d5051a036a127cce90e42093a0c3c1d7037a04cc6748029002a061c2e683e107c6187c10d86bf1a4e1d0a30fc48702660f8c01483cf051a33a45fd8ce28b9b061c24e457f888a07cc0fa8a311bce2b5224ecce9049f06f467e418783ae127412783dd030e0054013844114621acc1cf857f14221bfc2fa8ae3151e0714453851712222f445558ac1019a114c80a457f82660bec56a8015004e1aec55585cd1222187c5e880cd203e15fc80e86f1202e140c54745cd8d762aac222844110c21bc428d8339151e2b0457185cd1a79) (ReplayFast.packedGroup 6 0x2dc20d8c997150e00a400a86dd0bd6323c3008a8106a62a3c0d88ce90efe29541ea8a17043252f20d8ca870ed61e0c0d88a93173e22b44548a8286a72a0454385eb090e1c8408687791936185c31488b91d06235c3c58a550e5e0d4c4388a17138e0f1451d48d7950e2a4c5cf88d7150618d48e84c8f932e2a1c6648c8f1932295444f8791208a326c5474cc9950e33a40868773151e2a4c64ec6bf0d0235e264cca87132e17ac2428443004e11043b58c8f14aa077c3c8878b151e2a4c64d88ad144e11544f785650abe13a453e8c99138e32744b380a1033e0f5ca194c9d880a14ec48c4c998c360bf43394c8f8ed6265c1c58a870bd60c046478a8f0f062a4c1fc93090dd71b9437586a709e62ecc53c4c8f883a1dac1c586dd150e11140148015088600740138721193617dc3ca88af117208fc741887114761c6492b89db0d8a285c53c8c8b0dd2271c1e595168e5312443944c8d88864c82608c4f70a0a323a5fdcaa71516112c568490391ee112c4814bef9c0e07725f2c3290d861a7a5e4c3f907e629422e5c6a50b961b925d9c4431aed2e863608d78973f111422088d70b7922fe5cf88bf15e52e7e31c863b15b922a6445863511512d1e22186c909892b6610789f695af131454b4acd890e110c314859109951da63398adb0c2a18cc6238768956f1214013934c94c303d44744a45890e18b42584a21944207dc5148617146128864d88617135127f630b8ac891af121c00a8023003a009c2208c211822192a2c4c10d0ed6111422088d70c2e2b44510866f0b8e0ce42c448d7888a11045148aeb0cde171c19c88d6939b26f433789d88b07160c4e649f7888a379a4edc44508860ca4a2c461987e61cca0e0c54d038117de36a86d70f29081e0f882c7040e17dc30b8618939f162446b8aea939b2b4448184ff1565235e2c48add0b962b322fbcadd14d22bac56688d7145116262c485c90ba22b42167c5f7059d261e2228441198525ce22085d7237645e48ce90cf298a114c22b8837014e3f224aac36106e209ca4a9c381272e26fa4a0c4450d421a8c355859915a1240635786a31459235e2e5948084ef09dc46b440f85ca103c56348f1845229fa476c029002a00740138ad1144254644e980c511d1235e38483f30751202e57b8c8d15a913c609184430882043c276855b09e1186656a8a6115a2520451041c9821a072457f42cf890e111440586b9041218b42cc42c7858e277416789d4858f0b1c30d861915a9234e243862d0292093c0f8866f145123360358e7a918704343b58a8b13a6285a41ac83511ad09561c58254917f18dc573489191723a0c4384889949651a4516425584aa396c64d487187060fcc0e9486b8b8e04343b58445088247942f886331502234c3a5486987e6109a431c3f92995218647886e4901711146b548078806530a2bfc1f10afd161635c85848fbb18245a34071806601c2374c6b517c91ab62218ba0837f06fc4aa46538bd6222230ec2b7061517961bf88068bc31b5c5cf45cf86fe537a2d6c7772925070e1c681c2833b103c0ce455187362fba0c4c6a7031114ce2528550893b1034999410d8e4204321bed40522350cf623c8952862315f49c541b382c206ca110c445088253320fac15b11d1047e52589d9140a09e42f0410d821a048c08f81c9031e04cc6748445002a110c00e844103ea10341be8a8b15d61274492843f072e0e64676890d010e17b40368221140a479c2ff8ae11d3e3a9422985590c390886086812319d207240fa840d023e10fc1c78a2d073224340c7839719da0de457582f704420cf412a89c510020f5c11f831112911276086837d15d62a2c67481c903ea048c09984870052110418a8d470636250431682890c3612745258279225a11bc0588e84893b103438c83bb078213521bec12319d2072408681f5023e063c3518779150e0df41768533093a2b5c55c84fb0b5a26a41c585ef0dd222b43d285cf014a351a2e7cce90636250419e8e7f14520ef452345ad824633a43bc8a87063a0df224ec12319d2072408681f50d461de4543837d05da242424e831d135112762228441093914ce2228441073234fc484849da68e08841118d4723ce2b721becce90ef2048c0e4810d03ea103408f818f087e0e641c78d3f121228a42f785071cb22b4c4e288af07ae08fc6978311819225ba0facafb0ef22bca0a2c0ff106a22e2086c5cd024607240998441028a194c08685d9155e28d4a4189e3200213cc28b8523136a2b9c562891506fa21aa0a2c11f02460e6c5f7831d0daa04cc3408c91090e1104052831b03ea171c18885e50b9a04cc0148015004e085c0a283d3093a22fa0a2c0150052085c0a241f595fa48ac342927e828b14cc0a2844b150e271c24a89970c2e07d4792414593f2268c4e78145144114ce4cd89f31392286c0a2c37d0679048e299818f028a284c52a818f039229d42e78a5d0b9a2964099844b09ea29844f186b910e2264c0e2837d11e601b409144d783162e020a2c5330392063c53a813319d2110447c92a90b8e13cc53485cd0b9e521452c8a5d11e62954225849f01fa29844f1900110e2264c53284d70712088c4348891100a16b432f8144823f07540ef818f1016173452c86ad039229d42e78a5d035204cc497853503b624bc52c849f002a009c22088f301de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2aac362829a829b1e2c08681df081a0c6c1eb83bf185a24944a684d5149e244433094d112fd02b6056810d0f1602b4086876b010611040a68a291202284c51685e9070e1b9445c8e8307060f144c68a450602074c1a7835513ca0954187846f229d0f16086876b145217a41c386e5115e21e416488ad0f4a111422183c50e12283c92b86c5143614041ff861b07e208244de43ff821a1dac2438441085614d449383cb0c5a0fee2b291b0870704343b58a29010628b42f48901070e1b944578879059222d445088ad0f4a11142218383078a1c2450792570d8a165450d850107e210ac29a8927079610944de43f194361c24507867f0c361c8c4de84bd06320f2c0628927030e076c9ec43c5821a1dac22283a90c2a186c4de8209063216843628a1b2662249c1e582bb04ee283a1c1ca2d145204343b58445088226342ff830123ce0d3c4f2414d821a1dac36b8083090e11144ed86c70e0a1c643aa875107060f141ee8ad9041e185430e84350b3e171c2ff92af029a27ac1d48a04829b04343b583f114da29a451c8a65125e1a8c1fd872b0e6623140a6888f12c6120c2788a5c87e304343b583a915d62b8417c8637092a3d2a1d4c6a3070e1cec3724383821a1b5c4ed87510ed6111422091e70b7a261c2e3838314d22bac50089a905ea0d3a1c1c10d0dae276c3a88987088211148f38719070627ac50289e71312224464d4383821a1b5c4ed8751130e0e0c17c82f713250e0e2208445021a1b5c4ed87510b7a171c2e2821f130e1d4c21687550e321c143b5838314da29744c986a309f6326c1c59285116a07c44508768870704343b5834f149626b41c1887123c2211c4ec88a115b21854339434f8d460e1c1a786e4815b1b5c041844508822bbc57b8a310bd2276c38c83a9024633f453887530eaa1d441c383f123ce10b44c38a09158226c417c83f509f648b405643f195ee0e1c3638aef090e111457183c515b2083c30a861d086a167c2ff92af14120be431b83f5114a19aa1e2c6c7090e1114316829b0b32082c2ff43a9871e103436b89db0e32293c38286c715ee2bbc243844508821e2c67483a923ce077c6a3843f07a20c744e2829b1362342c0f8883b1006194a1d4c38f0652077c21f83d119220c742ff84b086a728fc2258a42859f24dc225893c84b3124475841b1888a1104319863523ca2a0a041ca8703620b3c545808315261dcc67481c1070e0e341c08a5511ee285c3c8825900762a3c53c8107020629f44b384f7024d07065458a8715261dcc67481210052005400e8027038229543c88a8f0d461c1c37288ad115e1e9443c872d0e56186c4e383d1077e0f5c51d88c32a2e0ffc0b48aac83832a2c5438a930ee633a4090841d0f2a1bac45688af11721e94513823f1d060fe43b99329084e0bfc4e383df079a285c51d86a91bb604ec3858dd707522ab43a593f10fce253a041ca8703620b3c54581210052005400e802706a61dac3c1878b151e295435183870dca22b445788b90f4a08fc74183c507e2020c1b0835d07220e7450b88f712de51f406489672a2e15340e081a11476052c38483f315590fc60148015003a009c0ea81cb2a2e1a444b343c585da0c4c1fa89ee8243111422085c70ba20ce45414083950e06c41678a8b06a61e2c52a8487088a1104041808502420ce491e8a830452174432689ef05f218dc8b141218362020c04282cf15162a1c1a9878b14aa0e1c3c18a8f0d461dac22284430b8e1b9445c8e8302420f142c9859104da495c1148a3b13de0be443443c5950e06c41678a8b06a61e0c547878b14aa1a8c1c3876b0b8e1b94457823f02420fc445a88a1078a271c212c2ff0ce50fc630a861b138e0f161048ad927b2285c062813a82432a2c35183870b8e1b9445a88a1078a2a1a041c2cf15162a1c0d883530f1629541c38783151e1a8c3b5808314f204842e386e5116a22841f883c59502185c1e243f1859e2a2c54381b106a61e0c54786a30f1629541c3876b0b8e1b944578879088a110c3629257147612442694121951e1a8c5438487088a110419c8a830ba21b9445688b51116221c0908a810d8a49042cf82090c590486220844506722a0c30b842523ba27bc0f89326810723dc52a8a8f0ed62a2c5438487095a048428288b5115e228411f932d142e020c54086290c2e0f142ee90df238206bc29284f112cd0f1654384450882171c2fc91e7130e27bc31982f90cd5020e00a80270d8e082c8238bd101050d4e674877f14aa0c740ef83970d2d0b3e1678a930f0e04341a98a8e859f06c41108a830da20e7c54382cf151e2ac43c6895b135623dc67489e30a2e171c3bb8a8114fa295407e831d03be33ac1ea843f13de285c1f8822510260c8441742cf836208845438a830c6a1c84086876f0e0e0b3c3c98a8114aa185c35583f9265e233c43c872883632a1c4cb81b115160f14547810d0ed61e4c3c38a5515260c0438383f908aa2e7c2eaca830baa532a22ac1b115160f14547810d0f2629543c38a9307f21c1c4cb8a8706020e0c3b581d31082289c22a874b13de18d44358a82878b06c45458997150e121c0148015004e2ac43c688f719d21734359835315261ddc52a81df07360f5405283c3142e03cc32789ef051e28ec066863905ee401c80982790636271a1a9c6b71af20d6c1b293f30ab2) (ReplayFast.packedGroup 6 0x21432b9527254a01640bb819e84b3110412c419d810609dc235818f015a067213bc18f015a121c22082771d42068c2b28bb30c52125c75342778106063c0568479033b068c0ce818f015a020c243844308821dac2b2855f17663a7c26384c5168e1f5c3ca86290c0217e406286a1233e0e5c116826d03e21624167419d831e02b40d18565176606743ca41a3802a110c0138ce9039234e43608bb30996147c1ed81a2833b121c05681c90c52020c220831d063616ac30082c707f5063e04184490106111c54d41878c02261c2fc40ad810602b40c38277037a2fec150861f021a1de43c58cb5033a0e1c0c781bd088a11048f3838305f20c5a0cec1bd0882121c31485e9031e0fec30b8a9b0a0225041638cf5070e0ea445c8e83116a228420e86d7088a110c0ce86330c9a1d4456d830f0602268c103822904de0d6c1c88f8e833b11042438629031e0fec0ce8565238506760de82c70c2e1964434838f06a627e438c819d24ea15345ce43a990162504372438f8ce619c431b89fd15c50e0e34085e90dae111422184410b7a18cc3a88382854302b413b8bfb010606f42f481870dae111422184410c0217e48f389870c660a843b5878b0ea232d41c3831705f21a041c1c69f0d422b6a188c90311f50a860918311081a0c741994277830e02b4041827719d204340918aef15ee2b5420681df0bd21a941888333014a0bb418e82a11a8e26c4279851f110a1f4a188c123021a00a400a8397071e2f34300899c84ef020c056844508820c4413b836b0eb217142fc856504b10c462b282a1815a121c0c38629010611040588e9f0c020c64163919f08d611e47534277810602b434086d7088209dc1b0856526020c4423b846b0706029c1d48fcb0ad2157c15081a5218e46ac659818511bd0ea67e186008707020c23c846b06c202b424381870c52110474f8ea70c02098c2b484010b0639da188c0ad030e121c314808304ee1594222802908820c4474f919f0c0217e413182a1058e0d3e8f38c0d05750c4613b8565002a0074188808719660a82188c0ad090e061c3148083047609ac13083110bb615a42af897315a109de2b2827705431dac0568445002a110c00e8027088215a42af8b47098a131c95282a10c0217e40428c8923ce028c05a42cf95ee28c456084fb12a50a860568487030e18a404184850052005401384411d3e029c04281290b5608640d291b10afa055c476427781061a0422081d519661594263855f0fae09640568083003a009c22095270226054c12ac4911d59054e24280a7033e054ca2541dd8d16074e22184c483a3110c0ee84ca836b0ccc0914187815a1b5c24384430e1a06d43c1818717421b049c684cb17de51e20c3c78319d2061c0568083037a1dfc5fd41878dae1c340c381b5888a110c5f24187815a020c2428015004e1a045d08cb523de077c1e183db02ba053607a88e9059d02b664e8083090a111422180ad066205340918cfd036a061c5758a6d15ee2a9c1bd86c524ae292c1f483f303aa32cc646890d0ab65194265947d0706512c4bd89431409061e0da8083015a053467e8443038e274c0c380c524962aaa0e3c4450882171c2f785d70bd209544d44187810602b40a68cfd036a071c1c08445256a19bc4e988af117207c406288791d06074c0e881870b420e0c3628aa283a7052430a84910855061e95a88b91d0622b43d289d3018a19bc0f88331088a11040e885a10d8a27cc8f385ff062608a41f888fb030e51f449b896b0a9a02840df879f04ee28fa0e8c445088618542c88acd0752495c3848a3e838f11145348a590bd21b1433789d303e203142d08acd0b3d06d604180ad029a33f435a81c7036a29b453485010bd226fc4e988af0972033c43c84d3085624bc51c861b0796270a0dac083015a05340e386b519fa0dec0da8aeb0a0226fc457823f10f23eec09d85e50dd207c406284b912122514269842b03b6291c30a83cb029227542e38e59054226a41a781d327b106d6056837b010605340e38cfd06620ffc0e885010bd226dc1a789bf117a274c1fb83f3115e22e425c80cd019e21e4741842b0fa2186c0da87f12436491c1fa8427085a0f2c49194a1061e4462216c9e7085a257a213c9b9085a255a0e8c37b0d6a07444868427108a210c410887902761ba425c894909a610ac52583cb06a9109e1c18427140a0fdc4bd842d8a9a3b0a0e8c37b0d6a0cc49968503019a08fc41e81d11112210c29a81af070625244bd8a050a9a06fa1ffc083015a05340e38cfd088a110417682f906020bfc1e289d9140a26b48f3822904122b84212890d07fe27c49964425810a4f7a1ffc4ad002a009c2208bd1121a140c066947d12f613c455e852508a640921e2c6b50a0217a44df89d3115e031425c80cd019e21e426983c507e20fd647388db079623ba1f8c1db12f90f164c2891b0796263a0e3ccfd15de2bdc53885e90a02321c4e988b9018a03340678e83122225340ed81c705da0c044be89b0838f0e045388331136e212c1fb8a4f12fe0f2c7d181c687070be41fa435595d6186c4ec425586722b720e9c313140105363c5810d15ee1e2c08681df081a0cc4243814d0c5a09545fe81d703a625fa12ac4450d0a311c2cc8faf04c6097c21f41d387022bbc2f48487088a14e42a48ac109f603fc45e882903e2)) (q (ReplayFast.packedGroup 6 0x63e1808862824f110c22084e9090e192c5518af315722b7427a8453024e46848cc8977117e14d450081bf128904f6243810d004601e401d81230f0e1bb42fb84850e3e1a044c5413195460c0452c411f80aa20da086c10d00f200ec2b28122821b005400e84410106008c74f86b90b46483404340e184da07c42c4403b80762aa4011403b804603842e3813d0dae01e42438029002a009c3c4810d031e0c7418a831b03921a044d88289141227742bf811f02620c9c01d82fb01ea0b1c1e090e904f2293a01dd2a9025600ea098c079027a1b5c07085c70f1204340c78681023e10e45e3411f88720c6c4ee81c9063a26c42bf831514122aac488811f071231b4400823f28ee28c435e83d3131604c44a6418f8f120e6c20681b481c304f4070878b0219038603c8aab027a03840ec8a3081c3088c08f81df031e01e424280e107a20ef41278347129a512c56a82c71dee37b4a45422383be04f403c8485004e1e2c0868aab03b228c41de83d302b623a44a641d98f16043403c8023112a48aa0e8c1d12396457432e91ce83a307448ad865522bd074632c86632399063e03c81c903be063a0e4c487063618b20c7c13d0aa2008a09ec07903921e4c011411f802a009c3f2407980f2008a07ec4450882273c19c85aa815b434408b902c80f3076435b80791d7a1e3c14181d1090a009c1ec83db0ace0f542c2815b023d01e635b81d900f21c343c0874280f307440ec8487002a0074220878d19d201e455885cd0a2e020c0c7900113c60bec325808703e203f4056899311e629a452e8a6500da18d475440ad8d9e1ddc5e48a4712122ae456e89a9064602b207eca7514a22b1448a89b515ce2f2419186d3015b01b41c280fd04461f6c6354079804e1e349548e71002a1adc37f8bb301e60e7c1ae835f19d207440ec8487090a00742208083031e021c80082fb0b0a3ab4325926707c60acc171815b027a01e405684af17e5087e2488f0a83bb12447ba41d980461b543408bc483a30cac38981c78daa1adc4c541a38046020c35b86b90c3d05363578fbb26fe1caa08fcce90046047c2e6818e823f008c35b8083002a009c75e811f0299063e0418cb5037a1ddc2ec413d928a24bc3bb89508263121c73488e8823f005422180270a4204f2056c99b14b20bd44f940598882159474f4023831e1dac02c80ad0106121c2428445004e068c3ca81df0046071c10483d707a20efc0ee815b0e3e047c10f859e823f0f5c00a876b03be08241e88131077e009c242815b086e110c2e387a90b220dd450380ed023e07442644131877e009c24283d702b611142d081490d8a171c08fc11f0261071e11d879508761dac243862d04621a8436386c5038e05242e385f30c96094c0ec825515462bbc5798a291402274c45f8403226d09562e3876b04aa2b8c5738a2504b2274212ac4870c5a09542238aaa84ab121c325876b04ee18d412a861b13920f144de4277890e192c50689e1117e186c179916483b323c405381d884ab11048d9856508d64712129caf715f62bac57082530e0e18d43959515118d071e36381f10b2a2e7c12a81c715d6174c5704255890e18b43b58441139a0fec12988d30cde186c518425386aa2bda118c4870c5a1114220829b0b3207c410585c704ca17cc4e6864b04a619bc57b8afb15d62b841aa823084a7121c3258441146228d45148a250c3608c631a91b308de3aea011c18f015a068c3ca80590106121c22280150462008c34581dd28060a6a0eec32903be1dac24283d7207a077409881c7023f047c35186a715550776345832903a20772118c4450d0650142cf859905722912011c18f015a068c3ca81df0ed601640418487090a1114221802700460f5c1e883bf02b61c7c34f821f8d421b1409881c7023d04c600a802701ea23a44a4411f877e0f5c08f8a1b1462283c4938501190e14d4118411f87ae005401380f5090a0efc0ad89d3256a22bc43c88e9125624dc4a684b909a5008e0c780ad03461e5421d84370866077c3b580590106121c22280150886009c52287350b8e17fc01189f705361a84362811f078203d409888a3156e23a44a289491236322c4934131939227644de891f019e274a08fc5c708861cd4243844500521104146811f06e2171432782e1014e02842b2855f114613a475189e1139614ec4ab411f8052121c146876b08820ddc611821f023e09dc1c58131116a0a84402825506a6094c1c1838f13aa0bdc4dc438f8cfa15fca768a0e87072bcc4f08c8b14690d4e23782410aca43fa12ac8cd04a90a86221844109e6140427d84ed152d09de4d889b5130a26344d482598e0e186ca5942558882159403cc079229611bc746407988d611e474540238046007401380791f5d068e0c780590d7e111439f85990106110c22085650346501439b84950919068e0c7808300b21afc222873f0b3216842b2844104ca09520cecedf1d9e0a5c768418f80b202b4222801d19d2072435f8d3903be1a040c7831d19d60e5c199836f08162f1405180b51bca16820c7c0ad19d234e4340805903921afc222818f0b3e166431383d51f5d063e6748d390392501435f8445005200541ec83d5178a39f202cc0ad031e068c0ce80af014e020c0c780ad002a110c00e8027088215942af8bb303ba131c26287d70f2a096430081871156) (q (ReplayFast.packedGroup 6 0x531c4f9403b955e008c24384410c9600ec54f4083804604cc3b58487088213d42818ac1158a297447f870707f2020c3258ab50ba618d4a659171060211cc4cf80851d35020e56283f9004604cc3b58445088208845cf899f0b8e0c0440394c1298e27d203ccaa309ea2ae2014c0230266110c22081c8804f134408f4015803a29e40138a8b0d4e2a1c07e80150052008c099876b090e1114221844100b2304470e91670dc6262c45688af11721c1451388791d0601e454780831476495c549933d13de06c48be932f01ee10147de80a112cd020e5478705004604cc3b58487090a0e9438f878b0ea229548be8387049a21a203cc029004601640138a8b003a29e46088e1d0105009e02c8a87004604cc3b587930f0e1e3452a8a93151e0fe4383802723b6265c18085d50be22e7a013c02302661e34547878715261c1c3c98a5507f22a1c24386291502185c013918f00f208844cb830110d627bc3278639232901e65498a870046121c541864b0c6a4652013ca870b8e009a00aca87004604cc243868b0d0a005437681c70d722a3c3148a810c2e463c3c380278b922e7c5414015803a29e4545801509e6304200aca8b002a0e0402c8a170d861b1c0134015950e03f454586850d4200a400e8a79004604cc3b586e7115a22bc3d2805922f2005480b80e1151e009c4ed8591142e45ec06780cd126623dc25d81cf0e4601e2013ca8f150e008c24386291502185c8bd4015804604cc3b58a8b0d421b9c02c8a8701fa45e445782c9003a29e400a8443004e110406284bf093e29f4274939901e61b1c2a481c10c0103f654581211a7503863458023010704cc22284430e6d01e601181330ed652cc30d89c707ae0f2c52a817b14760fcc117401d803a01660118565026500ee229863522e100a65438023090e1b6436b937315062a4c31a8e32803b008c099876b090e110c2208bb3191a13142638b470c521aec062801d005245bc74c917b08e62a2c5408a87142e17744e9402980760314350844508861104163802903e2020c070807906c20e5c13184ed06720162070c1f1058e110c220837104ae08b427683d700b303f4103805880f300ec163831904e601e40c3408380760b1c01481f1018a1a8400a8443004e110495293990b12016601181330ed6016203cc2c707ae0b1c01d8319004604cc3b5844308821e543ab84e901c201661678a8e80530c642438629004604cc2228029002a009c22082710bf208b41368425072e4a941a787948077121c314802300520054220821926ca180487c94c5231e2884540401d8886131435d8487176632343148b47004600a400a801d088200ec043821926ca18049cc90f922f2463c5108ad1156613ec540403b8886131435d8bb3191a48d42639479002a009c04292a5090e008c09980290886110405780a70abe13a401d898700b248cc1eb864f07820a3445b40598882111419c826b130e02140118133003a009c3ca81530eb2044c8f5403b804617e442f94fc8047110c03c803b0246008c2b2818f090e04c402c8023044201e401d81230f0e192c2af85690aca020c08680a7027a110409381bd0bb218d48d091bf21a63f442298457106d016609e8131090e043403c86290076048c22184410106008c02c82210f0e15942af86ed0c96467c27484c5024e06f430f85d90c6a185c37991a0827b04f427984430046063e35d84c4827b13cc098810d00f200ec0918443088204f404283110106140c27e855f03b104f6098810d00f200ec09184870882020c01181bd04421e1c093864b0bb218d475a4131826201e401d812300461bd43768443098a01e401d812300461e1c09e818f0262171c086876b0346020c2ec8205037a187c65a855f06021c1c4038ec3062d068e08681a3062201e401d81230046063c09886f5088206d44b594c9152e13f404141b589f206fa0d1c493026201e401d812300461bd4243810d0c52005400e84410106021c8cf413d821a268c09e81a31335063e0c781d3036907662748a9683a7074c03c803b0246008c3c3817d092604c437a86ed090e04343148485088611042678557098a020c2ec846b0a7646b20e9c0790076048c0118787031e05f424981310dea1bb4243810d0c52121422181b5099e155c8de853b098a2aba0dac13100f200ec09180230dea1bb422184410abe13a456b418f826201e401d812300461bd408684430882063c2af84e9036906fe03c803b0246008c09886f5088611040df81c98abe13a20dfc10d036b2acc0d1c44b0105063e0c784af099e12b40be8493026201e401d812300461bd4243810d0c5212143c38557237a14ec2ec418f892604c403c803b0246008c37a8487021a18a404184f5236d04f609880790076048c01186f50dda074a098c083021a01e401d81230ed60054221801d0882008c3c3855f00b215945cf84e9010e168c9d281a3027a06f465a81270bb21c1c2f6818e824f043454f844b159104360868127191a01e401d81230dea008a093c10d00f200ec0918487088611042b280230be2476c04187870abe192c274813d024e2aac5608ae315de04c457f413d890e192c22089a9136a266c4cf89a5026318d43ff4127821a008c2f880790076048c3c3855f01061bb42b285f70b8e1dac09e832b13161c14093844714b22a7c557813110c5) (ReplayFast.packedGroup 6 0x47434842f3868a1a7a159c2bd058a0bca12fd4610566529c2c9825f276d1bae38e818e86170ac4304830a8c5f4d64158860905560ecc146802503d207b41748a7f06de0d7420a939f0e82432c31746a58d4a28621dcd36309ce4f2c02e8fa908aa0ee42bb46e7849e03b2371cf811e424fc479a46db8a620fcc25180ee8da34a9410180ee8ce71ce4316466b8cd613f4339440f881e485a061c4631132030a351c0410d45130e1a584c287d70fa41f582b906991af601989708d770474359d0ad1d1a045c80646ab822e047480b46a7a96a320a04ac43701291a969768a9922711a8e1328b9480d30da41b38069037d1a5e99c8f768d2b399475981191ce51a4608d8ff88d170f6c0aa467fa05202f483e467da7364f7449f448d84961234a4345159196145407a467389f62d92284c11d0a11145628a80ec8ce317e466186008cdf2fac7c6466b9aea2d842838da6800705ac0014617893244120b4c7251ea9059e0b386171dc1059e0b38f7b02d23bea331c0a508124aea330d4dd0ec21c5c0c746578932437232acb5300da31ea09ec13d0fb9194e63a89a7194503ee5858c0517e214145858b7717e203ec5e1464199fe1dd466846378c0a17120bac1752829187e26d84608c3735346c387751b15185e81a816b1fc910e6602843917b517de7c28495232117be6c38d8b0eda36222f6d203081e536a2f5cfd302b116563be85948bd341dc9b54433891210ca070c5c701c1179e0b192aa8693165c1a444cda452133226bc6d709ad044e36d81128463183c11845e58d6a17922efc58d16e51136021879887f30fe422645db8ae21c422ecc6951519175e32f86408bab1b74a8445d3a13642721a7c593069d1746954895b04c608522e6c5e70bbe50722e4c4c1252116b6a9484aa8b571b5c38b869f094a128c29245a79e9e168e24c91688a430d5407e895c89e3166c27843b18c061ce41d88520899b23e4266821486930d243a086ca8b433d7414a91288b3316647e090b902fe41c22ccc4371f4206047cd459585fe21722c4cff121691616274875f0aad160e293873088770e5c21d457f91f2284410a4563a06e318a061c0c30055156e5828bd717b9154e2a98bdb171a0bd45db45538aa60be417b8b828aa72dfc1808bac8a6b106407e45218a521d6a261c4c301e113e636d904e82b702f47e9815a89e33084170864e89d3106420a864e89af1b0493144d59fa6055a269cbe717a61dfc5f444cb8d824ffa264cb0116ea14145bc428b9aca0a2c92185ad0ef2359a18fc2d3063d12fe24a8f0a863f4be4206831e897b0a4c60544bb8922424a258c7410d3d127e08b80492911123e2dc859e891b2fd43dc44878e823f4a242c5b91fa5096e0b5905080cb099c03292b904b61be490744838932469222bc7fd0605115601f83c4888f111c7b0444982321ac2223c49522d111162cf8628888712447b0444185320a7c88a443d9f4e0d543b2895c88770ae47d544398eea302209ec52f281d000e09e88c1000649ea21bc18509ad10d63e4853e88672934327431b92b60d7498e422b8b260ae418d802520a5062e13b822a8267062c099442d88e22162213c2b9068e39821fdcfa707f5100e252818e87ff0d4c72543fb8d2614c4344859e87ef12447a143f587be18a21f9c0bf017a14c21f8ca7b14ee13dc54443c5811602f401543a98c9a20ac170438f98fe10f21c5c66718ad0e26a4d8f6b1ea212e476b4245a96a09121c3c35b06ce09cca01438589223de21c1c4911e790d561b58a3d10550d4e2488e44869f0ae490e432382d62ffa18ec6f10c010c6e1a3817926d90c5e09b913919950c460b8816d20650bee0b8816d20690bce9018f2c859f0af416292031e650a0e30382828593124478d42c7894a13a2155c60905624ec2150c49523290a6e20c911c8513180c7274151a326361a060c0c102b901c63d580708073169c0a8400b8072002a09ec05502790a0e294818e84f30ae47b942778a5218340c742598572220a12ac1171dad094e30781b50455093e00892fe849b00c410e423185b60a22117c2f7195508ae9b9921f031d088e155862c82a301540a84221856e1ce498f4219837a14c2103c1210c99005600a928a820300540804205802a08aa0ecc0152441044600a811083a7005495941cf802a1f320e4c0150ac5037600a80dc838f005457a41c1802a4bea0dfc015146506f600a870e836b005450f41b1802a484a0d1c0151165063e00a848e80570054015418782d62e020a9c2b9274d05461628856827b27ec94141338e7a0542098c40d0f0a4c72093c2c104820a4c404412389a212cc08d886c824308b42f98a3c823f047c60a8c2905ee30c208fc11f18260be460c411f85ea0c0461541138d8a3f5a06bd15101ae44fc25b900e81af12bc259900a81ab035c00180d4821b133c9b140fd802a412c94c876481c34d9451e8c84819b068462040838aa6412a03cc3c907be0a3202cc28924924a7a01dc089011a0b92014d185004712647ad401580b20054011801d8e9a45d200ac015003a110c220802900764e6403c8aa70a0e23ea03cc5010a06243201dc03b0a0213d455e403b954e13ec54b4029802a007401181330f261e1c3c6802900f2020c5558a59155e2a5c1fc8707007608845cf899b0b8e0c0401181330ed6111422088072982)))) (q (q (ReplayFast.packedGroup 6 0x5b43e545d7806202c41a1c4950b1d0ace54c86d0854f0614963427f856e19ca12fc4990f7d08ae24d80ac83e700c4099853c812f51c45d394a680fb126c0184075a4ca45a2018c22b0bae04741a1809309e601dc24883831dda00c478d825f06862094115809309e601dc2eb84911ba604741c18eed00623c6c15a80d500920acc04b87c3106626cc3e0921b00d61d847ab92b120aa01d43d380051da608ec7a780bd054e3cb413f83a527f201f206ac52d0a5e4ecc987407d823a4bbc22f946d1ea900c611585d7012613cc03b8491023a0e0c77683430266012401886910d4a3cb416281e1012e1f043e187af243626cc8f8827f00de07cc1d280d5289601f4244875081ab526c7698be301a91a960458dd3104a0474035860920ba06d42c685911eaa3f4c9298b4d0e6d1a46018809309e601dc248811d07063bb4024806b0ec23d5c92992b124223d543d58f4f220e47ec3048097058a3cb2100c11d009212cc0b794e30a6e1074439887723f626cc04b940d0401175e04984f30ea604cca8e438382ca1bd21a1c0930ea908ae04984f30e6208aa153c043054e079457283c527a60d0a164cef50abe3bf2115c0b11c8904ce115849904561a9404986330166175c164872d026617b41c1849124623cb43e3887f18063d7432f8690826708ac04985d7016618cc279949b098e04cc172873509223b4c08d81db167504ce115872d0d4a0b242eb8049158e0e941d9849109b204cc776472d845615843c646bd9e5e3f3c77445d7845602bc1a942c98352024c35e422b812613cc0d48753092a024c16486a50bae1cb40ed822a860f197c183472d89e606a40498753015e02cc3ed913e8baf02bc0d4809309e61d4c16486a50c661ffc059872d0eb6164c749913f20320124016921902361f1c3e1887f136601bc2b4823b230e175c2fe475b8c66024c35281a909e61d4c16480af01661cb43ad87db9d261f6c8c0475b9d12450c805847d0eb51ffe2b0917e8d4b06a404987ff09e6125435247ffa7da125c0d4809309e6126c3a946a589221d4a196c08d0c120abc19686ad0bbd04f6158813c8d2b05dc352462fa76a18ba0dad46b036902b605686948d6701ac3594663862a198a3fec489295d1bce01986f282eb14b40ba47e78a5a4c922efc5df0c55094e04682528ba317444b047e5a302219c8b440399eae3d3c796865d00711cc624880768e5f13cc398872e8fbb12648e547db805a092c23e8b8a8f9b06f43a1403988e200e225dc4bb21311d4630e856a8d7b0b24279951d00ed06d6046905d0c1206d435687a88a7b1264a8d42c98ac21f341648499092a14f22ebc5a50bad14f629e829f015e3a4c2b482411926461a29ec2c30c66441487a80af0ad239e488684790ea10b262798077059202bc2488e451eaa48c435e8bbd0f8a13f443e853d0ad21d1c7ae47d38f5218aa3e6c0b30f9a12643e8c495227d1f36279838300ed1f2660391828f3312643cc47bf892a460a3cfc49521e91e6624a87938936460a3c8c79108fa11cc8d247919d7211c4750478fa05e3adc3adc11b1529048e726875b1dba3dfc0918f648f1b12447aa475589e601dc24884971eb11cce24a849b21791af6018804904824a4a0a7d153228640440a79068859f061496692bd13ad01de3a98ec51ed61af44c182cf00ee164c7a9872b1c96099430087330f1a054a399c59304ca180495490ee80ef3ddc76286bd13060b3c7b587530c661d547a188670cba3d843c7873300ee392a3c7d3cb1ea6103c23b8d188eab0b3c7b58f530162392c395c0490f7e3bfa35ecec51ed61d4c78f86bd1e86260c3958f75030a4b343e187c5106621f47a987552922392c7b093db26c51cae7628f4305863c7c0d486331ea61d54725855f1efa108c32f872b08d63d849b193cb0a86169440881a31e651cae68c872b1a991af678f8f6b1d8a1d4c4c1878f1eea3d4c35e80b11c951e3e7b58f53007a02c47258049023a11e477f8aa10f5605fc8fd8ef3012e022c29582c5031e1824799478ba5ca4b323c4c3710b7e4dba3c3cd1918c20c046864783830a1e0a3c2c633025a00ec16189ec8f0705fc77a4769920e19845b4476188f21cc47ab475b8eb6391c23e8f648eb711cc2388e4c8e571cac0524759a5ce3bb23abcf3d10ce3d5a03bd231023a01da3aac47917791d4e3198ec51e163dac0578e4b01663d0c1618f530ac215a423c8f751efa1d4632f891c8e9b3d4ca4d844e8e9711bc85a473d8e7a39bc23c90b28e7b11ac2398e6c8e771cdc7248f5108de3d7a39bc73708e611e47a747379c8e11ac722473585860b14795404f9c863cfc768804f1e891cce7bb8f6b08fa392a398c73108ee11ec72447319ea211f4722472f9c9a11e47ab42598b2609622f6c5ed24d91cb615e92030ddd1cae1af8a7e8e53124485f4723a85e3d6a1acc85b06b11c7e7df917f258642da38ec17f27391c3e121870e8e37066c16b893e8e3312647b447118a56063a387c1e1052637322a7c54f03911c2e66d806d166512e6a4c8ed709723daa384c04500551c162488e4a85e707941da82ad05e64fba37ac17f257e4b8a379c031005e3ffa35dc11d1d9518e65ae8b390c722d5a359c6bb0d66046c7f646ed8d0e496a1f5c35d07d51bae46584eb0a5a055a348c2c522c1088e3048222868b1c6c37540ad815a) (ReplayFast.packedGroup 6 0x117c30183fb031e24d448b847129350b2e4ae835526390ace3018a37087a18a205dc0bb12b90436194832b06b60d9419983e881771d943fe836b1479026681a84af2041001e003807f80621cc4018872280eb12548104027a3f620c404c8541057a1d1497c4007804e001c22f8603011601d40c74027804e001c22f81d309e6024c05d8196804f117c301808b031e009c00380758a5a14bc0e9809302ee4bf405a805b8c064dcc30e82b728261ff498f86bf25ed009e22f81d31b06001c0138185007e117c0e984f3012602ec159859909ca0afc04c87c510fa125421a4027800e13cc04980b10176016c89f4007800e175c16540078596117c301808b031e14b40e980010756009c166800709323b52003c18509e6131c99c9363195e1264a4d8ed31dba11dc61940019b0620fc27984c701260464000816d17c6526c2ce807e800304640c28bc1258212043f780011062001c29f810d00e90b2e3a9845f03a613cc22f86030ea20b2a3a9c45f03a613cc22f86030ea21a3a165c2cb059a1264768468f8fa23d0a20ac4991f110cb6018889c83db07b40b281711df507b67008f7a807302f40bb813525fa0ecc196863f0d1e07b4308841500711cc624c8734844713cc26384b71611059e27982ed02ce05ec05a822305da13cc39894250abe249239ac49523091cc627984c7096e2ec45ea82f5010a2e1a396cc711a1e0bdc6aa44b7896612dc8c242fb85f605bc7bd42a189360a82395c2a11f111c760bf818521151c3e0b681611df51b4623e90e2875712441d541978932065a272d121225e53a489541978922065a159c17707660acc31f41979eaa009c7a740bb80ce2fe49b180bd02ee4bf409a80bb09ca0ddc0cb8baa885b420c83c842d210916ee3df8f78856705dc05e860f269e13a415945999ea63dd4a748f6089cb00fc9e593630db216ec27284eb06ee14b49764471892a1662235c46b20e611c4836446b88ee11ac83d432f865e0ca4a3c80f4817700fc09480bb254a4ffa34bd07f08e639aa348c96d09f625e2080c4911db101fe1768b5514ee35b4a0b807f010a31f417b82fd0602345c66b8d4b07321024080828105c1175e176820089ef2c5c58884f71625117e22f879909f1167623584770d2e3d8227cc49129e5120695f922488bf4fb43cc9446878b12b4226435789324722099c115089900c6099803106ae024c279951b0ea50ee613286a3299e041ca044357806204cc174c4992a390b9632f878a859f05c419d42c585624d6430493cb00ba4d8c27c85d7094a177c2ce88e1292e485a02dd4e9229900e602d8454806300c427980930e621254018c2e5012613cc162807706ae00e4018813317c6406408c82cf22fe406401a82c30c66024c2af91870d22108c83781bb0fe218bc3db9121052a0242172c2c5006244fa162c357007200c431984f30126131c16282c305d2046425982cd09321ac47aa8eed011614ac0c7860905ca157c68e83078cbe3d72174c03910710b36259816f0232522400080078232001a111d41705d20db41ae814280730b3401c83070fca18cc111803f059a00e418393cb00ba16942ce9181078a1974973906e860f0d5c0188133060e164c2408200860f024c279803900ee0b34161813304460ee422f917f0abe43d48b49187053e108c183445f80720b340c292cd0f8a21f421aca0b22d10ee6161936317f2133c21a917f0abe38848c383b9084641bc66593be855321f429f403986ae0b3415480310c66024c22f80430bda1b4424c8e451eae00e432e93cb00ba22642d283c50eb11b462c984991c8a1206132827888bf0b341ab82c3006218cc279845f007e120424c8f1b1eae1d5c3878f4f1e5a4f2c9b1808d0c12167408891070abe1b42240c45f059a0d5c16180930e3a126478d948d1e9e48543e087c5243621f49f88f2d011a18243958f550abe063c7ae852b09011cae0c28a0a8e3b0b0c9b18bf9099e12646e884351eaa157c1dc86d19eba12067768423090110d60c284352599175e04686091699117e154889286af13cc1ab91830126126c03b4037806e43d21abc49727890cb605e817707664bf4944837506de506a166c031227e0b160188356855301ac111c0310266080604980b483e70b0c89f405989364fa2018c031016201641a141b58d02371204bcead1d25016602c803103e613cc024802d023a06d493882c509361f0c3958a95136611f424c806f0476460c04b9180839b125489041b5836a00c424a8cf2836b07cc08e803100b206d423e8a95057a480c3cc41b5836a22c401841b58062125402c84991c4606d48bf832d0f2506d6018849500b207cc09992ef27f62f8a02cc031092a00c402c85d700fb33cc0e688e280b307cc2eb811d006206d4154807d04be182482e862d0d7e016415e872b152a11f43cd41b5840207cc2eb811d006204cc0498495059a0e0c24d8223036a166422f438382e2332a166c11d1c460e0c6fb4223823a460c1c1907484030b3409981f30bae00c424a8e3d25de0aa424d82010a56088c9f44201a036462c8bf90f70402182498b42cd8266024c146c2a907664d3c0bb848925fa0a3400982cc8d4b125439242cd855202f49a793fd076e05dc1d984890a5a0b34a0d863f051a0dd4982469182fe4b8438e42a7a2420a9c8bf4223811a417400a82228ce7)) (q (ReplayFast.packedGroup 6 0x2642a4854d13fe065c09d87370d2205fc0cf807b092a32cc8289057053223920cfc495070504ee5428a8911ea19b454e889f142a208435483810275065e0078017003e180c9b985ad037e1f4c0bf86811be90266176845f0c06063c094808d0abe14e404093730002031400384f301264be440a82d3032e532426592812732041c34e82d10726067c04c817f0d2e081c5158a6b15f20fe457442078a0226ba04cc09912d1067e5428a9114a60fe450a419793fe155c531816391ea242c27d88fc829f0adc05a41358252023422f855f0102180c000800709e6024c5d7895d0a9215142a681cf016a488c00780e30c4e04d4a0f834704260c4c1034135837e05fc23583f08253023422f8081012604a42a292f9026a053c90e413588be180c04681290a8a192c2d992f90a8602040008093016a118c187831300364c7c193810c8253023422f808101264b1400b82670252487405a8463061e152497c41298102024c05a845f258a038c35f8627001e005c911808d01020004279846308ca15249ff84e7021a4be4940814706260c32071c45f0102024c05a82b7263d034661c84f709fe30d2046c4f3011a15aa04cc50112f102360498081016a117c301861c8103058c000845f000e157c04c80b1059202c499c8539007e180c9b984f3012604d40af82770b1a1644040825d04a6023400b83a911560484043812901c603443af854906ee06fc71384951b910346096808d0c06024c97c84f1057a03440cf8627032d094e30181cf03164be41b2935905c104d601f860309e604d490e86290e820f7c51781c52a4904d6279803f065e02c499c85390c064dcc049858d0b220204129818b04ba007c00b848b025a0ea409a8121010e04a41bb83b10b36161408982cd01ea0bac18a90cd02ca16747a94315833e0f7c0cbc3150846065a18ac99114ce0bf44e042eb92ca06b4529419f957e065a04cc45f0c06001c000816309e6157c0cf831504ee0d544ae8baf0a7215342a481cf01620264096846b13fe0bac61688f4862b001c22f800102c613cc2af819f007e02c45d7860305920c5490e862905620ae41ec874107be0ccc0bf834b0042245c4ba89790bba3bda1a5ca2f022a180c04986ad039e131497c80f50f4202dc775936529dd0cce29c846b06660bac0964333839e03dc777849920f10c5622f81630002001c279855f033e02c41648baf0a72180c4ae83550a92073c00f812d026a10fc175809982fe0262175c46b032e108c529407b802e007c03d95168593180c2a3854d031e23ac97c419f89e62ebc29c860326e6024c9b193cb0162138c0338caf0a8616e42a481c7258a4be4278812d057a09d4170836507621a7c3a0834b14e651bc1f487a102be065c068c17f01a24efa0cbc2eb0591058e279845f0162024c003860302c6057c0cf93390ad61cfc3168bcf0522065c2cc9505092a35f49c2917e837f25b44b484f512c9067e22f816304ee13cc000803f033e06fc11b42778c0648741f18628846f180c165843d04470ae498f41bf88be180c000800709e61cfc31686290572507c1fd8197031e10b42cc801f17a2360c08a85e6833f180c9b193cb0b7215ac39f862d0c520f7415c941f1c1e50fc2cf41638126001c0cf845f0c2a00c427981bf0b8e4ce42b5876b0e7e065c2cc950502fe058c5bb8b7b0cd208dc21541bf89e6117c00081bf0ad6024c003819f08be180c39f862d0c520ae41fd8197031e10b48668598837f00fc3019363279614542dc856b06960d1c39f844482cf071c1d440998d222592000c00702f6000203ac70f08d1000600384f3000223a40188099028206fc111807481330004003809911d200c404981bf00ea046411181670162457c358906a8447046411141bf80623bec77084491ef5026600380010062024c0cf871d09e623a42638b75096e02620a1c2e129761802086c6bf29c901ee49c84fb128d000600388e902f6117c30184f30126131c000855f028601ec0a0810d037e256c35b835b04d6073c985818a84d724d4498850311b106fe301931f0c5217c4326814f861e02d2086c4f30126117c003817b11d2131c000855f028601ec05a810d0c06395402284f3098e024c1d5921d059a1afc2c6818f0316150c91f8ec6821b117c98f800702f623a41d5800080f7180c2799339016201ec04086291ce2256c35b835b04d617f42d7926103150206301858d0b22400437f864d10560d6c1af825305c101ee058860326e60b3413b86ad039e192c2d7810d029e1804040807b037e12c20a7c60326e6189c3d4935909e24ea2086c0b10c064dcc314810d0f51050e0a1843508be024c27980070002157c5d784c711d205ec30180b5059a0eac0e7921d25f2192c35f83150ae24ea40c5414388be001c0bd88e90002024c279855f175e0ccc90e8435098e180c05883d9059a063c0e785430a8e4be461082b105720b843d0836d06ba17340a1814f0992156c0bf8423211910d622f809309e6001c000855f175e23a40bd8603263e18a419980b5075713cc2638603061e0b340e792f8866713cc2638603059a063c0e785430c964d8c2ed42cd926a540c498400189e600042b542198432063a088d36302224f2a000c09308be180c30e92f10e7e0ae431482cd016a4ce40cb80010d1d0b360498007033e13cc26388e902f6) (q (ReplayFast.packedGroup 6 0x4d41638001015e013c9b9856901ca0fcc3fe85af02f202cc0ef81db01e203bc19486c30026010c7e983df00f201a40a191971bfe12442d0858b09a6096c78d40698286024c034849122763a248a094a508b1000e279845f0c06063c04d8135058e117c301818f263e0344158809b08be180c31485910b1a4dcc0c780010ad21ff40ea84f30406013c0ed80f106523f4c0ef80b30be604d4057800301fa105c2a981590e6e025c0b5832308f205ca0acc787057e08840ac849502d6415a0acc6bd1e69034604d845f0c0618a42c8858d26e600040ea84f30406013c0ed80f106523f4c0e58135015e03440a1c7370932025a068c45f000202cc279809b0c0604d404980d1294a1244034d14d22b23f3c832400388be00042b4809b0c0618a42c9931f052202bc279828b10ba050c03487371d561a5c0e3800322e501a607b8cc500d1050e000856919f5026e00085610002075404d40fb9eee160478f409b88be0004027860309e6024c04d921d0c52076c1ef8c6701e2063c072c6c10405026e27980b30ad2180c0ed809b087a507c03380f102861b1c247409b8086165c1a38a2e809f00042b0804e80d33ca479d87d91ca1013e22f8603000213cc049829901ca013c059806901360c6c314409b8c064f342c890010dfe0d7c0a140698c064be46078c210be24874314895b06ba0ac4170404f8002117c07280af0532180c0d48093013602cc0ef81d503b6072c027921d0c52180498e82b92975013e42484f30c064f3430a85930b221634022804f00d2189c98e835d069a0f92034c84900d20fac8254069831e056455f8562809f13cc263937304d603ec264818f00d219242f98fd30aa6013ca5241438ffa059a07dc8490ffa20ac0c7931d129624a44a388231259026e000845f01ca180c04992f91842026c07d41238ee6353a07dd21d015e0d3c15b82b10285026e22f80e5000207540ef80b30b22164c3018c2125f203ec9b98093024610c49d482e1027a088c072845f000207540ef809325f2180c61085910166048c9d493730bbe164c218809b031e12940ed81cb015e13cc14c93cd01f6131c264817509321cda0bacbed01ee2f84269853b235d048e31382b104ea0fac17040e5853203ec22f8603000213cc5d780e5046e48743148175263a0dac1ae882b0b821a1c44d82b904de048a0bac45f0c0603ec14c84f3175e039411b921d0002024c97c8c2105720adc15887a1024702bc07084990245039600081d508be180c0cf829901ca18a498e882b0b72000405783650e1a212407d9373039a1d0434f8175044503960cf800108be02bc0bf829909e62ebc07d860326e60abc98f931d06ca20ac5dc810d01c6075411180e4855f117c14c819f00020b340ea82ae859b2ff4164c2b91f4d0abe313884905720fa47d386c7069a0d743b2419f833e117c97c82c9243a0f34301864b0b72308400080af02fe03ec9b9809304ee0ac43a0873905c20d9434f8175055d0b260cf845f02fe03ec00082c903aa0002164c60326e6192c0868627015e08341c380e3055f0734111c49109b1073624c84f3098e526c3978bde81cb039424c8a22833f117c30186290c9616e4049817f0446167c363931f18424be400082b104ea13c40ea83e881f7117c301800109e6131c07d8299033e4f340bf80af0d1e0abc164921d0af6025c223929d01ee213498e81cd06da0d743cf829f09de256c8cb409789e63ab404b916885930abc279829908be180c0cf93cd02fe000405780fb0c4e111c04b80f7263a0d74a5d895b0c010abe279829908be180c0cf93cd02fe0004057868f01f618a42bd844700aa025c94e87ab109a07343cf84952962163a0cfc29901f6117c2798baf02fe067c13894ef1d1e1a3c67d86e10cce327a14ec603087a0adc90e42998ad200020e6cf1f1ea600f43a640fb88be180c00084f30ad2067c07d93cd1caa164c90e82af0d1e111c0e682bf24e61f0c419809726ba1e3c7ba409789e611cc04b41cd839a3cca07dd4ef08be13cc26380010ad2067c5d782230c060ae490e820d26e602cc1c380e303b6072c0ea81df03e20a741e4884901f613642b18d6f08ee0a6430d40fb800206a407d868f0cce33ea14ec4f3098e0f9410580e509b231142b18d6f08ee34d414cc66701ad0976301864b10563e7a129cfd306560552027c495009d0886897905b1f9e44aa109c2950919081e34493c6838f3a54239916a837f511c7ac41b58d1249120cfc0af000105fe0598000829f1ca486e413b99b22ca427f8cdc826b16cc230864b26de49e2094ce7502363ff2088c4972151026614e909e8003026400082e881c7022c06a801481330004040408d89e63fc42598fee810312fc85b407f99be333466d8cad0efa3202000c00100fd01ee44c8110800f180c9b987a912b9000622f8081012600040a7921c8003117c04680810c0613cc09a858d0b22000424585270a86151c2a2818b098a192c1b4835b0be2051c0da8681023a389c27b400188be04d42c88129011a157c04086030002001c2798093031e005c071807b038a256c75e85f125020d8450e84a101321cdc24a813b02fe065e24c906e827725b427e88dc8133259447a81af14a501ee0408093016a0bb422f80e30c4e180c0c7800f038e488c09a85930b8e04a40468001018a001c30a80310442) (ReplayFast.packedGroup 6 0x14642fc86c701e5007e00b8027000e137401f813726c64ce426d84e1007a0454027801f27d1013e00b800700ce300402e809308aa04dc89c803903dd007e81f804f003e4a045e8931e809f180c10c92c5263e18a41648530807304dc0bb84c30071005e2b380168063160c90e40178ab2013c1008135002e1594018404f826a156405880af0aca009c24a8079227645a4859917322d605c402740798ab2009c24c80b500aa02bc2b28027000e024c8bf90b7230e061495b87c5158606dc03c8138816b02c432d8026802f009c00b868108cd005e09a8027025600f42d180270ace024c00385590aca180c9b980f702720d3c05a80bf0cb61ed43f780168273332c1c18186802f00dc14f861321fa005c87b40378122126401b40bf80aa024c00385590ace1594301937301ee04dc01f91fb10a247fc15e92f90c9a16942d7845d099e04e4930824f031e1c5c29891570d122f4405f9318827317d42f985250c52130426b412b826a001c30193730aca156413f82b7243a4c7c3e9825d098217cc800831f025614949408402825704ac09c92c905a2475209ac027007a4fa408ac49b004d03de05e80ef076e05dc04a87650c9630842d792c90986135434f8beb1f4a13043f34095875e13a40aa403d892a009e2b38559007a3c1407b8095007a3cf47aa81851ea6009c3f781151dda059400b81258aca3d7208ac0f7012a001c0498079016903de01e8095000e3744782860326e609fc15b861d1ea6487498f8f5d0d7e09740978571031e1a7c1f98fd3098212947768165017e045409b86f51c8902fe226946707f502560df803d8ab200f2034c06b048900f601e806b012602d410f81dd007a26843e2887d01ee1e0c27c80690c06001c04a9387024a007c05f8218812b3f6404a412593421f04427803323fa15ec511847b24a6113c08a83c481ef00f40358093016a13e4301808b031e00f403493730d02002c04a8745043e07740c293c11341025630192f90c960c3c09240698c064dcc024806b012602d4340898100d204d47868f07086e025423787c501ee21f47ec413583ba024c03580b513421f0c41982b7263e09742d2845b088501a62b2860326e6022c0c7852d0a5e1ff43e987a90b5e0c6403441098b5e3f4a077c17725fa122450c92ed034a2a641ba810f0986172475f403d89f21c1410f80b1000e0fdc0ee809300f212443c18137007e15943018f7d004e1fbc3fc81b702be03bc98f862905220ac415c857b1e663c7c0f08c0b007a07fc11d83310dcd03be09787390db6063a03cc137007e15943019373011602f40bb818f254a03b497e87fd1fa615c41fa921c80b71c9c3328d60800f001c02d807901ab000482c4079800e00047a8805b8ab2001c000805b20b2001c0008f5100b7159c003807900b6034624c901880b701e40038be319e2016c0038725022e4b7a03cc0071da6016c003807880b703442ac805b01a3001c05cc0010039016e003805b017202bc2c740b9800e016c2c780070aca02c467880071c7a1264003845f22fe44fc8c3804f81a2013a02dc00700b602bc722405b8aca117c0038e451eaa3c145f18f5d0162034479e804f8fde005a003c495000e15640844007892a001c080400b856a0352003c4950212159c0058007009e2e0405c8b811e1a23a444b404f8016001c08b804903ba23a4960400b843e117c0038117001603bc22f86030116063c296852f0d02016a005c603009d001e0058007092a00042ac8ed6800f002c0038495015e38fa003c4950016000400384912055001e00580071c7d049690e810d263d001e22f860326e615940588ed11b963b6c7658ee3030a009c3f787f9036e057c47481251cd2063c3fe80071daa4d8c99c8c01099e49f428b8edd1fa620dc3a083490012420476682912411001e2d2852d1b96180c9b98451244a1f0c3e2883310fa4d842a0846d0e8a3b7400385af090e18a2005c495001602bc382400b801604d209ec613215904d624a81098002510a005c559001503460c280268017125400580d101df1244049845f016a159430193731e163d0c7b08f751bbe3df40c2936326723004267851724fa3ddc3f48ef301164b147e980270e820d243f787f9210250b407d801726ae0a4412180c903f500c6301829d05660b2c8fe400b88be1594068800b0c0603bc8fd8831253a11b47bf80311e1d03be3f784910c06024c7ba8f0b1e863df47bb81850cce005c236815f01ee042461b400b81a2015400591fb0922031e7ba92b71e15002e3f784910c064dcc7ba8f0b1bbe3d0c7be92b7030a005c3e0935702be23a4063834f027a3c7c0058f3281a302c4382409ba2fe268485b40799eaa3c1424f8f5280e31f747c14069863a1a7a027d33f00e1010e24b902a806306145cd9302802f06140db400f89a249ac23988548003003c0008031230a125400080311ef5003e24c80010659000e25b903480030004279804f0006005c00f800f00d21adc0214069802e003c00f8003009e117c301800109e618a435c80438ad2071495481d501d9005e001804f08be180c00084f3031e005c35b8569038a468c101817901e1005e301818f0c52180c2b0856929ce17c43fe40038002158404d8003002e099c007801f009e000427981d503b603bc3eb89ff02c5000e22f8003037a13cc301818f0136))))) (q (q (q (ReplayFast.packedGroup 6 0x4ffa05bc1d30e82042412e40b5a60e0762059c6290be20a2a058c6810ad902be24c80508137105c07e4095921e0eec20880a28127013c5b440919946327c3b68ca0811f197c8ec4087963e2c6431a8b1a80fb197c6a6407ba46a144c089860080ef06f49c64053a4962194314405180a60142033c17701e1014e248805280cb2c2c5f3806d1719017614a800880ab152c2314001800248da029c0011d8901460008ec0809300047df404199a6333c2828b268077006400680ec801700ec27980212602043c020804900164ffa024cc430a0e2c52005c001004213cc01d87d70a92002c36786c90d821b1434386a1008214e4980837106c203e420280491aca013c2838d311b5e36ec190837f0e0e01443a786330b8a17e442f8db10c76348c029818d0fd620b42d48561218d014e0d480a480a300041bf88cf11aa08fc3f68ef1031a33fc0d583d71809013e5b3876d16c90126202804916922d9c5b28b6312320e042f188608093000420285071a6236bc6dd837f1232233c46a823f0fda3bc40c68cff035606bc60283d71abd010601084f300761f5c29c9301021e361c5ab8c37071a1524005840527fe1a8434386c50d8235ec2f78d891232234482285cb0dca36042e3833926c900ee33581511ae900866ac80211b0e14145ab40218a02140c5b2400b9b7a362c2838b68800f098c7d5400588de4612000c03b016600040058005007602c472580490042031c3e2887d1e163dd40c280071ef615949af8f7c80431564000c00b000a000404980208077002c0028001012600842b3803a807f3d842378f52807b3d5c2378f64807700ec003800500163dea01dc00b000a3c2c00580051e86002c00282c30aca15647be82e51ee9008603b8020807314a438a818e806f1d1c651401fa75a3e2a005c007000a007c3c685590015007e00280011192159c00f40358cbe474a00fc0350922007c00280b91e7a3c1496681850f8a21f49af8124806b001444e401f800a007c003889c8043001c7b8401f800a00044648559000a1e340108035134212443e2887d0aca007a01ac00501665472010c00501620d4a00fc005030a4d7c7ae400b800a00044644005803e00142ac800a800b02c424a80d5000a1564392400581aa196c0578cf10a7202bc005849b007a00fc0c282c3259a1f043db921b00424b1c14a827b09320014048831721e9008696687c10f6e001c04984992306448401085ed053e43d2010d1210bda00e409c80368017126c12f803b0932125483780210932125480c80350932125489f80931c463884059804100161a52020c035227e024c146834300fa019201ac065068600ec24a8059032e48c43e087b7005a126401a8091053e0a5487a93b5224100d624c8065003e0d0c352849524621f1c43f8049011e2e3c8c080410cbe00d2020c2c3102e18f48b0823b0b4a53ac8c3403d8042034201dc495003e0d0c24c806522fe4e443e2887d281600d62b2918680431254010858f003e156400f8035000e02541ab403580aa045c024816d25810086003849509320164027801f09ba015401088e30cea0a9c04980b105890086062803d009e00d40339339004100d60038035004300841504035804200040038555009e4d8c28c800727960174020808723be15d43cb8a408043010402780b12796017401e80c50002024c319805502da1e64207920300a6125437780670076021c01a879723be098403d91790d0e1c043c28a030bc6008201dc04f0c66031401e879900ce226402a816d00a6125402093cb26c6041c01d80510ae2266415c8216807718cc02080b10002024c8bb807b0cde061401d406787724d8a029c0b127964d8c27380530d460994a0494ce80a713740498633081e010402e8053220e030c09682c302f62482029c60528b6477ca0b8086806b013c0588053279615c42ba86870d361a6402a816d006a024c04d80910f6a47ec033409b8082017404380b111322fe414892ad2542036a033c49922fe4b3489f4053892a014604a80510162163a028c04f0aca019c02384650b7e0dac3b38789012600f40d2835f2692477c0288053012a0154228843f013612648c381850e8e07cc617409b800246247148e25231a450416184231a1a30a462f809b08fd019e2b2806700a9026e0c1824906b1025602a8049092a1594033403b825a00ec161895881171da403cc06d1945013e02780558932125401e90b6809f013c058805480cf12648c393c322fd015624a858f00ce12540009059022e01540b6855925821c92033c4950b45013e24a85a3009e001c24a849902da0314049913f0936460c927862f2241019624c80070e69013e24c849520de12543399168807f001c33a403d8ace007a004c24b001200146e640098582197412583051b9a206c00489e8804f126486b401f8002418a003c01f092a001c06a401f800e000400bd4431ea1001e2b38559000e007c1004007804e126400b8027007a01940038093216e45fc710809b007e1f043e287b71586013c1c1906f290e225c6038291016e15949f4921d263e461c09780150e3e06f48ab813307f5013e01e80171c42001c0498565009d0196013801f007a163a027c0bd0116019c5fc817701de025496480fd031e130c242864a807f2fe413385b3247e019400c800d0c3e20ac75f8b890de2) (ReplayFast.packedGroup 6 0x44fa0c7c089031d067e05582e2833b0b7c024419b85aa01220ccc2dd0091065e16d8048832b02ac21f41918156456a0c6c0ab0575061e16b8048830b02ac1394183815609b202bc057009105fe0558270805702240154179832a01220bac19b009105ce0cc8048813b027402440a1814201220b5c0ab1e89059e0558f0282c702ac7a3406380c601220aed0f91dee43847878f1d214d0346204840d01a2166a0adc0ab06be0dac21f40b580921cfc05a41158092182c08a4077811201da0a6d21d0c060f6431440eb8b9e03ac567413381564b3c06a412f96fa2e640368b028253012405580a1046a04ca027c76f009d046e85e846f2191001600291a882331754a1082331809029e29c8f051ea2060405340d18c16034208ac69302290336066804882270d849684111809214ac0ca8413025e0b9a085c089022503fe2f780ff1b221dcc6c640ff8ede1de46c740dda11e012206bd2750c7e056c342931a81ab01241b0836d03223102033c34100cd03069b48f6e815b0124297812881530f0c34540a79eaa11647a74099a1463b5a04bc6770afa50c4884408d89325402021c2bb11462df2001c04900a2010c0bd88e9000613cc05381090282023427984c729362c22046c11d02363b2a021c00309e6010a001c0510a7a1264001401f8092065449f852b022a0004055801e8007012424a84f30006065429580ab0002029c08a80a9011a025c49f801f8abe007c1428049032a51cc04c893f0b6e49a2054c0511c7902360558495227e01240288003014e042408e84f3028200042958195092a46145ab865f0cba19648c391812306309412c91211e3a43d2001c049014e014427987a302f6497408c80ab0006050458340038fa20124053804924ba0464028817b0f4612542798109028211f423984c722d2460458493bb0006157c8c3865f1615007e0248001015215240468043099e14ac08a80a702120654060934302ba0064085944f01321e64024808902be131c00080ab0a56065452b83fd00a20a0c30492a30f52198c3a0863105220f74a4386cb0f721eec36e88531586125400f811d0a16035c9d68c3a803f131c85b90c1003e355a054c0490a5604540ca85570186157c209908e8133012403180a928e5023683180438086510c02480430712131c05380510282042403fc47916aa0cf435d404380920e240558001098e029c028814102123d6c78286ab1e7a2d7c2af83068007000c8dc401f811a1622000c0890092014405581d3014e157c000807f003e065429582db022a030c085815d143251340218141078e0f2c1e083cf0392182c16e86330a72027c05680db02d60262056cb33166a2c8c5938b370d5e1df43a4837b119e08fc19b81f1011207bc38440438086042204ccb4b16ae16545ad407f809251cc024806304ce02a200fc04900020b6c15e80a70212074c055852b032a014400f81150186042c0b9944d02ba057c1d28099290e1ef43ce827d0222429200fc04914b6012400082db032a14ac00f810b02ba51342af80a703a602ac02883cb013205040848b2919b61acc056866501a9007e0448049000214ac0ca80dc800307040249097032a028c00c944d0782057c023801b001a24fc05381090abe074c055852b14ae0ff40288a19075e0f2c1e7814118820de40a68001114602649f384cd067e08ec03f819d02ce00bc03787ad0f6221d45618163003e06ec14b84231e7501fe0a08109005a01fc03787b1158612640dd849b236e45743c882f1167101fe08486b3054602b2000c0490a5604540ca85570c86029c0288141212e028c00c944d0782057c023893f0212157c0e98633015601fc07f8173005a521c3da822b000105ce78484731e0d03fe0248141127e042407f8167165a2ccc5988b21164e114c17c8f3e82cf047412a40ff8282042401694870f6a0004021c11d022e010c0564001965a2ccc5868b3116422c9c36980ff064a089417c8000829b01240ca83fd0a56295c84b83af1882029c0288a190282028c00c944d079e0f1c1e581150c160f040af805f00c2011c00d800d127e04242af81d3015613b42a486510b824f9c45186f3036a01fc39d94870f7226cc0b3816b0d562ccc59a8b23165e2c9c9c08b3700de1c1c0fb877d029905ae08484791d5a125c8cf41678092029c028873d2409007e00f8f4882c73d0c7a08679096614da04cc7e1066a184c04c413d827a3c220acc049014e0422055c0ab0091052603582ed0576052413894b50ba63152044c089009102fe20983e6815f043c3144049815e02fc024415185162afc07e41439a9a0bd4641413785f20bd462b413584620f3494a4133a7d60552060c195018104be0ae8019159504b61af839706f904ae1a283ba8253181c08a4125811202c49b985210ffa16e47d8939a822706f440740b9a7764e6c5a68533094a24fc275830b259d01eea3985b127764e6c91a8113207e48ec03d80b906da24fc30492ae822b02240c7410f8c0618da084c34307fd03de7cc82db179e0ac406980830462006c1d140ef8b8e157c33d838e815302243888645289d014605480af015203bc054805081df125402440ed8d6e1d0a06ec1c90aad035609490d481a3170432840c781122554138923d133201840f180dc8187022424486470072155a05fc49500a102e631486c10a22)) (q (ReplayFast.packedGroup 6 0xb043c34049817a3744279815908fa07ec10c8f570b6216dc2d980d702520354137926f09d6019c37b8fd50d1210043ca873f1d5d003e0d4819102b2047403f804908f211f47aa807b001e3d5c0af82970432076c05e812903c209cc0be88810fee06e2024c1a90322056408e807f014e07ec267804d009201ec7ab815f052e092c15f87b30f622074561886f037214240be84ad03c218fc7ea82bd07663c6c15d8302814f012c043c491001f06a40c88159023a01fc7aa807b1e9e0a5c00784ad04990136279804d286a0b1c96e87d7009606a40c88159023a01fc5aa84af14320a5c03d404d89e6232ca47804b035206440ac811d00fe08440ed821909223d6c2db807b02be0a5c12781291e5a04cc13782c124de021c033404b809a06a40ac84f303223d4c02485c71bba37847ba8033043a3d840ed81fb099e012c77982190b6e16c423c811d00fe08440fd88cb1ef608646ef815902ee093c09480d71e6604cc31c82c1010f06fc686404d8352056427981911ea601242e38ddd1bc23dd4019821d1ec2076c7bd81fb099e012c77982190b6e16c446584791bbe047403f841d02ee093c09480d71e6609bc31c82c1073a1e1a025c479023a06048fb887b110226cc42987f71dfe3e54284850d03724d5c025804d048e12d420f8c3c809306a40ac84790322047403f84911eea3ddc1258493056e3de43d687b10ff62b0c0248ef3094e06040af81b926ae10747be873f06163ccc1f78f1f044a2ed2024c1a902b23ddc15b87ad109e1fec2498f7902b23ddc125803302ee06d47998049089e12f42568fd51e3d01260bb857b01f62f2c89c804904f101ee0d4819102b2047403f8f5500f612b40438f5708fa092c3fa81811dda05dc7ea81091709021e7aa8159010e029c776408780f612b40d48f550322056408e807f049a076c04380e6849b3d547a7824d1faa3c6a073c1e103f605f42679456814f047427981a9014e0604a2b84cf03f5021e0d4807b095a06440ac811d00fe084405e80a103523d6c0ac811d09e605dc7ea863f02523c6c1d783b324ea09041308133030a051c043407b82b23d5408e800f1e9e018c7a98191092e3d6403d81db1eae11f412582bf0fea1eb43d987b102fa060490d881d158621bc051825b15da143c15e8f2d0dbe5384390931f0522444430c827c80f706a40ac8f55023a003c7a784f3032201fc7ad807b1eae11f432e8d6d16ae039c13d407b835205647aa811d001e3d3c0318dd109e601ec0fd82190592133c2db810704d2515c0a384a502fa0d740d1819f01450b260d481591eaa04740078f4f03f6133c0c8807f1612515c0c081771dd901fe2798159098e526c0a08b5f0ad601fc5aa847d08e63d5c7a7821903b616c47ad86591eb20c2c12c8045040506fe1cc8146830b0d7c1ae819e827f197c5ed406b80d604fa0a3c06b028d01160358044828301ac0a0418380d606120bfc06b03050426035817e80af015c084415d82ba06fa0a8c76b02a1038e31380e284a7277c1be40d78dae035a09bc2f1026d02de05b81d882d71b8c0b540d186d60342027c721009d04b61cd812c81df15640774009801206920abc25302ad0b1606282fa82c3058474042c39f2e0692099c3690265021612593e480930214024405d80ba069215fc6d103490aee2c580f6856f52ac0d240d586d2035215ac781085d04460888ee4855705cc743423980c208e2138c1971225034e0c380d282f305e49a1424b84960692118c231077e09c214bceed1e0a0594665428f881a0e5c0ca424f876602f40bb934f025218fc244828f04de14cc0dbc01314bd06d653780a1055506460db80f682db093c14b816d0369058e07b847b032212640b142b396962d743ba8b58855f11ec23c8c3e854f1824158862a854718242b742a189124a4495141bb9fa603320d2c0f7034a06de24881b682cf014407b849502cd069624a80f6827b124407bc1a5093206ea055c0f703b1010e0558042818f02ac09e4089811214d2024c0490156031a14ec089068904ae044812a80f70124055807a8173012404480ab0171026e044809a8187030c0244095812a0122092c125009103de07b8048826b04d40244039811200e2034c0ab00d10a6e04487cc853302ac4ca429781560b3a146c71b00910a160558350850702242a7427f85e6012213dc5b5009109d6044866084e719f40244271a52a0122137c5e9009109b691c804884d70a6c024426781561102132caa5009108c61188048831702240c540fd811203f206dc0ab01b5098e055842483a302ac0e8426181564aba12dc3a3009109562ec8048849f02ac19d424981562492122cbbf009100560448014848731040244237815630b2119c0890d5908ae0558550844b02ac6ff4205811208120ecc1d90091088e05591488443447402441cf8112073a10cd4730091085e055926884074f5c024420194b601220ffd2d7009107ee9cd804883ef4b6402441f39c6e01220f7c0ab259d064e0c9804883c7137c02441e1927e01220efcacb0091072604481c883bb26ec02441dba77601220ead3ef009106f604481bc839b40ec02441cb9f3201220e3c8bb0091028e0518048813f027c024406180c2012202fc05f009107060558f48837f02ac85841bb81563cf20dbc0ab1e8506d6055900e835f02ac85741a58156) (q (ReplayFast.packedGroup 6 0x1340e882cb027902ce00f805102b21dac068856b01e60a8405380b3074201e4026877d0eee0a92059c01f0ed60144068856b016603cc05381cb0bfa02c410e86ff1846066c12980f989ce07ea079c36b06ba061c0ba828d0dfe028c129801b05b1034605985fd003e01443b586f90ab2145c0e381fb0116056c15080a50b8a0eb430840b3803e01443b585f10432069405986f90ab2071c045815b05420a6405283ad01a6028c308801b24020942059c76b0d72071400f80510dfe520c2b5835d014e01e4165804c814f00e430781ce803f01440ac876b003e041406880a701661ae40e2824301e60694800842301f2040c2b58169025715140ec41038162156428e87fd01fa063c1358019046903e635c92290dfa15641ae80fc81e7076c0fd8517245102ce00f80d1014e041405981d901b601440ac876b031e0724306864303ae17f405181a511f24f3c965824308460522059c01f01a2029c082805102b21dac24487172626073c0eb80fd0ad6026c1368523034a0b34121807b08464cac08d846f0e4e4312041c26b0106028a053c0f301a2041400f863300a205643b5864f0c96027c050819d00f2148c9e780a7028208442b580b303ba03e429c8169034a04ac2118c751ac2358c6998c31048e08f43678707080a20d43a7407980f20562079c0d1020a01440ac876b091201e429183a1014e040c2ab856a80f3013416687711b1601e45b440dd807a1254a1d40d1803e01440ac876b073608ac1508299014a101c11092f90032003400d859b0912034406e80f281a31dac02882a1003e0e6c14c8221003202c40688aa904690346028801f0ed6034415040f38542101c1cd8249255206fca3a940701e606340bd83ec846b122436a86f10a2e4e3a082c1a5003e1dac082931303b2180c10490010c9615143fe42098c06076ca73851703f5041633285bb278a199424885ba80cb469c2379182803f01440ac86d50ed608d41b5835d04ce229c00f81050ab2148c28b808b25ea07ec331840b080e06940518019041252d4129829d07ae09ec0aa88e900ca2aec17b876f17750a760ac824101624c5438586650cbe443a104c12f18ba315c3b78c5a825f0064028815907ae09ec0aa88e900ca2e4c3b78b90820b007c11a835d06d60db402881590ed615ac108870302ea041403181e103be029402681a500a2056416584230412053c85081272125007e11a835d0ed6229c133836b06da01440ac812f011615ac95482110dfe1c0c35c825325964e4c00f80d715e1022e0ac876b0ab2148c13a808a825f0d7402881590ed6198c20584070146069400c800d0036501c291812f1f6e0a741eb815511d20194332865f111a0ae420a412f87a20d1c1e9815511d204ba169c1a505a3199c32f85f6859f23a42a9416980a201ba011c15902d21d1c0118004846b1dac01c80510542056411a856b0a46022e0d2804d05960b343b8808b1b150b365b38d8900da3282165c77d06021ddc654404d82b2090c15d86550ede013215dcd510ede354a121c2bb1a9908d63b580510542156416686ff0e061ae42fe821d046a067a10ec5590ed60144150815901621b54121809d00aa087416542cd8ab206141d082cb00c601540f042cb80a205640d2807b020e108c32a804d0ede0aee5a7806d18e900e607e80390ec50a861cd819484cf05643b5829101b618c431690810d720a8491486ff2906164c2f88185044a0aec10c813d00f611bc23c8f5f04ce43fa150c76b038a036c05886d5254601440ac85590a2e14743f382a1095605ec47481a50032019412682c985fa0bfc5c141af8c2606ba163c22509220aea15fc6030316192c2b8921c857703dc15d90e5052a3c6a14ec5230a3a03ca13ecc770ca61dcc63d427b803200345e842738d061a343a141f582be07d2137c7d50c8109a6292856a83670d8c1b7819482c3184ca8f40759eb601d45ec406f8e66547a017c117005e06cc4a787df083e10843f189b30f9e01bc0b086b525a509862d88218838f071c0e542518b8a094c12841c7811221240e3424f8836090a081c103028d041637f817f04a5039e0828c3f08f6039a126c2490cc654440514107820e42cc23c90c2843f0d7c1cf810f0bf902ee0a8828b0832105c13a875d03c2180c0ec80bb2625087608182118742051a08ac603022a52e2104c49500a2087a018c03103b1066624a801682af11ec237848300790346068840b04d9050e1ad8365032904ce3329066825306f4076410788e61d2a073c47522cd036e06d849501b6039c1c240fb872e060a073c49301b5035e14e809481ab0f4c204933b014502f669688bd1abd029e08383a10a36051a043c6490bf1003e007801680ff08242f9810880cf17d4033407b8f0e050c17b82f918dd019e116839f030501365a8806d18f101260bb863f075e286424480b1017a066432592c90b5e130c0ab400f8096021c0d480d500f60a5c00780d500f606b40af81a909e606442118f5d083a056408e807f042201240268f5700ce092c05080a706c20dc40c18c16814f06a40ac8211023a13cc0c8807f001e03542118f5d083a01ec0af8049009a019c05080a681ab124402540a789e601ec0af86eb03f5019e0ac8f57057e1eac41882731ea9013605e8dd103b607ec10c8f5b025216dc06a826f049e49bc0338f2d0802) (ReplayFast.packedGroup 6 0x1dac0058ee505ce077c1b5835d02fe015a005c051008e0e741c8839f04760564084801f08be06943b5836306b6001439c8741009e056401f80650cbe186c005806908de1264a8f80170846156401a8f5480d31264a8f80170846156401a8f6280cb1c640ac84992a3e3d6c211846f1a9a048c6a9403f82b200fc446404f84c207ec5cb869e807f00143a0873906b60d8c2e3865f0c3600fc02781af053e108c87a84790179013e32f805b0f7a20741848423010100fe2e3951f1ea600fc211847904c207ec7eb804e80b7521c24a815f027243d40da81272241013e6968d551abe2d3c2f281a715a5011e0ac8109000a05fc1b8837306ce0dac113822d0452013c02d80650ed60014a4f815902fe0dac1b38371021206f40234065800a1dac3a080650c424a8ca93895b0ab2229c28b87e7019901962ef818f0d32149c0dd405b831a189431387390e82063c2bc8fd30d3e149c066404f86e60dac1b38371000a1dac02782b1079a081ca4f8fe10d6e549a027c00506d60d9c1b8876b048a4d4ca4f804781da549a00fc76b072e01440ad817f02b10016028801f000a0e5c3b5815b032a0564044817f02a6013c3b580050366056c00f83970492050c20e829902b205fc0268ceb03c2069411d80db0612206c05189b3008e016c0608a4900e600cc7ac405b8936125c7a9803f006601ca027c76b000a056c00f8397053205640bf8195011233ac0f081a5051e199432f81530e5619442fa812101fe013c08c83d701a90016045800500b6079c0328159003e1dac038406580b6022c0ac8069034a01ac211800500fa019415184911e9e3d6c7968475007a054c32f81271e35016e0d2806b0846016c002407d8116056403481a500d6108c059807d1f1101c6989931f0c0601fc038864a81171264002407183b24c4c98f854500fe1ff2035c00500a20ba2002c06900a20014040406982b2007c3b5806300d60a2c01c826b00d203f201cc27503be00e2035c067043100160d28423000a019409985ba80cb056400f876b00ca0e7c4f1863126260ae40bf836b00720aec6a640659a9a35443bc8d4e800b056400f803f09360194002806b045a01fc057400582b2069401f849b00ca108c98f80050cbe01c2044c36b06ba060a038d31f003e1dac151863119a208944f1820b017e0a2a035c159003e00fc24d80650ed60ae4084806b051617e4311818f039e1ff413a406b82b2069400f803f0936019415c82b108461dac1cf89e3114e05fc989836b0452001401c808f0cbe0b046ab8d5d08964482027c11b016605c4032404986d60d740bf401f80a20564024801f009e01ac0388ca50efe3282038c77b0efa327a035c01f18ee31e43bc8c74809f012400f828b009e1dac044856b0a9201a40e781a5018601ec05180e700c20df432185fe809f007c024828b0dae1dac04480b10ab2054413a809b10921d7413681a5048e08f4120811f00f6013c30085ff0c86063c048806b299e1ea425284a300e2108c84a846f212501c66af8d5b1a661cb43668145031101ae00f804905161dac2ac8275009e17fc321818f0b5e180404d815104d60d741b680b109e6022c36385ab1d5e01ac107807081170694045809185ee0c0468987791a29022e0d28241049602f4211806e80e3006c193404f8092007c145876b01360544044827504da069403d824b01760372024c04f009205643b58249003e03fc2ac81bf011601c4048408b803e022c03680930ef21dbc6534093803e535a045c08b16de1dcc5b5408b8ef21dbc5b6404f8092013c00f876b081a08dc0ac815b007215640458093039e152400080e10c86180c2ff816901b6039c61f8ef7027604741eb8b068127018c14181e080d315240fd404980d201240d2876b25ea056400f809305a652d40484093809e1dac024845f0546198c051801b00324bd400f82b921023edc19383bd07a607d408c4069809e117c024876b02b6007c151866303c20df2024c45f009e05643b581430366007c0ec931f262629343fe83d7077e0ae408c80490932024c1fd80690c7e05b40b34093a62615c40ec81db0b223f4c07f8cf708de04e2034c76b08be0764526801f263e0f5c08c82b9077e4c4c0278159296a0fec048863f0cce40c2024c76b08be0764526801f263e0f5c08c8433057a4c4c2bd82b90522013c045841d02b206cca8f800f034a024c0b2816f00d202443338491052e3b4c0248f5680d309040348ecd00923b9a049cf531e663c7c12084571815022e12d801b046101c60368092809f0564044876b05320e6400f808b00e22c7c0278b1c80e3007c044808b01221dac14c840b014209240ad8143036603fc05381a10ad601c497c80ad01a20b440b140d18c0204b43d484db03f501c63b580d1044611ec0b1866500e103460d286650cbe03040ed872a818302cc24c806481673d642378f66814f02742ac854700aa063c0d280e7020e19942ff811d021e0302045c089003e022c03680fe811702243b5829907320284049808b05ee0692045cb3f16821db45a140898ed61534044407987360a62026c1e5055a075200fc01f00a205643b580b311f224149e7804d0ab2071c0458275034a0e6c1508299014a101c57e80a30d72006c9658287296a04ba026c76b01664f3c00f80510e0648ac914856b06ba10a405381cb00f2)))) (q (q (ReplayFast.packedGroup 6 0x2c400580050ed61b5c386874303b24874014802304ba0fec88b85f3034a011e023805519a204dc6584055860208ba023cc5718920be46274029a43a0764002870d0dae05640e985270f5206940848028800300840af8051001600143b586850d821b0c35b83e5006e00fc4248559000100fe1378cd51a0e1dfc681403782be23a49d78135007e0252010c15f00a200141ea802111d200dc01386c101e20e64034803f8032003407a403780a20084474876b036600141ea815f0162002c0ac81d9243a180c39c859b046e0654078839709461ea40d2802980d60e2c77b40278ed60a6c00240218ed601440d980050786057c058800b02f2008c03b80210d6e01e42f54021800a002c058876b00a206cc1e1815f02f2008c010829a8047487405b810d04b900863b58005293e0f0c0af81790262052c028815b03660f5405881590d421b04010819306f20e5c1cc80231a0e33bc67c8cbf166e3174282824b2851008e0118027165633040758ce4804f1ba440f823f0f4a22bc5678b25189a331c12581c280472c8c6258cb7197632f4282824b01d22b3a010c0050786057c0bc813102960f54028800b02b21dac31f80a9034a0064051822100d233ac11b83790046009c5918c4b183632ec0d580cb0041009e0138b2b18a6307c0d580c90041009e374881f104e1e9492c8acf183a2c941d38cc68047309c6778cbf166e317406781ab004309047f4400b82b20694011800500aa1d0439c800b007e014402380210052015c6518027084601b418488190f6e01c401b849900b500de005803f004600a40108051008e015400287390e82015c6518027084601b4184881900e200dc90d80b10ed6003c0b5807b1ea901c6028876b0e623d6c237847b1ed2013c7c2402780a2547c01387470cad009e02880272a3d015e02881610052008c00280550e72002c01f8051008e02c4010876b0846015c038800f00e60a4c01b8f551e6a01ee0698c8318ea11ec0ca82a101a23dfa039c0371e4101c614f80370c2d00a60118055001600fc02880470042197c038802900af1c8c14f805680e3197c028814e80531dac028856b0cbe0014211806d005200143a0873900a21dac2378071189e31741ed877316fa316416281ed15fa01e40a580a9009e19fa038c00507b2189c13e8c730a3a112c638406d98de0f646284023834a090403680230cbe015c793406d80a2069412084ba80471dac028800b007e011c02a80050e721d04035804f034a0904010856b0496108c038806d00460bbc03983d902b61c2c291837c80e713cc0028cd104860f7c29180bc80470694211876b00a215ac0398d111ac6090c05080230a3230c423791011ab501ce3b5815b025a0df40528523167901c602880050ed635341ec812d19b602941778d1880d752d40d240558ed60154002949f001601c49b2876b000a527c0d282d3296a3254046809680ab002c02a406980a201aa02ac76b000a527c02a40578932442a02ac0050ed6015a010c00b000a1dac02a949f0042015e09486008043015403b800b007e0144023802106be16fc10c81a505a652d42ac80e719050156005803f00a2011c05880050e721d0402a80150a4e1a7c2b88219000a0154313800b007e014402387390162188400a85270fa61dac02b85592451015600287410ed6015403485590df501a6005803f00a2011c0108055000a1d0439c876b009e069415381850ab20e841cd839506be014400285fd00f6087c2e281070c56535421183e301e22d140018098809f02c402740558016180403980050e82002c01f8051008e00841af80b100aa18ac950945b09c6118202ac1a5296a01cc005803f00a2011c010835f000a170c1698c970ca6325462b90f907aa07e463440478ed61b6436a81b3034a17fca5a82d30ca50086002876b1b26001401083cd07b202c401f800b008e01cc0c68069039a093c0ff8239013a01dc02a4073800a0f64158862700e5011e002802107b202c400d804703fe028c140857300e5011e05881eb03d2063439c804680d71dac0354077800a1dac3764071800a1dac09440218162002c002876b0042017c1b6837102e6028c0cf80690346182429385df135603e402b4069800a1dac6c98559000a1dac7f9829b0d0e1e240d280e705a61a9a010c069000a1dac094876b000a01a4a4f800b1fe60144002876b26ca156403b8c3f028e00840e884910445015603880550b7901c67f9800480d302c400580050ed61d0403486210c124a8c0388d9300e7014401f800b0c0215649b281a5187e52d4001827d0402108c0ae4071800a01443b583db07aa056c14c80a50ab20954051895b028e043c07085ff0076000c61f4069800a02c43b58233031e177c4d5806900ad01ae14c80a5014501a62a181fa80af00fc00581a505a652d40d88051000a18ac2ed865307b62e340778ef6807f00143b58ee50e1a00fc34387430c0a073a01fc6d7000a1dac772805105ce0d940ef81a5001a006438694a3093a0444005803f07be0f8c023820709ae03d416740478e821894119869e807f1dac00282e706d63b940ef80630b8a1b5c1b6836506ba006c0d2870d2946127400581d5003e1d042f08015007e0b4ca5a8c6518ae0bc463a403f800a1dac6c985fa803f00143b5949f056a05a406d8423189e17eca5a400b800a) (q (ReplayFast.packedGroup 6 0x443a186c10002004c6038f7902ca05bc77c8fd51dbd004e00f80050ed6002c00887430d82000424d83111faa37b2008c1bd0009001e3b580050016001c361829a800f001c00680050ed6002c0008013076a03b400a933b04ca0064058821500ee09cc103856b007e13cc00881a50ce2477c42f950d0036108c0b0401b834a0034005800103e202f401a806503a10046132821903f613848ef822d04fd001e00680050ed6002c0008013076a03b400a933b04ca00640f2821b00223f1c0ac80b1042a01dc13980030ab200fc0a08099002e031c08b905905660abc00382570ce20aac0264019800a1dac77281df05cd004e0008015267600143b580130032006c77240198016036c00680188027002c06d800d0ed600140098001002a4cec3b580050e1a077c3b1933b23de15140e480a2803f002c037401b84d64c7200ac00b000a1dac35f829a801b002c03b876b000a09cc103800107aa0f640588051001a042c99d821519d6028a006c051016200141ec83d5001601dc3b58273040e000414c839702160852005c051000a002c1ea80010572003400a800b0ed6056c0a181b3000200141e18ac707aa0ae43a087390b2618849d9801b02b208cc071824d01f63eda00dc59303b200c4092401580161dac0a181b3000a000439c801527660014310876b046615aa00ac00500160f5400082b9001b10ec99d80688017000415c80050e821ce43b5800b069e164c028862b0c0a005400685590ba219c2006c0510ed615ac3b580050e721d040058051002a06940008593057218ac30280b1000e0d3c33886d5114e148c28b92a1084e1f9c006849900a205ec474951f084604fc03a400d80a2000400585930572001c3b5834f0c56181400287390e82005433888a70a46109c05886d52542145c3f3817b11d20694006951f295a3d4a00acbf9009d003600580010572164c3158605261e01440ac80b1000e0d3c002874103e21dac0d286710daa229c29185172542109c3f384ab11d205ec86c823b00ce2fdc24a906f216e45fc70f802f2031002e0058001057200143b580b100a2005400d820d001a1b544f188f91356038c2c18fb715ca061408980a2801b00340ac81a500a202c401f801f1446184c24c84231c7647342c18035238d007e333801f0c361e5c23d84750432169a00fc6670496194a00dc01509122904000401580020ae4005800d02b2069402880050e821dac0d18015031e15fc302803f0036477c42f82190bee197c30d803d09320a540ab91208037000415c803f000a085413c90d907920f840fa82c9087100360ac80b1000a1dac36b8ee505ce00e40448fb90b060052005c001057200143a087390ed60764301921d016201449ba8583024a15aa000c0050016056405880510002003400d81d90c061ce43a092f90c96027c0ce801f00420f7c1f180230b5e04240358b93171a1ddc5c140238396192c2bb8c2126ea05643b5869f0316128c254802b008a03c4964856a8043007c006800b0036180c32581cb000a487408685f1058e00fa00fc00b001a006c97c819d0c06192c0ec9375000a1d0439c805101621dac1ec814d054208dc15f810d0046177c8ab84a504d1006e006800b000200140e5818d01b6006c1ed802717462ea435b87731749006e0e580db00331dac0028013825200fa006c00b000206940ac80050ed600340cb86490026527c15a818d010e0424a5a804307b6007a009c00b034a00343b580050256445a006c00d0dae000402880b100160564002876b00320764041805f00c204ac7cf835d00260f8c011817a8033002c0ac80050ed6527c15a80190036012498e81cf0c8617e200dc019000a0ad47f940198002002c0ac8005021252d400c83db07b20f0c1388042801b0694002876b001a081c058807709ae1c343a186c300361a8415a80c50002002c0ac80190212171c01083e3079e05dc13880db004a00a40bf837902d2108c65c8cd300822b7a014c05100c20dc41b594d10145009606f826301b20812010c00501e247bc13180610145006e002876b07b6103411b80f08033154c1f183cf04e2036c023400d800202c40058159000a1dac0ec86030c9a020c05580630032003402f8061034a006c1ed83e304ee048416380468037004c52f80e528c5004e36b837702fe10342a940018162002c002876b02be00041ef83cd0026076430187390e824dd400d84a31aee014c34f8021004a020c28f803a804b002c0028001079a004c0ec801b094635dc30180530e824dd405887390d3e0084313815f0ed6445c32481e30af207dc01281b68043180c0af92f90c9602842d785b90c7e156408a401b8016004c0ec93750002001431387410c060f341ef80510162056400d802125f23084050819d00522f8c47480b70212069403590310cce11ec641402982be014405880050ed618fc07892c904c639c430093651ded00860ec815f000a1dac04191170c92074c2f088e9275e15e200dc15f00a20064006809d02aa2982009c00500020f341ef815f00a202c4005876b040e01dc0c68135032e072c012801b0026135c04180f503e9000600080510162002c002876b0042081c03b80db04e20ecc0e587130792135c01b40218016000405582c68003002c3b58021000200a401f8027243a180c10490010c9500a6000802100a2) (ReplayFast.packedGroup 4 0x2c2af804a80171254001c00502b2002400380f700263d4c016800d22fe52dc8b4800321ea0a7c12087c906164484005918108fa0b0c02e87ad230a1feca1e80b4801703dc00281db230a07ec9f88f1d099e20340d682a88007004c0028f5300120564006917f296e45a40318007000610743e483470e7e0fbc0bb800a80271264008800f800a003c006c55f000d002e18580d728dd00260089063002d000e00385650012002c0018198801700140048495001d0026004800502b2001c005800d0022004c9f4801522ea45fc1858259296e01148b482610405005624c800a8027000c00e40118aca001a006c49b001700140068006801300140038009001600367a98565001e000c464400b82b2002c002800903522f8c00384992032016407b830b0aca44841099174801753f4004c495127600140ac8007092a002408b8100801313e415b87ad0922213c3fd847b049600cc185873f1e66002c7bd8009052218c42b2857b0972113a005c73f25e24c4c14882b90af607f478f4007800e002c000858680171254003c0010ab90016028853d2a3d0006028800b0002301c3df84990003000400f8005000e0f8c00680110322108c3328bda8023000400f80050ed6002c00887430d7e1b0400383e3001a0704a568f588003007c002876b0016))) (q (ReplayFast.packedGroup 2 0x45d48c38051216e04740ed82610abe08640fd917f0b6e00240f0800b0c1202e2005c0030162232c8bf9175216e04740f78185050a085c27581470d122c3c9cf818120dd002600184cf00a242dc0be92eb0371001e02884992a364c8c00094b7092a461c2af917e800b097c3f94003800612440048007000a) (q (ReplayFast.packedGroup 1 0x12640f9849501ee461c8ba916900a242dc00491810496021423e87b30f562074418830b22420a5402e8303230a0af414492f903c23fd48bf40098002) (ReplayFast.packedGroup 0 0x5646038011001e00040018005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37014 : (runProg 6 (evenMask 217) (s37014,get4 s37014 0) p37014).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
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
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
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
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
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
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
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
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h70 h72 h94 h98 h104 h110 h112 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u40 := (R u104 Z2011 104)
  have u103 := (R u112 (R u104 (R u72 Z2046 72) 104) 112)
  have u100 := (R u112 (R u104 (R u72 Z2055 72) 104) 112)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37014 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3509,Z7211,(R u1 Z3 1)⟩,⟨Z909,(R Z4408 u120 120),Z909,Z909⟩,⟨(R u27 Z1570 27),Z5184,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R Z2699 u100 100) u120 120),Z6340,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩⟩,⟨⟨(R u72 Z179 72),Z3757,(R Z7377 u110 110),(R u72 Z179 72)⟩,⟨Z1069,(R Z4568 u100 100),Z1069,Z1069⟩,⟨(R Z1843 u40 40),(R Z5377 u100 100),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u57 Z2929 57),Z6813,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4098,Z7534,(R u91 Z541 91)⟩,⟨Z1219,Z4904,Z1219,Z1219⟩,⟨Z2237,(R Z5504 u120 120),Z2237,Z2237⟩,⟨Z3102,(R Z6933 u70 70),Z3102,Z3102⟩⟩,⟨⟨Z728,Z4250,(R (R Z7755 u98 98) u110 110),Z728⟩,⟨(R u27 Z1398 27),Z5076,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2557,(R (R Z5779 u100 100) u120 120),Z2557,Z2557⟩,⟨Z3291,(R Z7029 u70 70),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3564,(R Z7255 u98 98),(R u65 Z29 65)⟩,⟨(R u27 Z941 27),Z4448,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1623,(R Z5218 u120 120),Z1623,Z1623⟩,⟨Z2784,(R (R Z6546 u98 98) u110 110),Z2784,Z2784⟩⟩,⟨⟨(R u72 Z334 72),Z3829,(R Z7413 u98 98),(R u72 Z334 72)⟩,⟨Z1108,(R Z4606 u120 120),Z1108,Z1108⟩,⟨(R u121 Z2093 121),(R Z5413 u120 120),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2946,(R Z6850 u110 110),Z2946,Z2946⟩⟩,⟨⟨Z588,Z4134,(R (R Z7591 u98 98) u110 110),Z588⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4952,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2265,Z5579,Z2265,Z2265⟩,⟨Z3158,(R Z6954 u70 70),Z3158,Z3158⟩⟩,⟨⟨Z773,Z4290,Z7780,Z773⟩,⟨(R u91 Z1430 91),Z5097,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2592 u98 98),Z5814,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3333,(R Z7072 u98 98),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3614,Z7295,(R u65 Z64 65)⟩,⟨Z1001,Z4490,Z1001,Z1001⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5305,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2831 u39 39),(R Z6715 u70 70),(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨(R u65 Z450 65),Z3874,(R Z7452 u98 98),(R u65 Z450 65)⟩,⟨Z1152,Z4644,Z1152,Z1152⟩,⟨Z2147,Z5445,Z2147,Z2147⟩,⟨(R u121 Z2978 121),(R (R Z6891 u70 70) u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z613,Z4172,(R Z7647 u98 98),Z613⟩,⟨(R u94 Z1345 94),Z4977,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R (R (R Z2406 u39 39) u45 45) u48 48),Z5685,(R (R (R Z2406 u39 39) u45 45) u48 48),(R (R (R Z2406 u39 39) u45 45) u48 48)⟩,⟨(R u94 Z3202 94),(R Z6975 u70 70),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨(R u112 Z807 112),Z4326,Z7827,(R u112 Z807 112)⟩,⟨(R u94 Z1529 94),(R Z5117 u100 100),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2644,Z5872,Z2644,Z2644⟩,⟨Z3384,(R Z7132 u98 98),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3713,(R Z7333 u98 98),(R u65 Z126 65)⟩,⟨Z1029,Z4532,Z1029,Z1029⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5330 u100 100),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2870,Z6759,Z2870,Z2870⟩⟩,⟨⟨Z497,Z4058,Z7484,Z497⟩,⟨Z1195,Z4700,Z1195,Z1195⟩,⟨Z2205,(R Z5472 u100 100),Z2205,Z2205⟩,⟨Z3069,(R Z6915 u70 70),Z3069,Z3069⟩⟩,⟨⟨Z672,Z4210,Z7682,Z672⟩,⟨(R u91 Z1381 91),(R Z5032 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u112 (R u104 Z2470 104) 112),(R Z5748 u120 120),(R u112 (R u104 Z2470 104) 112),(R u112 (R u104 Z2470 104) 112)⟩,⟨Z3258,(R (R Z7003 u70 70) u110 110),Z3258,Z3258⟩⟩,⟨⟨(R u1 Z836 1),Z4368,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u94 Z1545 94),(R Z5149 u100 100),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2660,(R (R Z6079 u70 70) u110 110),Z2660,Z2660⟩,⟨Z3443,Z7183,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3517,Z7226,(R u1 Z10 1)⟩,⟨Z922,Z4416,Z922,Z922⟩,⟨(R u91 Z1584 91),(R Z5189 u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u101 Z2736 101),(R Z6380 u110 110),(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3780,(R Z7386 u110 110),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1091,(R Z4578 u100 100),Z1091,Z1091⟩,⟨(R u101 Z1901 101),Z5385,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2933 121),(R Z6819 u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4108 u120 120),(R Z7554 u110 110),(R u91 Z550 91)⟩,⟨(R Z1227 u8 8),Z4912,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2245 u48 48),Z5508,(R Z2245 u48 48),(R Z2245 u48 48)⟩,⟨(R u57 Z3112 57),(R Z6939 u70 70),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z737,Z4260,(R Z7759 u98 98),Z737⟩,⟨(R u27 Z1402 27),Z5082,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2564,(R (R Z5784 u100 100) u120 120),Z2564,Z2564⟩,⟨Z3297,(R Z7034 u70 70),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3570,Z7263,(R u65 Z33 65)⟩,⟨(R u91 Z967 91),(R Z4456 u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1629 u30 30),Z5224,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z6551 u98 98),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u104 (R u72 Z388 72) 104),Z3837,Z7420,(R u104 (R u72 Z388 72) 104)⟩,⟨(R u94 Z1123 94),Z4614,(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨(R u121 Z2109 121),Z5417,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2950 57),Z6854,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z593,Z4142,(R Z7596 u98 98),Z593⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4956 u100 100),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2316 101),Z5586,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3179,(R Z6958 u70 70),Z3179,Z3179⟩⟩,⟨⟨Z777,(R Z4300 u120 120),(R Z7785 u110 110),Z777⟩,⟨(R Z1469 u30 30),Z5101,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2613,Z5837,Z2613,Z2613⟩,⟨Z3341,Z7088,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3619,(R Z7301 u110 110),(R u1 Z89 1)⟩,⟨Z1007,Z4502,Z1007,Z1007⟩,⟨(R u38 Z1724 38),Z5313,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2850,(R Z6724 u70 70),Z2850,Z2850⟩⟩,⟨⟨Z471,Z3879,Z7458,Z471⟩,⟨Z1173,Z4676,Z1173,Z1173⟩,⟨(R Z2167 u98 98),Z5452,(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨(R u121 Z2982 121),(R Z6901 u70 70),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z617,Z4180,(R Z7651 u98 98),Z617⟩,⟨(R u94 Z1351 94),(R Z4987 u120 120),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u112 Z2414 112),Z5707,(R u112 Z2414 112),(R u112 Z2414 112)⟩,⟨Z3232,(R Z6979 u70 70),Z3232,Z3232⟩⟩,⟨⟨(R u72 Z811 72),Z4336,(R Z7835 u110 110),(R u72 Z811 72)⟩,⟨(R u94 Z1533 94),Z5133,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2648,(R Z6030 u70 70),Z2648,Z2648⟩,⟨Z3390,Z7138,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z139,Z3721,Z7339,Z139⟩,⟨Z1033,(R Z4540 u120 120),Z1033,Z1033⟩,⟨(R Z1817 u103 103),(R Z5348 u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2880 u40 40),Z6775,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z501,Z4066,Z7498,Z501⟩,⟨Z1199,(R Z4710 u120 120),Z1199,Z1199⟩,⟨Z2217,(R Z5477 u120 120),Z2217,Z2217⟩,⟨Z3076,(R Z6919 u70 70),Z3076,Z3076⟩⟩,⟨⟨Z678,Z4218,(R (R Z7735 u98 98) u110 110),Z678⟩,⟨(R u91 Z1385 91),(R Z5053 u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u112 (R u104 Z2481 104) 112),Z5752,(R u112 (R u104 Z2481 104) 112),(R u112 (R u104 Z2481 104) 112)⟩,⟨Z3263,(R Z7007 u70 70),Z3263,Z3263⟩⟩,⟨⟨(R u65 Z868 65),Z4378,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨(R u94 Z1549 94),(R Z5154 u100 100),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2664,(R Z6130 u98 98),Z2664,Z2664⟩,⟨Z3449,Z7188,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3525,Z7234,(R u65 Z21 65)⟩,⟨Z929,Z4426,Z929,Z929⟩,⟨(R u91 Z1591 91),Z5193,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u101 Z2745 101),(R Z6454 u98 98),(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨(R (R Z268 u5 5) u8 8),Z3789,Z7398,(R (R Z268 u5 5) u8 8)⟩,⟨Z1095,(R Z4586 u100 100),Z1095,Z1095⟩,⟨(R u38 (R u37 Z1910 37) 38),Z5389,(R u38 (R u37 Z1910 37) 38),(R u38 (R u37 Z1910 37) 38)⟩,⟨(R u121 Z2937 121),(R Z6839 u98 98),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4116,Z7565,(R u91 Z558 91)⟩,⟨Z1232,Z4928,Z1232,Z1232⟩,⟨(R u112 Z2250 112),(R Z5538 u120 120),(R u112 Z2250 112),(R u112 Z2250 112)⟩,⟨(R u121 Z3137 121),(R Z6943 u70 70),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z761,Z4270,(R Z7764 u98 98),Z761⟩,⟨(R u91 Z1422 91),Z5086,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2578,(R Z5788 u100 100),Z2578,Z2578⟩,⟨(R u112 Z3306 112),(R Z7043 u98 98),(R u112 Z3306 112),(R u112 Z3306 112)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3577,(R Z7279 u110 110),(R u1 Z38 1)⟩,⟨(R u91 Z977 91),Z4464,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u94 Z1635 94),(R Z5264 u120 120),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R (R Z2805 u102 102) u120 120),(R Z6562 u98 98),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R u104 (R u72 Z398 72) 104),Z3860,Z7430,(R u104 (R u72 Z398 72) 104)⟩,⟨(R u94 Z1130 94),Z4626,(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z2129,(R Z5427 u120 120),Z2129,Z2129⟩,⟨(R u57 Z2954 57),Z6865,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z603,(R Z4150 u100 100),(R Z7619 u110 110),Z603⟩,⟨Z1307,Z4961,Z1307,Z1307⟩,⟨(R Z2325 u110 110),(R Z5647 u120 120),(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨(R Z3183 u30 30),(R Z6964 u70 70),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z789,Z4308,Z7791,Z789⟩,⟨(R u94 Z1477 94),Z5106,(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨Z2623,(R Z5863 u120 120),Z2623,Z2623⟩,⟨Z3355,Z7104,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3642,(R Z7310 u98 98),(R u1 Z99 1)⟩,⟨Z1012,Z4512,Z1012,Z1012⟩,⟨Z1765,(R Z5317 u100 100),Z1765,Z1765⟩,⟨(R (R Z2857 u103 103) u120 120),(R Z6730 u70 70),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨Z480,Z3883,Z7471,Z480⟩,⟨Z1181,Z4684,Z1181,Z1181⟩,⟨Z2175,(R Z5460 u120 120),Z2175,Z2175⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6905 u70 70),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z4188,(R Z7667 u110 110),(R (R Z642 u5 5) u45 45)⟩,⟨(R u27 Z1364 27),Z5010,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2421,(R Z5715 u100 100),Z2421,Z2421⟩,⟨Z3239,(R (R Z6994 u70 70) u98 98),Z3239,Z3239⟩⟩,⟨⟨Z815,Z4352,Z7849,Z815⟩,⟨(R u94 Z1537 94),Z5137,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2652,(R (R Z6062 u70 70) u98 98),Z2652,Z2652⟩,⟨Z3417,Z7156,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3729,(R Z7357 u98 98),(R Z163 u8 8)⟩,⟨Z1038,Z4548,Z1038,Z1038⟩,⟨Z1826,Z5364,Z1826,Z1826⟩,⟨(R Z2884 u40 40),Z6789,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z508,Z4078,(R Z7522 u98 98),Z508⟩,⟨Z1203,(R Z4718 u120 120),Z1203,Z1203⟩,⟨Z2222,(R Z5484 u120 120),Z2222,Z2222⟩,⟨Z3092,(R Z6925 u70 70),Z3092,Z3092⟩⟩,⟨⟨Z686,Z4230,(R Z7739 u98 98),Z686⟩,⟨(R u91 Z1390 91),Z5058,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u121 Z2516 121),(R Z5759 u100 100),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3268,(R Z7020 u70 70),Z3268,Z3268⟩⟩,⟨⟨Z883,Z4386,Z883,Z883⟩,⟨Z1553,(R Z5161 u120 120),Z1553,Z1553⟩,⟨Z2675,(R Z6194 u98 98),Z2675,Z2675⟩,⟨Z3470,Z7195,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3546,(R (R Z7251 u98 98) u110 110),(R u65 Z25 65)⟩,⟨Z933,Z4434,Z933,Z933⟩,⟨(R u91 Z1598 91),(R Z5204 u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2766,(R Z6534 u98 98),Z2766,Z2766⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3825,(R Z7405 u110 110),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1101,Z4598,Z1101,Z1101⟩,⟨(R u38 (R u37 Z1914 37) 38),(R Z5408 u120 120),(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨(R u121 Z2942 121),(R Z6845 u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z578,Z4126,(R Z7572 u110 110),Z578⟩,⟨(R u72 Z1239 72),Z4947,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u112 Z2256 112),(R (R Z5547 u100 100) u120 120),(R u112 Z2256 112),(R u112 Z2256 112)⟩,⟨(R u121 Z3144 121),(R Z6947 u70 70),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z768,Z4278,(R Z7776 u110 110),Z768⟩,⟨(R u91 Z1426 91),(R Z5092 u100 100),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2588 u98 98),Z5809,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3319,Z7056,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3591,Z7283,(R u1 Z43 1)⟩,⟨Z985,Z4472,Z985,Z985⟩,⟨(R u94 Z1646 94),(R Z5274 u100 100),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2815,(R Z6632 u110 110),Z2815,Z2815⟩⟩,⟨⟨(R u1 Z411 1),Z3864,(R Z7448 u98 98),(R u1 Z411 1)⟩,⟨(R u94 Z1139 94),(R Z4636 u120 120),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2135,Z5432,Z2135,Z2135⟩,⟨(R u121 Z2974 121),(R Z6870 u110 110),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z607,Z4158,Z7631,Z607⟩,⟨(R Z1330 u30 30),(R Z4969 u100 100),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2382,(R Z5671 u100 100),Z2382,Z2382⟩,⟨(R u94 Z3193 94),(R Z6968 u70 70),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨(R (R Z802 u8 8) u48 48),Z4316,(R Z7821 u110 110),(R (R Z802 u8 8) u48 48)⟩,⟨Z1487,Z5112,Z1487,Z1487⟩,⟨Z2632,Z5868,Z2632,Z2632⟩,⟨Z3375,Z7113,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3651,Z7325,(R u65 Z116 65)⟩,⟨Z1021,Z4520,Z1021,Z1021⟩,⟨(R (R Z1787 u33 33) u39 39),Z5324,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2863,Z6749,Z2863,Z2863⟩⟩,⟨⟨Z486,Z4050,(R Z7475 u110 110),Z486⟩,⟨Z1189,Z4692,Z1189,Z1189⟩,⟨Z2197,(R Z5465 u100 100),Z2197,Z2197⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6911 u70 70) u110 110),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z668,Z4198,(R Z7673 u110 110),Z668⟩,⟨(R u27 Z1377 27),(R Z5018 u100 100),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u112 (R u104 Z2466 104) 112),Z5724,(R u112 (R u104 Z2466 104) 112),(R u112 (R u104 Z2466 104) 112)⟩,⟨Z3246,(R (R Z6998 u70 70) u98 98),Z3246,Z3246⟩⟩,⟨⟨(R u72 Z820 72),Z4360,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u94 Z1541 94),Z5142,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2656,(R Z6074 u70 70),Z2656,Z2656⟩,⟨Z3436,Z7176,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3750,(R Z7364 u110 110),(R u72 Z172 72)⟩,⟨Z1044,(R Z4556 u100 100),Z1044,Z1044⟩,⟨Z1833,Z5371,Z1833,Z1833⟩,⟨(R u57 Z2917 57),(R Z6800 u110 110),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z512,Z4086,(R Z7527 u98 98),Z512⟩,⟨Z1210,Z4726,Z1210,Z1210⟩,⟨Z2227,Z5498,Z2227,Z2227⟩,⟨Z3098,(R Z6929 u70 70),Z3098,Z3098⟩⟩,⟨⟨(R u94 Z709 94),Z4242,(R Z7750 u98 98),(R u94 Z709 94)⟩,⟨Z1394,Z5070,Z1394,Z1394⟩,⟨Z2537,(R Z5774 u100 100),Z2537,Z2537⟩,⟨Z3275,(R (R Z7024 u70 70) u110 110),Z3275,Z3275⟩⟩,⟨⟨Z901,Z4400,Z901,Z901⟩,⟨(R u27 Z1560 27),(R Z5179 u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2694 u100 100) u120 120),Z6304,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3488,Z7199,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3510,(R Z7217 u98 98),(R u1 Z5 1)⟩,⟨Z911,Z4410,Z911,Z911⟩,⟨(R u27 Z1571 27),Z5185,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u101 Z2729 101),(R Z6362 u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z181,Z3763,(R Z7383 u110 110),Z181⟩,⟨Z1070,(R Z4572 u100 100),Z1070,Z1070⟩,⟨(R Z1844 u40 40),(R (R Z5378 u100 100) u120 120),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u121 Z2930 121),Z6814,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4100,Z7549,(R u91 Z544 91)⟩,⟨(R Z1222 u8 8),Z4906,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2238,(R Z5505 u120 120),Z2238,Z2238⟩,⟨Z3103,(R Z6934 u70 70),Z3103,Z3103⟩⟩,⟨⟨Z732,Z4254,(R (R Z7756 u98 98) u110 110),Z732⟩,⟨(R u27 Z1399 27),Z5077,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2560,(R Z5780 u100 100),Z2560,Z2560⟩,⟨(R u112 Z3293 112),(R Z7031 u70 70),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3566,(R Z7256 u98 98),(R u65 Z30 65)⟩,⟨(R u27 Z945 27),Z4450,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1626,Z5219,Z1626,Z1626⟩,⟨Z2786,(R (R Z6548 u98 98) u110 110),Z2786,Z2786⟩⟩,⟨⟨(R Z352 u103 103),Z3830,Z7416,(R Z352 u103 103)⟩,⟨Z1111,(R Z4608 u120 120),Z1111,Z1111⟩,⟨(R u121 Z2096 121),(R Z5414 u120 120),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2947 57),Z6851,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z589,Z4136,(R Z7593 u98 98),Z589⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4953,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u112 Z2268 112),(R Z5581 u120 120),(R u112 Z2268 112),(R u112 Z2268 112)⟩,⟨Z3166,(R Z6955 u70 70),Z3166,Z3166⟩⟩,⟨⟨Z774,Z4292,Z7781,Z774⟩,⟨Z1446,(R Z5098 u120 120),Z1446,Z1446⟩,⟨(R Z2593 u98 98),Z5815,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3335,Z7075,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3615,(R Z7297 u98 98),(R u65 Z69 65)⟩,⟨Z1002,Z4492,Z1002,Z1002⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5307 u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2843,(R Z6719 u70 70),Z2843,Z2843⟩⟩,⟨⟨Z455,Z3875,Z7454,Z455⟩,⟨Z1158,Z4646,Z1158,Z1158⟩,⟨Z2159,Z5446,Z2159,Z2159⟩,⟨(R u121 Z2979 121),(R Z6894 u70 70),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z614,(R Z4174 u120 120),(R Z7648 u98 98),Z614⟩,⟨Z1347,Z4978,Z1347,Z1347⟩,⟨(R u112 Z2409 112),Z5700,(R u112 Z2409 112),(R u112 Z2409 112)⟩,⟨(R Z3205 u110 110),(R (R Z6976 u70 70) u110 110),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u72 Z808 72),Z4328,Z7828,(R u72 Z808 72)⟩,⟨(R u94 Z1530 94),(R Z5123 u120 120),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2645,(R Z5954 u70 70),Z2645,Z2645⟩,⟨Z3385,(R Z7133 u98 98),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3715,Z7336,(R u65 Z127 65)⟩,⟨Z1030,Z4534,Z1030,Z1030⟩,⟨(R (R Z1813 u100 100) u103 103),Z5331,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2872,Z6760,Z2872,Z2872⟩⟩,⟨⟨Z498,Z4060,Z7489,Z498⟩,⟨Z1196,Z4704,Z1196,Z1196⟩,⟨Z2207,Z5473,Z2207,Z2207⟩,⟨Z3073,(R Z6916 u70 70),Z3073,Z3073⟩⟩,⟨⟨Z673,Z4212,Z7683,Z673⟩,⟨(R u91 Z1382 91),(R Z5043 u120 120),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u112 Z2471 112),(R Z5749 u120 120),(R u112 Z2471 112),(R u112 Z2471 112)⟩,⟨Z3259,(R Z7004 u70 70),Z3259,Z3259⟩⟩,⟨⟨(R u65 Z859 65),Z4370,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u94 Z1546 94),(R Z5151 u100 100),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2661,(R (R Z6080 u70 70) u110 110),Z2661,Z2661⟩,⟨Z3445,Z7184,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3519,(R Z7228 u98 98),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z924,Z4418,Z924,Z924⟩,⟨(R u91 Z1585 91),Z5190,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u101 Z2738 101),(R Z6410 u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3784,Z7390,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1092,(R Z4580 u100 100),Z1092,Z1092⟩,⟨(R u101 Z1902 101),(R Z5386 u120 120),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2934 121),Z6820,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4110,(R Z7555 u110 110),(R u91 Z554 91)⟩,⟨Z1228,(R Z4917 u120 120),Z1228,Z1228⟩,⟨(R Z2246 u48 48),Z5530,(R Z2246 u48 48),(R Z2246 u48 48)⟩,⟨(R u57 Z3118 57),(R (R Z6940 u70 70) u110 110),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z739,Z4262,(R Z7760 u98 98),Z739⟩,⟨(R u27 Z1403 27),Z5083,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2567,(R (R Z5785 u100 100) u120 120),Z2567,Z2567⟩,⟨(R u112 Z3300 112),(R Z7035 u70 70),(R u112 Z3300 112),(R u112 Z3300 112)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3572,(R Z7272 u110 110),(R u65 Z34 65)⟩,⟨(R u91 Z970 91),Z4458,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1630 u30 30),(R Z5231 u120 120),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R (R Z2802 u102 102) u120 120),(R Z6554 u98 98),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R u104 (R u72 Z389 72) 104),Z3854,(R Z7424 u98 98),(R u104 (R u72 Z389 72) 104)⟩,⟨Z1125,Z4616,Z1125,Z1125⟩,⟨Z2112,Z5420,Z2112,Z2112⟩,⟨(R u57 Z2951 57),Z6855,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z595,Z4144,(R Z7599 u110 110),Z595⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4957,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2317 101),Z5599,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3180 u30 30),(R Z6959 u70 70),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z778,Z4302,Z7787,Z778⟩,⟨(R Z1470 u30 30),Z5103,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2616,(R Z5853 u120 120),Z2616,Z2616⟩,⟨Z3351,Z7092,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3620,Z7303,(R u1 Z90 1)⟩,⟨Z1008,Z4504,Z1008,Z1008⟩,⟨Z1726,Z5314,Z1726,Z1726⟩,⟨(R (R Z2853 u103 103) u120 120),(R (R Z6725 u70 70) u110 110),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨Z472,Z3880,(R Z7468 u110 110),Z472⟩,⟨Z1175,(R Z4678 u120 120),Z1175,Z1175⟩,⟨(R (R Z2168 u98 98) u110 110),Z5453,(R (R Z2168 u98 98) u110 110),(R (R Z2168 u98 98) u110 110)⟩,⟨Z2998,(R Z6902 u70 70),Z2998,Z2998⟩⟩,⟨⟨Z618,Z4182,Z7653,Z618⟩,⟨(R u94 Z1352 94),(R Z5002 u100 100),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u112 Z2415 112),(R Z5708 u100 100),(R u112 Z2415 112),(R u112 Z2415 112)⟩,⟨Z3233,(R Z6980 u70 70),Z3233,Z3233⟩⟩,⟨⟨(R u112 (R u72 Z812 72) 112),Z4340,(R Z7837 u110 110),(R u112 (R u72 Z812 72) 112)⟩,⟨(R u94 Z1534 94),(R Z5134 u120 120),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2649,(R Z6034 u70 70),Z2649,Z2649⟩,⟨Z3412,Z7141,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z141,Z3722,Z7341,Z141⟩,⟨Z1035,Z4542,Z1035,Z1035⟩,⟨Z1820,Z5354,Z1820,Z1820⟩,⟨Z2881,Z6778,Z2881,Z2881⟩⟩,⟨⟨Z504,Z4070,Z7500,Z504⟩,⟨Z1200,(R Z4712 u120 120),Z1200,Z1200⟩,⟨Z2219,Z5478,Z2219,Z2219⟩,⟨Z3077,(R Z6920 u70 70),Z3077,Z3077⟩⟩,⟨⟨Z680,Z4220,(R Z7736 u98 98),Z680⟩,⟨(R u91 Z1387 91),Z5054,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u112 (R Z2484 u110 110) 112),(R Z5756 u100 100),(R u112 (R Z2484 u110 110) 112),(R u112 (R Z2484 u110 110) 112)⟩,⟨Z3264,(R (R Z7016 u70 70) u110 110),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z872 65),Z4380,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u94 Z1550 94),(R Z5155 u100 100),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2665,(R Z6132 u98 98),Z2665,Z2665⟩,⟨Z3463,Z7189,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3536,Z7236,(R u65 Z22 65)⟩,⟨Z930,Z4428,Z930,Z930⟩,⟨(R u91 Z1592 91),Z5194,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u101 Z2746 101),(R Z6456 u98 98),(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨Z300,Z3792,(R Z7401 u98 98),Z300⟩,⟨Z1096,(R Z4588 u100 100),Z1096,Z1096⟩,⟨(R u38 (R u37 Z1911 37) 38),Z5403,(R u38 (R u37 Z1911 37) 38),(R u38 (R u37 Z1911 37) 38)⟩,⟨(R u121 Z2939 121),(R (R Z6842 u98 98) u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z560,Z4118,(R Z7568 u98 98),Z560⟩,⟨(R u72 Z1233 72),Z4929,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2252,Z5539,Z2252,Z2252⟩,⟨(R u121 Z3138 121),(R Z6944 u70 70),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z764,Z4272,(R Z7765 u98 98),Z764⟩,⟨(R u91 Z1423 91),Z5087,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2580,(R Z5792 u120 120),Z2580,Z2580⟩,⟨(R u112 Z3309 112),Z7046,(R u112 Z3309 112),(R u112 Z3309 112)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3578,(R Z7280 u110 110),(R u1 Z39 1)⟩,⟨(R u91 Z979 91),Z4466,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u94 Z1636 94),(R Z5268 u100 100),(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨Z2806,(R Z6564 u98 98),Z2806,Z2806⟩⟩,⟨⟨(R u104 (R u72 Z399 72) 104),Z3861,(R Z7444 u98 98),(R u104 (R u72 Z399 72) 104)⟩,⟨(R u94 Z1132 94),Z4628,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z2130,Z5428,Z2130,Z2130⟩,⟨(R u57 Z2955 57),Z6866,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z604,(R Z4152 u100 100),(R Z7620 u110 110),Z604⟩,⟨Z1327,(R Z4962 u120 120),Z1327,Z1327⟩,⟨(R u38 Z2346 38),(R Z5659 u120 120),(R u38 Z2346 38),(R u38 Z2346 38)⟩,⟨(R Z3184 u30 30),(R (R Z6965 u70 70) u110 110),(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨(R Z798 u8 8),Z4310,Z7794,(R Z798 u8 8)⟩,⟨(R u94 Z1481 94),Z5107,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2626,(R Z5864 u120 120),Z2626,Z2626⟩,⟨Z3357,(R Z7108 u98 98),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3645,Z7317,(R u1 Z100 1)⟩,⟨Z1013,(R Z4514 u100 100),Z1013,Z1013⟩,⟨Z1773,Z5318,Z1773,Z1773⟩,⟨(R Z2858 u103 103),Z6731,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z481,Z3884,Z7472,Z481⟩,⟨Z1183,Z4686,Z1183,Z1183⟩,⟨Z2191,Z5461,Z2191,Z2191⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z6907 u70 70) u98 98),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z647,Z4190,Z7669,Z647⟩,⟨(R u27 Z1365 27),Z5011,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2424,(R Z5716 u100 100),Z2424,Z2424⟩,⟨Z3240,(R (R (R Z6995 u70 70) u98 98) u110 110),Z3240,Z3240⟩⟩,⟨⟨(R u112 Z816 112),(R Z4354 u120 120),Z7852,(R u112 Z816 112)⟩,⟨(R u94 Z1538 94),(R Z5138 u100 100),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2653,(R (R Z6064 u70 70) u98 98),Z2653,Z2653⟩,⟨Z3432,Z7157,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3742,(R Z7358 u98 98),(R Z164 u8 8)⟩,⟨Z1040,Z4550,Z1040,Z1040⟩,⟨Z1827,Z5367,Z1827,Z1827⟩,⟨(R Z2885 u40 40),Z6790,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨Z509,Z4080,(R Z7524 u98 98),Z509⟩,⟨Z1205,(R Z4720 u120 120),Z1205,Z1205⟩,⟨Z2223,Z5485,Z2223,Z2223⟩,⟨Z3094,(R (R Z6926 u70 70) u110 110),Z3094,Z3094⟩⟩,⟨⟨Z689,Z4232,(R Z7740 u98 98),Z689⟩,⟨(R u91 Z1391 91),Z5059,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u121 Z2523 121),(R Z5760 u100 100),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3269,(R Z7021 u70 70),Z3269,Z3269⟩⟩,⟨⟨Z894,Z4388,Z894,Z894⟩,⟨(R u27 Z1554 27),Z5162,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2677,Z6248,Z2677,Z2677⟩,⟨Z3471,(R Z7196 u110 110),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3547,(R Z7252 u98 98),(R u65 Z26 65)⟩,⟨Z934,Z4436,Z934,Z934⟩,⟨Z1603,Z5209,Z1603,Z1603⟩,⟨Z2768,(R Z6536 u98 98),Z2768,Z2768⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3826,Z7407,(R (R Z326 u5 5) u39 39)⟩,⟨Z1102,Z4600,Z1102,Z1102⟩,⟨(R u38 (R u37 Z1915 37) 38),Z5409,(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨(R u121 Z2943 121),(R Z6846 u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z580,Z4128,Z7573,Z580⟩,⟨(R u72 Z1241 72),(R Z4948 u120 120),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2259,(R Z5550 u100 100),Z2259,Z2259⟩,⟨(R u121 Z3149 121),(R (R Z6949 u70 70) u98 98),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z770,Z4280,Z7777,Z770⟩,⟨(R u91 Z1427 91),Z5093,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2589,(R Z5811 u120 120),Z2589,Z2589⟩,⟨Z3320,(R Z7058 u98 98),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3593,Z7285,(R u1 Z44 1)⟩,⟨Z989,(R Z4476 u100 100),Z989,Z989⟩,⟨(R u94 Z1647 94),(R Z5276 u100 100),(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2824,(R Z6660 u110 110),Z2824,Z2824⟩⟩,⟨⟨(R u65 Z434 65),Z3866,(R Z7449 u98 98),(R u65 Z434 65)⟩,⟨(R Z1144 u70 70),Z4638,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z2138,Z5434,Z2138,Z2138⟩,⟨(R u121 Z2975 121),Z6881,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z609,Z4166,(R Z7643 u98 98),Z609⟩,⟨Z1331,Z4970,Z1331,Z1331⟩,⟨Z2401,(R Z5676 u120 120),Z2401,Z2401⟩,⟨Z3195,(R Z6970 u70 70),Z3195,Z3195⟩⟩,⟨⟨(R (R Z803 u8 8) u48 48),Z4318,Z7823,(R (R Z803 u8 8) u48 48)⟩,⟨Z1499,Z5113,Z1499,Z1499⟩,⟨Z2639,(R Z5869 u120 120),Z2639,Z2639⟩,⟨Z3376,Z7115,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3658,(R Z7326 u110 110),(R u65 Z117 65)⟩,⟨Z1022,Z4522,Z1022,Z1022⟩,⟨(R (R Z1788 u33 33) u39 39),Z5325,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2864,Z6750,Z2864,Z2864⟩⟩,⟨⟨Z488,Z4052,(R Z7476 u110 110),Z488⟩,⟨Z1190,(R Z4694 u120 120),Z1190,Z1190⟩,⟨Z2198,(R (R Z5469 u100 100) u120 120),Z2198,Z2198⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6912 u70 70),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z669,Z4202,(R Z7674 u110 110),Z669⟩,⟨(R u91 Z1378 91),(R Z5019 u100 100),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u112 Z2467 112),(R Z5728 u120 120),(R u112 Z2467 112),(R u112 Z2467 112)⟩,⟨Z3251,(R (R Z6999 u70 70) u98 98),Z3251,Z3251⟩⟩,⟨⟨(R u112 (R u72 Z821 72) 112),Z4362,(R u112 (R u72 Z821 72) 112),(R u112 (R u72 Z821 72) 112)⟩,⟨(R u94 Z1542 94),(R Z5144 u120 120),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2657,(R Z6075 u70 70),Z2657,Z2657⟩,⟨Z3437,(R Z7178 u98 98),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3753,Z7366,(R u72 Z173 72)⟩,⟨(R (R Z1065 u5 5) u53 53),(R Z4558 u100 100),(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨Z1834,Z5372,Z1834,Z1834⟩,⟨(R u57 Z2920 57),Z6802,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4088,(R Z7528 u98 98),(R u27 Z518 27)⟩,⟨Z1212,Z4728,Z1212,Z1212⟩,⟨Z2231,Z5500,Z2231,Z2231⟩,⟨Z3099,(R Z6930 u70 70),Z3099,Z3099⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),Z4244,(R Z7751 u98 98),(R (R Z719 u70 70) u110 110)⟩,⟨(R u27 Z1395 27),Z5071,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2541,(R (R Z5775 u100 100) u120 120),Z2541,Z2541⟩,⟨Z3277,(R (R Z7025 u70 70) u110 110),Z3277,Z3277⟩⟩,⟨⟨Z905,Z4402,Z905,Z905⟩,⟨(R u27 Z1564 27),Z5180,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2695 u120 120),(R Z6310 u98 98),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3489,Z7200,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3512,(R Z7221 u110 110),(R u1 Z6 1)⟩,⟨Z918,Z4412,Z918,Z918⟩,⟨(R u27 Z1572 27),(R Z5187 u120 120),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u101 Z2732 101),(R Z6364 u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u72 Z184 72),Z3775,(R Z7384 u110 110),(R u72 Z184 72)⟩,⟨Z1083,(R (R Z4574 u100 100) u120 120),Z1083,Z1083⟩,⟨(R u101 Z1898 101),(R Z5379 u100 100),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2931 121),Z6815,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4102,(R Z7552 u110 110),(R u91 Z546 91)⟩,⟨(R Z1224 u8 8),Z4910,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2239,Z5506,Z2239,Z2239⟩,⟨Z3105,(R (R Z6936 u70 70) u98 98),Z3105,Z3105⟩⟩,⟨⟨Z733,Z4256,(R (R Z7757 u98 98) u110 110),Z733⟩,⟨(R u27 Z1400 27),(R Z5078 u100 100),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2562,(R Z5782 u100 100),Z2562,Z2562⟩,⟨Z3294,(R Z7032 u70 70),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3568,Z7258,(R u65 Z31 65)⟩,⟨(R u27 Z954 27),Z4452,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1627 u30 30),Z5220,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2788,(R Z6549 u98 98),Z2788,Z2788⟩⟩,⟨⟨(R u72 Z385 72),Z3832,(R Z7417 u110 110),(R u72 Z385 72)⟩,⟨Z1114,Z4610,Z1114,Z1114⟩,⟨(R u121 Z2102 121),Z5415,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2948 57),Z6852,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z590,Z4138,(R Z7594 u98 98),Z590⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4954,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2273 u100 100),(R Z5582 u120 120),(R Z2273 u100 100),(R Z2273 u100 100)⟩,⟨Z3170,(R Z6956 u70 70),Z3170,Z3170⟩⟩,⟨⟨Z775,Z4296,(R Z7783 u110 110),Z775⟩,⟨Z1447,Z5099,Z1447,Z1447⟩,⟨Z2594,Z5816,Z2594,Z2594⟩,⟨Z3337,Z7081,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z3616,Z7298,(R (R Z87 u70 70) u98 98)⟩,⟨Z1005,(R Z4498 u120 120),Z1005,Z1005⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5308 u120 120),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2845,(R (R Z6721 u70 70) u98 98),Z2845,Z2845⟩⟩,⟨⟨Z459,Z3876,(R Z7455 u110 110),Z459⟩,⟨Z1164,Z4648,Z1164,Z1164⟩,⟨(R (R Z2164 u98 98) u110 110),(R Z5450 u120 120),(R (R Z2164 u98 98) u110 110),(R (R Z2164 u98 98) u110 110)⟩,⟨(R u121 Z2980 121),(R (R Z6895 u70 70) u110 110),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z615,(R Z4176 u120 120),(R Z7649 u98 98),Z615⟩,⟨Z1348,Z4980,Z1348,Z1348⟩,⟨(R u112 Z2411 112),(R Z5703 u120 120),(R u112 Z2411 112),(R u112 Z2411 112)⟩,⟨Z3211,(R Z6977 u70 70),Z3211,Z3211⟩⟩,⟨⟨Z809,(R Z4330 u100 100),Z7830,Z809⟩,⟨(R u94 Z1531 94),(R Z5128 u100 100),(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2646,(R Z5990 u98 98),Z2646,Z2646⟩,⟨Z3386,(R Z7135 u98 98),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3716,(R Z7337 u110 110),(R u65 Z129 65)⟩,⟨Z1031,Z4536,Z1031,Z1031⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5336 u120 120),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2874,Z6761,Z2874,Z2874⟩⟩,⟨⟨Z499,Z4062,(R Z7491 u98 98),Z499⟩,⟨Z1197,Z4706,Z1197,Z1197⟩,⟨Z2211,Z5475,Z2211,Z2211⟩,⟨Z3074,(R Z6917 u70 70),Z3074,Z3074⟩⟩,⟨⟨Z675,(R Z4214 u100 100),Z7685,Z675⟩,⟨(R u91 Z1383 91),(R Z5051 u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u112 (R u104 Z2478 104) 112),Z5750,(R u112 (R u104 Z2478 104) 112),(R u112 (R u104 Z2478 104) 112)⟩,⟨Z3260,(R Z7005 u70 70),Z3260,Z3260⟩⟩,⟨⟨(R u65 Z862 65),Z4372,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨(R u94 Z1547 94),(R Z5152 u100 100),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2662,(R Z6082 u70 70),Z2662,Z2662⟩,⟨Z3446,Z7186,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3522,Z7231,(R u65 Z19 65)⟩,⟨Z925,Z4420,Z925,Z925⟩,⟨(R u91 Z1586 91),Z5191,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u101 Z2740 101),(R Z6412 u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z3786,Z7394,(R u101 (R u65 Z239 65) 101)⟩,⟨Z1093,(R Z4582 u100 100),Z1093,Z1093⟩,⟨(R u101 Z1903 101),Z5387,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2935 121),Z6822,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4112,(R Z7556 u110 110),(R u91 Z555 91)⟩,⟨Z1229,Z4922,Z1229,Z1229⟩,⟨(R Z2248 u48 48),(R Z5532 u100 100),(R Z2248 u48 48),(R Z2248 u48 48)⟩,⟨(R u121 Z3132 121),(R Z6941 u70 70),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z749,Z4264,(R Z7762 u98 98),Z749⟩,⟨(R u27 Z1404 27),(R Z5084 u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2568,(R Z5786 u100 100),Z2568,Z2568⟩,⟨(R u112 Z3302 112),Z7037,(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3574,Z7275,(R u1 Z36 1)⟩,⟨(R u91 Z971 91),Z4460,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1632 u30 30),Z5233,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨(R (R Z2803 u102 102) u120 120),(R Z6556 u98 98),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R u72 Z396 72),Z3858,Z7427,(R u72 Z396 72)⟩,⟨(R u94 Z1126 94),Z4618,(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z2117,(R Z5421 u100 100),Z2117,Z2117⟩,⟨(R u57 Z2952 57),(R Z6863 u110 110),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z598,Z4146,Z7602,Z598⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4958,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2320 101),(R Z5604 u120 120),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3181 u30 30),(R (R Z6961 u70 70) u98 98),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z780,Z4304,Z7788,Z780⟩,⟨(R u94 Z1475 94),Z5104,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2619,Z5854,Z2619,Z2619⟩,⟨Z3352,(R Z7097 u98 98),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3632,Z7304,(R u1 Z91 1)⟩,⟨Z1010,Z4506,Z1010,Z1010⟩,⟨(R u38 Z1729 38),Z5315,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z6727 u70 70),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z475,Z3881,Z7469,Z475⟩,⟨Z1176,(R Z4680 u120 120),Z1176,Z1176⟩,⟨(R (R Z2169 u98 98) u110 110),(R Z5454 u100 100),(R (R Z2169 u98 98) u110 110),(R (R Z2169 u98 98) u110 110)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6903 u70 70),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z621,Z4184,(R Z7654 u110 110),Z621⟩,⟨Z1357,Z5003,Z1357,Z1357⟩,⟨(R u112 Z2418 112),(R (R Z5713 u100 100) u120 120),(R u112 Z2418 112),(R u112 Z2418 112)⟩,⟨Z3234,(R Z6981 u70 70),Z3234,Z3234⟩⟩,⟨⟨(R u112 Z813 112),Z4346,(R Z7838 u110 110),(R u112 Z813 112)⟩,⟨(R u94 Z1535 94),Z5135,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2650,(R Z6038 u70 70),Z2650,Z2650⟩,⟨Z3413,Z7153,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z161,Z3725,(R Z7353 u98 98),Z161⟩,⟨Z1036,Z4544,Z1036,Z1036⟩,⟨Z1821,Z5361,Z1821,Z1821⟩,⟨(R Z2882 u40 40),(R Z6783 u98 98),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨Z506,Z4072,(R Z7506 u110 110),Z506⟩,⟨Z1201,(R Z4714 u120 120),Z1201,Z1201⟩,⟨Z2220,Z5479,Z2220,Z2220⟩,⟨Z3089,(R (R Z6922 u70 70) u98 98),Z3089,Z3089⟩⟩,⟨⟨Z682,Z4222,(R Z7737 u98 98),Z682⟩,⟨(R u91 Z1388 91),Z5055,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2488,(R (R Z5757 u100 100) u120 120),Z2488,Z2488⟩,⟨Z3265,(R Z7017 u70 70),Z3265,Z3265⟩⟩,⟨⟨(R u65 Z875 65),(R Z4382 u100 100),(R u65 Z875 65),(R u65 Z875 65)⟩,⟨(R u94 Z1551 94),(R Z5156 u100 100),(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2666,Z6176,Z2666,Z2666⟩,⟨Z3465,Z7190,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3539,(R Z7248 u98 98),(R u65 Z23 65)⟩,⟨Z931,(R Z4430 u100 100),Z931,Z931⟩,⟨(R u91 Z1596 91),Z5197,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2753,(R Z6470 u110 110),Z2753,Z2753⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3823,Z7402,(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1098,Z4590,Z1098,Z1098⟩,⟨(R u38 (R u37 Z1912 37) 38),(R Z5404 u120 120),(R u38 (R u37 Z1912 37) 38),(R u38 (R u37 Z1912 37) 38)⟩,⟨(R u121 Z2940 121),(R Z6843 u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z565,Z4120,Z7569,Z565⟩,⟨(R u72 Z1235 72),(R Z4933 u120 120),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2253,Z5540,Z2253,Z2253⟩,⟨(R u121 Z3142 121),(R Z6945 u70 70),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z765,(R Z4274 u100 100),(R Z7766 u98 98),Z765⟩,⟨(R u91 Z1424 91),Z5088,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2582,(R Z5807 u120 120),Z2582,Z2582⟩,⟨(R Z3312 u120 120),Z7049,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3579,(R Z7281 u110 110),(R u1 Z40 1)⟩,⟨(R u91 Z980 91),Z4468,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u94 Z1644 94),(R Z5269 u100 100),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2811,Z6576,Z2811,Z2811⟩⟩,⟨⟨(R u72 (R Z400 u70 70) 72),Z3862,(R Z7446 u98 98),(R u72 (R Z400 u70 70) 72)⟩,⟨Z1134,Z4632,Z1134,Z1134⟩,⟨Z2131,Z5429,Z2131,Z2131⟩,⟨(R u57 Z2956 57),Z6868,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z605,Z4154,Z7627,Z605⟩,⟨(R Z1328 u30 30),Z4964,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z2348,(R (R Z5668 u100 100) u120 120),Z2348,Z2348⟩,⟨Z3186,(R Z6966 u70 70),Z3186,Z3186⟩⟩,⟨⟨(R (R Z799 u8 8) u48 48),Z4312,(R Z7819 u110 110),(R (R Z799 u8 8) u48 48)⟩,⟨(R u94 Z1482 94),Z5110,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2627,(R Z5865 u120 120),Z2627,Z2627⟩,⟨Z3372,Z7111,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3647,Z7320,(R u1 Z101 1)⟩,⟨Z1014,(R Z4516 u100 100),Z1014,Z1014⟩,⟨Z1774,Z5321,Z1774,Z1774⟩,⟨Z2860,(R Z6738 u98 98),Z2860,Z2860⟩⟩,⟨⟨Z482,Z3885,Z7473,Z482⟩,⟨Z1186,Z4688,Z1186,Z1186⟩,⟨Z2193,Z5463,Z2193,Z2193⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6908 u70 70),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z665,Z4194,Z7670,Z665⟩,⟨(R u27 Z1371 27),(R Z5012 u100 100),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2427,(R Z5721 u120 120),Z2427,Z2427⟩,⟨Z3241,(R (R Z6996 u70 70) u98 98),Z3241,Z3241⟩⟩,⟨⟨(R u112 (R u72 Z818 72) 112),(R Z4356 u120 120),(R u112 (R u72 Z818 72) 112),(R u112 (R u72 Z818 72) 112)⟩,⟨(R u94 Z1539 94),Z5139,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2654,(R Z6066 u70 70),Z2654,Z2654⟩,⟨Z3433,Z7171,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3743,(R Z7359 u98 98),(R Z166 u8 8)⟩,⟨Z1041,Z4552,Z1041,Z1041⟩,⟨Z1828,(R Z5369 u120 120),Z1828,Z1828⟩,⟨(R u57 Z2915 57),Z6792,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z510,(R Z4082 u100 100),(R (R Z7525 u98 98) u110 110),Z510⟩,⟨Z1206,Z4722,Z1206,Z1206⟩,⟨Z2225,Z5486,Z2225,Z2225⟩,⟨Z3095,(R Z6927 u70 70),Z3095,Z3095⟩⟩,⟨⟨(R u94 Z700 94),(R Z4238 u120 120),(R (R Z7748 u98 98) u110 110),(R u94 Z700 94)⟩,⟨(R u91 Z1392 91),Z5064,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u121 Z2525 121),(R (R Z5764 u100 100) u120 120),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3271,(R (R Z7022 u70 70) u110 110),Z3271,Z3271⟩⟩,⟨⟨Z896,Z4392,Z896,Z896⟩,⟨(R u27 Z1558 27),Z5163,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2682,(R Z6254 u98 98),Z2682,Z2682⟩,⟨Z3472,Z7197,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3550,(R Z7253 u98 98),(R u65 Z27 65)⟩,⟨Z935,Z4438,Z935,Z935⟩,⟨Z1606,Z5210,Z1606,Z1606⟩,⟨Z2771,(R Z6542 u98 98),Z2771,Z2771⟩⟩,⟨⟨(R u72 Z331 72),Z3827,Z7408,(R u72 Z331 72)⟩,⟨Z1105,Z4602,Z1105,Z1105⟩,⟨Z2064,Z5410,Z2064,Z2064⟩,⟨(R u121 Z2944 121),(R Z6847 u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z583,Z4130,Z7575,Z583⟩,⟨(R u72 Z1244 72),Z4950,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u112 Z2261 112),(R Z5555 u120 120),(R u112 Z2261 112),(R u112 Z2261 112)⟩,⟨(R u121 Z3150 121),(R Z6952 u70 70),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z771,Z4282,Z7778,Z771⟩,⟨(R u91 Z1428 91),Z5094,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2590 u98 98),(R Z5812 u120 120),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3326,Z7061,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3596,Z7291,(R u1 Z45 1)⟩,⟨Z995,Z4478,Z995,Z995⟩,⟨(R u94 Z1648 94),(R Z5281 u120 120),(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R (R Z2829 u39 39) u53 53),(R Z6664 u110 110),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨(R u65 Z437 65),Z3868,(R Z7450 u98 98),(R u65 Z437 65)⟩,⟨Z1148,Z4640,Z1148,Z1148⟩,⟨Z2140,Z5440,Z2140,Z2140⟩,⟨(R u121 Z2976 121),(R Z6887 u70 70),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z610,Z4168,(R Z7645 u98 98),Z610⟩,⟨(R Z1332 u30 30),(R Z4975 u120 120),(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨(R (R (R Z2403 u39 39) u45 45) u48 48),Z5677,(R (R (R Z2403 u39 39) u45 45) u48 48),(R (R (R Z2403 u39 39) u45 45) u48 48)⟩,⟨(R u94 Z3197 94),(R (R Z6972 u70 70) u98 98),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨Z804,Z4320,Z7824,Z804⟩,⟨(R u94 Z1527 94),Z5114,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2641,(R Z5870 u120 120),Z2641,Z2641⟩,⟨Z3378,(R Z7130 u98 98),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3708,Z7329,(R u65 Z118 65)⟩,⟨Z1025,Z4524,Z1025,Z1025⟩,⟨(R (R Z1791 u33 33) u39 39),Z5326,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨Z2866,(R Z6754 u98 98),Z2866,Z2866⟩⟩,⟨⟨Z489,Z4054,(R Z7477 u110 110),Z489⟩,⟨Z1193,(R Z4696 u120 120),Z1193,Z1193⟩,⟨Z2201,(R Z5470 u100 100),Z2201,Z2201⟩,⟨Z3052,(R Z6913 u70 70),Z3052,Z3052⟩⟩,⟨⟨Z670,Z4206,(R Z7675 u110 110),Z670⟩,⟨(R u91 Z1379 91),(R Z5020 u100 100),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u112 Z2468 112),(R Z5739 u120 120),(R u112 Z2468 112),(R u112 Z2468 112)⟩,⟨Z3252,(R (R Z7000 u70 70) u98 98),Z3252,Z3252⟩⟩,⟨⟨(R u112 Z822 112),Z4364,(R u112 Z822 112),(R u112 Z822 112)⟩,⟨(R u94 Z1543 94),Z5145,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2658,(R (R Z6077 u70 70) u110 110),Z2658,Z2658⟩,⟨Z3439,Z7181,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z175,Z3754,Z7368,Z175⟩,⟨(R (R Z1066 u5 5) u53 53),(R Z4560 u100 100),(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨Z1838,(R Z5373 u100 100),Z1838,Z1838⟩,⟨(R u57 Z2923 57),Z6804,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4090,(R Z7530 u98 98),(R u27 Z522 27)⟩,⟨Z1214,Z4730,Z1214,Z1214⟩,⟨Z2232,Z5501,Z2232,Z2232⟩,⟨Z3100,(R Z6931 u70 70),Z3100,Z3100⟩⟩,⟨⟨Z724,Z4246,(R Z7752 u98 98),Z724⟩,⟨(R u27 Z1396 27),Z5073,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2553,(R Z5776 u100 100),Z2553,Z2553⟩,⟨Z3279,(R (R Z7026 u70 70) u110 110),Z3279,Z3279⟩⟩,⟨⟨Z906,Z4404,Z906,Z906⟩,⟨(R u27 Z1565 27),Z5181,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2696 u100 100) u120 120),(R Z6312 u98 98),(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,⟨Z3491,Z7201,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3514,Z7225,(R u1 Z9 1)⟩,⟨Z920,Z4414,Z920,Z920⟩,⟨(R u91 Z1580 91),(R Z5188 u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u101 Z2734 101),Z6366,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z191 u100 100),Z3776,(R Z7385 u110 110),(R Z191 u100 100)⟩,⟨Z1089,(R (R Z4576 u100 100) u120 120),Z1089,Z1089⟩,⟨(R u101 Z1899 101),(R Z5381 u100 100),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2932 121),Z6816,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4106 u120 120),(R Z7553 u110 110),(R u91 Z548 91)⟩,⟨(R Z1225 u8 8),(R Z4911 u100 100),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2243,Z5507,Z2243,Z2243⟩,⟨(R u57 Z3106 57),(R Z6937 u70 70),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z735,Z4258,(R (R Z7758 u98 98) u110 110),Z735⟩,⟨(R u27 Z1401 27),Z5079,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2563,(R (R Z5783 u100 100) u120 120),Z2563,Z2563⟩,⟨(R u112 Z3296 112),(R Z7033 u70 70),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3569,(R Z7259 u110 110),(R u65 Z32 65)⟩,⟨(R u91 Z964 91),(R Z4454 u120 120),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1628 u30 30),Z5221,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2797,(R Z6550 u98 98),Z2797,Z2797⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z3833,Z7419,(R u104 (R u72 Z386 72) 104)⟩,⟨Z1122,Z4612,Z1122,Z1122⟩,⟨(R u121 Z2106 121),Z5416,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2949 57),Z6853,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z591,Z4140,(R Z7595 u98 98),Z591⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4955,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2313 101),Z5584,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3172,(R Z6957 u70 70),Z3172,Z3172⟩⟩,⟨⟨Z776,(R Z4298 u120 120),(R Z7784 u110 110),Z776⟩,⟨Z1467,Z5100,Z1467,Z1467⟩,⟨Z2600,(R Z5832 u120 120),Z2600,Z2600⟩,⟨Z3339,Z7082,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z88,Z3617,Z7300,Z88⟩,⟨Z1006,(R Z4500 u120 120),Z1006,Z1006⟩,⟨(R u38 Z1723 38),Z5312,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2847,(R Z6722 u70 70),Z2847,Z2847⟩⟩,⟨⟨Z460,Z3877,Z7457,Z460⟩,⟨Z1170,Z4674,Z1170,Z1170⟩,⟨(R (R Z2165 u98 98) u110 110),Z5451,(R (R Z2165 u98 98) u110 110),(R (R Z2165 u98 98) u110 110)⟩,⟨(R u121 Z2981 121),(R Z6900 u70 70),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z616,Z4178,(R Z7650 u98 98),Z616⟩,⟨(R u94 Z1350 94),(R Z4981 u100 100),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u112 Z2412 112),Z5705,(R u112 Z2412 112),(R u112 Z2412 112)⟩,⟨Z3219,(R Z6978 u70 70),Z3219,Z3219⟩⟩,⟨⟨(R u112 Z810 112),(R Z4332 u100 100),(R Z7833 u110 110),(R u112 Z810 112)⟩,⟨(R u94 Z1532 94),Z5129,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2647,(R Z5992 u98 98),Z2647,Z2647⟩,⟨Z3388,(R Z7136 u98 98),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3718,Z7338,(R u65 Z130 65)⟩,⟨Z1032,(R Z4538 u120 120),Z1032,Z1032⟩,⟨(R Z1815 u100 100),Z5338,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2877,(R Z6769 u98 98),Z2877,Z2877⟩⟩,⟨⟨Z500,Z4064,(R Z7495 u110 110),Z500⟩,⟨Z1198,Z4708,Z1198,Z1198⟩,⟨Z2214,Z5476,Z2214,Z2214⟩,⟨Z3075,(R Z6918 u70 70),Z3075,Z3075⟩⟩,⟨⟨Z676,(R Z4216 u100 100),(R Z7734 u98 98),Z676⟩,⟨(R u91 Z1384 91),(R Z5052 u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u112 (R u104 Z2479 104) 112),Z5751,(R u112 (R u104 Z2479 104) 112),(R u112 (R u104 Z2479 104) 112)⟩,⟨Z3262,(R Z7006 u70 70),Z3262,Z3262⟩⟩,⟨⟨(R u65 Z866 65),Z4376,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u94 Z1548 94),(R (R Z5153 u100 100) u120 120),(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2663,(R Z6088 u70 70),Z2663,Z2663⟩,⟨Z3447,Z7187,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3524,(R Z7232 u110 110),(R u65 Z20 65)⟩,⟨Z927,Z4424,Z927,Z927⟩,⟨(R u91 Z1590 91),Z5192,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u101 Z2742 101),Z6414,(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨(R u38 Z267 38),Z3787,Z7396,(R u38 Z267 38)⟩,⟨Z1094,(R Z4584 u100 100),Z1094,Z1094⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z5388,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R u121 Z2936 121),(R Z6823 u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4114,Z7564,(R u91 Z557 91)⟩,⟨(R u72 Z1230 72),Z4926,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R Z2249 u48 48),Z5533,(R Z2249 u48 48),(R Z2249 u48 48)⟩,⟨(R u121 Z3136 121),(R Z6942 u70 70),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z754,Z4268,(R Z7763 u98 98),Z754⟩,⟨(R u91 Z1421 91),Z5085,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2574,(R Z5787 u100 100),Z2574,Z2574⟩,⟨Z3303,Z7038,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3575,(R Z7278 u110 110),(R u1 Z37 1)⟩,⟨(R u91 Z973 91),Z4462,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u94 Z1634 94),Z5234,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R Z2804 u102 102),(R Z6558 u98 98),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u104 (R u72 Z397 72) 104),Z3859,(R Z7428 u110 110),(R u104 (R u72 Z397 72) 104)⟩,⟨Z1128,Z4620,Z1128,Z1128⟩,⟨Z2128,Z5422,Z2128,Z2128⟩,⟨(R u57 Z2953 57),Z6864,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z600,Z4148,(R Z7618 u110 110),Z600⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4960,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2322 101),(R Z5616 u100 100),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3182 u30 30),(R Z6962 u70 70),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨Z783,Z4306,Z7790,Z783⟩,⟨(R u94 Z1476 94),(R Z5105 u100 100),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2621,(R Z5857 u120 120),Z2621,Z2621⟩,⟨Z3353,Z7100,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3633,Z7307,(R u1 Z92 1)⟩,⟨Z1011,Z4508,Z1011,Z1011⟩,⟨(R Z1736 u33 33),Z5316,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R (R Z2856 u103 103) u120 120),(R Z6729 u70 70),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨Z478,Z3882,Z7470,Z478⟩,⟨Z1178,Z4682,Z1178,Z1178⟩,⟨Z2170,Z5455,Z2170,Z2170⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6904 u70 70),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z4186,Z7656,(R (R Z640 u5 5) u45 45)⟩,⟨(R u27 Z1363 27),(R Z5008 u120 120),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2420,(R Z5714 u100 100),Z2420,Z2420⟩,⟨Z3237,(R (R Z6992 u70 70) u98 98),Z3237,Z3237⟩⟩,⟨⟨(R u72 Z814 72),Z4348,(R Z7840 u110 110),(R u72 Z814 72)⟩,⟨(R u94 Z1536 94),Z5136,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2651,(R Z6044 u70 70),Z2651,Z2651⟩,⟨Z3415,Z7154,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3727,(R (R Z7356 u98 98) u110 110),(R Z162 u8 8)⟩,⟨Z1037,Z4546,Z1037,Z1037⟩,⟨Z1822,(R Z5363 u100 100),Z1822,Z1822⟩,⟨(R Z2883 u40 40),Z6784,(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨Z507,Z4076,Z7509,Z507⟩,⟨Z1202,(R Z4716 u120 120),Z1202,Z1202⟩,⟨Z2221,Z5480,Z2221,Z2221⟩,⟨Z3090,(R Z6923 u70 70),Z3090,Z3090⟩⟩,⟨⟨Z684,Z4224,(R Z7738 u98 98),Z684⟩,⟨(R u91 Z1389 91),Z5056,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u57 Z2490 57),(R Z5758 u100 100),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3266,(R Z7019 u70 70),Z3266,Z3266⟩⟩,⟨⟨Z878,(R Z4384 u100 100),Z878,Z878⟩,⟨(R u94 Z1552 94),Z5159,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2667,Z6188,Z2667,Z2667⟩,⟨Z3469,(R Z7192 u98 98),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3545,(R Z7250 u98 98),(R u65 Z24 65)⟩,⟨Z932,(R Z4432 u100 100),Z932,Z932⟩,⟨(R u91 Z1597 91),(R Z5198 u100 100),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2764,Z6484,Z2764,Z2764⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3824,Z7404,(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1099,Z4592,Z1099,Z1099⟩,⟨(R u38 (R u37 Z1913 37) 38),Z5405,(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨(R u121 Z2941 121),(R Z6844 u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z576,Z4122,Z7571,Z576⟩,⟨Z1238,Z4934,Z1238,Z1238⟩,⟨(R u112 Z2255 112),(R Z5542 u100 100),(R u112 Z2255 112),(R u112 Z2255 112)⟩,⟨(R u121 Z3143 121),(R Z6946 u70 70),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z766,(R Z4276 u100 100),(R Z7767 u98 98),Z766⟩,⟨(R u91 Z1425 91),Z5090,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2585,Z5808,Z2585,Z2585⟩,⟨Z3317,Z7051,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,(R Z7282 u110 110),(R u1 Z41 1)⟩,⟨(R u91 Z982 91),Z4470,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u94 Z1645 94),(R (R Z5273 u100 100) u120 120),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2813,(R Z6580 u110 110),Z2813,Z2813⟩⟩,⟨⟨Z406,Z3863,(R (R Z7447 u98 98) u110 110),Z406⟩,⟨(R u94 Z1136 94),(R Z4634 u120 120),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z2132,Z5431,Z2132,Z2132⟩,⟨(R u121 Z2973 121),(R Z6869 u110 110),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z606,Z4156,Z7630,Z606⟩,⟨(R Z1329 u30 30),Z4965,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R (R Z2352 u45 45) u48 48),(R Z5670 u100 100),(R (R Z2352 u45 45) u48 48),(R (R Z2352 u45 45) u48 48)⟩,⟨(R u94 Z3188 94),(R Z6967 u70 70),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨(R (R Z801 u8 8) u48 48),Z4314,(R Z7820 u110 110),(R (R Z801 u8 8) u48 48)⟩,⟨(R u94 Z1483 94),(R Z5111 u120 120),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2630,Z5866,Z2630,Z2630⟩,⟨Z3373,(R Z7112 u110 110),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3649,(R Z7322 u98 98),(R u65 Z115 65)⟩,⟨Z1019,Z4518,Z1019,Z1019⟩,⟨Z1775,(R Z5323 u120 120),Z1775,Z1775⟩,⟨Z2861,Z6748,Z2861,Z2861⟩⟩,⟨⟨Z485,Z3886,(R Z7474 u110 110),Z485⟩,⟨Z1188,Z4690,Z1188,Z1188⟩,⟨Z2194,(R Z5464 u100 100),Z2194,Z2194⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6910 u70 70),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z666,Z4196,Z7671,Z666⟩,⟨(R u27 Z1374 27),(R (R Z5017 u100 100) u120 120),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2434 u103 103),Z5723,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3245,(R (R Z6997 u70 70) u98 98),Z3245,Z3245⟩⟩,⟨⟨(R u112 Z819 112),Z4358,(R u112 Z819 112),(R u112 Z819 112)⟩,⟨(R u94 Z1540 94),Z5140,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2655,(R Z6073 u70 70),Z2655,Z2655⟩,⟨Z3434,Z7173,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3745,(R Z7361 u98 98),(R Z167 u8 8)⟩,⟨Z1042,(R Z4554 u100 100),Z1042,Z1042⟩,⟨Z1832,Z5370,Z1832,Z1832⟩,⟨(R u57 Z2916 57),Z6797,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z511,(R Z4084 u100 100),(R Z7526 u98 98),Z511⟩,⟨Z1208,Z4724,Z1208,Z1208⟩,⟨Z2226,Z5497,Z2226,Z2226⟩,⟨Z3096,(R Z6928 u70 70),Z3096,Z3096⟩⟩,⟨⟨(R u94 Z703 94),(R Z4240 u120 120),(R Z7749 u98 98),(R u94 Z703 94)⟩,⟨(R u91 Z1393 91),(R Z5069 u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u121 Z2529 121),(R Z5767 u100 100),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3273,(R (R Z7023 u70 70) u110 110),Z3273,Z3273⟩⟩,⟨⟨Z898,Z4398,Z898,Z898⟩,⟨(R u27 Z1559 27),Z5167,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2688,(R Z6256 u98 98),Z2688,Z2688⟩,⟨Z3475,Z7198,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3563,(R Z7254 u98 98),(R u65 Z28 65)⟩,⟨Z936,Z4446,Z936,Z936⟩,⟨Z1614,Z5213,Z1614,Z1614⟩,⟨(R u38 Z2772 38),(R (R Z6545 u98 98) u110 110),(R u38 Z2772 38),(R u38 Z2772 38)⟩⟩,⟨⟨(R u72 Z332 72),Z3828,Z7411,(R u72 Z332 72)⟩,⟨Z1107,Z4604,Z1107,Z1107⟩,⟨(R u57 Z2067 57),(R Z5412 u120 120),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2945 121),Z6849,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z587,Z4132,Z7576,Z587⟩,⟨(R Z1249 u120 120),Z4951,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u112 Z2262 112),Z5556,(R u112 Z2262 112),(R u112 Z2262 112)⟩,⟨Z3155,(R (R Z6953 u70 70) u110 110),Z3155,Z3155⟩⟩,⟨⟨Z772,Z4284,Z7779,Z772⟩,⟨(R u91 Z1429 91),Z5096,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2591 u98 98),(R Z5813 u120 120),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3331,Z7067,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,Z7293,(R u65 Z63 65)⟩,⟨Z999,Z4480,Z999,Z999⟩,⟨Z1657,Z5283,Z1657,Z1657⟩,⟨(R (R Z2830 u39 39) u53 53),(R Z6714 u70 70),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨(R u65 Z441 65),Z3873,(R Z7451 u98 98),(R u65 Z441 65)⟩,⟨Z1151,Z4642,Z1151,Z1151⟩,⟨Z2141,Z5442,Z2141,Z2141⟩,⟨(R u121 Z2977 121),(R Z6889 u70 70),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z612,Z4170,(R (R Z7646 u98 98) u110 110),Z612⟩,⟨(R u94 Z1344 94),Z4976,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R (R (R Z2404 u39 39) u45 45) u48 48),Z5678,(R (R (R Z2404 u39 39) u45 45) u48 48),(R (R (R Z2404 u39 39) u45 45) u48 48)⟩,⟨(R u94 Z3199 94),(R Z6973 u70 70),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨(R u72 Z805 72),Z4322,Z7825,(R u72 Z805 72)⟩,⟨(R u94 Z1528 94),Z5116,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2642,(R Z5871 u120 120),Z2642,Z2642⟩,⟨Z3382,(R (R Z7131 u98 98) u110 110),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3710,Z7331,(R u65 Z125 65)⟩,⟨Z1028,Z4530,Z1028,Z1028⟩,⟨Z1811,Z5329,Z1811,Z1811⟩,⟨Z2868,Z6755,Z2868,Z2868⟩⟩,⟨⟨Z496,Z4056,Z7483,Z496⟩,⟨Z1194,Z4698,Z1194,Z1194⟩,⟨Z2203,(R Z5471 u100 100),Z2203,Z2203⟩,⟨Z3066,(R Z6914 u70 70),Z3066,Z3066⟩⟩,⟨⟨Z671,Z4208,(R Z7676 u110 110),Z671⟩,⟨(R u91 Z1380 91),(R Z5025 u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u112 (R u104 Z2469 104) 112),(R Z5747 u120 120),(R u112 (R u104 Z2469 104) 112),(R u112 (R u104 Z2469 104) 112)⟩,⟨Z3257,(R Z7002 u70 70),Z3257,Z3257⟩⟩,⟨⟨(R u112 (R u72 Z823 72) 112),Z4366,(R u112 (R u72 Z823 72) 112),(R u112 (R u72 Z823 72) 112)⟩,⟨(R u94 Z1544 94),(R Z5148 u100 100),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2659,(R (R Z6078 u70 70) u110 110),Z2659,Z2659⟩,⟨Z3441,(R Z7182 u110 110),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3756,Z7369,(R u72 Z178 72)⟩,⟨(R (R Z1068 u5 5) u53 53),(R Z4566 u100 100),(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨(R Z1840 u40 40),(R Z5376 u100 100),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u57 Z2924 57),(R Z6808 u98 98),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4092,Z7532,(R u27 Z531 27)⟩,⟨Z1216,Z4732,Z1216,Z1216⟩,⟨Z2233,(R Z5503 u120 120),Z2233,Z2233⟩,⟨Z3101,(R Z6932 u70 70),Z3101,Z3101⟩⟩,⟨⟨Z726,Z4248,(R (R Z7754 u98 98) u110 110),Z726⟩,⟨(R u27 Z1397 27),Z5074,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2554,(R Z5778 u100 100),Z2554,Z2554⟩,⟨Z3282,(R Z7027 u70 70),Z3282,Z3282⟩⟩,⟨⟨Z908,(R Z4406 u120 120),Z908,Z908⟩,⟨(R u27 Z1566 27),(R Z5183 u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2698 u100 100) u120 120),Z6338,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,⟨Z3508,(R Z7205 u98 98),Z3508,Z3508⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37014 ok37014)
