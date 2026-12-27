import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s33960 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277145) (lf 57349) (lf 57349)) (node (lf 15235063971) (lf 6198817661073102192664) (lf 15235063971) (lf 15235063971)) (node (lf 1468229559387742214) (lf 9298276011418640646208) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 2056427) (lf 140746884644876) (lf 2056427) (lf 2056427))) (node (node (lf 1155211) (lf 878296495806578716) (lf 1155211) (lf 1155211)) (node (lf 8633913991695816810634) (lf 9150296715071022415900) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 121510330785941) (lf 999897532962947084) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980582645) (lf 8117306064141126238228) (lf 16980582645) (lf 16980582645))) (node (node (lf 2080579607) (lf 107213927350316) (lf 2080579607) (lf 2080579607)) (node (lf 11879686313) (lf 864777996316704798) (lf 11879686313) (lf 11879686313)) (node (lf 1117012018828214424) (lf 5682263782215928414216) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 2072821) (lf 9445777885523826507802) (lf 2072821) (lf 2072821))) (node (node (lf 86322065875085) (lf 109960491827272) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911211163) (lf 1134999473396514856) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504007331) (lf 78074720927756) (lf 15504007331) (lf 15504007331)) (node (lf 3195149) (lf 8191327239711350259754) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204363) (lf 3162479) (lf 1204363) (lf 1204363)) (node (lf 125906229469349) (lf 9297915701458217795608) (lf 125906229469349) (lf 125906229469349)) (node (lf 15638012103) (lf 9150620998433449492552) (lf 15638012103) (lf 15638012103)) (node (lf 1957999) (lf 8781650055176219508748) (lf 1957999) (lf 1957999))) (node (node (lf 11745222791) (lf 107212853608476) (lf 11745222791) (lf 11745222791)) (node (lf 11611234445) (lf 774704905331245084) (lf 11611234445) (lf 11611234445)) (node (lf 122610110881991) (lf 16577151002) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023639) (lf 120956211920916) (lf 2023639) (lf 2023639))) (node (node (lf 48932092911641) (lf 107214061568046) (lf 48932092911641) (lf 48932092911641)) (node (lf 12416622757) (lf 7379481348182792060968) (lf 12416622757) (lf 12416622757)) (node (lf 68725987057693) (lf 9445426594857286320136) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445881521099733975230) (lf 108862389141536) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 18144022454287) (lf 1135023667417153620) (lf 18144022454287) (lf 18144022454287)) (node (lf 16980123821) (lf 900814490990870572) (lf 16980123821) (lf 16980123821)) (node (lf 131407277777063) (lf 8781316788803793485836) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375385) (lf 8560181059691454447664) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11074084997) (lf 3416479) (lf 11074084997) (lf 11074084997)) (node (lf 11745419427) (lf 864774697781821464) (lf 11745419427) (lf 11745419427)) (node (lf 1794187) (lf 138546787516512) (lf 1794187) (lf 1794187)) (node (lf 9372022478413690945710) (lf 8191147080333092323342) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1204243) (lf 1035914785042776094) (lf 1204243) (lf 1204243)) (node (lf 131403384971431) (lf 7822320292945868685340) (lf 131403384971431) (lf 131403384971431)) (node (lf 66526963769431) (lf 16577658968) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445854497302006923448) (lf 9445732846229017837588) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 7969822190145161576596) (lf 1116991672963498036) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1564823) (lf 9298023796645367906344) (lf 1564823) (lf 1564823)) (node (lf 69825498701855) (lf 93467615510536) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889590849) (lf 7969759141945038684196) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 8191210140627843104918) (lf 138547794247776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228243487) (lf 954858784957300782) (lf 4228243487) (lf 4228243487)) (node (lf 62129454243881) (lf 6493974566855176880140) (lf 62129454243881) (lf 62129454243881)) (node (lf 3457321) (lf 140750776959046) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13355901063) (lf 864774700667502616) (lf 13355901063) (lf 13355901063)) (node (lf 6789194545579406164104) (lf 1116976278525444120) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1728595) (lf 1112477078017802248) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 7969687075554907602964) (lf 2023635) (lf 2023635))) (node (node (lf 99516071190675) (lf 1035935127954047016) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737416622121) (lf 1116978477548830748) (lf 35737416622121) (lf 35737416622121)) (node (lf 103972048137830297449857048) (lf 1044957171353976926) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1711438235534573660) (lf 108861986488346) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 8043618171440365453450) (lf 107215269396544) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16711622837) (lf 8486466136592473571368) (lf 16711622837) (lf 16711622837)) (node (lf 70925010329693) (lf 127552476479496) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304157634752) (lf 8560289139485441769508) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 10625756950164884652056) (lf 139651063988336) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 70922862469153) (lf 1035926877858742324) (lf 70922862469153) (lf 70922862469153)) (node (lf 128108608659657) (lf 8117333081340843999244) (lf 128108608659657) (lf 128108608659657)) (node (lf 3359035) (lf 8191345279398627213400) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 286727) (lf 3342685) (lf 286727) (lf 286727)) (node (lf 8338730055520019054755) (lf 7895918115857467949080) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023044231) (lf 954873078608461896) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040943787) (lf 8560181039900245147660) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155085) (lf 878307490923020316) (lf 1155085) (lf 1155085)) (node (lf 26941055131685) (lf 6420223628153316507676) (lf 26941055131685) (lf 26941055131685)) (node (lf 134705007206549) (lf 806237801317482510) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980549861) (lf 93468420816916) (lf 16980549861) (lf 16980549861))) (node (node (lf 14429659287) (lf 1144021519279570988) (lf 14429659287) (lf 14429659287)) (node (lf 434227) (lf 1116979577060327454) (lf 434227) (lf 434227)) (node (lf 14832853147) (lf 7969660047360073564168) (lf 14832853147) (lf 14832853147)) (node (lf 70927023726687) (lf 7305649331493499338784) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 121506572230797) (lf 1135017070347386952) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953542813) (lf 9372080988917983051816) (lf 12953542813) (lf 12953542813)) (node (lf 15638241507) (lf 8559928838321111941132) (lf 15638241507) (lf 15638241507)) (node (lf 3326221) (lf 8781650071668893925418) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597587) (lf 3342703) (lf 1597587) (lf 1597587)) (node (lf 125906229436549) (lf 774702706307989528) (lf 125906229436549) (lf 125906229436549)) (node (lf 128106595147913) (lf 963886874932985940) (lf 128106595147913) (lf 128106595147913)) (node (lf 1648379043718676526) (lf 8559955861018387841038) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 10805698701) (lf 1135014318951071772) (lf 10805698701) (lf 10805698701)) (node (lf 11611185293) (lf 783712103512260636) (lf 11611185293) (lf 11611185293)) (node (lf 118211661586583) (lf 12013830180) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445950812216) (lf 140747421515796) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 84628054252200188107194376) (lf 1135014320159031342) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16443154581) (lf 7084360464600666636328) (lf 16443154581) (lf 16443154581)) (node (lf 12839492374438441811996) (lf 7305631303900850290696) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70927023841401) (lf 127554087092256) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 88521357615255) (lf 1035945571368353878) (lf 88521357615255) (lf 88521357615255)) (node (lf 16980025501) (lf 1035922479812231212) (lf 16980025501) (lf 16980025501)) (node (lf 131407143297191) (lf 6272586616372495335436) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162395) (lf 8781623053369664536624) (lf 3162395) (lf 3162395)))) (node (node (node (lf 738671712145571973) (lf 3383707) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 8486285992611741450374) (lf 7822320290746845429784) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695943) (lf 1144052852273938528) (lf 1695943) (lf 1695943)) (node (lf 70926084153393) (lf 120955809267726) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 14161191059) (lf 1144001176099864606) (lf 14161191059) (lf 14161191059)) (node (lf 131403384938639) (lf 954848890426392604) (lf 131403384938639) (lf 131403384938639)) (node (lf 66526426882073) (lf 16577691740) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980599019) (lf 8117288053041151606810) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269787) (lf 900822189384204346) (lf 1269787) (lf 1269787)) (node (lf 2023575) (lf 8412616109902717845544) (lf 2023575) (lf 2023575)) (node (lf 12913288357932668993566) (lf 8560054936911655288840) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 70926621089889) (lf 108862657576996) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 1318945) (lf 125353654616164) (lf 1318945) (lf 1318945)) (node (lf 12953575583) (lf 1116988373153349678) (lf 12953575583) (lf 12953575583)) (node (lf 66528037642341) (lf 8117288045344570212364) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260715) (lf 130856380121176) (lf 3260715) (lf 3260715)))) (node (node (node (lf 40134926082057) (lf 963853892469833752) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034123400) (lf 9150620972045170425880) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14295916691) (lf 972875934930239496) (lf 14295916691) (lf 14295916691)) (node (lf 2056371) (lf 9445426601454356086804) (lf 2056371) (lf 2056371))) (node (node (lf 86321931657349) (lf 1116999921246863400) (lf 86321931657349) (lf 86321931657349)) (node (lf 62125695672361) (lf 9372062967922403770396) (lf 62125695672361) (lf 62125695672361)) (node (lf 136903762043081) (lf 5682227753418909384712) (lf 136903762043081) (lf 136903762043081)) (node (lf 141304224768221) (lf 127553684439066) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 18143888236557) (lf 107215269527616) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416524441) (lf 1035920280117837864) (lf 12416524441) (lf 12416524441)) (node (lf 70925010329633) (lf 8191246156226359771144) (lf 70925010329633) (lf 70925010329633)) (node (lf 3416479) (lf 8117360119431282688042) (lf 3416479) (lf 3416479))) (node (node (lf 10805829789) (lf 1144050657881211000) (lf 10805829789) (lf 10805829789)) (node (lf 17248559281) (lf 900825486107148352) (lf 17248559281) (lf 17248559281)) (node (lf 128108608430249) (lf 96766418878476) (lf 128108608430249) (lf 128108608430249)) (node (lf 3547567) (lf 9445732885811436437596) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3277151) (lf 1138821) (lf 1138821)) (node (lf 55528894341157) (lf 6346436649659320827928) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466154191170060422) (lf 963880277863219272) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15772459181) (lf 8560262104693537964044) (lf 15772459181) (lf 15772459181))) (node (node (lf 11611119757) (lf 954870333855924252) (lf 11611119757) (lf 11611119757)) (node (lf 97318390292645) (lf 756690505747988508) (lf 97318390292645) (lf 97318390292645)) (node (lf 1098999269653364884) (lf 990890333842407438) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443416757) (lf 9445498659048394145812) (lf 16443416757) (lf 16443416757))) (node (node (lf 14429708439) (lf 900815592314437678) (lf 14429708439) (lf 14429708439)) (node (lf 1466531) (lf 1144001175227334686) (lf 1466531) (lf 1466531)) (node (lf 14698569883) (lf 8781316786604770230280) (lf 14698569883) (lf 14698569883)) (node (lf 141304358985951) (lf 6494019613846566944800) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 121506840682637) (lf 116561319559252) (lf 121506840682637) (lf 121506840682637)) (node (lf 16980074677) (lf 783720900679024684) (lf 16980074677) (lf 16980074677)) (node (lf 16443547813) (lf 6272559594774731063308) (lf 16443547813) (lf 16443547813)) (node (lf 3260687) (lf 118759067680816) (lf 3260687) (lf 3260687)))) (node (node (node (lf 872488965) (lf 3252619) (lf 872488965) (lf 872488965)) (node (lf 8412526037914533249156) (lf 783709904489005080) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1044953874296258696) (lf 1035944470044786772) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 140203773485231) (lf 87970459942926) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1450127) (lf 810734803673841694) (lf 1450127) (lf 1450127)) (node (lf 1433647) (lf 7084360458003596869660) (lf 1433647) (lf 1433647)) (node (lf 9076770979996205891734) (lf 16577282090) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905641107641) (lf 8781623037976501747732) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 88520954912905) (lf 954862086377865268) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564857) (lf 7379562412976084877352) (lf 1564857) (lf 1564857)) (node (lf 138553297944788) (lf 90169080578056) (lf 138553297944788) (lf 138553297944788)) (node (lf 70927023808625) (lf 8117540257918819696672) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 87421577519247) (lf 1135024763170685014) (lf 87421577519247) (lf 87421577519247)) (node (lf 1135012671697354908) (lf 9372062976718496792620) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 9076870068535266164902) (lf 7969687071156861091852) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326235) (lf 8560289146082511536176) (lf 3326235) (lf 3326235)))) (node (node (node (lf 4764852231) (lf 711652313336627224) (lf 4764852231) (lf 4764852231)) (node (lf 57727649128485) (lf 9150485864056349065240) (lf 57727649128485) (lf 57727649128485)) (node (lf 14966972615) (lf 1117019159479058534) (lf 14966972615) (lf 14966972615)) (node (lf 1007699) (lf 140747018862606) (lf 1007699) (lf 1007699))) (node (node (lf 1220629) (lf 878297596123529256) (lf 1220629) (lf 1220629)) (node (lf 8781442908838841073806) (lf 85769423945756) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 66526426865737) (lf 16577790056) (lf 66526426865737) (lf 66526426865737)) (node (lf 17114816731) (lf 8191093043734633545754) (lf 17114816731) (lf 17114816731))) (node (node (lf 1270046982634954770) (lf 1035935129162006586) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 3825639465) (lf 9371846801737359360040) (lf 3825639465) (lf 3825639465)) (node (lf 140202699579551) (lf 7969786148149640167432) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304359002361) (lf 127554355527716) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 35736342749209) (lf 126456924340326) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114325179) (lf 1035923579323858990) (lf 17114325179) (lf 17114325179)) (node (lf 66527500738601) (lf 90169349013516) (lf 66527500738601) (lf 66527500738601)) (node (lf 3309873) (lf 130856648556636) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9740205152083657170950) (lf 1035911486507892760) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1342097980676988962) (lf 9298275989428408090648) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 8043744303020015894674) (lf 1112516660436992008) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9224480056518695862450) (lf 7305631310497920057364) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 117108257235077) (lf 783720902490964012) (lf 117108257235077) (lf 117108257235077)) (node (lf 11216124826914795126824) (lf 756691605259616286) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 119311307448473) (lf 76974940848136) (lf 119311307448473) (lf 119311307448473)) (node (lf 16980599005) (lf 8191246166121964421146) (lf 16980599005) (lf 16980599005))) (node (node (lf 51129237069837) (lf 1135014321366990912) (lf 51129237069837) (lf 51129237069837)) (node (lf 34638576050203) (lf 1144006672785342504) (lf 34638576050203) (lf 34638576050203)) (node (lf 70925010280481) (lf 8560262102494514708488) (lf 70925010280481) (lf 70925010280481)) (node (lf 3383707) (lf 120957688315946) (lf 3383707) (lf 3383707))) (node (node (lf 10805813401) (lf 6420169582758764707864) (lf 10805813401) (lf 10805813401)) (node (lf 1630403) (lf 105560633245760) (lf 1630403) (lf 1630403)) (node (lf 136904835670185) (lf 8191147079233580695564) (lf 136904835670185) (lf 136904835670185)) (lf 3260743)))) (node (node (node (node (lf 1138823) (lf 3539297) (lf 1138823) (lf 1138823)) (node (lf 99517413499043) (lf 756688306724732952) (lf 99517413499043) (lf 99517413499043)) (node (lf 48933166964745) (lf 1117002666804510792) (lf 48933166964745) (lf 48933166964745)) (node (lf 15705342124) (lf 8560280119092047478796) (lf 15705342124) (lf 15705342124))) (node (node (lf 148437156880390) (lf 107212853477404) (lf 148437156880390) (lf 148437156880390)) (node (lf 95119232770189) (lf 9150341751067296202780) (lf 95119232770189) (lf 95119232770189)) (node (lf 103367511432038939215151174) (lf 1153019920428040206) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974935) (lf 8191147083631627206676) (lf 974935) (lf 974935))) (node (node (lf 18143619751945) (lf 963877534318641198) (lf 18143619751945) (lf 18143619751945)) (node (lf 11363446580124630417428) (lf 774711501327269928) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 68725987057749) (lf 84671522357256) (lf 68725987057749) (lf 68725987057749)) (node (lf 140204578824415) (lf 7305703374689027883040) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 14832345237) (lf 116557561593940) (lf 14832345237) (lf 14832345237)) (node (lf 12953493677) (lf 864785693971841068) (lf 12953493677) (lf 12953493677)) (node (lf 108203214782563847118798886) (lf 7969660049559096819724) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195157) (lf 130853695766576) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483134469) (lf 3187075) (lf 2483134469) (lf 2483134469)) (node (lf 6912548903) (lf 7084360455804573614104) (lf 6912548903) (lf 6912548903)) (node (lf 1695883) (lf 1117010363385905238) (lf 1695883) (lf 1695883)) (node (lf 1144045712696983726) (lf 8560054940210190172174) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1319049) (lf 954849991749959710) (lf 1319049) (lf 1319049)) (node (lf 61026049810447) (lf 864776896805077020) (lf 61026049810447) (lf 61026049810447)) (node (lf 53332287348821) (lf 1071955129416925232) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445854497302812360920) (lf 8781641052375011262484) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 119307280490633) (lf 1026919680415924276) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564851) (lf 8412580081105698816040) (lf 1564851) (lf 1564851)) (node (lf 138553297895580) (lf 8191093033839028895752) (lf 138553297895580) (lf 138553297895580)) (node (lf 70927023743041) (lf 8191345248612301635616) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 122606218043535) (lf 9329049696) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592315) (lf 7822284274044454305838) (lf 4362592315) (lf 4362592315)) (node (lf 66527500755045) (lf 8781343810401557757964) (lf 66527500755045) (lf 66527500755045)) (node (lf 3326241) (lf 120959567364166) (lf 3326241) (lf 3326241)))) (node (node (node (lf 13355786375) (lf 783709907374686232) (lf 13355786375) (lf 13355786375)) (node (lf 92919941079177) (lf 9150539907251877609496) (lf 92919941079177) (lf 92919941079177)) (node (lf 14966972559) (lf 1144052852273938544) (lf 14966972559) (lf 14966972559)) (node (lf 2007267) (lf 5903651739295679725588) (lf 2007267) (lf 2007267))) (node (node (lf 46732801155093) (lf 954870334661230632) (lf 46732801155093) (lf 46732801155093)) (node (lf 1450033) (lf 1026906484464451612) (lf 1450033) (lf 1450033)) (node (lf 53332287234073) (lf 17181892736) (lf 53332287234073) (lf 53332287234073)) (node (lf 9372081034554964132026) (lf 7969786158045244817434) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 120409073901723) (lf 900827140743299136) (lf 120409073901723) (lf 120409073901723)) (node (lf 8120639529) (lf 954855487496159272) (lf 8120639529) (lf 8120639529)) (node (lf 1144036915530023070) (lf 108860778528776) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 141304291885304) (lf 8191327236412815376420) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 53328528777241) (lf 136352529055856) (lf 53328528777241) (lf 53328528777241)) (node (lf 1581121) (lf 7822284277342989189172) (lf 1581121) (lf 1581121)) (node (lf 62129453998121) (lf 9445471633052583362572) (lf 62129453998121) (lf 62129453998121)) (node (lf 3473717) (lf 140752387571806) (lf 3473717) (lf 3473717)))) (node (node (node (lf 11342651529) (lf 1134990678310223896) (lf 11342651529) (lf 11342651529)) (node (lf 102816082665643) (lf 7822131141761518780444) (lf 102816082665643) (lf 102816082665643)) (node (lf 102762974726248130400632852) (lf 12013633548) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121131061) (lf 8781370836397368541204) (lf 8121131061) (lf 8121131061))) (node (node (lf 7822230220957885309074) (lf 878307491996762156) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11879702701) (lf 7379481342685233922078) (lf 11879702701) (lf 11879702701)) (node (lf 977398781112287384) (lf 8559919828922833928200) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 17249050845) (lf 9445723842328297963546) (lf 17249050845) (lf 17249050845))) (node (node (lf 51129237020685) (lf 109960491696200) (lf 51129237020685) (lf 51129237020685)) (node (lf 12819325083) (lf 1035920280788975656) (lf 12819325083) (lf 12819325083)) (node (lf 15504023779) (lf 8781641045777941495816) (lf 15504023779) (lf 15504023779)) (node (lf 3260681) (lf 140748897910826) (lf 3260681) (lf 3260681))) (node (node (lf 1335331) (lf 702645111196188696) (lf 1335331) (lf 1335331)) (node (lf 56630687899719) (lf 1035933474928508992) (lf 56630687899719) (lf 56630687899719)) (node (lf 1117020816129196200) (lf 120955675049996) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3490133))))) (node (node (node (node (node (lf 155653) (lf 3178845) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 6420178589958019465240) (lf 11476983971) (lf 11476983971)) (node (lf 127008023060679) (lf 9372062987713613070400) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925291) (lf 7969885229540465754124) (lf 1925291) (lf 1925291))) (node (node (lf 1171595) (lf 783712106397941788) (lf 1171595) (lf 1171595)) (node (lf 8633913990596238000266) (lf 9297870667660967264284) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 134705007239381) (lf 1112519959240359948) (lf 134705007239381) (lf 134705007239381)) (node (lf 16712114405) (lf 8560027921910960783380) (lf 16712114405) (lf 16712114405))) (node (node (lf 5838675991) (lf 1116987274916986924) (lf 5838675991) (lf 5838675991)) (node (lf 12953460909) (lf 864777997390446622) (lf 12953460909) (lf 12953460909)) (node (lf 14967087323) (lf 6051198663690790535176) (lf 14967087323) (lf 14967087323)) (node (lf 16980549853) (lf 9445804907121590779930) (lf 16980549853) (lf 16980549853))) (node (node (lf 10537361557) (lf 109964249923656) (lf 10537361557) (lf 10537361557)) (node (lf 9224227823600260169882) (lf 1144006672785473576) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8634112179769926238370) (lf 7305550241306580729868) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3244301) (lf 8560262121186212380714) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335435) (lf 3211631) (lf 1335435) (lf 1335435)) (node (lf 125905424130181) (lf 9371702677753190219800) (lf 125905424130181) (lf 125905424130181)) (node (lf 13490512009) (lf 9371981927318366765128) (lf 13490512009) (lf 13490512009)) (node (lf 69826572574823) (lf 9445777877827245113356) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11745353871) (lf 1116978478823964700) (lf 11745353871) (lf 11745353871)) (node (lf 11879686309) (lf 6641611578635998052380) (lf 11879686309) (lf 11879686309)) (node (lf 122610110881943) (lf 999897533902471194) (lf 122610110881943) (lf 122610110881943)) (node (lf 66528306077785) (lf 122055723565076) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 84628054252200188107210772) (lf 1116988374428614702) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12416622741) (lf 783718700582027304) (lf 12416622741) (lf 12416622741)) (node (lf 6241820701) (lf 6051252706886319079432) (lf 6241820701) (lf 6241820701)) (node (lf 9445881518900173848766) (lf 118757993938976) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 52229017165851) (lf 1144030862913814612) (lf 52229017165851) (lf 52229017165851)) (node (lf 16980123805) (lf 94565516967980) (lf 16980123805) (lf 16980123805)) (node (lf 128108608413863) (lf 9445399575458545303564) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408153) (lf 8117540266714912718896) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10000375941) (lf 3441021) (lf 10000375941) (lf 10000375941)) (node (lf 15503515811) (lf 864774698855563288) (lf 15503515811) (lf 15503515811)) (node (lf 1925259) (lf 139646433362016) (lf 1925259) (lf 1925259)) (node (lf 70926084202601) (lf 8560081961807954444302) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1812111379) (lf 86870747643934) (lf 1812111379) (lf 1812111379)) (node (lf 105015105904783) (lf 900805694897848348) (lf 105015105904783) (lf 105015105904783)) (node (lf 53332287348761) (lf 14764703795) (lf 53332287348761) (lf 53332287348761)) (node (lf 8523849851) (lf 9445777882225291624468) (lf 8523849851) (lf 8523849851))) (node (node (lf 7969822186296669536392) (lf 1135006071473012788) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 2023615) (lf 9371810772940340330536) (lf 2023615) (lf 2023615)) (node (lf 1576329145255452758) (lf 7305676339897124077576) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 70926889525345) (lf 8117333094534983532580) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 8191210140627843104910) (lf 138551552344160) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523341855) (lf 963865984212058158) (lf 8523341855) (lf 8523341855)) (node (lf 66527500755017) (lf 87970325725196) (lf 66527500755017) (lf 66527500755017)) (node (lf 3162411) (lf 120960775323736) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13356032135) (lf 900803497686532120) (lf 13356032135) (lf 13356032135)) (node (lf 8560118009301034123428) (lf 1134990677303361560) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5839167571) (lf 806234502379896840) (lf 5839167571) (lf 5839167571)) (node (lf 2023603) (lf 8117261028144852451348) (lf 2023603) (lf 2023603))) (node (node (lf 117108257235091) (lf 92368305782824) (lf 117108257235091) (lf 117108257235091)) (node (lf 62125695688745) (lf 1134992876326748188) (lf 62125695688745) (lf 62125695688745)) (node (lf 119311441764553) (lf 1112519964743286878) (lf 119311441764553) (lf 119311441764553)) (node (lf 1711436586065756252) (lf 118757591285786) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 8043618172539877081226) (lf 1026926277485690944) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953526441) (lf 963862686750916648) (lf 12953526441) (lf 12953526441)) (node (lf 53332690051105) (lf 130851011411976) (lf 53332690051105) (lf 53332690051105)) (node (lf 3195139) (lf 9445732855025110859812) (lf 3195139) (lf 3195139))) (node (node (lf 10625756967207516225564) (lf 1135043454868357240) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 11806208975238511067168) (lf 1135006070466281524) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 128108608659625) (lf 8191120057635816423436) (lf 128108608659625) (lf 128108608659625)) (node (lf 3350935) (lf 8781641089758406606936) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3162463) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 711652310450946072) (lf 1351717) (lf 1351717)) (node (lf 8486466157489772093634) (lf 8486457146985404858440) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15772442795) (lf 9445624755439914237964) (lf 15772442795) (lf 15772442795))) (node (node (lf 3020136461) (lf 900805696709787676) (lf 3020136461) (lf 3020136461)) (node (lf 26941055131661) (lf 7084306414808068325404) (lf 26941055131661) (lf 26941055131661)) (node (lf 1098999269854716114) (lf 806241099852414990) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16980549845) (lf 7969759133148945661972) (lf 16980549845) (lf 16980549845))) (node (node (lf 10671546515) (lf 878300895061114926) (lf 10671546515) (lf 10671546515)) (node (lf 483379) (lf 1134993975838244894) (lf 483379) (lf 483379)) (node (lf 14967070931) (lf 8117233999950018412552) (lf 14967070931) (lf 14967070931)) (node (lf 115457138711704186634616894) (lf 7969732118148251156512) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 14832345243) (lf 1144024265844047944) (lf 14832345243) (lf 14832345243)) (node (lf 16980123835) (lf 6641611587432091074604) (lf 16980123835) (lf 16980123835)) (node (lf 15369789605) (lf 5682263784414951669772) (lf 15369789605) (lf 15369789605)) (node (lf 3162383) (lf 9445732858323645743146) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597603) (lf 3482023) (lf 1597603) (lf 1597603)) (node (lf 6641602578041397330052) (lf 6641611576436974796824) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15638143177) (lf 9150548947436481200212) (lf 15638143177) (lf 15638143177)) (node (lf 1648386740367253550) (lf 6493947546356924235790) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 1171597) (lf 1144021518205829148) (lf 1171597) (lf 1171597)) (node (lf 1417381) (lf 783712104586002460) (lf 1417381) (lf 1417381)) (node (lf 122609976533143) (lf 16577232932) (lf 122609976533143) (lf 122609976533143)) (node (lf 113643491687329514818043960) (lf 8560181044298291658772) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 88520954929301) (lf 1144021519413788718) (lf 88520954929301) (lf 88520954929301)) (node (lf 9002839869819446395028) (lf 7379508369780556333096) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 139103053766869) (lf 8191075019440519381000) (lf 139103053766869) (lf 139103053766869)) (node (lf 70927023841393) (lf 130852622024736) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 105014166282395) (lf 117657073221718) (lf 105014166282395) (lf 105014166282395)) (node (lf 16979959965) (lf 1116987273641852972) (lf 16979959965) (lf 16979959965)) (node (lf 9076870068535266394310) (lf 6493947545257412608012) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195163) (lf 8191345257408394657840) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (node (lf 1384489) (lf 7896107267041817853976) (lf 1384489) (lf 1384489)) (node (lf 1827023) (lf 1035953266137808996) (lf 1827023) (lf 1827023)) (node (lf 1007733) (lf 122055320911886) (lf 1007733) (lf 1007733))) (node (node (lf 10403111059) (lf 774711504212951080) (lf 10403111059) (lf 10403111059)) (node (lf 131404458745999) (lf 963856088607408156) (lf 131404458745999) (lf 131404458745999)) (node (lf 53332287332425) (lf 14899634270) (lf 53332287332425) (lf 53332287332425)) (node (lf 16980599003) (lf 90170288537626) (lf 16980599003) (lf 16980599003))) (node (node (lf 32437673615379) (lf 954865384912748602) (lf 32437673615379) (lf 32437673615379)) (node (lf 9076653869361316282518) (lf 8486403086197690269736) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202699612375) (lf 9445498652451324379144) (lf 140202699612375) (lf 140202699612375)) (node (lf 70926621089857) (lf 118758262374436) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 18144022470681) (lf 125357412712548) (lf 18144022470681) (lf 18144022470681)) (node (lf 17114341567) (lf 1135002771931267118) (lf 17114341567) (lf 17114341567)) (node (lf 62129454227529) (lf 8560009903114404757516) (lf 62129454227529) (lf 62129454227529)) (node (lf 3309867) (lf 140751984918616) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9740061028098481635332) (lf 83572212629528) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8560118009301034107016) (lf 1116976278525575192) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14698602707) (lf 1112507864343838728) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 6051252713483388846100) (lf 1859795) (lf 1859795))) (node (node (lf 99516339658901) (lf 1134999474403246120) (lf 99516339658901) (lf 99516339658901)) (node (lf 62126769446957) (lf 6346436652957855711262) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311441666201) (lf 6051162634893771505672) (lf 119311441666201) (lf 119311441666201)) (node (lf 17249050875) (lf 130852219371546) (lf 17249050875) (lf 17249050875))) (node (node (lf 51129505521691) (lf 1116998270033264704) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711622825) (lf 92366493712424) (lf 16711622825) (lf 16711622825)) (node (lf 70925010313305) (lf 8560181037701221892104) (lf 70925010313305) (lf 70925010313305)) (node (lf 3449251) (lf 8560081977201117233194) (lf 3449251) (lf 3449251))) (node (node (lf 10805829785) (lf 1144052853146370172) (lf 10805829785) (lf 10805829785)) (node (lf 17248559265) (lf 9298059838636526469184) (lf 17248559265) (lf 17248559265)) (node (lf 136904835899593) (lf 7305703363693911605260) (lf 136904835899593) (lf 136904835899593)) (node (lf 3162439) (lf 9445777921807710224476) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 7084306412609045069848) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466157489704943750) (lf 9150548940839411433544) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980467885) (lf 8781623033578455236620) (lf 16980467885) (lf 16980467885))) (node (node (lf 774704907278172292) (lf 963856091493089308) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11879686315) (lf 8412471988117571960860) (lf 11879686315) (lf 11879686315)) (node (lf 1098999269854716052) (lf 999897533097164814) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 991351) (lf 96766955749396) (lf 991351) (lf 991351))) (node (node (lf 14429642887) (lf 900827139535339566) (lf 14429642887) (lf 14429642887)) (node (lf 1466515) (lf 6420241649148895789096) (lf 1466515) (lf 1466515)) (node (lf 16846119067) (lf 9445399573259522048008) (lf 16846119067) (lf 16846119067)) (node (lf 141304358887647) (lf 93469226123296) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 14832378013) (lf 1026937272601968724) (lf 14832378013) (lf 14832378013)) (node (lf 12550774941) (lf 9150368781461153497132) (lf 12550774941) (lf 12550774941)) (node (lf 1099005867797004452) (lf 6493920523659648335884) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3293455) (lf 120958090969136) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1409359877) (lf 3408249) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 783709905562746904) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1695939) (lf 1117009263874408532) (lf 1695939) (lf 1695939)) (node (lf 140203773452463) (lf 8560009904213916385294) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1155209) (lf 864777999202385950) (lf 1155209) (lf 1155209)) (node (lf 26941189349391) (lf 810733701276532764) (lf 26941189349391) (lf 26941189349391)) (node (lf 9076798002144061472918) (lf 1071955129014272042) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956185305) (lf 9445705824631253565460) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 101715631349909) (lf 954870335466537012) (lf 101715631349909) (lf 101715631349909)) (node (lf 1515687) (lf 7822284270745919422504) (lf 1515687) (lf 1515687)) (node (lf 121510666338460) (lf 7305649318299359805448) (lf 121510666338460) (lf 121510666338460)) (node (lf 70927023808609) (lf 8191327234213792120864) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 105014032031887) (lf 1144031962425442390) (lf 105014032031887) (lf 105014032031887)) (node (lf 1135012671697289372) (lf 810743596881182766) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 9076870067985174806694) (lf 8117261023746805940236) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178785) (lf 8781650074967428808752) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9597689991) (lf 756688309610414104) (lf 9597689991) (lf 9597689991)) (node (lf 57727112224777) (lf 7896161310237346398232) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040714439) (lf 1144040757645934694) (lf 16040714439) (lf 16040714439)) (node (lf 111830139851395718072385586) (lf 8191345238716696985614) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 29138736029715) (lf 864783496760524840) (lf 29138736029715) (lf 29138736029715)) (node (lf 8781505959783715651726) (lf 1116978477548699676) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48933972287513) (lf 15973376110) (lf 48933972287513) (lf 48933972287513)) (node (lf 17114816699) (lf 93468823470106) (lf 17114816699) (lf 17114816699))) (node (node (lf 102815008792731) (lf 102263910432826) (lf 102815008792731) (lf 102815008792731)) (node (lf 3825639449) (lf 7896161319033439420456) (lf 3825639449) (lf 3825639449)) (node (lf 1144036915530088654) (lf 8117360100739585015816) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 141304359002305) (lf 130852890460196) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 53328528793625) (lf 1117019164512288870) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819226783) (lf 1116988373153480750) (lf 12819226783) (lf 12819226783)) (node (lf 57731139051561) (lf 7305649320498383061004) (lf 57731139051561) (lf 57731139051561)) (node (lf 3375413) (lf 140752253354076) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9740205152083657170948) (lf 83572212760600) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1342104577880981547) (lf 6198817663272125448220) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1744981) (lf 1112519958971924488) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 8117288049742616723476) (lf 2007157) (lf 2007157))) (node (node (lf 117110136283269) (lf 878297596391964716) (lf 117110136283269) (lf 117110136283269)) (node (lf 11216124835161333678124) (lf 756691606333358110) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 136903762026649) (lf 7305541231908302716936) (lf 136903762026649) (lf 136903762026649)) (node (lf 17249050869) (lf 8191345245313766752282) (lf 17249050869) (lf 17249050869))) (node (node (lf 18143888187405) (lf 1144019867797536832) (lf 18143888187405) (lf 18143888187405)) (node (lf 67623924883483) (lf 8486529186987256873000) (lf 67623924883483) (lf 67623924883483)) (node (lf 12987084341976450662432) (lf 8781623031379431981064) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3178761) (lf 122057199960106) (lf 3178761) (lf 3178761))) (node (node (lf 12953329821) (lf 7084252369413516525592) (lf 12953329821) (lf 12953329821)) (node (lf 1728707) (lf 1116998268757999680) (lf 1728707) (lf 1728707)) (node (lf 1117020816129425608) (lf 8560081960708442816524) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3293511)))) (node (node (node (node (lf 1204359) (lf 3457381) (lf 1204359) (lf 1204359)) (node (lf 125905692565667) (lf 8486258962213521129496) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729259986953) (lf 1026930673720262728) (lf 57729259986953) (lf 57729259986953)) (node (lf 16913350828) (lf 8781641047976964751372) (lf 16913350828) (lf 16913350828))) (node (node (lf 148437157003279) (lf 1026927927893983260) (lf 148437157003279) (lf 148437157003279)) (node (lf 11611234469) (lf 9297915703657241051164) (lf 11611234469) (lf 11611234469)) (node (lf 103367511432038939215151126) (lf 12013699092) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2040055) (lf 8560081965106489327636) (lf 2040055) (lf 2040055))) (node (node (lf 48930482233365) (lf 95666840535086) (lf 48930482233365) (lf 48930482233365)) (node (lf 11363716797751741530148) (lf 8486276985408123666472) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 53332555767837) (lf 7305604282303086018568) (lf 53332555767837) (lf 53332555767837)) (node (lf 140203773386943) (lf 7969786161343779700768) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14832345229) (lf 1117009265149542484) (lf 14832345229) (lf 14832345229)) (node (lf 12953493661) (lf 9150449846254446313516) (lf 12953493661) (lf 12953493661)) (node (lf 131407277777123) (lf 8117234002149041668108) (lf 131407277777123) (lf 131407277777123)) (node (lf 3227925) (lf 140749300564016) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483200005) (lf 3219847) (lf 2483200005) (lf 2483200005)) (node (lf 11342766243) (lf 810731502253277208) (lf 11342766243) (lf 11342766243)) (node (lf 1794243) (lf 1035945569556414550) (lf 1794243) (lf 1794243)) (node (lf 1076488969238724782) (lf 96766553096206) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1450121) (lf 963857191004717086) (lf 1450121) (lf 1450121)) (node (lf 97318524510375) (lf 864776897878818844) (lf 97318524510375) (lf 97318524510375)) (node (lf 66526426882133) (lf 13289021510) (lf 66526426882133) (lf 66526426882133)) (node (lf 9445854497302812360888) (lf 9445723839029763080212) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 119309428007061) (lf 1035935128759353396) (lf 119309428007061) (lf 119309428007061)) (node (lf 1466535) (lf 8486367057400671240232) (lf 1466535) (lf 1466535)) (node (lf 1826911) (lf 8560027915313891016712) (lf 1826911) (lf 1826911)) (node (lf 70927023611969) (lf 8560280130087163756576) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 122608365592719) (lf 13087146080) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523358271) (lf 864786792409727022) (lf 8523358271) (lf 8523358271)) (node (lf 57731273498665) (lf 9445426597056309575692) (lf 57731273498665) (lf 57731273498665)) (node (lf 3195173) (lf 122059079008326) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134610055) (lf 810731505138958360) (lf 10134610055) (lf 10134610055)) (node (lf 128104984289445) (lf 963853889584152600) (lf 128104984289445) (lf 128104984289445)) (node (lf 16040714383) (lf 9372081032898448162936) (lf 16040714383) (lf 16040714383)) (node (lf 2007251) (lf 6051225691885624573972) (lf 2007251) (lf 2007251))) (node (node (lf 46732801187861) (lf 92368305651752) (lf 46732801187861) (lf 46732801187861)) (node (lf 26941189365801) (lf 9150611967044938924060) (lf 26941189365801) (lf 26941189365801)) (node (lf 66526963769369) (lf 999907980940656710) (lf 66526963769369) (lf 66526963769369)) (node (lf 2072701) (lf 8191147086930162090010) (lf 2072701) (lf 2072701))) (node (node (lf 6862900449933387776138) (lf 954868683447631936) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953526453) (lf 9150539916047970631720) (lf 12953526453) (lf 12953526453)) (node (lf 1144036915261587614) (lf 118756383326216) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 1157564759124410560) (lf 8191345250811324891172) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 53330676293661) (lf 138547794247792) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738356162593) (lf 8486403092794760036404) (lf 35738356162593) (lf 35738356162593)) (node (lf 66527500509225) (lf 6494019602851450667020) (lf 66527500509225) (lf 66527500509225)) (node (lf 3506485) (lf 130857453863016) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13490135177) (lf 711654512359882780) (lf 13490135177) (lf 13490135177)) (node (lf 102815948431523) (lf 7895918118056491204636) (lf 102815948431523) (lf 102815948431523)) (node (lf 12544308438262711230484) (lf 16577036300) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 8389566549) (lf 6493992585651732906004) (lf 8389566549) (lf 8389566549))) (node (node (lf 7822230218758660702340) (lf 94567328907308) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106114751783081) (lf 783713203023888414) (lf 106114751783081) (lf 106114751783081)) (node (lf 1117012018962530456) (lf 9445363544462503018504) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 2105597) (lf 8560289133987883630618) (lf 2105597) (lf 2105597))) (node (node (lf 88521223397525) (lf 109964249792584) (lf 88521223397525) (lf 88521223397525)) (node (lf 12550758555) (lf 9150620980841263448104) (lf 12550758555) (lf 12550758555)) (node (lf 15772459235) (lf 8560289124092278980616) (lf 15772459235) (lf 15772459235)) (node (lf 3293449) (lf 8117459198623085019178) (lf 3293449) (lf 3293449))) (node (node (lf 2885984291) (lf 702645112269930520) (lf 2885984291) (lf 2885984291)) (node (lf 1468229559387750471) (lf 1116998268758130752) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1117020815994978472) (lf 122055186694156) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3359063))))) (node (node (node (node (node (lf 286725) (lf 3195229) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 6641539518842936737816) (lf 15235080355) (lf 15235080355)) (node (lf 118210990497927) (lf 9372081002112122585152) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943843) (lf 8117459182130410602508) (lf 16040943843) (lf 16040943843))) (node (node (lf 1269899) (lf 878297595318222876) (lf 1269899) (lf 1269899)) (node (lf 8633913991695749628042) (lf 9371657643955939688476) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121510599237781) (lf 806229005224329230) (lf 121510599237781) (lf 121510599237781)) (node (lf 16712114389) (lf 9445471637450629873684) (lf 16712114389) (lf 16712114389))) (node (node (lf 10268893331) (lf 1116999921515298860) (lf 10268893331) (lf 10268893331)) (node (lf 12953460905) (lf 963857188119035934) (lf 12953460905) (lf 12953460905)) (node (lf 14832853203) (lf 6493920521460625080328) (lf 14832853203) (lf 14832853203)) (node (lf 2072797) (lf 6493992592248802672672) (lf 2072797) (lf 2072797))) (node (node (lf 121506572230805) (lf 1117002668079775816) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953542837) (lf 9298275998224501112872) (lf 12953542837) (lf 12953542837)) (node (lf 1876069) (lf 7969633027961332547596) (lf 1876069) (lf 1876069)) (node (lf 3260685) (lf 8781623050071129653290) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597579) (lf 3285391) (lf 1597579) (lf 1597579)) (node (lf 125906229502117) (lf 6420241640352802766872) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107668906183) (lf 1117002666804641864) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129856897071) (lf 6272559595874242691086) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 13892837519) (lf 1116999920441557020) (lf 13892837519) (lf 13892837519)) (node (lf 11879686309) (lf 7084333436405832597532) (lf 11879686309) (lf 11879686309)) (node (lf 119311441649815) (lf 12013797408) (lf 119311441649815) (lf 119311441649815)) (node (lf 70926621024345) (lf 127553281785876) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 84628054252196339615170568) (lf 1116999921649516590) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 101716973625493) (lf 783718701655769128) (lf 101716973625493) (lf 101716973625493)) (node (lf 68725718556701) (lf 6493974564656153624584) (lf 68725718556701) (lf 68725718556701)) (node (lf 9408965512754617893054) (lf 120957017227296) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 52229017165839) (lf 117657073090646) (lf 52229017165839) (lf 52229017165839)) (node (lf 12148121757) (lf 1116987273641721900) (lf 12148121757) (lf 12148121757)) (node (lf 131407143526599) (lf 5903651734897633214476) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490073) (lf 8191327243009885143088) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074117765) (lf 3539325) (lf 11074117765) (lf 11074117765)) (node (lf 15503581351) (lf 9150449835259330035736) (lf 15503581351) (lf 15503581351)) (node (lf 1053962173398139018) (lf 1135043453861691488) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 62129856913457) (lf 108861181181966) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10134659219) (lf 1116979578335592478) (lf 10134659219) (lf 10134659219)) (node (lf 131404458746027) (lf 9150485866255372320796) (lf 131404458746027) (lf 131404458746027)) (node (lf 66526426882121) (lf 14765416540) (lf 66526426882121) (lf 66526426882121)) (node (lf 8389615675) (lf 9445804903823055896596) (lf 8389615675) (lf 8389615675))) (node (node (lf 7969822190145161576584) (lf 1144013270727770164) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1368215) (lf 7822320299542938452008) (lf 1368215) (lf 1368215)) (node (lf 1576312652513853470) (lf 7969759126551875895304) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 70926889525313) (lf 96768029491236) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 8191210140627843072142) (lf 139647305891936) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953575611) (lf 1035923578652721198) (lf 12953575611) (lf 12953575611)) (node (lf 66527500754985) (lf 7305631306099873546252) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195179) (lf 122060286967896) (lf 3195179) (lf 3195179)))) (node (node (node (lf 7305658333200028598407) (lf 954846693215076376) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8560081976655523119240) (lf 1143997876692320280) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14430150867) (lf 12013600776) (lf 14430150867) (lf 14430150867)) (node (lf 2056419) (lf 8559982885914686996500) (lf 2056419) (lf 2056419))) (node (node (lf 117108525670547) (lf 107213658914856) (lf 117108525670547) (lf 117108525670547)) (node (lf 62126769446959) (lf 1144000075715706908) (lf 62126769446959) (lf 62126769446959)) (node (lf 136903762043093) (lf 5239505895649074839560) (lf 136903762043093) (lf 136903762043093)) (node (lf 1711438235534524508) (lf 120956614574106) (lf 1711438235534524508) (lf 1711438235534524508))) (node (node (lf 1286173) (lf 1035935129564659776) (lf 1286173) (lf 1286173)) (node (lf 12953526425) (lf 9150548923247225389096) (lf 12953526425) (lf 12953526425)) (node (lf 70925010329689) (lf 140746616209416) (lf 70925010329689) (lf 70925010329689)) (node (lf 3227907) (lf 96768432144426) (lf 3227907) (lf 3227907))) (node (node (lf 10625756967207516225560) (lf 1135043458626453624) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 11806492703664705568816) (lf 102262098362426) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 136904835915977) (lf 8560054939110678544396) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375425) (lf 9445723876413158424664) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1161947396767268868) (lf 3211615) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 29140078370853) (lf 711652311524687896) (lf 29140078370853) (lf 29140078370853)) (node (lf 7896134315035445444742) (lf 954873079682203720) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846250155) (lf 8117540246923703418892) (lf 16846250155) (lf 16846250155))) (node (node (lf 1206988891270258692) (lf 900827138327379996) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 24741897609229) (lf 7379454319987958022172) (lf 24741897609229) (lf 24741897609229)) (node (lf 990910679573217428) (lf 12013649934) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16443547861) (lf 8117333085738890510356) (lf 16443547861) (lf 16443547861))) (node (node (lf 14429642899) (lf 864786795295408174) (lf 14429642899) (lf 14429642899)) (node (lf 1482931) (lf 1144001175227203614) (lf 1482931) (lf 1482931)) (node (lf 16846151899) (lf 8191020976244990836744) (lf 16846151899) (lf 16846151899)) (node (lf 115457138711701987074490430) (lf 8191093047033168429088) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 10805813397) (lf 963886881576763476) (lf 10805813397) (lf 10805813397)) (node (lf 12550840493) (lf 7084333445201925619756) (lf 12550840493) (lf 12550840493)) (node (lf 16443580645) (lf 5903624713299868942348) (lf 16443580645) (lf 16443580645)) (node (lf 3211535) (lf 8781695107665167712298) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7158066364012550996100) (lf 3359091) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526040113757855906) (lf 7084333434206809341976) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14564270217) (lf 116555749523540) (lf 14564270217) (lf 14564270217)) (node (lf 13503584177088541540398) (lf 84671925010446) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 1171593) (lf 756691608145297438) (lf 1171593) (lf 1171593)) (node (lf 11611185293) (lf 9150368772665060474908) (lf 11611185293) (lf 11611185293)) (node (lf 9076798002144061571270) (lf 806241101731463210) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303956283609) (lf 8117540251321749930004) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 84122774184073) (lf 864790093830291508) (lf 84122774184073) (lf 84122774184073)) (node (lf 93696104730989123072213014) (lf 8486313014205142695976) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103053766813) (lf 8560009900915381501960) (lf 139103053766813) (lf 139103053766813)) (node (lf 70927023841377) (lf 140748226822176) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 122606352326807) (lf 1117010364661170262) (lf 122606352326807) (lf 122606352326807)) (node (lf 864793395117523100) (lf 1135001672419770412) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 9076870068535266394278) (lf 84671790792716) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244315) (lf 8560280138883256778800) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1006706695) (lf 702645114081869848) (lf 1006706695) (lf 1006706695)) (node (lf 57727112241161) (lf 900803494800850968) (lf 57727112241161) (lf 57727112241161)) (node (lf 1958095) (lf 9150621013826612281444) (lf 1958095) (lf 1958095)) (node (lf 958547) (lf 127552879132686) (lf 958547) (lf 958547))) (node (node (lf 14161240211) (lf 878296496611885096) (lf 14161240211) (lf 14161240211)) (node (lf 7010555477762724118670) (lf 1026906483659112476) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 66526963769429) (lf 16577708126) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980598971) (lf 7969732114849716273178) (lf 16980598971) (lf 16980598971))) (node (node (lf 1270031589472165906) (lf 963872584167505978) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 1515577) (lf 900812291967615016) (lf 1515577) (lf 1515577)) (node (lf 122610245099679) (lf 96766150443016) (lf 122610245099679) (lf 122610245099679)) (node (lf 70926620958785) (lf 120957285662756) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 35736342749213) (lf 1117018065000661092) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819325103) (lf 1144009971320225838) (lf 12819325103) (lf 12819325103)) (node (lf 62129454227497) (lf 9445453618654073847820) (lf 62129454227497) (lf 62129454227497)) (node (lf 3178801) (lf 122060555403356) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9740205143286557491204) (lf 107212585041944) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1400875) (lf 1134990677303492632) (lf 1400875) (lf 1400875)) (node (lf 14430134419) (lf 999897532694511624) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 6493974571253223391252) (lf 1859763) (lf 1859763))) (node (node (lf 117108525703317) (lf 1135014319756378152) (lf 117108525703317) (lf 117108525703317)) (node (lf 62126769446953) (lf 6420223629252828135454) (lf 62126769446953) (lf 62126769446953)) (node (lf 136903762043033) (lf 6272523563778688778248) (lf 136903762043033) (lf 136903762043033)) (node (lf 16980599005) (lf 140747824168986) (lf 16980599005) (lf 16980599005))) (node (node (lf 15944730714125) (lf 1116999922857476160) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622809) (lf 1116985074618466344) (lf 16711622809) (lf 16711622809)) (node (lf 53332555800609) (lf 9445624753240890982408) (lf 53332555800609) (lf 53332555800609)) (node (lf 3514795) (lf 108863060230186) (lf 3514795) (lf 3514795))) (node (node (lf 106113677910169) (lf 5829873772398985314328) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197695665) (lf 9371846814931498893376) (lf 141300197695665) (lf 141300197695665)) (node (lf 136904835899561) (lf 7969786150348663422988) (lf 136904835899561) (lf 136904835899561)) (node (lf 3211591) (lf 9445777922907221852254) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335429) (lf 3342687) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 7379454317788934766616) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 1035937872303882312) (lf 1646665) (lf 1646665)) (node (lf 16980418733) (lf 9445705820233207054348) (lf 16980418733) (lf 16980418733))) (node (node (lf 1171471) (lf 963877533110681628) (lf 1171471) (lf 1171471)) (node (lf 11879686315) (lf 8486258964412544385052) (lf 11879686315) (lf 11879686315)) (node (lf 1761367) (lf 1044933529370951694) (lf 1761367) (lf 1761367)) (node (lf 1040503) (lf 7305703368091958116372) (lf 1040503) (lf 1040503))) (node (node (lf 7895918115861830975622) (lf 954858787842981934) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1482805) (lf 7084324435803647606824) (lf 1482805) (lf 1482805)) (node (lf 9224371956933029675162) (lf 6051225685288554807304) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304358887615) (lf 8117333092335960277024) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10537312397) (lf 1035944471856726100) (lf 10537312397) (lf 10537312397)) (node (lf 16980074669) (lf 810742498443296812) (lf 16980074669) (lf 16980074669)) (node (lf 1892455) (lf 81373255860236) (lf 1892455) (lf 1892455)) (node (lf 3326223) (lf 122057602613296) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483101701) (lf 3424633) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113757855876) (lf 9150368770466037219352) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1794255) (lf 1035945568885276758) (lf 1794255) (lf 1794255)) (node (lf 140203773255855) (lf 90169483231246) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1319053) (lf 878307491057238046) (lf 1319053) (lf 1319053)) (node (lf 61026184060971) (lf 810733702350274588) (lf 61026184060971) (lf 61026184060971)) (node (lf 9076798001593970114710) (lf 12013928496) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956185273) (lf 8191345242015231868948) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 119307817394325) (lf 963869285632622644) (lf 119307817394325) (lf 119307817394325)) (node (lf 1515671) (lf 7896071247040891846696) (lf 1515671) (lf 1515671)) (node (lf 138553297944732) (lf 7969732104954111623176) (lf 138553297944732) (lf 138553297944732)) (node (lf 70927023808577) (lf 8560262115688654241824) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 122606218076303) (lf 125353654517856) (lf 122606218076303) (lf 122606218076303)) (node (lf 1135009372759752860) (lf 810743597954924590) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 1908841) (lf 8191048000041778364428) (lf 1908841) (lf 1908841)) (node (lf 3211553) (lf 8781695110963702595632) (lf 3211553) (lf 3211553)))) (node (node (node (lf 10134560903) (lf 774702708119928856) (lf 10134560903) (lf 10134560903)) (node (lf 57727649128457) (lf 954846690329395224) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893165199) (lf 1135043453861691504) (lf 13893165199) (lf 13893165199)) (node (lf 2023669) (lf 9445723835731228196878) (lf 2023669) (lf 2023669))) (node (node (lf 29139004497941) (lf 878307491728326696) (lf 29139004497941) (lf 29139004497941)) (node (lf 8781505959783715618958) (lf 1134992876326617116) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 66526426865689) (lf 16577839214) (lf 66526426865689) (lf 66526426865689)) (node (lf 16846250171) (lf 8117333089037425393690) (lf 16846250171) (lf 16846250171))) (node (node (lf 120407194837147) (lf 1116994971498381370) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120639541) (lf 954855486422417448) (lf 8120639541) (lf 8120639541)) (node (lf 1004422578034032798) (lf 8560081958509419560968) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 141304358969537) (lf 140748495257636) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 53330676293663) (lf 1135033563021803622) (lf 53330676293663) (lf 53330676293663)) (node (lf 17114325167) (lf 1144009971320356910) (lf 17114325167) (lf 17114325167)) (node (lf 66528037642313) (lf 7969732107153134878732) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391797) (lf 127558247841886) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13490004103) (lf 1116976279800709144) (lf 13490004103) (lf 13490004103)) (node (lf 1342104577880973346) (lf 6641539521041959993372) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 51133264076821) (lf 1112477078286237708) (lf 51133264076821) (lf 51133264076821)) (node (lf 8389599349) (lf 8191075026037589147668) (lf 8389599349) (lf 8389599349))) (node (node (lf 6641530511650192507012) (lf 878300894926897196) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11216124835161333678120) (lf 6420241643651337650206) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 136903761928345) (lf 7969624018563054534664) (lf 136903761928345) (lf 136903761928345)) (node (lf 141304224719069) (lf 8560280126788628873242) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 51129505521685) (lf 1144021520621748288) (lf 51129505521685) (lf 51129505521685)) (node (lf 11585104751532957909018) (lf 1026913081534218280) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1859683) (lf 8191345235418162102280) (lf 1859683) (lf 1859683)) (node (lf 3211529) (lf 127554758180906) (lf 3211529) (lf 3211529))) (node (node (lf 12953329817) (lf 7379400274593406222360) (lf 12953329817) (lf 12953329817)) (node (lf 1859779) (lf 1135012667535917120) (lf 1859779) (lf 1859779)) (node (lf 1117020816129425576) (lf 108861046964236) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3342663)))) (node (node (node (node (lf 1335431) (lf 3408231) (lf 1335431) (lf 1335431)) (node (lf 125906229436579) (lf 756688307798474776) (lf 125906229436579) (lf 125906229436579)) (node (lf 57730333745161) (lf 9150611991234194735176) (lf 57730333745161) (lf 57730333745161)) (node (lf 138554170441900) (lf 9445723834631716569100) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 1215997190170861574) (lf 1035935127148740636) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 11611234445) (lf 9371702679952213475356) (lf 11611234445) (lf 11611234445)) (node (lf 122610110882003) (lf 16577101844) (lf 122610110882003) (lf 122610110882003)) (node (lf 2089207) (lf 108861583835156) (lf 2089207) (lf 2089207))) (node (node (lf 48929945329673) (lf 1035935128356700206) (lf 48929945329673) (lf 48929945329673)) (node (lf 11363716797751741530132) (lf 774711502401011752) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 8389402717) (lf 7969687068957837836296) (lf 8389402717) (lf 8389402717)) (node (lf 9445881521099734106334) (lf 8191147090228696973344) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8117288054694580748428) (lf 1117009268907638868) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16980123829) (lf 9371810775139363586092) (lf 16980123829) (lf 16980123829)) (node (lf 128108608643271) (lf 8191020978444014092300) (lf 128108608643271) (lf 128108608643271)) (node (lf 3277077) (lf 8117459201921619902512) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9463472261) (lf 3375485) (lf 9463472261) (lf 9463472261)) (node (lf 11745435815) (lf 810731503327019032) (lf 11745435815) (lf 11745435815)) (node (lf 1925315) (lf 126451354222688) (lf 1925315) (lf 1925315)) (node (lf 1144045712696787118) (lf 7969786151448175050766) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1450145) (lf 86870747512862) (lf 1450145) (lf 1450145)) (node (lf 105015240155307) (lf 9150449837458353291292) (lf 105015240155307) (lf 105015240155307)) (node (lf 48934106603545) (lf 16577511494) (lf 48934106603545) (lf 48934106603545)) (node (lf 9445854497302812229816) (lf 8560289130689348747284) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 6789122479188201341064) (lf 98965375549492) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1466519) (lf 864783494948585512) (lf 1466519) (lf 1466519)) (node (lf 69825498701911) (lf 9445471630853560107016) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926889590897) (lf 6494019616045590200356) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 7010483411371519295630) (lf 136348770959456) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228341807) (lf 864786793483468846) (lf 4228341807) (lf 4228341807)) (node (lf 66528037642343) (lf 6051252709085342334988) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227941) (lf 127556637229126) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208351879) (lf 878300893584719896) (lf 11208351879) (lf 11208351879)) (node (lf 128105521160357) (lf 9150548914451132366872) (lf 128105521160357) (lf 128105521160357)) (node (lf 1695945) (lf 806222407751811080) (lf 1695945) (lf 1695945)) (node (lf 2007219) (lf 6493947549655459119124) (lf 2007219) (lf 2007219))) (node (node (lf 83418980732527781374738436) (lf 107213658783784) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737416622125) (lf 1035913683719208988) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526426767385) (lf 1153030368271532102) (lf 66526426767385) (lf 66526426767385)) (node (lf 1711438235534573684) (lf 8560081968405024210970) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 8043492070650799079562) (lf 963875882702389312) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12416622761) (lf 9298113868637915480104) (lf 12416622761) (lf 12416622761)) (node (lf 9371950412022486253726) (lf 120955406614536) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304291885248) (lf 8560280132286187012132) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 53330676293657) (lf 138551552344176) (lf 53330676293657) (lf 53330676293657)) (node (lf 70922862583841) (lf 900818889037381684) (lf 70922862583841) (lf 70922862583841)) (node (lf 108807456308923179341512744) (lf 93467883945996) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3522869) (lf 140753058660456) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13490266249) (lf 878288799225069596) (lf 13490266249) (lf 13490266249)) (node (lf 6862972516324592599178) (lf 711654509474201628) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121510599237843) (lf 891811141905858572) (lf 121510599237843) (lf 121510599237843)) (node (lf 8389566517) (lf 90169885884436) (lf 8389566517) (lf 8389566517))) (node (node (lf 7822230220957683957892) (lf 107213927219244) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702697) (lf 783713204097630238) (lf 11879702697) (lf 11879702697)) (node (lf 9150562459341049888920) (lf 5460875831733246869512) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 17249050845) (lf 8781650062872800903194) (lf 17249050845) (lf 17249050845))) (node (node (lf 10805813403) (lf 1026930675532202056) (lf 10805813403) (lf 10805813403)) (node (lf 16845856939) (lf 9371981909726180720680) (lf 16845856939) (lf 16845856939)) (node (lf 15369789603) (lf 9445777875628221857800) (lf 15369789603) (lf 15369789603)) (node (lf 3326217) (lf 8781541985277836836906) (lf 3326217) (lf 3326217))) (node (node (lf 11208532131) (lf 9150287705672744402968) (lf 11208532131) (lf 11208532131)) (node (lf 1468220762355195910) (lf 1135012667536048192) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1958123) (lf 127552744914956) (lf 1958123) (lf 1958123)) (lf 3539287))))) (node (node (node (node (node (lf 155655) (lf 3244381) (lf 155655) (lf 155655)) (node (lf 15235113123) (lf 7084261376612771282968) (lf 15235113123) (lf 15235113123)) (node (lf 127007083520135) (lf 7896161336625625464904) (lf 127007083520135) (lf 127007083520135)) (node (lf 16846282987) (lf 8191246158425383026700) (lf 16846282987) (lf 16846282987))) (node (node (lf 1400971) (lf 878300893853155356) (lf 1400971) (lf 1400971)) (node (lf 1417261) (lf 6346436651858344083484) (lf 1417261) (lf 1417261)) (node (lf 134704738771093) (lf 806232303759261710) (lf 134704738771093) (lf 134704738771093)) (node (lf 16712114357) (lf 6494019607249497178132) (lf 16712114357) (lf 16712114357))) (node (node (lf 10671562903) (lf 1135001673426501676) (lf 10671562903) (lf 10671562903)) (node (lf 864788446912544936) (lf 86868935573534) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16846135515) (lf 81372987424776) (lf 16846135515) (lf 16846135515)) (node (lf 2089087) (lf 90170691190816) (lf 2089087) (lf 2089087))) (node (node (lf 10537361549) (lf 1135017066589290568) (lf 10537361549) (lf 10537361549)) (node (lf 12953542829) (lf 9372062974519473537064) (lf 12953542829) (lf 12953542829)) (node (lf 13134604255219359170596) (lf 8190993956846249820172) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3293453) (lf 8191345254109859774506) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335443) (lf 3309935) (lf 1335443) (lf 1335443)) (node (lf 125905692565637) (lf 7084324427007554584600) (lf 125905692565637) (lf 125905692565637)) (node (lf 119310502125705) (lf 1144024264971518024) (lf 119310502125705) (lf 119310502125705)) (node (lf 69826438291503) (lf 81373390077966) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7600842271574514024582) (lf 1134992877333479452) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1450157) (lf 7822203199355556839452) (lf 1450157) (lf 1450157)) (node (lf 122609976631495) (lf 16577200160) (lf 122609976631495) (lf 122609976631495)) (node (lf 113643749955258445950943288) (lf 130851816718356) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 84628054252200188107210760) (lf 1135002772938129454) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12148056213) (lf 9297942731852075089960) (lf 12148056213) (lf 12148056213)) (node (lf 8389369885) (lf 87970057289736) (lf 8389369885) (lf 8389369885)) (node (lf 2105473) (lf 122056528871456) (lf 2105473) (lf 2105473))) (node (node (lf 52228882915343) (lf 117660831187030) (lf 52228882915343) (lf 52228882915343)) (node (lf 16980025517) (lf 1144008871808598060) (lf 16980025517) (lf 16980025517)) (node (lf 131407143526567) (lf 6051225687487578062860) (lf 131407143526567) (lf 131407143526567)) (node (lf 3522841) (lf 8560262124484747264048) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11074183301) (lf 3359103) (lf 11074183301) (lf 11074183301)) (node (lf 15503515783) (lf 9371810764144247308312) (lf 15503515783) (lf 15503515783)) (node (lf 761869) (lf 1144050653250650208) (lf 761869) (lf 761869)) (node (lf 70926084202545) (lf 118756785979406) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 10403094675) (lf 1134993976845107230) (lf 10403094675) (lf 10403094675)) (node (lf 131403384971407) (lf 954848889352650780) (lf 131403384971407) (lf 131403384971407)) (node (lf 48934106505241) (lf 14764925020) (lf 48934106505241) (lf 48934106505241)) (node (lf 17114833147) (lf 87971265249306) (lf 17114833147) (lf 17114833147))) (node (node (lf 7969822190145161560200) (lf 864793392365174842) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 2023591) (lf 900812290893873192) (lf 2023591) (lf 2023591)) (node (lf 1576329145255452702) (lf 8191120055436793167880) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 70926889394241) (lf 8117360116132747804708) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 8191210140077751713934) (lf 1035953271707844708) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575599) (lf 95665028595758) (lf 12953575599) (lf 12953575599)) (node (lf 57731273269289) (lf 7969714092754625363980) (lf 57731273269289) (lf 57731273269289)) (node (lf 3244331) (lf 127557845188696) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122313) (lf 954870333587488792) (lf 1122313) (lf 1122313)) (node (lf 8560118005452542083208) (lf 1035911484695953432) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14698586323) (lf 16577003528) (lf 14698586323) (lf 14698586323)) (node (lf 2056403) (lf 8781343814799604269076) (lf 2056403) (lf 2056403))) (node (node (lf 117110136283283) (lf 1116985075893731368) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737416605737) (lf 9298275991627431346204) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311441764505) (lf 5460866824533992112136) (lf 119311441764505) (lf 119311441764505)) (node (lf 17249050875) (lf 122056126218266) (lf 17249050875) (lf 17249050875))) (node (node (lf 18143888236565) (lf 105562445316160) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711688377) (lf 1026913080728879144) (lf 16711688377) (lf 16711688377)) (node (lf 53332690018337) (lf 7969885227341442498568) (lf 53332690018337) (lf 53332690018337)) (node (lf 3318163) (lf 7969786166841337839658) (lf 3318163) (lf 3318163))) (node (node (lf 10625756967207516209176) (lf 1144050654123114616) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12953460897) (lf 8486403099391829803072) (lf 12953460897) (lf 12953460897)) (node (lf 136904835915945) (lf 9445498654650347634700) (lf 136904835915945) (lf 136904835915945)) (node (lf 3408193) (lf 8781650096957661364312) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1106053) (lf 3244383) (lf 1106053) (lf 1106053)) (node (lf 55528894308389) (lf 9150296712871999160344) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486430125394151096454) (lf 9150539933640156676168) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16980467941) (lf 8191327223218675843084) (lf 16980467941) (lf 16980467941))) (node (node (lf 10537246853) (lf 954848892238331932) (lf 10537246853) (lf 10537246853)) (node (lf 26941055082509) (lf 7822176177757792567324) (lf 26941055082509) (lf 26941055082509)) (node (lf 1098997070630109332) (lf 16577052686) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16443547829) (lf 8560054943508725055508) (lf 16443547829) (lf 16443547829))) (node (node (lf 10671546503) (lf 878307492130979886) (lf 10671546503) (lf 10671546503)) (node (lf 1532083) (lf 1035914783230836766) (lf 1532083) (lf 1532083)) (node (lf 14967070875) (lf 8559955857719852957704) (lf 14967070875) (lf 14967070875)) (node (lf 141304358985967) (lf 8560027928508030550048) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 121506840682645) (lf 116557561462868) (lf 121506840682645) (lf 121506840682645)) (node (lf 12550840477) (lf 783720899605282860) (lf 12550840477) (lf 12550840477)) (node (lf 15638241445) (lf 6051198665889813790732) (lf 15638241445) (lf 15638241445)) (node (lf 3244303) (lf 108863462883376) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1089541) (lf 3391859) (lf 1089541) (lf 1089541)) (node (lf 8412490009117514285188) (lf 7822203197156533583896) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638012041) (lf 1117009263874277460) (lf 15638012041) (lf 15638012041)) (node (lf 140203773485287) (lf 8117261024846317568014) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1319055) (lf 783713205909569566) (lf 1319055) (lf 1319055)) (node (lf 1417357) (lf 9371729701549977747484) (lf 1417357) (lf 1417357)) (node (lf 9076798002144061571222) (lf 12013879338) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641238745) (lf 8560262109091584475156) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 119307280507029) (lf 900818890849321012) (lf 119307280507029) (lf 119307280507029)) (node (lf 1515699) (lf 810740299420041256) (lf 1515699) (lf 1515699)) (node (lf 139103053717661) (lf 6493992579054663139336) (lf 139103053717661) (lf 139103053717661)) (node (lf 70927023841345) (lf 8191246169420499304480) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 122608365609119) (lf 1117010368419266646) (lf 122608365609119) (lf 122608365609119)) (node (lf 1135012671697354924) (lf 1144008871808729132) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 9076843046387410583718) (lf 7305604284502109274124) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3277083) (lf 8781641067768174051376) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4764803079) (lf 878287699444989976) (lf 4764803079) (lf 4764803079)) (node (lf 26940786647049) (lf 900803495874592792) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695887) (lf 1117018059967430756) (lf 1695887) (lf 1695887)) (node (lf 1007715) (lf 130851414065166) (lf 1007715) (lf 1007715))) (node (node (lf 7748434236364146507923) (lf 783718703467708456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781505959783715651750) (lf 1035913683048071196) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53332287332377) (lf 15570722920) (lf 53332287332377) (lf 53332287332377)) (node (lf 17114816747) (lf 8117306067439661121562) (lf 17114816747) (lf 17114816747))) (node (node (lf 1270046982769180699) (lf 102263910301754) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 4362543157) (lf 9150485872852442087464) (lf 4362543157) (lf 4362543157)) (node (lf 140202699612319) (lf 7305703361494888349704) (lf 140202699612319) (lf 140202699612319)) (node (lf 70926084087873) (lf 122056797306916) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 53328528793629) (lf 1135032459752079460) (lf 53328528793629) (lf 53328528793629)) (node (lf 12819325087) (lf 8486529190285791756334) (lf 12819325087) (lf 12819325087)) (node (lf 66527500738633) (lf 6493992581253686394892) (lf 66527500738633) (lf 66527500738633)) (node (lf 3244337) (lf 127558113624156) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9740205152082650513412) (lf 1026904287253135384) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 32438747504683) (lf 1143997876692451352) (lf 32438747504683) (lf 32438747504683)) (node (lf 14698569875) (lf 1044933528968298504) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 87970862596116) (lf 1728691) (lf 1728691))) (node (node (lf 99516071190661) (lf 1144021519011135528) (lf 99516071190661) (lf 99516071190661)) (node (lf 11215908654132681343016) (lf 7084306415907579953182) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 136903762026697) (lf 6493884492663606050824) (lf 136903762026697) (lf 136903762026697)) (node (lf 2072827) (lf 8117459189826991996954) (lf 2072827) (lf 2072827))) (node (node (lf 51129237069845) (lf 1135012668542779456) (lf 51129237069845) (lf 51129237069845)) (node (lf 1531963) (lf 1134999473396383784) (lf 1531963) (lf 1531963)) (node (lf 70925010313249) (lf 8191327221019652587528) (lf 70925010313249) (lf 70925010313249)) (node (lf 3547567) (lf 118758665027626) (lf 3547567) (lf 3547567))) (node (node (lf 12953329823) (lf 6198808653873847435288) (lf 12953329823) (lf 12953329823)) (node (lf 9445602264933327044768) (lf 954868681635692608) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 128108474212521) (lf 8117360102938608271372) (lf 128108474212521) (lf 128108474212521)) (lf 3227975)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (node (lf 125905424130211) (lf 7895963151853741735960) (lf 125905424130211) (lf 125905424130211)) (node (lf 57730333745223) (lf 109958679756872) (lf 57730333745223) (lf 57730333745223)) (node (lf 16913350884) (lf 8191345237617185357836) (lf 16913350884) (lf 16913350884))) (node (node (lf 148436083138566) (lf 85771235885084) (lf 148436083138566) (lf 148436083138566)) (node (lf 11611234469) (lf 756690506821730332) (lf 11611234469) (lf 11611234469)) (node (lf 52232775721031) (lf 1071955127135223822) (lf 52232775721031) (lf 52232775721031)) (node (lf 974951) (lf 7969786154746709934100) (lf 974951) (lf 974951))) (node (node (lf 1253401) (lf 963865987097739310) (lf 1253401) (lf 1253401)) (node (lf 64325255864341) (lf 7379472340983537303592) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810525) (lf 6493947543058389352456) (lf 1810525) (lf 1810525)) (node (lf 141304358756543) (lf 96767761055776) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 121506572181645) (lf 1035944475614822484) (lf 121506572181645) (lf 121506572181645)) (node (lf 16980074653) (lf 864785692898099244) (lf 16980074653) (lf 16980074653)) (node (lf 61029942616135) (lf 7305577262904345001996) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178773) (lf 127555160834096) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409392645) (lf 3449251) (lf 1409392645) (lf 1409392645)) (node (lf 3154452519) (lf 9371729699350954491928) (lf 3154452519) (lf 3154452519)) (node (lf 1925327) (lf 117655261151318) (lf 1925327) (lf 1925327)) (node (lf 1144045712696983758) (lf 93468018163726) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1450125) (lf 900827138461597726) (lf 1450125) (lf 1450125)) (node (lf 61026184060943) (lf 7822284264148849655836) (lf 61026184060943) (lf 61026184060943)) (node (lf 1777753) (lf 16577331248) (lf 1777753) (lf 1777753)) (node (lf 141303956054201) (lf 8560280123490093989908) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 101715094446217) (lf 98965375418420) (lf 101715094446217) (lf 101715094446217)) (node (lf 2023609) (lf 864783493874843688) (lf 2023609) (lf 2023609)) (node (lf 1135028616763703452) (lf 8117306057544056471560) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 70927023743073) (lf 8781623044573571514400) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 122608365592731) (lf 126456924258400) (lf 122608365592731) (lf 122608365592731)) (node (lf 1135012671294636188) (lf 7379562416274619760686) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 62129454243941) (lf 8559982881516640485388) (lf 62129454243941) (lf 62129454243941)) (node (lf 3277089) (lf 118760544075846) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11208302727) (lf 878296495538143256) (lf 11208302727) (lf 11208302727)) (node (lf 89464347826477860678582308) (lf 954846691403137048) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 16040845519) (lf 1144050653250650224) (lf 16040845519) (lf 16040845519)) (node (lf 2056437) (lf 8781695092272004923406) (lf 2056437) (lf 2056437))) (node (node (lf 46731190542357) (lf 954855489308098600) (lf 46731190542357) (lf 46731190542357)) (node (lf 8781505959233624260750) (lf 1144000075715575836) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 66526963769417) (lf 17181335680) (lf 66526963769417) (lf 66526963769417)) (node (lf 16846119099) (lf 96767358402586) (lf 16846119099) (lf 16846119099))) (node (node (lf 120409073885339) (lf 900825487919087680) (lf 120409073885339) (lf 120409073885339)) (node (lf 3825541145) (lf 8486457129393218813992) (lf 3825541145) (lf 3825541145)) (node (lf 1144036915530088606) (lf 8781442887394336833544) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 141304224751809) (lf 8117540260117842952228) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 35736342732825) (lf 136348770959472) (lf 35736342732825) (lf 35736342732825)) (node (lf 17114325151) (lf 9298276001523035996206) (lf 17114325151) (lf 17114325151)) (node (lf 66528037642281) (lf 8191093036038052151308) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424565) (lf 130856782774366) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13490004101) (lf 1116999920173121560) (lf 13490004101) (lf 13490004101)) (node (lf 96218878664867) (lf 7084261378811794538524) (lf 96218878664867) (lf 96218878664867)) (node (lf 64327672045589) (lf 1112485874379390988) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121131109) (lf 8560009907512451268628) (lf 8121131109) (lf 8121131109))) (node (node (lf 7822122132367603810436) (lf 864785695783780396) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11216124835161333661736) (lf 7084333437505344225310) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1117012018962530504) (lf 8190984947447971807240) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 17249050869) (lf 8781641055673546145818) (lf 17249050869) (lf 17249050869))) (node (node (lf 51129505521677) (lf 954873081494143048) (lf 51129505521677) (lf 51129505521677)) (node (lf 12819325099) (lf 9150611973642008690728) (lf 12819325099) (lf 12819325099)) (node (lf 6913040483) (lf 8560280116893024223240) (lf 6913040483) (lf 6913040483)) (node (lf 3227913) (lf 130853293113386) (lf 3227913) (lf 3227913))) (node (node (lf 864779649745649816) (lf 7822122132363240767512) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1630279) (lf 1144019866924875840) (lf 1630279) (lf 1630279)) (node (lf 1049465172316979368) (lf 118756651761676) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3391829)))) (node (node (node (node (lf 1597575) (lf 3309929) (lf 1597575) (lf 1597575)) (node (lf 125905692598437) (lf 9150341748868272947224) (lf 125905692598437) (lf 125905692598437)) (node (lf 14564270279) (lf 1035937872975020104) (lf 14564270279) (lf 14564270279)) (node (lf 16913301676) (lf 8560289126291302236172) (lf 16913301676) (lf 16913301676))) (node (node (lf 10671480967) (lf 85771236016156) (lf 10671480967) (lf 10671480967)) (node (lf 1417387) (lf 6420241642551826022428) (lf 1417387) (lf 1417387)) (node (lf 119311441748167) (lf 12013748250) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023655) (lf 118757188632596) (lf 2023655) (lf 2023655))) (node (node (lf 48930482233353) (lf 95666840666158) (lf 48930482233353) (lf 48930482233353)) (node (lf 93091568007182266614972436) (lf 7084333443002902364200) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6510321693) (lf 8559982879317617229832) (lf 6510321693) (lf 6510321693)) (node (lf 9445881521099734106302) (lf 8560081971703559094304) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1302559) (lf 1135023663659057236) (lf 1302559) (lf 1302559)) (node (lf 12953428125) (lf 8486403088396713525292) (lf 12953428125) (lf 12953428125)) (node (lf 131407277777095) (lf 8559955859918876213260) (lf 131407277777095) (lf 131407277777095)) (node (lf 3326229) (lf 8191246178216592326704) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10000343173) (lf 3391869) (lf 10000343173) (lf 10000343173)) (node (lf 15503532199) (lf 7822284261949826400280) (lf 15503532199) (lf 15503532199)) (node (lf 1925339) (lf 136347495825504) (lf 1925339) (lf 1925339)) (node (lf 1144045712428351662) (lf 8117360104038119899150) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 792721504878035080) (lf 107212987695134) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 96218744414351) (lf 9371810766343270563868) (lf 96218744414351) (lf 96218744414351)) (node (lf 53332287348809) (lf 14496981080) (lf 53332287348809) (lf 53332287348809)) (node (lf 9187586568371679461560) (lf 8781650059574266019860) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 7969714099905612644488) (lf 107214464221236) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1564839) (lf 9150449844055423057960) (lf 1564839) (lf 1564839)) (node (lf 53332690001951) (lf 6494019600652427411464) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889590881) (lf 93469494558756) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 8191075032088930599054) (lf 136352529055840) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523341883) (lf 900815590502498350) (lf 8523341883) (lf 8523341883)) (node (lf 62129454243913) (lf 6272613637970259607564) (lf 62129454243913) (lf 62129454243913)) (node (lf 3309861) (lf 130855172161606) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355835527) (lf 837753102903230488) (lf 13355835527) (lf 13355835527)) (node (lf 128104447385737) (lf 83570400690200) (lf 128104447385737) (lf 128104447385737)) (node (lf 1687752) (lf 666607519627640840) (lf 1687752) (lf 1687752)) (node (lf 2023651) (lf 84672327663636) (lf 2023651) (lf 2023651))) (node (node (lf 86321931657363) (lf 1026927928699289640) (lf 86321931657363) (lf 86321931657363)) (node (lf 62125695688749) (lf 9150620974244193681436) (lf 62125695688749) (lf 62125695688749)) (node (lf 103971162662587912732344344) (lf 999920075568562268) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 14020102025499227619420) (lf 8781442897289941483546) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 8043618172539944263818) (lf 105562445185088) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12416622745) (lf 963862685677174824) (lf 12416622745) (lf 12416622745)) (node (lf 53332690051161) (lf 122054918258696) (lf 53332690051161) (lf 53332690051161)) (node (lf 141304291852480) (lf 8781641061171104284708) (lf 141304291852480) (lf 141304291852480))) (node (node (lf 10625612834976808796184) (lf 139647305891952) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 35737953509409) (lf 98963563479092) (lf 35737953509409) (lf 35737953509409)) (node (lf 136904835916005) (lf 7969759128750899150860) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359031) (lf 140753461313646) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7379454317793297612932) (lf 878294296783290396) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8633859947400709554314) (lf 711654510547943452) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311307530389) (lf 1112507864612274188) (lf 119311307530389) (lf 119311307530389)) (node (lf 7852433461) (lf 7969732111551181389844) (lf 7852433461) (lf 7852433461))) (node (node (lf 7822230220957885309060) (lf 94567329038380) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953460911) (lf 810734800788160542) (lf 12953460911) (lf 12953460911)) (node (lf 1117012018962432152) (lf 78074452492296) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16980549853) (lf 9445732849527552720922) (lf 16980549853) (lf 16980549853))) (node (node (lf 121506840682651) (lf 1035937874786959432) (lf 121506840682651) (lf 121506840682651)) (node (lf 16845856923) (lf 1116985074618597416) (lf 16845856923) (lf 16845856923)) (node (lf 15772475619) (lf 5460875833932270125068) (lf 15772475619) (lf 15772475619)) (node (lf 3178765) (lf 8117540263416377835562) (lf 3178765) (lf 3178765))) (node (node (lf 11476967587) (lf 9297861658262689251352) (lf 11476967587) (lf 11476967587)) (node (lf 1468229558448218118) (lf 1144019866925006912) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 1925347) (lf 130851279847436) (lf 1925347) (lf 1925347)) (lf 3178841))))))
set_option maxRecDepth 524288 in
private def p33960 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdb4010801101f6216c49b898f10d624d44bc485b8d361aec1b684f906c20d9c19a8331010a020c4378931125a216c39d8101128a41dc45849318022008434d86bb06c20db407d83671262256c4308957126b036484849318022008434d86bb06c20db407d833506620214041874f0e7626a40808931117241dc4d14931820203644989091131524c6363906490df008400880fb0882021404190710a620404437892f01b224c44b788c70e76071c2a889ea92631d1c28c895312ad24be4cf874712b521be4a1874712590b4e47390690882006400886830d021a1434382d3126224d449c894309d213b403f892f126e14c442d80690ba614646bb42d380461a1c008868304621a1434088e720d211040108019129213a4276807f0a6203ec169886f10ca264c4bb820f00d2174c69d486f929a083c43789cf12fa036428c895380d2342a4a6c94d10de21e443185190ba63d724a6c0d91d02340c28c8069130d252634089b1134a1d0c4d5485586ce215448bc4e510e325744d2874f13552156438836710aa256c4c7874f133121c61b08367125a24dc42fc74f12792156010801106c20db407d836711ce006425b867f10aa26a406c885f09d201fc62f806912ae25e43a7898090bf0c241a6833506620214041895d063a1f543b487a3024607240e881bd117521561b383330662239c83480870106217c438895d129a215411b891705ae18cc4d58739136521c683488e713520364010801106c20db407d8367003213a403f887112ae01a468785d912cd21c6008801906da13a403f906911ce217c4d480d90cfe00841b080fb069a0cd419983310d3610e40428083004a12dc4a986650b5e207c0e3909312f2340445e485f90be0084008836106da03ec19a8331010a020c4a481c710e1254e4d480d90cfe0d3425b8953212642564e287391371424e18481dd02461e963d2831d0eda1f6a4a9c331065e021c0428383002200641b684e900fe0d84358869b11ce008c38f87210c661274338857904620b4c3a78953123e08dc42a49a986da0d9c430897f90d61d3c439485f804200441b0836d01f60d9c198832f010e021411c909310aa217c4a6c331065e021c042894d07061b4c36689b30e5e26c2438c019002221c44d488c101b213a403f897f1a0301a46804949804200441b0836d01f600644a4887113520364274807f12fe42460348d0692930084008836106da03ec1b38331065e021c042823921262154848885f9292217c83886cd0705252606c8948a1230cc419784410872021c042894d07061b4c2a9494986da0cc41978087010a006400884e900fe42444bc89490e760e0c369898aa1270db41b380190022257443084e901b201fc4ab909180d2171c68748558cfe0c241b68367069a0ee419687df0ee21f4c18e831b01b20834107885510de185483848e7a0d2239c84888e2a023048c19690110f41424646d869b0e9e1d0c46988eb06ce423e34086baa11b0f2c363908b820a1c8272cc1771cb107b63a7873712e504162208439010a020c0128023003200442aa810503da06f2844c5a106953436347832a9a0302140418cfd1a1a069c68042d390d626d449b8979041e0b4a843d0870e9e1d0c4b7508792be1d144e0508592d61d3c4de50839cb205dc6c55081a0fe36340b58d9aa0ff05c40b48e72a0fb05bc6d6507b8856117a83cc747137141de2a881c6a0eb0c3c34e86d30ce141ce19c867086570c34195507190d621e43a38860a0df0064008906d827201fa835cd430566353a834c42b20cf10e422f50658e42154446150638e76259a830c8490ff5417e363871e85a701a469842d185a20cfc169505d8c06416e04381ff04fd1e76412879ca0b3119424750578a12057282ac6a10212119425750538d361a0c81f50518d36414246bc8db11ce133446b4b5b8d362d6a0a3c69f048616042d6413f828e0cd409f4b3f96862cdc3998b3ea0a30dac827c6850d7d41365fb8c430e96311a825cbfb18aa1cbc62b504986d209a240fc4a108191d9e3b3881ea08f0d9c360440f87e2103a822c69b06d61b02249c9e7137a1cec4b5448d891a196c24950438cae199c24550418e2618f421f855284d708fc2d8426584ca0ccc135503f86d61afa082c107020a1554220802c94b340fc52c8a5d097229825b2c36d0d812d6e1b686be96a72d4c5b28b6d09722d6a5a9cb5316be12ec5aa4b53898213345a9503f94a6296c25d8a5494a713042668a52a07b09142bc85aca0771a0c35c5039822215441eb84af0cce1c8280dc41b203540de0d0903580a2025a819c4670ce140c601a825300dd1f2e3b387caa05f00ac011844d205b17f422247bf90261efa815c50b0ce140a62fe86188f8b20ec3e25027809a0262812c05120470adc04c502181323ff67fe87c4a03f143c222501d889a18ea80dc04f00dd406615a8270a02f1a0435e501586ca0fba3f5c8390fd5404e19687d3202321243ef500f82320782806c7c310721dfa805c051013140261528618a00f1dfc802c8390f15400e3b9900190721ea27ffc7ab1ffb20ec3c647bd90621ef2074c4630935037e06f80e900593fee22d80a6842f085c111802c9ff30d940fa81449fef09142d94ff59fea31442e68b7a9feb16dc2dd8b7e9fe708fc2d64ff1821212ba2ccc5770b313fbe17582dd17a5) (ReplayFast.packedGroup 6 0x13c44f3896b130a0f2c19681051e1e15a47b043bf82520e7c07483bf07c7239c07482d312820494094819306a20c2404280830a5e26f44cd867f07460e5c1d5896b0926255448183b9041a0b9c18d87d50ed21f9c1f181d5118a041c1eec3d70379070e4eb873713cd04a609288e701d20b4c4a08351088212dc45183dd0386072429987df10ea035442d87d50ed21e8c0918129020601a443789ac8fbf049416983dd125a070a1eec0210022121407e41c381d2228c042808307ba26f40ec81cf03b621d4462896b020e0f240de41bf837e0d040e143dd81d2228c737808501023b1c0b68dc2824b03a4042808110be04940ce88a306e226f41ee87a58f4a05e43b6c16f1b490f7604280810ade20b21b8c08501021fdc3ef412587ba03a4169894111ce41a40118011024a261483783710eda03b41d58875120608ac034820d065a34ea3b6c8e701d20b4c42f83dd06e2008400888a301ea139c09787fb135a26f44a0844108720214041802300220e84481822b041a11ec2a989e7037e14f446281cf1e1911ee34e908c86e3278c4de874313ad049606883dd11ce03a4169894106a20c248348087010a008c0108011096e13c427189bd10ea03d44d6869902061fec1d1839f0712278c481822b12aa19f4106831d0faa1da43d18123024a15bc7ae8f4306e23b3a1eec85f11ce03a4169894106a20084008899b08f61db44f183dd01fa0e8c3fd43dd810a02040ce88a301b60f743ef476d9282266c33f8309010a02040108011096e24bc0ce80d101f613ac18e89bd135a1f6c28c84630eda1fe423c447b81d20b4c4a0885f11ce0d448348985065a11ea497c99b1282008400888a301fa036c29287de88f725044cd867f061224bc068831d0fb61db43fc847a92631e0441d87b488f712dc794847b0ade26f2497c0850102067445180db2102399242fc85f125b03a40fa87fa90bf03a447382d3096e217c45181f30ff521be271898490bf21d40e4894106a2035442d87d50ed21e8c0918103020226b446281ef09260c561eb831490b70d441848319063a083433e890313c60e843fd482d82e6059c6d947df810a02043ef47fba10a275a3fbd08121051f7e8408e628f4b02140408dc91ce605b476447719dea38640b48f3a8aeb110429943dd8a3626f21dfc96b06e7278c3a289d6865b17644eb42d381d20b4c4eb4315810a020c088907685a726f43a19085073a278a074d06901d2083c49b869b05a61aec1b3885f12590b4e34089430e8624f2126c69b0d06245c19986ba841f1a6c34383610d7503a60118315002241a434d80e90d761a0c11886850d02239c196820f133e1d0c4cc420fa0d2239c169869b01d21aec33986830d021a140118315002208c4196824d0cae083c4e787431391083e2208531092a1a6c25b820f077e0dcc27a89870e5a262c1e5908a86e7083c1a883150042004407d837310f21d0c439437386121a6408180d9063e3a043e985610ee21e92196c011062a00844c789b5041e0efc4bc84f501f621ac06c8e7c849b00441a8831506121a6401084b7065a0dcc4c789b5041e0c6c3ea87690f460efc4bc84f501f641c408180d91d06048c09283dd04990dce1968351096e1d1c49789cf041e0dcc83884f5130e0efe2e98f5086e70c2408180d903ba0c7c4a28122865b1104298895b12be258c4b7820f0a323d32074c8e706a20c541698699092a1a6c8348441087202140418021002212dc1978331066a0d9c358836d20ce13bc07d832d06e6256c4af88610cfe03640818575128e0efc4b987df0d8e1c8429d855501d206f43fd81c90ee21e8409147df92b619fc4af8441010e0214298896f0a323adc7318e8d06e30dc412643bf8d32125422084390e0e14f41df8553049a3af22bac087010a0e0c36686d312de1cb44b94373892a0094010844108e2004418a80fb066a0cc4197869912fe040c3ef898f08c619fc06c83730cca15d44a786cd20ea270439789c48aeb19fc1a883090d32021404183b9049a0c747148e650fa61dc43fd80e90a76069c0e388bc86e70d441848087010a0e0c338894f0aea0ee4126831d1d1e39943e983730ee220b432947df86a21d3c4cc810312711e963fd80e8865b0b4c24a802520ce13bc1b6836711ce0d4434d90690872006425b893108261fdc4bf833306620cbc1a883090d32021c04281030f4a263c42d886f125e1cec09389a30f421b1c3b883830fbe252c1dc832c8f4b040c184867f01b21e9409247f78d32256c4af886108c619fc06c8103024a1e843d187710ed21fec3fb80e90ac211e2498d06709de0db4358836711ce0d4418a830905a641a40118011096e24c4118893512b621844b1867f01b2040c1078125063e251645887a2926b0084008831501f625fc0818934927319fc06c9092926b24d44c789b9136a03642e6820f1d0524d61a8830903ba1d3c093899913921e8c33f80d9041e1da43ea831e9263008c00885790b2608ac30a908713b641e44b349178af216ba45cc7e7116321043ea48718da61c82437c3350662021404181c903a206f445c485b847208dc4ca89150b6218cc4cc8739134509361a8830904a60934809831e90ab1dc43ef832c85a741a434d82d30d760d9c42a84e910e12156834869b05a61aec42a836d06ce239c00c801100fe245c34d86bb06c2)) (q (ReplayFast.packedGroup 6 0xc543ea83cb113e07247cd83ef0e7e15c41b38949118909be0928375062a1f541e587dd0392008c008808710d6253c45e89430396225c45d871310b609ba45dc081010602fc3ee894f0796008c008808705a222ec137c3ef073e0e6c1b1822b11f609bc49b88db041a3cf245dc08701060b4448d84390eaa117c4dc89bd085e01f446d88638bae3dac72182b91f690dd6092889f0db607240428087010622ec1eb81bd068a0b341ba886b134a246c431895f110621243aa88c9099226f2431c0870106049445d83d7039202140de8345059a0dd448d89a510d625140df869d113e1b6c04080bf10c2232438989411f35218626384c9097a25e44de8953131d0dd60438083024a22ec1eb81c9010a06f41a282cd128a06fc34e889f0db602041ba885910d221843a38f9b017e1c4c46484c1097e12e443a886310ca254e217904e90c3021c04183d7010a06f41a282cd10b2218444188490eaa251e46484c110e90dd645d8125113e1b6c0e481dd03b20dd444188c90ae2136c2618f9b135a1d544ae48c9810e020c4ab4883810a020c0df87131f362124843896686eb021c04183d7010a06f41a282cd0886220c1ba890c9177110421c85550faa250c45e885103b2251c43d48ad8bae22b2092c89f039211040428439010604942a981bf128622ec45e88511192130c29e8fa4824b04944a9889f0db6072422080810872020c35089550ab202fc22f8759085e108c1b386bf0cb612b24abcf671c7a0ae47d44955810a020c1e481110379049636d875d1f36421c09248eb8842117a44fc1c912991f563ea895f113e21aa3eac7d511d621823eac1dd0fa9254e0e4844108723e6c4248559128622f439688c8929b020421c80831297117c21680be929302140418e3d03423b6242dc08701060f1c42d49478db6110c1bac39f0c350c2e1858374928b0214041892d866a0cc40de4849810a020c49647e58fca211e4248846917322e41f24943810a020c4a18edb034239024a1c0850106068c0d28e2a92830f6484389b8927b0b4c4b549398d360dac35d4935834e0532497c34107dd09be48d826f11f5049609289b890bf0f1c42f492d87920fbc19a81bc920f0d140de49038fde20c43c74837812e001c0a647d7906e1f5a3f0c8490fc123ae0ea8850913f07440ee88bc90df27040ee8878905b08f4166833104c51f7e1e982cc8dc705c472f42fb878e0bea23dc68b09210f9e7378d9502d2397a1b8c1691ccd070e2c48670820b0e2418e40e9820a070c21c80e9020a04a41b5869b0d021aec2f380250886008c4218583010e020c371863b07aa08f417e82cc820b03a41b183a3020a1a2442183e713ae227c1b887de87cf03a41b181050d12210c1d1886f06e21f7c4164371873a0e8c1b184430872021c041802500420064008869d0d8e0f2c390905f05f618ec11f85e3122e207c250842708f609a407a870507ce0dc217dc23d05f60b32437c8970e92228a421c69b0bda1aea082c0e920d20e84008839d004608cc1b18105060a098a41ac69b211d04162218439067e0d1c11e823f0c76417c3ef908f020920b64f3873713791fde1b4807902791f9e21682688f4b11f4338476b87920fba1dfc69306aa0efa3b4c021002204d407a46e38d8e1c7c83986c7088210e445987f70e3d124e1ea863a8253124c4dc812913ad124e84284930e92257a249c74b0e9a26e20f6c76b0925070e092909512bd04960f6906313bd04160e189bc81d303a43b4812501d21b8c3a48105096e238c1d0839d11fe0f8c416412581d21b8c3a687330e920414092896711c6277c43784eb08f51b8e082812501d2236c37187e7096e11ec275897907420e742ed88fb07c624da371c6e301d11dae3b58834820b041407443718f4a0dc23eec3d110851dbe3b787dc863b0c2418e48b38d3a1b1c38e47a581a2021404087a5010a020445948e782de3b1a459c17302ce05d46d9486f8bae176c4c047c190561f0242fc08701060bfc42dc3ef06660b32421c087010a19fe18786d30705049607481250cfe041447d83a10dc519fe07481050cfe03a43a48125074223fa41ac9730e9a2712092c0e9024a1da23fdc83710691fde1eb849d0aa904960748125020b041439e87491381049625b80e9024a0a1c011801107460e7411587f70022008407a882d07c61fec2eb889e905b24dc3a4893c8ff708341f185d70ff6035443947fb810a02047408e5b02e2363a3fbc0e911b61d2447147df8fbe1f9e4e2873113711f7e3a4873313bd1f560e988b2824b03a425b81248ed71ccc39a895e8ed31b8c33fc67f01d1049638281248dc7257c3a589b88cff1d24094c74d12cd0496220853505a60e7c094867f0736049233fc8db0e7e23aa092c67f024a0f8a33fc9370e7e250a1f1c3590d260c2433c820d077f1aac18d8389916220ca169c2d313821d044af42d38e7e1d344b7412991f61cfc48341258bae04164ed873f137103a647380e905a625041848351024a145c0948193020a26f41df852f13c619f43a3896b073e0e244818955041a1b1418d87d70ed6210c37143bf937a21d44a0844100460084008899b01f614c406c83a3075625ac481822b03ba0834735432d890a14c2082c12507c603a4169894113c6239c094819320d211040118011077e240c115820d137a14c4396874709ce) (ReplayFast.packedGroup 6 0x1641f88d009063116c41843bf8cf20efa41dc457208120e622d89949063021c4ab482b810e1662412c45712911bde22b86f6903f115c4a642398d2e08e240bc16d20fd1c2e228881e8d33136c52944998d32126224dc69909351aa634986a88d4f1a4c35346ab8d261aaa34ac6950e151c3634a870c86330c2418c431b86120c6a18fc309063d1fa622d89728fc7115c46447a78fd21e9a3d8c7e30f611e7e3f1879e8f2b1f8c3ca400d907600323ddc83b0f751fe640b87f8903720ac40d46539082194a410c841107d200641288008ecb20c43b247ef90621fba405c83910411d8e41c880a801b1d8c00647658eca0032747c085010606fa429c69b10a521a623688689d071a7482f484386d6210a126c5df0499245e34f89169d03021482b4e738d3a40e25b2c69b16c939ae34d903a9ccb1a6c8234e5b8d3640fa721c69f207909ae34f826a82bf02140af415b810a056a0b0c08502c1058e04281628507021c141427d810e09f2209c3f10825102e1f8840a9c83020c7fd40a78106029a38ec69d0e390e0e18783828e4b1a74392471f8d3a1c7a140c08705010a16043828484ff021c13f415d810a0572238c3f308e1024e04080928d7f1a6c35f46bb8d361aea35cc69b0d711c8e34e8722819f0c4c06746bd8d361af22d7c69f0b5d38f634f8ff68b671a7c2d945ab8d3e16aa715c69f1fe516b634f85ac8b631a7c2d8441187e21042206c3f10819160e1fa858284130c44104494f8d423fc2256c6a1095912d635084b4895f1a8425744b38d4212ca336c087129d198e331866c81d31c9c07444e789ce4152714c29b20b936962f69052902320944084d3b869604cc19280f49a17114c2224d038e12315a4efc50713bd340602081ff0059209e21a85329027204c4134c5f8e1218aa02ac05500ae0d2a45dc08711752e1622b85030aa927ae019811d00d91df63f1877c9107013c44149b1823e15b40f34235809e26c2116c235002a08b24f3c4670a29278e0d8834a93bf1414338497d8d6614023d5c83b0f5525ce163897c8f6f25cc3db49db804e03ea4a7c60b129d273e2fd85f90af216ca4e4c4810ce1271612a807093731dd43c0c83b0f0126d610f826493670fcc22249b1823e106403649ad806220ba456c085115926ae4b089750e6625b24d4c5030a652696368872093472e145b7873317112666161834a932b1c54165863c9327047c03648f3919a23e417088f289631a8423284e30961262e35084b0930f19c44ad83f508892616040829903fe0a0a4bbc00f12ed2606232867092ff1214299482f84aa406a329c82f0ca525f6304863c92f300741174977803a08aa4abc2c70c12255a4b9c8250ef125be12a896b823e01c24b1c567023e07823ccc0dd0eea1dde41d879880e720c43bb807180e60004038479b90621e6a4afc2070059077e0ef87a98f5220e43d9495d8a0614d23dcc7e30f71256e30386050ce1255e142801d014d25560c7853292a700a4222494f840e0a124a6c71b0ab12526389863c928f020402282990125250e222894187ea19c249ec609088924de14c905a8f8707fc115437386e61f0a493c04503fe0a6411547898fc61e22486c8250f6d23ee3e188390f99201641d880491b71acc3af48c98a061bda463c085018e415a45dc609050922b6063850f02b91576350869d0ab9227e350869d0aa519b619d866d0b59220e018806e8f5f20943d746f78e261562375c6eb0dee19c243cc6b709fd21c6189831100591f4640987d08b33180c2224239847216622adc3690289155e2ad84350aad21be21b843f0aa921a608684ae90c71a741e888708e431a743904861882a117a42dc09710a301b43c5c78b06e720e43b942d3927a0b4c1b94849866a0cc40e343158f0609be03781ed90621dda092c0850392020c0f68125062a06fc4a188bd04de21440ec83a310f50c560408083017e10e44a6886108be108c424869d07961d4c18a905e9093110421c855912aa154a18ac443088210e434e83cb0e260fbc424885b066a0ccc2aa863b096219ac2d74125839221a418a894d10c607b41ec81250392110421c8949118e2554441855290d30494043808305a2249c0e48315129a2322431c1250392021404181bf10c50c5609289c1039207b4137887903a6130c4638955136107b6092831503da25bc4e089eb0e761d747cd41ed8392253418a81c9113e25140f68f9b0ebe0c540e4889f128a11040428083037e10e42a986a10d021afc430c0810872020c05f86c1885e117a0f6c72703da03a41bac69b202d0c561ba87d50d820dd434e8125039202140408087010606fc4a28315129a1c4c05f82d110de1d44434886112be243446d896a90d3021c04182d110d621a44a3885890c3021c04182d103ba246c4d28861119121be437896e8d831a740e480810872020c7cd889f128a04a422f894d017e10bc360489f86ea1f52431c943118d214e1b69016824b04941bac1c904df020421c8083017e01ec22f41258392020421c80870106227c0928375062a1f5413788bb0eaa22b4168845f017e10bc03e88fb03a6216443a887310c6214a47dc08701060b4442888c5115e236e26d88c8915b04941ba83150faa22ec3aa826f113e0724040843901061c4c4a1845f1186214446280bf085e01f426d88ad1f4d22ee137812506ea))) (q (q (ReplayFast.packedGroup 6 0x3062525ca5d1822292c26d8c1294bb467c61c8a5b09ae297261cc4dd09b230e28cfc4bf098a131c530519d86860f4c89b409d80a202725a4c52b22f21a140f787608b97172c5a4512b8cf244aa56ec67d063a1b943b78844907b171456e47e18fc220f2610c5d70b8230825bdc5bf0baa17645bd519b887e10d48ccc69f0d3a18da8cbc04d00dd465621f809323270054141519180c2103a8c7c04701e9463621d8441067a0194438518b887e10d43aa8636a313179427786bea30f030c8c1518585e644fc8055183a16246067ff8934a26f22ec336831113bd296652c8699097b44dc26184bd185d44de61584cf18711a6626a8699099230a260ec5e1122d174e02380f901ee0c3489b45cf882a45fa2e5c5cf0ba617642e58b768ba7173c5bf85d3189d173e2ea85db0b9e2dd260dc05500fd2d265a48c1d183617446124c1d8b9a175c60e4b49969a2d3c2e48b48a2ff113422f517d833e15528bdc05f0e1545e61f581f6a2ef01441ff493d810e24f2887c2b7221d056621f8159050945d638485468f131e244145173892e45c602883fca0c3180c1414137826e206619180f48f4f058401382828f47013c1fe47a18232059c06180dd0f2e4014883464d801e006c284818902c2024c1ca85348ae7031c1bd816089371c8c38e83310cae1af2093c1270ae61e9c40c412382060d4c09187a10f464184458849b0c9a0c728b7c50f02bd1b2636486cb088945b6007801d046510a621480590ec91aae33c86aa8cc31954330848ea2d717f430d51698d8e1c823f9c5030ecf115c22245dd8b2e17743b387f2a2cf0f5c392516588e242aa8b1c6db0c35458621b915f90de154c1eb871ea2bb17f430b47c18f821f6288fd11f1329456e2819144a2b310fc30c40c181823a028abc043032e024a85ec0332179455623e84832159454e0c08994a2a314240b0504788ae411a81ed03d0ee542ae30f86190d9242aa8a7c6f90a6a453621f8616801b07ec006514b8df214c28a4c7750ee61eec3f582150b6e0ffa8a3c1fb0429451622c8554a28742bc338514185e2026c89fd0050f9944f60d2809aa277143c0e2513985ca2daa456c1b51159426e304909aa26f03141a54ff388323fca89ac5790ce144ce286860d088944c61a281c4a25f1e548655103823e440a896c2b7013544ae1aa86a6a25302741588280a24f0ae480550e38342014406190e2a24b15fc20951238a6a14cc34586c90ce144861f884250e151b4e06190ea87a31b4c1e8871ea23f0f3c0b0511da0423cf288dc19f12e544663b18544a22f208436e511590021fc23dbc7b703c1444e0d2856321ad4446027803308363b6c82990bca21f068404d910d8c52442e4098792a21300cc02690bd0ee640148675107834225ca882d0d30135440e02690d892870444259480f8a0614cc29a848308fa1bb48568942901305a40d18545101a203c3d587ef029a001c1fe479f8f3e2022880c2c905960d2a87fc481215926660ff829b045d0afe15f8998a1fb12f40f050fb837206ec1a550f988da262a87bc2e1163143d60c290f3818e05827f9c235009e125c7f950f18a0614c2877c0c9094e11c210ec21d005943b619881c0a1d7068c0a650e980b601741a549e38366278a873c1a1029a1ea40f050e58342438e81d814ca1c3007411850df827604bc1a550dd8572428486dcffd0135342e1f88d0aa1b306942b390d7a19643560f090d3921a1e42836c03f20d94346031834aa19f068404b50cd81860372865c1a5012d432624e8470a18f0ae404d50c58dfe122429b50c38bfa3fee0428ffaa183081c2c150bf823e01b6026806ca17b046403650bb847a0b3a85cc27f050608f4420c3cd05a91d96229884084270acc04c40d383f60a2410980d30ec942de15680450125342e2fe8d0a8f5b1e6c3d650b58df20dd2859c68706c21af215dc2bb04fd42c60d3809aa15f03d434880f687f7165c1fd50ad8c0242ae2ff86709a071a9468150a9818605b449a50a7840e164a852c6f90c35428e1ff82b10b2a18ea850c28d1e79427e24b83fc9e7b07ec79e509d93be19c43008444a1370b1c14250999fe2425e3c5806aa12b03242385093804e08ba848c3ff01ff240c80540f981fe004c07c508f850e1862842c5910b164212846c60f0889422e2888670a10f0b1c71449b38dfe1bb44ef89b30ce142164ef85350a661bb43d2508382da40e2804c5fd201142060d38096a0ff1be430b500d807207ec046900d2031413e15990670f1a1e043e2904f011941e63bf808ca0ef11ac2a584aea0e71b443925007a00e0232838c7610ebe1b1c392506f87a21b4c39241c38b1a070a834c5790b59419e159900aa0cb0ae48135063886e186282fc465095d41762c78618a0af07fc14150558a8a20443f850538fd61dca827c00504e1411e3898552a083030c0b7814ca07f042c087802ca07b401404b503b8f5e1e4404b50398186053280fc68d0921405e0fd8270a027167c2054ffb88ae407a7fbc4a108153fce3b987eb07f93fc602690229ec305ec4ca4f5d8d661d8279ec2b904e13c3e0fe802c9e1b1c4c3ae4d3b808e34ea0a8c0c302a13b6e2cb83fe9d9f0ffc529c62910261fca4cac0c702b925ce026809692af04ac099834a929b115402f80a69293007414248c9834e24d400380969083167c207483f810e) (ReplayFast.packedGroup 6 0x21a6350886890871a0c421526d886e186a935c3f1088949a608381c4a3a30f1c16a44a98ac245d2252c109094a12a48e8526782762062932c2ab0c311c2e1f8870a8927124c31b5133810e44ca931c5790bc638aa8dfc047237d231e0c288c6a4c314240c58536a4bf05f41bc81ab02b5497630183770501496e00387b50eee037292cc567092e151292bc58f045d495608d81e0a4a71124206525188a21112927c2a1012549364dc807081c30384016524b8c061862924c04d2195491e222894187e62502922c82708bd1b4e0b386d2a4870464866c1672199490634286b8a47f428c3b9523d80d608560048214a477180c13f5239849e013401a9237a46601ba8e3c1a50ac6471a91ac043012548ce3b99005042509de8c88276a46305cc881522f88ca12b286bc41b1db53c3e147808c8c7f069486b46398c7e10dc31c46a7818e056a33bc3f100c63c3a31ac6310c6a11121acc6770ba20d6435347e58fca1a52916c3cd0599095e11b8256a45719f418e52298df6185a913c75706ce0dd24a2c945020e0512912c1070379488e0c989c08d5319e435452218d021ae290fc3d50e4548761e683829fc7111c7f150db82d6441279ed0db1e79486e1ea916893831bf429a432b888e3f0a110c35d0d1e0884195476588421d92343c687138148660e48e8f0fa927061b086be914f229c4e08525131d485e37d861a9eff111c7bf521582d2068443d52138e0a186a827c28b209d267e0b78db0914f229c28d8521133d229e4478519114d48461f883f31841483e3a88374a41b121427c520b848a0b52904d025240f01444818edaa38f471c2a252058f2a205249ac1a7126a3ffc04e513f813644fc1795203833642da900c189012547fe0fd9018a3fb1c0c33851fb89ca41628fcc50323ef112c2ac51f38a12062c8f951ef823a47ba8fac37b06f20b3a51fc56f07c228fa2b9c1830ae547ce1bd815ea3e3047c8f7c41d00e147b67f882b723d744fc17851e98e12473a4adc67112b60fd43f951e7a1a625ca8f2c2b305e1478e21e8640a2f70fc48bd500f82ea403a8f0c3d9076d294e2cb82b514a5477e1b1823d04d10da61b48260a3bb067c24a8544a073059c81c51db832a024a8ecc20900593fde2288ff6a39f473c04c51d78942404a8eac01302c10e061c0827ca3a7014476d51d1a15e122c07b4979801e25e28e7c793102618aa8e6c01d028e103a529ca5307fd472e224842300b2103a8e4c5790b55471e40a8795012d471686585690e1206948e1c7911022151a8e0c04f0836406c8298edaa20b068488281e28353032c0d4815ca37f0c9c11548ad830622b28dec18d07d60eda12cc25903fa08aa8ddc2ab0c0646aa8dcc5910b1619c28dbc44908610f0e1e1870ca36b069442851b386f60a024a9c0850a260dfc4a951b18e0a064c30e85350b22162c4ef50578536415a8d7c58f055a40a2851c051200a1fac8518098a25f45cc028912f0fe946b620c804f092e41541fe414d82d605328bec7eb200a01448b88097092a45f28d5c1ff06f60a0a1ffc04f07fd46a61f0857103cd469e2c7861ea34b033423851a38df6187a8d0c5032295467e281882a8d530d5435450d180c243428ced19d17f61cdc601519d8e661d245ff5189836a058a8bcc44d20f544de0f5855497b32adc5ec8ab8a1c301ec0f8813ea10707d481ec07b027d404e28184510aa52f662668abc9563009c00a80fa93b7011c4ed823294732ac451c80d701aa2f6251cca3913e528fe08c81e6947328e406d8a3e9a03017c22a840c9873114c8094c218212262a60cc34106620512609c04f213d254e4a981608713003c870431f87120c7a558c9f31562036455b4c11834e25ca5a7c44908bd03c60cc80f881c703c4071802c969712dc2578a5892bf30845a785bd16952326152916a90a3013481e806e90730fac3b042c188323ef2098c04d10a20262079c0f3026207d40e3c6fd0ec104c607985050a0610ec22084350d360db446481c712be063c098813502561afc4a78c110a7203c4071802d058220e40328421202520e621f82c7107244dc187834a858310fc21a85a1058218ea608c43f086a1d4431b85e522fd0b1616082c506952d2637e853892bf257c07984f522fd297614d859292bf232428281930dfa123c29c48c981e61bd434281f10a7103ce0c980f2917710ec2208d009093400480288c88f5f16244ef4691a162460c3c6800307671e04046410b806e042a13dc04d00a233ca13cc10d005909de257840a838f0c4410389de81e702bc079410f8b4a104a085d08302da1ebc3c2808c81e745e4284850308761104079827902160f3c13d903f038d042e13c80f322f2042c37a8b490a71042e2848503087611048ce81c70692043c085913704ee00b213cc0f322f21424281843b08820fac37e83b7076614e41868691079e071c1a4810f0216257c4ef40f38a0614248bc8849002a22ec0e3827907d61bf41db853901e61a44195822914b909e613c91790a06142400a88bb038e21241f586fd0a7229761a4833d087e45fc3b08685231243044ef4a51886245fa13cd1790a06142400a88bb038e0d2419e8849087e10d41138a4d13be15e431d827907d61bf41d8853901e60caa526c6f514971a3429c48bb87a60f3c45d44c394ba292c2618a4d09822942261c4c90986)) (q (ReplayFast.packedGroup 6 0x4b0e063837f25851c5e3b0875d0d6a1c5c1a553a583322a5a9d1c111095d44662b19118a6cb15fc2d6511983c244643d9449f82ea37e2066c49f01991ebe2c687aea2bf05a47724f6184b63d82066c0cd26c9127621b849d22bd451628781b52289432606690c8a7431be494e91550c2d071e1f481c6a73f1be430f50d7809e435a9bec1a326fa1b4a9cec459233d4e6e24b8c130e12150e3f888110a854e5e01a9396a733031c961539784a647029cac47513ed4e4e2238cc8a7231eac81c538fa15a4d5a9c6c2a526851ec63d886d2a71716148a353898e1215942a4c4970a9130d62b38c34a70f204492c4c35892e30d28eac6a5187d1ec68ea87b110294e1680b87cb0f0e02329c1c039006e39f29c0c58520c54dfe32f8592a5070fd421e9282a6fb1eac4068546a48f1bb437f8613248d4a860cc92a09a1b34341d7537b890a452a9bcc5930d1e1a3455853778e0a4c6a8fec6fd26351bc637891fca6eb140c44f537386ca05029b8c18d064e0eb260fc95f184a307c2e28b4ca62706343829312a6df1a34245936d8cd6164a9b5c04d217906a60c781a8a6d344ec0b05367874a03ea9b2c47d08e14d8e281932087030af41c040f1826a03c29b0c4852629494e02c842324a54d7e1a2833302814d1637d9344a667180c94f526b860e0b5e19982d6a3e708b48499159266546de0cf91f2884f0164213807f1272140269dd1b724d610c21abc44b1a750b5e19882d682030d5c0269027012e08dc080535d804e005455881f101f94d6e153861f0e0242aa9acc50312a940462159274878310fc29b410182020f048085245885612149225143840e041c8a15165a2b245920a6c1a102993d862c78f60a6af1c1430e53558562092c183534f8c0603e41c88283004e4d3a9a9c1a722e94d465b58b710e722cda9a7c01501ed4d361e5863ca6970f3c0e25349830626529a3c69f0d3617e29a2c3e91eb94d0e186831104554d060cf90348c4b402c3129176a4ef112493b533985264ce299fc253228d4cf608f885aa67705940b053398ae610fc8d94c718fd61e8a61cc59f1872464431b8493095e199c3904c6f98e231bc1a55337a1a212ac209485b809a216a99ac69d0c714b7e19392dea6670e440b05331804e005407e510ba216317a997c30d061e0eb296fd2df237d34ee281917c864b0c9486841a98a1206a469d4f61854649e269dc18f008e02142848f61018e34ea996c40314b14cae34d869d0ebd4ca6868870aa64f1a142798b5aa64b4a4c0b153238f1e1fbc8b95321894211442aa531f8a621e9624187a4a63b017c206531b8a12062c29a52b3864e4aca960c567258143f625c90fca633066429c531786f6398a98ac19916914c4e2428538a623063c29c530f826a063c29c81f7261b0e7407c530b874207da984c2552381278e4f1894ca60f0f840f353058ad20f840f25303858e390256cc5d115b14c0612285b0a5ff14240b152fd82d243aa97dc13901e14be609c84850a014bde0c98538a5eb04740b780dca5e7032424552f18c6617d2977c32501f14bb6350869d0aad4bae3a98e82a5d31a6c27f52e78d3613ea972c195216d4b8e1b2813c83bf068c0ef86d2a5c31a3424552df804e463a96ec46513154b561e5872292b711fc96a40f1890a03c237ac6e90dea256a96dc49d0ce14b668608670a5af16a420952d5819243228edc043053a476a969c2010b0543ce37a8530903b18cc2094653830243ca11cc653103a08e2320c45b0d3a1a7c16386090c814b461a08345059d4b3e389875ea59b0ccc16752cb8b2e202a964c03f025a031407b52c7867e0702962c36f04e94b0e0c18160a583125c8ea52bf85ce0b74591429783fe0a5a95ec02d018a0afa14bc297237d03c619380f0a5770b2c4a652ab88aa4aaa95cc7cb0f7e451c17190168c570ad4315523d8f7e07b491e52b787c215a40f152b58a06066c29951d5834615128cac29d06f6061c8ca91d501254ace0638183231d4ac60c4850902bd4a262879288a55f448c222480b856a18a217bc3e105ed1f36314880b0f9943d676485330e071c0c4ef4ec98a6a14e424189de9cc7142487a4e5980a6017c2184817902e39640b981791d91396640b8e591cc50876114821ca127004c84952ad887e186a955c69f0d424aa602f8412a54f1394952c46509154a8e15384a38e0a187a0dcc603052a186208ac05b0372128c062812f02294a863829291253d3cee79d81791ced4a7e1539212a53b185c21f8530a5370c3418783b4a5330c4c1878160a52f1a342475295818e060c023832701f94a4e289908aa52310fc29a528f887e187269dc1ab0cee34ea946c49f0ce14a2e00b802b04550c86190822ca513031c0b152878cae19942c952858df645a2941c6190b261a2430d52818c060a0c93790a6a4ff1c140c9895ca4fb165c321870918a549ee0838140a4f30c9c11644a5821a129293bc41f08bd439e22488eaa1cb05ac872500d82d6439a79ec2b91e792dee145900c914f059445342c1883a0b023d0c0330f41257e5bd895e8d33045c34c4137807e04da8c6c33b23194176152905c877f0c241df525d853e497212cc04104b149d6225845ea3570a5c8d5410f88a6043a355c3550d55432628590c8a4e705bc0a842398b7608e2938c45903760f54053526f8c06415a860c60b2181) (q (ReplayFast.packedGroup 6 0x5156220843b0059457e2848505019d372e8af8f248ee31dc4774816b02e2372a6e7ccef1be6094c6e74da3a8aa05c40b78da2a8ab38740b68eba933f36644cf8e0ca8a7111c6fd488b9116223401651e38866478aa28c5eb0d0d04f603d813c8a4b2d542928b6ea89f0f240e052d780c6114c96b544d8e7e2b8a627c73d189d3fe603d8ff8a893223c2668896827b07d409e53df887614ca9b4d4491f9d3fd634d869d0eb131469ef8c4f0e861cac56b4c4f95ce1d2456a4c1f854a2b7e2c7906308bd2a56219907a92bf313c60f895f0b86176c5bc483d95be20f454a85bd152d20f62eb883c95bf2a6457085c115bd313e60f895f18a2171c5bf4c4d8e522dc25bbd36902b517462e88ff5189e2ddc626544b8a4a14844c85449888e37f2077c4031315038607780e0a5eb00cc23a92f4a88f1acc2fc5445a2fa1dca9d3c1a110924e9aa21d0010f66495292dc1a521b2496c92a422f855a08baa20d171282e125421f9046a87f12149ac543d8a121602848c051212150ee35c8e6b0d02185aa1cc1a5225950de2be802ca86b15e42c9540583ce1ed4402c8050a51445e367871c84b30c9c12c502d847a0b521eec08308b640b2030c50309421c2c990901300c20f726bbc6792256445c41942818c060a026a9c03500d534de6a98f47280a34da6a9cd531f5a093c6bb4d5384a2094c6a954338cd6199428a533f806a4cfaa18c56f0ae215a47f04c4b8cd619642454b778b822dda2c0c3f10b012dce0d281a11df517465b985d116ea16e45bc45d18ba217146254b738bae16f42e48b728b031124222440990d200b4204811309650826121858104111b760ca86dca85f0cfc1988260a02f0acc1098289202d50b60d3885094a71914529534b8c7a18dc12285ae8197231c731818501964d2aa15c0311fe542a68548fff182150a60a181f6a84f11d452a5207a40e40daa12c1a524a948d624190f09c83046c86647e1804e058a372c2cb1c811b76157923486171b1436e87e106151b86370864b0dc9312639c8c48a80f113c22f48f18cf2041489548cf91e2501c46782df11c5501e17482db123d23c647f88cb05c623c2825d30f2096501c5ff406d823201b2a11c24f280b09547a8530f8e0e501234cc485261d12f634c84bca3ff0a248ff42018b16080288fc0c7223d033628880cca1df142c87752a78d0a4a9a87cc2a5234d043608690f8a3630aac8d85123887e448aa10c6cf0889507e5e3921f18855076061816f2305304e20c8c12a837105c904541982324ffa95cc2892571505e028871308ae424631e8637056216548485415883e45eaa09c035049e01ba100c2010b4a160aa08c2ad0c314f3632293cca81f18dc24989a4a72310b422f533d886e185a17bc64905ed3a064dc899282a305441b7926e986710848bf4c2f84aa2142615c031267910369c8878c81970184065840d02223a0226ecc0d14ae13746194c298abe303e0d3857698133b5c7ca81a71c75301e1ea871e897f302425f8c0709ae30aa25fc4bf0982303a604cc2918121314617540d9bf211d46ca540b85a20f341415409a80e412c62dd40718b55016a04904b280e5012a04c7310e721cac6004c5b8e8a316aa03c74b0e6a1d0462c54058e521ccc5fa5403867a19bc2574b9b8e621ce45cd54019bea01446c051eba3d6026292ac56724a9444e0ba9112a7ff069442d53fd8832013c609905313d541060d390411ffe40d2080c06f020201b29fdc06326c94fe624293f78a12061429952c38a264b0a9fac2b705e54946287808507e249429f9cffd04e9491e0409157032e491a9f8c6850d7d4fbe0da8558a7db0abc9f5c6fb22d54fa628193e78e0a066429a481d8a9620729f2c54f0c79491e9238534a7c700c404652bd830e42da82ac2430b0216ba34bc08303fe4af22bbc49720aa45c211cc6970aee08e29f0c66f0cba122a9efcae515c21ccc5684c47a7be4f845f98739188d4f8639b874f18054f7e3a587490e622fda119c047064e08ca2c1c5ff0b053cee1a2833302853ade75b8f3b1b953ade9ef8e1902e63ada9efc17502ee367a9eec04d03424394001885a92c7068c4b153078ade4c1a9edc6850d794f6630185fd1eed4f5e02f8455081d4f560c78135090a03e280bcffd202d4ebe1279236811f0cec19793af011e163c13453d38cba19bc186831301ea03f409a848a811f0c4418682ad216e023c1195237809a48da9e8c70525ed4ebe188830d008a0ab411543b585560ed2656c2b9195905fe0bf93aea79f17f43f943b5861e0c34382819307694f3680c82b511f723ec17853cb849e220a9e3c311061e426a3ebc7d7109532269e382b5056e32221d7c2ab075d4f263928758a78f325c1598cb2a78b0a7c830c311061e41829e1c05127614f060c3913aa77b180c9de53bfa77e074c0e58ab8a77f29040e789f2a77b0c4418782a105054bfe187831325fd4ee60a280f4a53306649dc513b86720cf4187831302b644ec94c5289833e4a2227ec5df09f94eee188830f052a41829dcc70525354ede0c593aea76b01d403b8870a7670abc04953b1818643929d7c50925314eb60cd8705055e4a6a1afc0f706be03f29d5c2a704b6163c8d383a904594c7685586ff0c3d476602f845507e2020c98e840f10d2168c8ec53a985461c148d347b78f6e01c29d3c7b303c1) (ReplayFast.packedGroup 6 0x443908e83279e337a3b3d4af0d8e1a7411480170022162c2c7860f0c2a1a248dc946d0ece52d421a946b0a22119c37d89a50cf6277c2498863067e0cc41ea8c1d106a0eb40228047033a088c30a8307296d52e602080450b1e38046fe8cf1011e37a2a5bc1f1083e2964020858f1f96356c7e38f91011f192404754b5889a1112a57d4af296a115c22f54b58c1e005c00886c70d3a1bec741833928da46e2a59c751106a0cc474154afa2fe1d9e37d88b2811f1bbc30786150446095458e82290b16163c344808f295e0e8c59e82dd295a2c941ea8766a95f005c00894af167a1b7c5bf94b117060f2c3b3c76722d152c63998b6a8ecf005c008869d0e3e36343b354af963a0f6416e83ad164a0f34a56871f0c6a45a42859074a95b0f645c1873b26a1023e03382d9011e31e419d806705b20cbc1349061195e333c1458255163a192437d8cd6962f2d3458b82eb166151ae35086cb28d517e603c85f8a86f0fd4a1b54ab88b60b1c06d548d80f2156a370c7430dc14fbea048ca4925324a43a089248ffb143c22c93ee8f83119c245467d8d1a416212bc67d041a0c6c3e082568edf1dbc3fe46e18a321b8212bc2db04ad21560818854a1a343442094c2f806630ba874c021002203d280ace6902da36ea4cfc99f10bb05b4a4640dba1d2029a06bc0db01ae21721f3c3e702da40546e154a98156366a80ac1671b591aae0fa9014820b19e426d80d5020a1aaa60bc637048a18f260acc17168e170460a54a7a0aa16bc1fa802ca5b717f431b44f98a0213e435792da930f12042448986a94b1644856847d2295528e22584491f75528614782891bb9527e0598dc2a93b0acc15b8f76a5d31a84974549b8bfa116c8cc894113be0f729a7c47f269d46f637d8327055646f2a4cc2ab0c3d0f0638283c0a71f0aac9c743c1a42643141e05493864e4cc4a4153af864e0aac1db51b1987e31043a08bf0a1eb43d44e0514f87d63c3287ac7af229d05b60b9816d1d8e43d405c8d18a1eb05cc0b68ec72362524a764cec921ea11f437851b182da05cc7638179275e0ed4650816502da05cc763817923624ebe0bc93af292f180c14f9212a75f05b4765816d292e05b401b93af02e63b1c05e8ed6a75f4ebc76954978b9e3b4c65c8eeaa52310545a751b18e0a4a448d852af93be4abaa4ac6a10d3e102aa49c0af1c595246147946682f305b40bc8ee49ebb0fac37d8f5ca91f07b48f7548d9d5a05c4730548b866a0cc40e254898e0a0f029b3d36701ed521e37d829f22d5521628891b8a9070aac11948f186aa23c2a40d47b0c3551fe37386f3128151f621e861aa8f71bbc3808940a8f3093c01a945ea8ef1e2c7f85475867e0cc41345473a0b60bf414b53a38ad24d4a2a6c54d274551c61e481c4a8df17f4a1d51218a06488a030c0610c9a448297ac0c325e95186287815ca5530604a2b51ab8896111282bd18118213c5621b907a9c8751848cb460d831645421bec60d06fa415a574c0c9008e0664193848101f922ee1438f1520c2180c0438ae9051e3c1c82d858f24de16442c582b11e520dbc65391ab06fa3b1c8dc894128da3c9ca37843513be11bc2358f2528e238c48438f2b1c8622ec693803126124aa479048bb80a622eaa38c1712162069c3c687ab029d51be7938ec71e5216042228f21089e113471881bf1e56390c0d386450b2e2c3aa36c44b0a1611123fcc58d0ff2186aa35c46b23713c561458f1295d30a2c143946b15d2111c78a508f86f60a0c103908a95d3180c8474abf95d22af455f873315712ba6a368ae90e762b4aa36c7350e9a2b5aa35cf130c064d5a862c43f218a43faa34c42324e9519e322825523d9519615b87090c59518e03185a9081d51863c5809891f723ec8ff545f809a465c3c59022a8bb17f494f51fb8b0a4a8a422c04f247e01ba3fcc6ef0ce11a5e02386968fb71d448b446df86ce1aea33dc3cb134909e627792408227044c13c46518d0a47ea23cc67b063a1f6c3b787f9108a11e432886dea8b7445c459861aa8b30c9c07d54578086493aa26c4490846117a648c5651921502605e8cb4a737111c63c500d818640329ccc25323694df620f840e99bf31e4651c4471989324620c939a990b328c0d281a319224bfc6424ca39926337c0d092ff1945479e8f381e0a3130c3c189850f2311419627787609ffb1c249be4f69a61e50246024cb9a1423ff48324cad80624c22586c7090ad22c32645d1ff0f961e4c8124c89991232e46568c8a98df1ca43968bc898c70adc8f54ac5a8460cec19c832f067a31bc1288c62958715441eb81110e42199c25a4a8d8a9626922edc63b0e3d17562ea8a99158a176457045d58bb62a342ea8a968bb7176c2eb8ac2989f0fcc29a849095cf2b9c5698c4f15a12b9e7b48ae70e862b827b4c74928990f061e092129e8f0f1c17f83ee9e873d1c147828b1e853d1e7a3828d1ed1372e6e58df89b930f2c3904db387961d541f74ac995922b4428c8ae2893f2a6c6e1849f1b29366e40b876d1b66366c0b38dc89b1b1b448154d8b9b5a37e40b78d9496bb111c6f848e796ba239c7374b5d82d605d472f476d96ba1db46c64b5d82ea05ac6c54a9b95363a840b98f24953705dc0bc8e6e8a4b10cc22f4521953614942908519151d2a6e5ae8b6f0a362a6a845d3992586422a292c5251521))))) (q (q (q (ReplayFast.packedGroup 6 0x2df472887e512a6220475481991fa601b42df4881873e0eac77686f100da38044ce8f2d050e034401b819d011a1e0c3cd90f108e6433444088bf03ba22d24a9cb59054e3e6c3788b7d1ca21f94776806d1c02267479682871fb2068c0858ea903323f4c2b188be8fcb10ec01487e500da380437883f11f820fcc0da81b1096a22540c586ca912b22741fc88948de301b47008cd9133a3cb466b817702d205cc4a98fd31dda3aa44a086f1091249825bec3f11f8201b4700904f053e3de25b1c2a71f352d665968fdf00da380466c8cd7050e10f41f9843305560a7ca3d8f551ef2185c31d803903860ac49c2895380da38044ce8f2d087a10cc0b2816912a63bb2596c3f11f820a9c7cd8b591aca0aac14f8f551ef247fc3e58793015a2cb25acc06d1c020a9c7cd83f11f822d643c181ed27962d861558f5496b301b47008cd9133a3cb466b8287087a0fcc21993e3088e05940b48fd31dda1c144a98b578386185a312d0050fd61892098c031026123d62de85c111d108be11f85b2832b508c6be8255025f094469e406d816601b40558e5080db0fc47e08d65009e2674796806d0832106c7e58fdd025e3aa40ca8eed02ce030c3d0905721ca11cc7ec92b51fa506564ce8f2d025e3aa408c803307e23f04027819503123f4c88990111fb106561f88fc1009e10ec014815d016e067c7cd89730f1e07b4035824b049e08bc7aa412f933a025421d8017005206540c0911f22a6194c0499011038a04bc1c6c38d01e9065604a899d1e5a10ec77681a1032a25fc7e9816b10fa40440df406d9aca267479683f11f82013c0368ea9016e3e6c47a8eed206e1e3c0f6941325ca3d5247ac0b71f360fc47e0804f0876005c0c091530126067c4b9878f03da504c1568f5480db35944ce8f2d07e23f0421d8433006601b408c877310b606948be8fd89103074c0e88960845f00ac00b858f045d215e42b888101aa23d25a8c43d054e52025a2c4cf09aa2db24cec99d0d9610ec0c985350de30fd41f98cd719b21bc2596d0251ca1267605a8e00932326444ce898d87e60fc426d84c110ce30844c642bf857e036a497c335125d2cae88a84de96370cf41978142962f0664a4948b9810a142468547ff89be31c43ff47e18c060dec14f87e105051f960ae839302c51e9e1bd829f0f4d1dbe2c78dfc8ecf17f4226863c8dc7105493a4541854a186a24cc2d312c21112081c0f925e603d2047c6fb008a163c0478dfd011e1c142c783ba811f1264081870508ba4e4c04743e5888e3f32111c4471fa1023e38280170022183c222808f295e1502047c4990e0a01040478179888e3572047c0470e0a12643718179011e111c7e68ea11dca3e4c85480b11c9105e638280470446011400b80110c1e112c222850f02f21d9c65183e48ecf1a7c34d92ed107a07a40ce4499808a12643b38c7b07c91d9e0228c7b0c1e163c38284990dc61d9c0238045002e00446ca8dfb1bf21f94222876f0a8241f23f2c44d089247246ff927d1be91dbe020804519e2011c6ca860f0932005c00884450a8236b4a5c80c30162415c6c046e3808a1b8c70043e5802e004430783e48dc71c14365c4471fa517567e985bf888e38022a0c6cb290913ce6c5817982f21b8c7504499808a31e223bc44d08c3305c48b863687cb51b422586c92371040e38280450b1e040c9b443bb888e3f3a18dc44719e1040e3b3860f02060c6c1a7c44d0c6d0c6e2c78ba88207040ca3587050ece0104111858f24ee47246ae8fd11f72501c93a90d70b2e106c7248fcd0fea308c60a87950a8225ca081c047008a040c18bc4471b29040e022810324ea514a081c1030022183c00b80470d121c1423b849108ce1114a358223008a163ca0392771752113460a8563088e36046ff8df51b864824114c0bd1bd1040e008860f002e011c344870508ee1244233844508c21194a3587670452088c2c7820b0c2a2ea40814127970614f45b14103896e257c58d8b5709e61d5c18d864b020617642df8b2d16762df45b083170e9e0bac1dd853d0fca0f92081c34f0b8e314c5f08bf91876299c1a8873b0a7a040c03481dd024d0d3e5c18b7916c60fe429e94a2863722e45958b8316f22cf45978b63069e0fe429e831b0ede126223bc7670452088c2c7820b0c2a1a245d4895f162e2c6c5a8847716ae2d1428d85d496af2d5c61e85c716d52d5e2ec85bf16d12d465a885d90b7e2d5a5a8cc310b8e2d625a2c8b916562d145ac48b98bb216fc5968b3b16fa0d3c3a782eb11712d165958b2f01b228741b686fb10692cae2e38c5317c22cac5fc4b17982a2d1423b851b0baa2c5c5ee8ba1169a309c5f48b2b86a20b9c39d88b8962f2c5c2e08b9f17b6308c5f382e906a2302a58bcb2b16622c5c5a8834f18171d3c45cc3bb11720c6a5a2cc0b168a170460647578eae1b7a2eac6fb07461b7c2ea546b8e0a011c2c7860f0d121234a35869b0d7e50ec19a832f0dce46e400b80110026117ca368435089212cc238546b8446163ca3554b7888e37daa56c50d237151ae4af8ba988be112422691c8974f113460b4ba5a8d652b45d3873117492c6e5d48b1d0b7e2c6a5d4c5d90b8e2ea2a5acf99293a393a27bc69b09ed52b639b8749176151ae5d58baf0e662e8a59fd4ad167d1d9ea358766a95f011466f546b8df60ce43638045002e) (ReplayFast.packedGroup 6 0x1abe2238de88bf332d4632824f195108c601580170b1e08c22f6c06d0d6217b435785f90be2149236cc0ad059917e646e874f11c917b62fc806d12d217b44ba873712c117b62fc86d911aa25a42f686b100da0f548b486f112da0dac3f2d01106e91b6643e86d88bdb17e403685ed11aa1f94036884b0bf217b446a87e70d36234434088e50e720b944778cb5116d1f9e46a88e50e9623a23f2c8ed0e8a23922f6c88d0bd91abe2fc806d0fca01b435788bf13b117b62fc86b100da1f9c48788850bda22aa442c06d110a24ac34e843d086651ec19c8e83124218ec3a585e71249221639c89208fcf17e4358884b00da10f4219887d0fce221434d947b0c7a32d465782b519a51f9e425801f08661a743f3947b014e32d465782b319191f9e21e8433112a1f9c31d489587ae3a0a43ec5f90d6201b42f6887d112a27943a689c2912b2274036487d80da25c4452896c8bdb10f42f6861690af52d442b949d05723d9242bce37056a38ea3f3c4330bd2117a2fcc6b10fce17e4036843d0c2e17b444045f98fce0d8c358884b00da10f4015889507de0e2c1d1839d07420a0c4668705087a005c30c858f0bde178c43e947b067632d46578ca927a6326c13082890bf2215a43ec69d196e32ac658828910f9233621e85ed0c3122561a1833928f51f9e3f388ef00da239439b88dc8fcf1b6442580170d3a51ec1d08cb520c232bc9a18ca90512233236cc06d11da23943a188dc8d6301b444a86b10db20f641b3836311be1f9c47646d980da126436c88e511aa1d1447648df91ca0d8c4b448a58e7e258244ec7410e8e26fa44ac6b111291f963f28968912b01b444a8880911b10f4015888c9137413c7ba488d853e09fa3f3c73d11d11ac61df85db999e3344a3d45bb9bd20fe62238f92877f0efc2da884b00da10f41fa843307e222342dd86490c8632d47cc83f92876225419983670d6216bc4a0863712ca1b1c3a289d48b87274c2e489c687f316d403685bb0c9222344258cb507f201b22ddc06d0b6a22341df83f507e227442d7833b066622541fcd47b11010efe1fc85bb121201b42da888d07f216ec4448595109610f421985c30c9216f465a88a512da273431d8363047a0efc10f82628b8701b42da888d07f216ec44485951096272c4ec89690b861a941b189830bb651ec19d87e7197d176e036843d0866186c4ee821f0e524a1c13189e1067e08f42ed488d887a10cc446488991ea22744ec45bb8b6a225436c836712d2170446a43f98b6a01b421e83f90d36083ca1d8889112a1b64358889b0b76242c2e0874511be1854476490b8b76272c30a87fb8ff627722ddc5b70b7623921fcc3f9121316e42db89d887f30f64425806d12120fe236cc36b11290fe62da83f313b212644e686490db2185465a8cb707f12426036874b117f1d344dd48b78d8e250244cc519113122d67c78f6d051637d2455c929121d22961f88f990b2e3e3a450c6830b2522762e288e491370fd41f9928b0b2642aa44ac43d106a1aec341861691130cbc32e86ba9097212c036843d08662224446ccd1111a466466a488d87e232f434f85970c862742444c43d253e2222425c06d087a417494f884b11132d4466280b72735212e21e82a70c361a6c34e8cab10fa212c442c6d913c2276439a896890970a9c00b838b0746212c0498cb1051a31ea24cc49913ba27643a08968910322044df89c30e7a26ea440c88113ba1d244f248818e861cfc4ec487f92f626243a1898290fb242448087311209212e21e802b052a0a0a36cc6d90e721d2c4f447fb8e8e26ea3f2c96d0de31d244b046d992ea1cc44b6449989321abe3a7874b137d126621e843b086612643a189708b7f111c7b84359888e3c92036c43d07ea0094219806d06b2335c66c8e010c3626cc36543f9a5061b1c8dc43bf887a52021acc6f100da38041438359011a00e45b0435986b20fe472882a707e23f047ee806d1c021e0c0f68f9b135a16fa1acc6f106b20efc7284359874a0d64378806d1c02267479683f11f820a1c357842f085635947e58031009e3a049f146af8056005c00f80291116260c05880a3073e3e6c48982e512b10e9620a940686b30e941f883f5003e10cc1ac83f91ca2029c2e78e3c8b7f02b46b243f98de20efe5be8b6286b300a421d83590726058c77683a50b2a267479683f11f820efc72891770787240c81b43bf965a3f7c014843b06b20e4c0b18eed074a2674796801f0866029c31983bf116e0f0c0d18fd8878710ec2198558877f0eac21e85e10c2d0d661d286f1133a3cb421d83f5003e10cc01483f102ba21f477681a303423f6472880a71c7a18cc31088ab0786212c3fd86e3111a17a42f085e510fe226c1ac88a4874b1bc44ce8f2d07e23f0400f843316b20a9c7cd8b7d1ca20e9444e8895077e029c43e85cf1fbe0fe4455862311410fe61ea889903a6075442786ab11110efe44e83f101462b0c44288ab23c6189c7ef43a5854e3e6c3788b7d1ca22d641f88fc107560e941c985bf0fca0fe444080a30b6a01b47008cd919ae10f421d802b07e60fc4142890b12323de456181110db2478c4c589411fbe12dc3578b7b077e2492440c393054e3e6c21e802b08660ac41428f79056a18ec7ef47e58b7e0e7c1538f9b0de22df472889650146247417289d08b7f2d641538f9b0de2)) (q (ReplayFast.packedGroup 6 0x5c31a40e3802e038a458c017233d22a600b893c90e3005c43846c9802e1b223f9c0170fe5226600b91329123005c7fd482b802e20aa10bc017042d111600b844481bf005c06f402d802e00b2444c1711d8d21fe282850723724a3a43bc2ab234d20ce15c8ece9043091c2d747ffa30242023a9c00920451ba628581c28dc30f4c48382d48d8b40ec0a746a98b0a4cfa33cc69f266919d61e5875322d1172e38984608b7343ec06d4525a7fa3c7227fc503208d12e6280838d09fd10f615a824f051223ea21dc17b0d4d0fd62af849708ea04743ff43f38c060a121f8c23f0bc6245a1dfcea71d12428471343b987722bbc57b82e316050ee61dc8aed05ca2bca1dcc2e105da2bf21c8d3bf03aa07440e689f8871b1a344c04107832e455c28480c70086194c0ae911f038a041c1c643559f223e4c23a8e92863b12549294303802e0f449e78862848f005c121824700590c0600b89a528421c8209ec5cb122e257a06cc1c101b5035e02b82488057153c4d24029883e3402012c27f20b6429a00fc083010e0b4200bc899003e005c292843d0cf1007e1c88017913221fc01586fb0a4a10f418186e90c36185c44483f30602005c35483b8802f1ba421e802b0c2e22241f9869d0a4a10ec1fa8017004a007c01483f10b56529c387834506760ccc4a080d90a6216e41df84b91d4204f406b43018dd210f4015861711120fcc34e843b07ea0fc466783010b561c3c4a080d90a623f3c2dc83be86030c044e9802b0e4e222449d912b10662084458835513aa19d44db89d1087a185c30d86e1063a265c1cf80d110ed0fce180852500561c9c1fa83f30b6a16342f0907513a6275449d89510d8a35da444c43d0732186a374c759005516de05a8f2289e303f427880f48603226421e861b060222644544433809e0c56018831527c50c06180802b087a2264455861a860312e421985b70b6a1494448888906021aa603e89b48973149400b802901fa03d4278802b08760fcc06c89c1091510ce015843d0dd212e464d8c9d28fe10cc35444b9805610f41f9843301ae0364248907f0df221da06cc43d0d161a3430b40d781ae0362219c02b0a4a10cc03d84b90dce1bcc83d8b1b21064cac4a044b98a4a00ac21e86170ec221dc2f7858f060612e2374c52500560fc46678cd128fe236403d86e908623f3c27883be91b3333c0158cd128fe10f4354c6a90c2d22ae1cf87608973149421d8433085e41ec29884b91f223f0c7a58d5b049e23b446e851911b11aa621d8017086600a429a80f510ee0efc3548fcf20f63f0a422c031108922a601583990ec116de2ca85b691331bec0154891805610f490b46e9887614d437493de910f47fc789484f892e213a27bc6a109ed1ba601583f30d161244374894090ff1d8443f484f80a2471a06cc89101ae213c06c8886877f22644d083bf11512266a25889911210c0e21e83030c3519e62f5861689730fcc1f8867911561aa44df84b9184226ba474c5f11cb5239603e830504d12386913835388561d5a082c3530209237e0c393b291ab24b493d48a586860fba1b4c07906d121de21d868d189d1bc635092e68cf312dc35488ab24221334378431f8cf20c7a2e1c0fd1b3516e61cf947c8773222447089d10bae274a185c3b9061516de2db89d90b6e27442dc89ca8b6f170c2db85bd139921b619a834504d11aa645586a909aa133c4df46a9896e21b44528876863f0d5418f86a891a30b441e6926e919b1a3c2c948bf847a50bc16a449d8a0a127245bc43f22c117b619e85ec915712dc4c848a5899a26323d3c6030f4d22861f9946c913b067c642488d854e485a2ccc0810b31220634e8d8c90fb106c52948678e72316a33ec4e30cf9212e224937c8ff70d9c6d947578d021d5a2a6c46b0a991c5e22994628db30f2c97546b1a6561c5a069c7bd01a517e62298c38893b199c24e45ed866a4cda2bed347139d06a62be937882ff05fc0d441df82ce077a1a8c1611b35095e1a882568a3713bc9ed4499834e3b1a06bc0d71266035443343bf8a36270a118c3c7269901b678b8ed702ce3a4a015c3bf0056333c668947b00da0e44440420d853e186a015c43d0056185c43e802b110201b2015c5ed0496126401586b104620e743fd85ed0bf2240449f820d195232aca3d45f980da0ba4482874911f912661d082318ff608c42f6824b00da223444e85f913561a744b4849905c6191ca3d8615121e4bc466945f98d36223414f82ab0ff608c42f6884b12d20b8c487887f28f617e419c833b0db122761df806d19a2333ca3d8391093122363fd8231111a17b2015c02b002e495a446c8f905d225a2442c4471e9921fe11888848ff710f43fd8617109632dc65a947a8ff7212c65b8cb528f61fec43f488592e201b44b4874312c121fe036887f10960efc7cb806d0bd622023fdc43310c108c6118843d0c2e0efc42587fb1f2e08c41ec806d093221f62f585248ff717b417682310ff601b22edc29f05a10e4621e83f50c36185c15588a084630efc2ed85ed109608c418683d9049610f40158433074e0e44a3d82830d3e0d0c1a3869d196e4b6c17382cf11e508c62f6824b109601b411885f9017221f4a3d8cb507c2329243eccb707c2329a2fcc5f928f632dc633824f19551f9e345848a8de312ec4d346b18d362a541ba832f28f5) (q (ReplayFast.packedGroup 6 0x473a862cc4325aa2fc2861d06f243e0a02853cc111d7348149a9473597561cd45cc4c478bfe16ca2e6cc470b9a3ae43a6873b18ad3ae68ce85cc82fb3cec824415f82fa057a733c13504652b9675c81711ccd2aee5708ae51575427621f85070a0a46e430b4bd18b2e2f42847ce29205b2344816508d8e461c7419886570d75268622d82cb1341278e95589e2a10710d4a074c39887e30e2840c645259504f62da813c884b05a49d343c1a5320f02030c42500c1412e187904a8227004c089503b9cd640ea39bc7430e6d26f63a289bc871b1a841c648e586c62392320d3c70c8117b622885ec92271624489490b8c12242a181c7dd060527362c589cc8de3121498c44f98de213e23fcc5890ff141f60239458878306641e04061a2f60182320c641295541e61499472a0eb191ca324ac38b1e2b0a12ec65b131508b6859837504ba08b216dd2bf05b62cda82dcd9b1571414ea2a8470a09b111c7dc504b8dae41162378670822711b4089503f95da0c042304113822612d231ec2310c7940ee1079045045940de700828b1ef140ae80a8e4b1e4e06847735015893238c40d18e2c980b51244514c01987e30146204b8797e22e8c1738b6a95a7142ca56432186c60c8255ec7431801268e4d1872d0e7e2e1a55ccab9157a2b843a68aba957b1d3c55e4ab995a62b443a58ab89273083c49c822c9b47368c80a472f988631043978bf0988b228c44784d5109930163948c4298031d243a78c0097ef114c56d92ba954b2a9455d8a9705c22aaa552caa505ca0b8c5454aa595120bb45524bf3a3622fcc622874b17e92fce3a287430e7a2fca39bc74f0e6e30124dec72b0e862fda4c7c98f137a13544354c6f979631bc5e64c4d934631345b64f6987ae0c02243c48701f10586063929302c118f660b82cd0c79132642688a30992224a56dc3d707a618f22e6cc47209a30fc39a8bf08b9317342e44ad995a22b4c3988ad68b9b17342eb8ad88b9b2b842e68ada980727b453c84d51501219e9878f692096219c39e8c02a02f01347215007823201348894ffb8666169458b41af835e1c6c2ab4ec980c62c5a0c0cec9166d024e021818101253fce1eb91689d9f523c3c14ec996de1cbc5b848378f6a1ecc3d59005106d3a0601f8b589cb7111c6fa4e3d8ada046c806403d807a237a6d9c2b3034a44fa6cec6830d7d2e365c68cf88cab19549bf4d8da50e2bb439084608a6f48bc25685050a6d362e37d914e86430aac1904ae58e6a2b92424c7ff1092000c83c4d778b362c5a55ec7491579328e189830d067a0cbc9dc41df87c2077a642c68d26da123a638c2af2425034e01a80d298b70a844194499834a1262526ca4d18a714142474bf980a22fe2627d2050a8930e621a867b0c7930c60d293870f21309e1ee850712d2162c2c8949a98474ddc0b64c1586ea0cc48b44c0d822612ca40fc58f04670aac4f480270465084e0d7881e81a7093c109923301a61e3a483c983120d034e069806a98170f842b781e28f4f05f43d34bf9a64642025f3c03702e6401c8654be1806a4e62362c1a70d892f7620b912e96c715cc84792c30a1e121c5b14bdb8832220a4dcc9b927c52ea619882cc973f4a1c5cf44918d161b742484ba187564c2a5cfd4330a2a196c2c94b8d960609446754b7d8192031c28a4b638cb60ca428a80c7030603f25b0c07b14b12d6604280c700592d462d78b16965b142c96c4b178c76124c1664a938c922c722e4ca971526172454c4b03a846373a57bc32f067609a49a14aed867e245c2494ac3855640a254ac1711a31294e30087a493d30c9c0c6918e93cb04e497d92b31b9527866738c131b392776382949893b3043452c49d5891243fa4e9c5052371274614d924a939f38a46ee48a58c0222924e6c5ff25a5272e12394a6938f11ac25649c38c060a7c8d949bf8a1222a2372c3d70dc926ee0c98ec891eb23d40e249b781861ffa4d7ced702e23e4a4d5c5050a61269e82987a292fb04d4242897c934b17f441249a18e3618f24ced27f1abd20ce3019212881b40dc0d0840c8077165c419400d807600323ffc0510ffd265e0cb8043249e35024c8c6f91fea43d24c6c1fb2291174e97785d28b97115c2e5498388ae260a452c50d08890ede38282ab162e4d5c0cc8989064e4e7c1db90c504ba229216dc2db1775262615592789307143430384448d2f016c34b49818556468a492c9251a3107e60fc92c492030d241a181bd0ab91ebe22d85fd07ba46643d7890092f706e43d7882a92eb36ac4638d9292db14244b649718c060a7c9ab496d83161e9a4b4c5fd20fd25969d087af229525863d586d292bf1be47fa93a092b317fc46c49538a061164222495186920d0c0de92ec92834554298493f8bfe1e9249ec6ff246924ee382819b12b924ce8ca8f729257182422b8899120d24a60289016924b46546a0492188ae466c44f491d806a3fca48cc60305421862489c59b0b05243e9e18ee892170b1c13f490985c62e32483c457233240ac2224905852a186a480c7050c2d20ce028883291fb0a9c377916a802f005c84648fb802e4aba47cc017235523d600b903e8227005c0894599802e1662070c01701c10f7600b83dc8813005c20448f3802e430a477c017273923b600b93ce91bb005c9da4697802e1a5a10ec0170439236600b909c8c6b) (ReplayFast.packedGroup 6 0x443c6d44f2f9bb637d278ec03f024a37ac22492532396108c8e68f19a4ea10223d8c7b11bf93c262329275095d1ec67848dd1208e37d42249253092a37748d5882b1bf614242b387b09e1351346f54e75a21e36b2738d10f1b4d376e6f4941b1bf936268978dd69a57105c8e947b19b2a37ec3d88dac9a4b01347f8811f006a093c84b407380e61e3a481d1d31206449a4bac52512ea3c9257ccfb91aba1064a3c4975816a37e4292cd8912ea439c6e18ddb1c623c8c69280b30c4249d42928197020e361c76381bf1a560adc7388d291e5e51e424c8f0915f2251c1684e719e3e3c9a292cd870a4939b64d4895d0d1641646bf4d259e46117420a80b3010239c402180651a4a041c7638d2b1e4e3c7c7904d2b9e322fe478e4d258a06227c92345259cda14943c58d291e3e34aa292cf190a4a3492738c41501663cd2736ce6d1ce23c7c73a4f359e2e39bc3c58d269bb702dc6e14d879e4210646934975816a25d420a80b9169e36166fb8d8399e210646fa4ce5856e0ae46ed49e199d610646e94975816a36046c489e1017233946c180bd01a237ec4ba90e71bea3c7c6fb49759bda25d48738dea92eb304c5fc87f512ea1e5488d4d839b1227840c786210a06112c9ac895d0902270422f84211afe262c1a081ad1d0647e26bfd2c50aa9339667a80bd19de49fc79a49e1817227846c28d7f19ca44846c393fd21ce360a890c44b224223ac6c151218896140c310804f13d61dcc3f587a3092a15542a981e912ba448444a49e1817a33c493f8df721ce497c7f8878b0f1e365c3f789e0a4bf37ac6c993fd1be13cd667b8f1f21ce33ca78fd323204938ce3238c5e9b1336247928d89016a37e26c4cd891b8638cc0598f291cef349c20e8f229c67370ca4f92e71c6634b473b80d124bd39de7198d2d009a3cd473b80b713d651dc78f52e7a93e370c9739157016e38c41438f1728ce349a973c0b71c623c5c6938f8d1cdd497e05b8f1f28f2497c7a852d9810e46ac2044d89816a362496c8dfc9be737cc6fb52d98452360405c8c7b19e2519c969c2870781362605e80b91bee37f46c48df3883a33c26c4d2d31b1237cc6cf8e1119f21e2e026878b1fe14b4e6c08d951bd23e3467852cd8aca2b963848ae4a597159475c4d038c86340a963c4510a061112962c8950aa54afe22588b0a55f163c4c0493fa296229449f8444a11f3d248238f6c972f423c14b42db85b62e5a955c2b11c52215a816c38f205a08aa94cd1cd1d0122ae37d88aaa51746ac7b7528392da3b8237ac6f5130e14c293cc50924f149ee560807b13ed49e60c48534a1e73efc0288e4e8907120c879504784a2411a834c147057641a2930c1bb058625323ccc0330f3201c292fd2e51ced2e5e5cb8b8ea3271b7474e50f78a1e1112823c1fb05124f325cbd0f7172d3e3612a91929e6f100c2a94e579cae0adc1598f8c9d631c4c4128639087e100c823481d903a18d273cceb1023e047473c4eb19d62046479b52578a9a07da927c6dd1cdd475e9478530a32700cca2f51258e124392407c457101d431e15c90c703f64fca326c2890c994346150884096c70a7c42046e98c060a7c8dd86e90c392106301801d00c60a0c420923a93a708f406d437d92e220ac1be89d294a71be436b480f8e2618da374cb6306f6464a2bdc6f9273e186c9568ff50a6215ec52941918102229448c86e90b3103360238b5880c30204228880f03220334030490182fe3462326c1a11e790306060800c819b062428480cd08a21284928864d113e4494891406181021144250850312024d8c8eb8061088a24b41eb90d1037a0d149b2524b834243548835235806a00cc73e52238d16416290fc345258d10463508410a347468c8ce811d1cd9485e92f8956a3e70ae462f490586de4dc236bc60312091b5636a86d6a3a3111c70a49cf852a0a02151c2b10572273a12dd3ab054643e42c7825b23e51b5e36b84449a1b0a7c30192168c3b4f1414f860313860dec14180270406081c16a91d106860cc41e993250e02343430e5161a2c24d22908ce211bae47fc6f150ffa1fe384a8f2c7952681478e86e8f649caf38e415a8e56a3bb09448a050b1a15e1f0407b4677a5ae21a433b4eb99d7242c28e7cad3002d471e377861aa36745a42e651b197561d3439f8ba517321b645d648d191a2482a8d5c4511161121e201863686530ca4243514f8df242744e04999a11e2662807d14f27911ea63d4900ea347047c8ce519f886a488a8cecf1b1aa2046474b44118d3e10428c0c119023e3a7a8bdd2ab197923d647a88c6a2c3447c93492b291eb14240428047030a447c47a5155868a12bc96b4065867a0cec0328870a2a70b445e3514f8ec20f2c3ac51499a0247744a64b8da8462e32767c2551d9e4f8a844c28b23c906ae37e883882bf06ac1bc815e8f171e2c4f544df823e159c26f4e1b88b622a2117c5f3045e17ea624c63b15b64222317c62f0889044e013811291f7122424088fa8f9b16543e64bf58dfa22aa079c0f311511cce3998b3d0eae2dfa572c72718864b54459908d17e526f64de8c4917e905be0b78ae51b4105be0b68e1b02de36e24a0c705054e4a7c9568940a27f3d1c1e392cca22f445c38e86d1088944ce638819b055e4554a44512b854e0f0288ac19f118e40aa87fcddf23fe3752872c2b7009a)))) (q (q (ReplayFast.packedGroup 6 0x3972305d42328bd176e0a48465096e145c29280370bb6107408e8f8d10b602fc93f93771811176e25b85170a4a0524232860b1a4e0994310819326ee05b46a682b704a20a3c54385db1511182e6978d23056e49fc9bb8d3902da461c68a44658292030606084b70a2e14940c48cb9017a073ea4b8f12831302f469341498176052405c8f29096e145c2928f17056e1914a0d82511176411c79091411e26112495f882b0a1240aa0a4c0b91e0d030605e8f06802725d41ff8073039201b405980c1031214240a480b71e96465400981cf1fe22c843c6811908c9073e05b8f4b232a004c6a2892921ce359a009c1891d2e35447b3804d0572004a060c0b30dba0204060819b016e073c6848e971fe21e3462d84658f8a47fc74541cf8ca6073c15b862118d231ac68e81a10186059c89691830f1a35bc3e28503089626a48ff84450a6a351430591230dfa11946bf46539aa23b6406181670f42415c23989a91f49073e08c8b2081833b3473f8d3501861e840b3905708e64ad47ac406d92ea0ffc0e480b300da062428480c10293455c0838653072a2572060c0b7168e0524026811f16423a4c8ca862103123d9442b8013802602640cf80c10f19052605b81c9027e2d1c31081cf232a0b4415b81890292341c492811b0512004c51289f1033e073495883871459073e0c486211a0a046c8ca8d3f05720b444f881cf0027062479e90c7050e0dbc900801322a12d1e6988f451cfa28c63c5841508322d3c7a441cf839e28c2370d4a308bd01b605986dd016e2d1c370811f16423a4c0e48ed700da29ba370c1c9027e353468382b70336188408d8d19039206840b389ed0dc227c25a3cd311d9639f40b38a6e964300d4026824f213129be08f91090f42132c9254073a40601ca4cbc567274d01ce05b80731c9a391c05982651c6a38ec32282510dba072409f89231439258620e8cfe9247047c08d8cfc80e702dc05980731ea2248c6b88fa7009a093c01a8ff10f1a1e3c3e281ed23fe01ac7c181190542455c75749239f2e34946b0407380e63d2c7c88251208e356c7b7804d006a3fc4150878f22ae07b48c0806a80e709944918961283609440399047039235646a08449132e46ac2cc813f1a0e357c284811b034a06fc50049619a9a047c01a841d10b606849bb8ed692473d146988073823e508c7f8841d00e50f0e1e18d2a898f0694a1c90d324a90ffe6fc897507fe131c6c0491b8ae2190c8ea44c7898e072405f93a912460a94263862113c2516c48d8e151c22383c32185690e12310a48dc2a512c2193463d891a93c30a9437c8a53273e186c2c88601201e369435f836724d5258667b8cf90c42516c81d8d0319f5245648a8df49247131c2259275082a140c44f82a519e2246e02682a301321e3c0f6936b0782365248ad12f1bf524466068a58898f131c47cc58f13b921665df8b2105da2eda3f8d33d08bd131e6c084c71bed13660d2896089af108c224949500b2472c92981c90c42129c3f884d70249131e05d804103921884263844924a6472c02c8423292a11b4092801f09af23e415b891b0996136426b891510b24c9c491446d828e00b4204846d0fe123e63108125003e0adc48847f18a06051c33188f926ca15fc199833f047e448c60d80df26bd131e05d8f2e87ff25d40e484c7017e36041ff8dd50fe211244f088eb1c21278667a803504a627845a38e0e93c301348d592751bbe105415c8e428fe333d46ea8c7f1c061fc47079249034a1e3c0f68d8526d636644f08ddf25a63cf24f0d2490f2220440d28a531c2a15a48ba47f1a4ea10541ab877326d64a846cc43ff87fe112447587f092c306846da47f199e20ffc3f88dd10c9a27823f8c04d235649d420a8dd1006a42fc3b990050c4b026415c8ddc87ff1fc46c48961006a361408f81c90c424ffc85f885b1c0e1dcc0cf81a1200a1fac3128db52016449c1ff88c71bc6189c09f8a53052a516c5374d89823e49d420a8dd1006a42fc42d877303420d5c9bb8dae8fe333cc3f88d8919ee36148974d898c42112c458927519da1054893878f0fde45c424a92a3253e17ac30081c7116d1fc6679827b0a9233e476d87f10fea20443ca8d8919ee06949c4809d19f60ae45298cec9b13112c458890319d921ce439911714dd2d1e6f991b493c3047c01a93ff1bf525864f08d891ba519366f98dfc8a931524679841d1c11152620c841719f1131e4ba80bb1b0219342178b4f0c9a37a415b842f0c42131c701900b0f1a1f14a4b90fe898f117c93a8435086e15243238e0124ea1be483f85310a6a48bc0b28dfb034a50e42b38791121a078c0f083d905da1d846d28b5f098e2d1a2a4c2b70c4215244b08e071c16159c384941e92c30adc310900b0f1a1e443e2881112c206949c48e0092c3525c9084549886e072437c90a5050e152470381a50ace2c1c5e393770dc1152680591850f220f64408875d0e0e37ec0d285670a9119366c086210c9a38446f68dd50c8a09448238ddf010e180c6db8e030892494c8e58423235616048e68e0f0a124b64a1c8db1007e1e344b08d989b6f014463187b1850e484a326c6211bb61ec401f8f1d1ce23d44704844924a6472c02c8423239a3a0496c8db70c9a3792738c6211bb61ec478e803f0c8a3cbc22492532396016421191cd0b2a3a0496c8e71208e) (ReplayFast.packedGroup 6 0x340c6af417f812a188405e82c102fe02d41e68451172e37a47f88ddd0f26204c8de8e010c8e47ca228c03b079a157c04a80b5017a145c31084b7281a123422882d119ca2f02228c03b079a05fc05a82c1009a145c937836f06f613cc3628dac879b02d42288dfa858302d405c8cf082ff072404a80b513b100ee0e48095096e25d404485bb0c4202e44b880bd255600ec1608d5d204e1e3c3f78c13079900ee25b81c9012a25d405c8971017a00ec0bf88d11f2505fe3108095039202242dd92ab031e240401890270f1e1fbc6098b4716ce333c6688fbd229e05fc7ee92cb1dd12d1e0c78621012a07242dd92ab281232dc7c7914f02fe3e6c9658ed69203063c3108095039202242dd92ab18ca319c6b08d4d229e506c6b28d59259624024b8c0b90392025425b8975011216ec2288fcd1abe00c405e8f9516ce23e47ea403b8172072404a84b712ea348c01d82c11aba3a849fe83cda1ce3ee2160c1c9012a022447c85ba8077188404a81c9096e25d404485bb08a202e405e92ab1a4a23441e682d100761124160803116ce3a9443083f485833504683828b0556064c9bb816d153d00ee01d803116ce0b045a3403b9a82358401d8d5891a335746068fce879b12dc0438603053641849378e29079a234416a89cd068a0d1c1998f3b12e2164435f89df0b0234ec25984c29a4b35347cb8e93083a0fd2691c0b90392025425b897508a2357c7518031017a3e545b3878b1faa10648738fba989318849664451816a11423cfc47525ea1e7c29444518392025422884471a4a112c22f841503920254025858f08a2312405c8d230062517c3c5824b24fe26247504d2d810e180c14d906111421fe2692c1c9012a114422381c9012a11446248d2500622d9c93f8fce9a4b02e4691c53b18d326746ae4c498392025463484508cf319e46244d1f8306458230ed1bb0c39176e9dd85da92f74eec4bd4d1580ce468a687c2ff227d34269d6913282932d940a442bb887e420a101c203057533f622692da8bdb0d042f64c918a224692089c021022531ae0418085205512e697484b88ff31fe430c492b810e24aa2dcc4590b7108b6116922098d3111c05e927f1f2524167e7941b1f711146025822901721144873827b1b06112c3108df519e23fc43c5878f1b2a1fbc1fe84950b1e46f4155887722b235fa228c0b918d2306c15b82d90c4237f463d8c7919e2191412a946716ce3fc43c58287000a00bc3c687931b2a1f143e882f507b211446ee890504e91146228808703fe180c4208445217200b4569909298d337f4a0d8df498c737f46fa8ddd0077191401d4c1b896e1932606c03116cf095420e945e968f2d1c78f8d6b0f163aaa5a3cebd0f1635ea38ec2b1202d1b46459871d0da214c201dc417007528c630181b9052a41a2025c5bb00960d644ecc5bb1b85176e22580870372180c44c88a1038516ee02580bd0b7627642ed8447017228c22edcdd1017233c4a3c8415169e360a2ddc5db0b751f3615b8fcf1e9a0944322941b051e3ee417887cd23952be661e9301178d2a265b3936f16a92a1e0e1861894633d348738af88bb702e451884471f9e176c6ae4a31896e37446fe8cf11be651e24ecc0bd009616ea428c4b70292276407b45db80621074305454990c251e2232ceb51aea0fd608e8130839f33e42a48d9f1c3e0fd470440c1809a1074818404b8182012c23285db039e149603380be839f030402585db08ca12dc28b85251a4e3c5c2179275039e1e3488a912c839f073c78345db88ca12dc28b852505b24fbc2ed8ca71e0e32e4789897b257e294c2248f271e5a324479045db8176349c232c4b70a2e14940c780bd08ca439c2ed90e710a20a3c127947923da10643238cbb13223f02428ccb921ce4fbc7b28f8f13224afc7cd8c911f29176e7a28f4908323c7c93f8f4e88cb063c05c90e71a9a319c6328d5921ea359432382b7204a1e4c4098c5f1339012e06084b70a2e14942ed88511e52012c018841d0c163c5a025cf0700961192492c0591249012e01f84b70c42329c78b828f04a2411c322941b18c63c4c790804b010e249692991cb084611b2428cf29096e145c2928653006210747838cb904a63c4c42892bf2229194e05d8d268bb7030425b85170a4a02f42ed80310ca632e4492860b082a28b65a782c0924b3e5c0188253083a21447b2819f257e231c604465380623d4420e860b1e89176e2ed80b908cb353423284491ac20a3c15b82510c8a411c6a09141257e20ac6af8509034e3462232c4651ac1176e05c8d3088cb506c6ac4149841e490407c40c188ca03040a48d071cfa3a4ca3c841508322d3c74e4149896e145c29280c1029204742ed8cb916423d9404392bf0c063e5485493fd1dae50f47c745db94623d120a4c4b70a2e1494060846502924e0c6988d4d0bb6439c6ac45db851e40943c6878118460232060c0c108cb12dc28b8525029202ec21780b91e0e3c5c5a78f21204a1e340e7c7c52142073a0a4c4b70a2e14940a484650bb63d443298e9b1a1e51e420a8419169e3aaa329c653023a32e45908f6b010e180c95f8fb127fa42a47d0943d1db9194e6968d55056e0a3c93f93771af605b43488d1e8bb711940a484b70a2e14942ed8d07006210743058e7b19724e5c1298e871d2a21440438603257e160474c8509034e)) (q (ReplayFast.packedGroup 6 0x1512357c3250532026431080950d5e011c5cb86e1088e33c46fe8c630c8a11248e5842300b247342ca8b591ce91b862c7844719e2097e12f89888d5f0c9404c8621096e1abc01f86e1088e37446fe8ddb208e37d46ee91cb0846494c04381471e311b8635783250ada025421786e1088e50046fa90230f2220443c581a524b11b862179253092a111c370878ba4ea37ea370c1a5189e50e22c0c0870c061602357c29906350f0e01c8f4c876f031c0c1837b2276422c1a4834316ed0c961928299013202cc6a643258132049414c803b0c4212dc04a85bf1a9a32dc7c9803f07864aac1db8f9701fe0c921dbccb50b1e0eda1e1c099053216fc04a84b707fe353401f8f93196e049401d86210d5e3e5c37083c31dad1b867a288c7262e067c8f146af9e8a10bc93a8f95034a4374a4b8f648b7f026435743cd889643da1e1c3c3064b24947c7429980ce026401d8621096e02541e6832512ea145c78b8dc3194e329415b8ff10f1a1ddc2df813f1e6a39bc2468d87023a11d497a8a2f08922c8476382d10b323c1c14c86c48b7f00ec19283cd0dba370a1fec44b11490c961fe85bf0dc23fc43c5878f03da42fc017832511321b744034899823e4f7436e88df1cbd0c9619286e0900f480c75046e18b7e0f3404c84b7012a1b847c9806da40601b2370c5bf07fa047c0268067013200ec25b85170ada4f7476b8807012623441568f4487fb105420c85bf07fa42dc0b291030dc10ff644c8325823e2c842df83cd00ce00ec25b83fd1e9a15b41928ecb030e1b7409f8e7d091a05d49ca48d18c42025404992a9050e215c88e8f649133026420c92911f1d201e09f848d06aa29522dfc0670abb026401d8529812a02fa1fec4b7012a145c03643cd80ce026401d8293812a05fe04480be8197159c2b8856d1fd102662ae803b096e02ec2df813f07fa16d429480cb052602640bf80951a0e046c4038d410572240c6ac82a508920f3444c8d6520761a943218a6a9133140c1528d07006e4e7c8d0859108e641642aa819f01361e343bb90cd10b74ddc68c43cd854a188425b89e128b640ec1e6480787fa16d429480cb052602ec31084b724de06e495f8a5307a239ac1e645bf8a5202ec065829318ce0a941e0455d87fa032c05d8415082e2d3c6ac43fd8a52032c14980bb02fe18842ae8d610b7e10542108d591a82014489791271abe1e3c281844b0fde0a942c790f907fa4e7c24a8d7e8b7f307c149455d8176032c14982a31ac114a604c80bb02f2032e149809902fe047c06582b90262105420c841d088e14a49d48a2c83f323d40fc8e628a533ee48738fce819714a40bf811f013200c401d85bf0196107442d81a11da616fc01d809902fe047c29480cb083a00c442d819f217e1dcc3f590d727fe0a4c042850925fe3dcc225855d23f215542228f6d094e1b3c15291b92639032e08f80311eea032c85f93ff0ee63dcc1ab927508423db2065c11f012a105420c92751eda3dcc2248567220610940b98ed301963a222dfc5290b7e0262294d49702fe047c04c82930a52107409882b11c5114a629483bb013114a614982a38b1e2742149c29302fe0a8c04c88070a52226465c8cab1d960a9c0b48a6f078239f244cced3196205a453782a707823a22403d3770a53026414982a307eb16fc65c888485274ccc0bf82a3023e02641fa82930c0606e430d8689004a0ac4098841d07750fd6294817f0546047c04c803b012a0fd440191031a1a176c7ec902b0ae2479a401c08902ee372a1fac11f19920fd46504529900600ec0bf82a301322a6c88182930a52112c287864c8a533a8c7e68f4f0a52180c8b148038076025415ec29306f615cc0c1843f22760a0c00a8293018e15cc99c92c303060dec21f8511057a2ddc35382830692450a1fac56d06490a8e15183f48ca74a4c2c0464d810e06e400b86d68c4b15b425b848d027e341c08d9426854702640bf9497054516ee0b990e287eb026405d8178870349a485842a3817634c46a0803921ba4284146819f03421f2c68c8787118e02340b98d06852349d405d843084eb0a9c8e3417f8132022404a804b02fe00ec1528ca707820d6212dc60320f105fe04c803b04b609d47378f2921ce05fa13ac09904b6022404a804b007610741488f13083a00ec15c8274852338a4158827587ea39ba12dc03b0ca503fe07f8d2a82ff01340338d871e42111c4f593fd1e4a1dcc1ab8f26813302dc0bf8381023e025425b83ff0ada0c946d685bb1ba2096c63c817f012a12dc1ff838118f6047c2b683251b5a16ec6e882a50d8a013415180990f1e1fbc0f6878d0f8a019c3268dfd217e27ac03890d7000a36541258df5018e0a446ee827506de4cec31246c58a22144c8dc91588c4b047c88191e7251237ea2ddc17f0702025425b83ff023e15b41928dad009a019c01a85bb0c4a377415c80990f1e07b485f90e71b0518960428c7b18f2047c03386030372176c2c4858d1bf64a4c9ff85811b0516ee01a8095096e0ffc08f856d064a36b402680670c9a37f49ff90bf272e37ec3b98df524a2401430186248a5315b408f804d08ea05d4a02852907b2200c403900503da02649aa8d52870302dc01d8dc2864b05ac9254291808e0a440ff87c316b20e041924451889622620bfc0bb016e33c201dc03b088e05fa1e6cd611aca) (q (ReplayFast.packedGroup 6 0x34dc50c449184aa21121aac31d0f1600f218ec5fd010a1134222850911e602cc0259453109e0004a2684471b2d012e7e68ea1093e046c0d28567284a15743d987630a8a0c747dc403d807a24544e8856d096e04fc2fe8085089a11142848511055e02dc8b583550096124452a49d18bfa021422684450a12271605b8f92922b00f44e885fd010a1134222850911e612dc09f844d0bfa12344e2891493a300f42fe8085089a111428488f3096e04fc22685fd091a3e4c4e2c88d054e0aec814845f0bc210c4a37932c807b17f4042844d088a1424479803d0cbe02ec48acb5d0002111c6c9465f81763e4a1dbc01f1ac504de00f89151b4101560638183026e44ec1bd83b70d4e197c103866d07a601524dfc01f1313088c1a448d5803e3f423aac17502ce3bda25fc4b7091a260c4fb416f896e0b640b7819d017e23540a082d9096e12344c4898326e649ec4978109082a155c3aa84be935315b47e84987930e2f041708b54931312dc2468983154e2adc1708079151d261e5998bb905c62fba4c1c4751fa123d6225850311e925c676281671e05249608b81dd0de9247e8fe818b0a12112c7364915803e240408d8db9132e3882482c1a1034a3bf2480c17302ce36e247ac95d0dfa201c6bf48df8f1202fa468c41d138906de22381b69137013444d44a5982e1f7a1c0c18306f60e0435341b79bf6213c6fa412d88461c5c226949524a6031c0c1913b026e04b4252834b036e5182457cef31dde2f7477a44d79b0624521c0c183018e18242b98adb0701129601f91cb24a61a7c2d484a5095e0d2c288911e8533113428493b70532227c26b47d786321f5c386489b849e48cc6a9412d807e04b496490af25491bd65058b0103ae29f2303c50308ae110c30386f491333a8c0598d07009a047c92491030f1e05940f690b71cfa093c6a9483f8ace1092414c44d137d208e0ba8475030e27da403c9a9244625723e6d15f286d1e2e16c85288f13108c8bf47538b9e44221bfcd631d4e44247754349803e37fa14cc44d0a1206144638e63223e07141bf834905311abe2b88bf289af113404284d68c4b046c08f8ce68b7f33c46ca91091b59012e25b804a8abb435481a4559a82e510421f87f523ca156226bc983053110460d08c2a85331424042898727ed0266217917e8097046c68a8d04807712dc73c811b1a21007e00f8095096e10444ba808900960a640208099007622ec15b86211e4a23e4794864528363c8422484232396494c8e6859525b23c4c405882310521f143ca875304e10a6600f803b0532349a04cc03b0132007c78b44c7a4de38a40ff902c8823104400f8299007611b60598d268823007c01d83bf888e370a192c4490846016494c4317853e4f1430191cb0846016492984110b0211ac3fc814701ff48eca05920a80db0ac44e18ce480ab0154740401f896e025407f8089003e145c036401f80760a6400f80ff016618946ae40ff813200ec310809501fe0adc19283bf023602fc236844b257e0b44360944d062e3ef4322927500f628ca18bc095096e00ec04c831707fe03fc19283bf02e602fc236844b0d824afca0d889a88db025425b803b01320c5c1ff80ff056e0c941df8173098e02fc01b846d1faa1914a0d8fbb2396494c2ca886909ae3dcc145880b0f12023226bc0950b0220fc2848f4f20560a3c8ee446d82e6525c7b9904f29461b021dfc32501fe025425b801f053202643108d07077e3a8c22592bf05a23a243608ea52836411c74e8e7d0082135a1dfc299003e341c19280ff012a12dc18b83ff0c4250e43c687c5077e3a94a0d944d1d390efe382949710ee0efc73e432581fe0c5c00f82990076127c6ae8ea1098e3f34192946912090c9622586c081ff025418b8299013218846a68f93064a3e5422592bf10ae1b047cb80ff289a3e3a192c095096e0c5c1ff8099003e3a4c0b9811b1f2618842b381a5084a509486c8ed70f66014428490051f1e026c2c08856862f007c04c8621096e025428b856d091a16fc15b8317023611d40008447201a37ec6d6844b010a143c222860305a22f0218bc01f062d000623a81750236444c000811b24b505069af82d506820cc40a0425f9ad634cc8238d42803f1b7419282b70132188425b80950d5e0ffc12f846d172e0b4400f89050aba1e2ca0d8f75209e0594382895c8f17112c281889f1f7a32ec322878b2342247c4ea84448f173ef425b8fc107c215c43528bbb1cca2f222aec32504be1574a0d902518623f522aec3250d5e097c00f8905012a188404c846d172e3ef47b688b51f7619146d982ab064e066438291e0803f18842ae803f064a1abc12f91cb00b2007c2ca81471f9e2d64322910f1dc911b62ae83250d5e097c04a84b707fe1f3400f88070f164afc236941b1ea2322c7ba446da11e3ef200fc55d007e0c9412f82b7013200ec31084b70892472c211805924a65254236801f09ae31ac74788ae84bf026401d88990b1e097c2944899812a12dc35783ff064a157421790e7100e49d43c54807812a12dc35783ff064a0694a1c878d0f221e044088807113249647a44899a8721e4440881a521ba49647b64807900e3d347a4931725823b2a403c039051e02340b492591dc24c5c7dc478b9f763f347a7902500720a3c3c687810f8a02348ff81691ee64c5c77346e19022) (ReplayFast.packedGroup 6 0x17f437d861b0c2e0aac5cf81b7088a22bc90a8df8807b00ec9f4803b033200f2025c8a9162d00f601d8001012a06fc28b803f0bfa11348cc80d1096e1c141e09497289a185c29b82ab009606848bf85350a72026403a807b0882141c01e8aed10e206a447d802d0e4e0e0c2bc80e70762462c0968137024207645858add15fd04de5048a0b0982283a096ca7d1502130453d404ba89a02647738ee117ba3ba201dc001009604dc01d801f025a3a9c00f89831c7a1e846bc412d803e3baa01dc12d033600ea09bc0b3025b007c025812d00020d5493a841506fd04b6000804b003e04b4a348ea7003e0d2477585bb1f7d04b6025801f1d4e012c000803b003e241404a81bf02ca12dc08d812d0892494c8e580bb062e0b4409b8857140504de9af894f0cd61b042d6403b8096000400f84b7026e02cc09f803b06e21d54753403b803e012c09b8001016600ec25b813f012a0c7447a81bf120a27b44b88571141504de025801f096e04dc47a89a9000212dc025813711ea366c00f816f027e0dc61b88ea682df12dc0258001026e23d46cd801f012a3a9c08d837102de02ec7d7900d1dbd0dc608d84be826f0004025801f012a06fc482852d096e0c7400f8905026e3f7c1b8857114f90dc648083708a5b12dc6cd848d14f2260c753431d8df214d418e914c809717f4226804b010211148cc84b7012a14b428188a1091a0abc9f69029016645ac344813f10461fe4197833906764ef435e84c50ece02dc1664823a2d602cc81485fd089a02042229199096e51bc26286370aba02dc0228af715a5157634494348a5b17f4226804b0102111429682af27da40a415d85458bc245fa048c5fd089a020404884448a5b17f4226804b0102111425b852d091a0abc9f69029016645aca3782bb122a04fc411452d8bfa11340258081088a1514048c52d012245aa2a2c4b7009602cc09f80810aba51bc2a2884f14a115162fe84b70aba11340408445216e0aec30b85791496164a262c54b14b1101644984c51145012e00085451b36067425b8095009627442028099027e28b45178375244e24b4492c39113da249453b4a2f889a17f48b586170bbe18ec17c80be945b12dc04a8545000206746cd848d0096101404c813f089a17f405f89eb22fe296417f85e120520e8417c83910ece154460142ff8c6e18ec2a5855105fe1f5422249d992560b32202c095096e012c4e88545091a11342fe946f13b204fc8bf8a59017e10c420184050c6e18ec2a882ff0faa20724ecca2d096e000402589d128de15146cd819d13b240a48bf83a100fa2ae42e48f011fd638f47614a2d812a12dc000804b13a251bc2a28d9b033a17f48b5861713b204fc05f84b7091a11342fe917f14b20be421884030c75276625b848d089a17f48bf944d00f6118452c854b180a11124e8d2750e26244637d887b889a17f431b86170eba1d642f083671b39012e2a284b7091a113404a804b22fe21ec48886c1017e274448bc2a72051244625b854522fe025400081bf1b36067422685fd28de2444a26807b00fa245460185c916e5244604a8001037e366c0ce84b7027e276243dd17f089a17f430b887b0d82274243dc5fd0c2e45ac25b8545009645fc04a848d28de27ac48b80bf044e086ca26807b10f624424f5c2a722d527664df8c0293a312dc09f80010a8a366c0ce8095000206fc25b848d0bd640ac60149bf8342069426c84471de521ee04a8001037e366c0ce887a8853494c20491ca809702542fe888d27d61bec1558617122e02fc2a28429036e012a48bc095000206fc2a28d9b033a11342fe8b9f088a21ee815887a922b118457691688a8b15143e645f9884217e244cc44d0bfa15046c68616909f11342fe8445057614ac411d32d22fd1f3604a878ba8ba02fa32fcdc90c79151625b8545013217f4382921321e2185c1558c84807b12dc28284ad0a0e11342fe946f007a185c2958b6122fd00f601e84608abb25a437c831c8a8b12dca2680990bfa484c15587050c2e1134943846115da1c848bf807500f601dc18e839f1156486434186bf088a164c19a87cc863b14d45268538807b1c8415d833f122d000618e86dd063a00f400f84b7012a151409f803b26ee1234000850f0896166405b82d11d4e215c4c18a2e8003007c00088d48a8b02cc18e43818a12021422289d527ed0d5600f83491fae358c9188ea6863b00f49bb89be80033f5c0008ea6825b007c04a811b1fae43cc86c403d807a1b74096803d0bfa02142268355088904b618e803d0bfa021422684450a1223cc25b8095025a06da18ec5fd010a1134222831d007a0d56288851311e602540c1913b017e17f42269199111a0a9c9ad82bb22d61a2489a431d8bfa021422684450a1223cc7e6803d063a069401f85fd010a1134222850911e612dc04a812d07023dc4159809b0f22204492c8fb8863b17f4042844d088a142432f403d86aa151425b831d027e17f4042844d088a1424246803d0236208a01ec355007a23cc44c4545863a00f42fe8085089a111428488f306aa15146ba9195023e4af47c3889b1eb515161aa84b7063a04fc01e82d90bfa021422684450a1214442899199012a159c15793c1257a4fb42a29029150e099469b946f0b0a2d1454445458bfa021422684450a1214442899199055e4f0495e8a8704ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e421880bd089a521c1f587610d06164c7fd86be843b10a42fe84b7094a055c10e85f920ba163c814829b1f263ee47b882b320ce1e3c3f7847122e6119470b44718832357210ec429096e123400084a502ae51bc09086ef089a17f41559029122a023c8cc87010b1602f457b8671032e135c8bf821d08060084220847089af11342fe863709264a1210ec2ab205211342fe8001012a111415d846b08de101c016821d03fe197c25f83ad03e2296225fc863243a1d9a25ed293061e056a25dc7510bca33f2252c6fb024111b6379844d0bfa1d4435f8767182e2ea2230d199088a19dc58b8407005a21c482244298bfa0004212c4b7081510468b585fd0c2e089c2269199088a427415d840710e1102e9e88705032614d430b8505252d08e61848238880b3e1c76a8c0f1ef50ede04087f286ff115c38986f7094a209218ec28b1d9d06de12a942c8323113428188a908be24843f184ff0e263ac40f484a705f21f7c403833b0c0d055e05c8000820f02f40004003831a2062000c01f0002000c795403d889a1c4c2ac4003889a00f400084b70006021c3048ca7194a3c940db88a9020e0a8448c916b0d92055c794819105fe070c7938d871e4214442af84990aed055e00081b71a4e1134001803d1e4a041c0ab8f07006a02dc78b824f12320a848b586890c1212dc2da8e770e3a009217fc44d0b3e10842058637232241da0abc8a90c1226144a392e506de055c7378ec724e61eb497a4003889a000425b8095020e020478985fd088a06dc69380b71e2e000c79491af05fe3c1c6c392388007349c1598ca5194e39dc12a92391e0e0ab485b94110d8a05945698ec71e4e415c001901685ff11342cf8ec90ec906de0598107820e00041df4197810a1b1400b4107807a0004792403d803e0004795803d010223b40db8067032e00f400080951e4e3ca417f810718663b1c7908d8717f10bfe0db8001032e3ca47938e6f27fa30cc7904197807a12dc04a85b5036e019c17f819714a10bfe17f81b7083a000418e8371812a40ac7378c2f1e2d0c764148e6f1e2e3c4c0198255246d0bfe05b803c836f00f4000846c807b007c000803d1e5505be08b8473099e263a01ec095007a1e2a065c0850a12111201ec44d0d8200ec00084b7019602ec47689d128de3c5c794803d1e59032e0008ec71e523c9c0658417289a3c82065c00117f21e24790403d8d4a19244eb403b8a12113404285fd0889000601d86dd007a007c4c4803b27d200ec36e80cb086a000436081b68003032c000803d05fe0d2400f843502dd0bfe000803b007a032c25b8435088200fc17f8423239a10a20dbc1b70a510bfe00f89051dd63efc7eb9035240a4b020dbc001007a007c05d8349076e06dc00f811f1dd610947eb40cb80761b7406541b78ace3f5a0b7c45f082a05bc6b140cb807600f41a4844727ce235201ec03b0dba032c814803d012a0a9c05f40cb80761b748bf80cb007a17f42269199096e06dc281850b0a1a0bfc2c685e10bd6070c2458637067a0cbc0a284c485ff06dc8bf80cb007a11342fe84b708620bfc182c54b090d0bfe8bf803d096e10c404a800101962744a3781b70a16140c05f85fd089a466401d89eb0d12122c52c8c19244a0bfc31d85ed08260ac40a2801b001e0d7c0b285d50ae20c140d09105160e1d2c58443059dca111c6d642ff88821574203804710e22b4a0dbc03d096e000406589d122fe105422685fd088a06dc2f085eb0c76217c0948d651dda104470041b7896e00f40658095017e11342fe8445000227448bf946f08620d540db8e73080612ac17f8ff902523bb40d088c1118623142de8fdc836f0c7404a84b70196274401d803d017e06dc2fe844d22fe10c4a3786890c2a111400c902f021e164c8df8305025217521aacf370c6d0c7601e87cc85f318dc2019012836f11342fe8445002200848bf916b11920be431d85790bc2164c218868f0d1a100c07d89450aa906a62238ee48197032c36e803a832f11342fe8081088a02dc0219199032e1414a2b8ca322aa2c5c2d289b311f614e2065c03d0002032c8bf841509ae05bc6af912f1ab105be08f803108224ffc77340cba1ce025400081bf007a17f405f945d111a26fc0b78d0b019622f20b7c4b70bfa00f404a80bf111a51bc153916b205223f4a2e917f007600045cf82bb0a2a2df402383270806119c07e80fb097a05941d18c190e4217340b789971fb105be6dd84471df100f60598099007901f6469896705d223da03ac88f112612ec451403d812a12dc000807513a251bc01e844d0bfa513403e813708c22bb48bf80bb00f605bc0d487d507460e7c8b541a980f61c642fe844d233212dc450844511ba46e49b784c482df12dc2a8816f1896296203ec03b007a01d425b89d1289a00fc2fe917f00fa01ec428819b26de40a430b8701074e040a0cdc2ab25bd05be9a581bd00560d144548b5081cf00640108405111501d604c8075026e00f401d803f289a039c09641378bfa40a41d58616825b11342fe89151b1a0486155916a81cf11342fe803b000212dc37d861b0c2e0aac9b78b9f036e11144578df900424d9c7e68117107d01d604c84b7007a025400081bf007600fc22685fd289a01d4a37917f00f621448218c4b245e4d2c6e4892507221bd40ec813680eb025400081bf089a) (ReplayFast.packedGroup 6 0x2e42188839057616a42bc8403096e0aac943936f173e164c5be8a590cba485a113c5fd0c2e45fc05c8431031e4c4429a8489088206ac15d84112869048622685fd046246640ff928726de372460b86370af2048210dc68b0f8107fe0238591064e040a0bec5fd089a46643b38c170c6e16942ae85930cba1a3c162922d076104f615593708243174c46680f880cb11342fe8001096e025409080bd24ea02e4032812f0bca17ac407861706ea1a041978333162e4304495412fa4ea51bc218871310f633f4379846d0b4a1afc197892a80cb00040909275017202f422685fd096e0254097813d00ca07c40f981ff091a2b0c09b85e10bde33f426284450252235c7cd8d65049e3d520a1cdd91bce48e467d4065896e0004090812f21ce49d42fe806503de07d40a1848d02fa168460e902903ef0e8430b417d91e611342fe8cfd098a11142798c448287201c5c24065812a12dc0008121025e04f487380b911e602f422685fd02fa40a430b81ff091a050c6d18ac3053e1c042e68129009207dc0328f3b1aee241a0a1c4b70002048404a812f027a07fc246817d017a2ae47cd821b028607da110d2f11549050e05c8f3b1586050c1b48aa48437025425b8001024204bc09e90e724ea105422685fd032342447e0417d817249d405e844d0bfa12dc2c685890bc233f431d849302fa12340fb8b1b1e7627620bec5fd081504f687380b924ea02f42fe844d23321c4c967880f10f618f42cd86f31a5a22a44958049231904be09781370bfa04bc30b9029074204bc25b8429091a048400085fd24ea02e42188191012a04f447980bd03ee05f42798ab90b923f720fbc4b703ee39cc52c412f896e10a42468121000217f493a80b90862064438c8095027a02f42269199043607c40f984c514b2342c2c084a7080604a431d8b171f363f7419d823d2372235ca11812e843712dc214848d024200042fe9275017210c40c88719012a04f447980bd089a466410d81f5098a29646858581094e100c622898f0c762c5c6d182fb067615ac46b91b91a6d086e25b8429024200042fe9275017210c40c88095027a23cc05e821b0c2a1a2411084f315723e6c1138fdc84434cbc2fe8265044208041d687dd120d089e55286331079086e25b8429091a02540008121017249d4218813d11e602f48b589b50436148410e8da30ad62fca10ecab915923e6c1768bd8843710a404a8001024202e493a84b7086204f447984f315723f4a0ffc5fd0849064622684b70c6e0be4201848d14b207ac2ab413d817a12dc0c88713091a089a090c5fd000212dc04a821b024204f405e81ff043a305430b421d8bfa17e4226858d049a1af4199804a83ff11342fe876719fa305c2ef90290c2e0dd4198829f0599073e22685fd0bca17ac67e84930fb6185a09ed17f043604f40008121017212dc2fe85f9043a145c2468095039e11342fe80bd09fe012c60e8136839f12dc2fe85f90a2e123422681cf1b9208c43338301095a02142798074839f02e425b85fd0bf2123422680bd09fe012c60e861722d23fcc238404b8576012a09ec001096e17f422680950ece305c09e81438bfa185c81480b9054e101a09ec1210a8a33f2090c21b043a17f400084b728de048409690290c2e050c8b4833f06620a9c15582630279050e2fe821d043612dca378121025a40a42268001012a1d9c60b82ab054e0a7c416813d817210c409e8447039d04860ff81370bfa048410d81ff0c2e45a41a08001017212dc19881430cea3fcc0fb41ff8242000405c8107043612dca37821d0a2e12342fe844d233207fc8b586c722d23fcc33a868906820ce4198849328ea050c2d2855d0ce2023c0fb83a9045507fe25b821d0a2e086c0908001017251bc246844d0bfa0aac943872106820cc424981430b4a164c32d8b4a824304843b381ff205217f42268c17000202e408384b7012a101e14f87df059a0d041988143174107fe09086890c2a041c10d821d089a17f400080950dde101c0ff838b2502197a203c5fd089a466409086370aba185408380010172023c57b86ef23721a2460b8767043612dca37821d0a2e123404a839707524a041668341066251d40a1822b845640bc2358a5883ff17f422691990c6e157430a80b9011e2bdc37791b9032e1a242d28c170ece12dc28b848d0a5a021c93781ff115210248259053080e13cc28b8447096e1234a068c1b158114b625b87df059a11c61a08331285104862fe8617089a18dc2d28095043a145c10d84b728de041c09085930cb645ac60b8767091a0a7c1668341066212bc929847084370004296821a89ff12dc1a28f3b0966296210dc5fd043648a2113d17f19fa1d7c20181f514b1086e000917f017212dc21880bd043a145c24680950b0a244438784ff0ea21a0c47486bf22d60cbc199821b088e37a46e88dfd0a2e503425b82511bf6157c544421b8bfa11348cc820104360a6c11391b908c22c5c01080190806414a27fc00127d6185441c44718286296210ec429096e13fc2fe85590bf2041c00080b91f2608742268fb900a211c485187731bf23d34a0981788ab313fc10e8429096e51bc083815704ca3f3c69b8f931fa61a943248b7e8a6f11342fe8d8d122d13fe00084ff0a5b1bec8bf85fd0c2e17ac41c44ff8df6000410e84b7012a11962fe861722fe)) (q (ReplayFast.packedGroup 6 0x2e5c0c782d1229e23e47ef84b700ea3f6a090c001096e008a07bc0030002007c03ec0b51bfd01d60a486490d4a2f4a032c001016a111c00183488097000c00f81571ac5008e38282ab076a064c97b85350cc221fa008c6650d8e4d2a001c001016a11342fe8001096e0254011804b010e000c34080bd22fe00442f284bb162e0ccc35e401188da51ba001c04b0022008401180650bfa000425b86170d0645fc2f586bf16b6000a025c02300ca11342fe8001096e0254222804b0d0202f48bf80b900ea23b409787c109760634859885301f101d625b800100ca008c04a804b22fe073c37d946e809717f4226844522d6185c341804b0f8202f48bf80b90bd65144a37812f12222d6c21880f90e1e08040bd8b9e809717f430b868322d6113422280bd0a06117c98885070172073c218924104021192011c0650bfa11348cc8001096e025407b804b017a49d487380750042021c008802308820dfc4898213024204ac099868b27c24a942aa818d03de07ac0d6812921d2000c7cd83a7069619e411e807d0456232c17588e2826704f40f881f5058a04a48148f9b0bde08ac46b412b8882063c9ac817d09020c3419e898b226e43a2090c095000201d4220804b017a03dc2fe808706fe49d420a88f30172019422684b70c2e163c2c6927f031a0484952855503de07ac16984c91f363f4c0a181711dd90486000806500ea021c02580bd01ee17f430b818d24fe49d42f7809508820dfc09e88d703ea04a410e8fd280eb00040259275082a03dc873844d0bfa12dc22288ed1b1601d410d812103e207cc2628190824312dc2fe844d088a012c476807504360004032812103ea4c32090c5fd0096228422688a501ee4664090932f150d048603a870101ee2b0c000804b0bfa113422284b711da086c10c81eb1142439c6108557035e019409980bd0172025430a83a7053e4cc448989070676502413082cd198a088428f8523130d01d6000804b0bfa228422688a524ea03dc05e9199012a45ac30b85e103860cec14f8b168097000407b80b900ca17f42269199012a0484043801900461d9448980bd22fe10540b7804b025604a47cd807502fa2b0c0ca8fd282fb063c37f86ed139215d203ac33919ba45a4848404b82de45fc000844d017a03dc09080190eca110403285fd096e025430b85e119fa124c025818d0e420d1429a8667208612cc5a5807503ea229c0948fd282df000437d8838827b263c09e899b09b6219209ec16f099a21d2095c6750c7904860958001096e17f4226844501ee0bfc4e38121027a086c52c81eb0d9201945be81f102fa45fc15d85e120520e540ad8415088e36b46fd8c291be906562238142832317340c8412b800203dc05c85fd089a111425b82ff024202f48bf8415027a05f410d89c714b207c403286c916fa07ac15d85e1205216841ca815b0256466428a866f12ae0a7c2f48b5303ea3f4c2e683d5032a15947e64195880a0acc5e382ed177504ae7cd812b0aca15ac7d5417d8df6048209ed17f082a12dc2fe844d088a0bfc4e3919900021be429582bb14b2166c0fa89b3067245a42e6909119b904ae04a8f8f1a9a3e5460491ac824317f4226844501ee000430b917f0bc220e415d40f780ca17f42269199000212dc04a812124ea02e4218812b00420044220813d01ee49fc345821327c24a942aa92d703d606b4001834a81ef04f493a84b7017210c422685fd08820d5438987190022008405e90ef01ee07c41d480fa81ef11044aa8011004202e42fe844d23320b149e980f7205246e40fa82650252235c1158f9a827b49d425b80b9086211342fe844106aa1c4c05e916b0c2e04f4346817d031e07a4952855482fb17f430b868d089a25749b792a5226e07fa09ec44112aa0634008802101ee07d4112412ba4ea12dc05c8431017a17f42269199088a4b1c095821b027a07c418281af25ae255c82493d3008e06bc0ca412b8bfa228493a84b7017210c4963844d088a185c09581f125c204f6262848714b104ae25b85fd089a45ac93a80b908624b1c30b8839088a466409e936f017202f44da812b04320e6407c412ba4ea12dc05c8431017a17f42269199025604cc0fa817d0e362a340cad2d716a6255c5629408827b011c9e98ad282430194000818d04c604f40ca80872052089c09080010172113405e80650bfa12dc04a82c52086197c15583a7025243a47cd81171ef23d5444d8d64858b004401083a701f90656113812122fe12dc00080b9086211342fe84450df60aec201821b14b207c41138065024211342fe8445027a40a425b80010df645fc05c843105760aac2018a59017a09945a98d3703d607d41ca843b032a2ae41629423152a33c2162c4471b9d06560ca8f9a843312dc92b8a58840317f422684452332011c100829b08c20c4410c903326b904f61138121000202e405e806504c60b140c6813d05f3157426b413d810a021c25b81ff03ea1bbc25f813c858b18542fe844d2332111436482bb16fa15740c68047064e2bdc0cb89e701f9098e37d8120845701f417682e711fd089e3828121800201940c684b70bfa185c1138839045607d4090422b896e17f48b58617044e20e405c80bd04560894155936e844b004401089b511ae03f41128d37043b229c10e422b8bfa11348cc916b0c2e12dc113844522fe) (ReplayFast.packedGroup 6 0x92c12a8253196a32a4023938c802304bc01e801103d64c4c82641eb802204bc2268089012a41340cad45d129505fe5699028802311342fe812f0182004405e917f082a428c3b9803d22f24c4c0bc8031088e035e7c9882f1f9d004602880c1089a45e40978089007a02540bf895b24ea035c20a8773017e00449f483bb02f240c4442417f818205fc2fe9179111a06520bfc09502fe04ba0f4c0891b96200c444417d811a111c1e1415782ee2222097c157025e107c93a412f825e45fc20a8157202202d405c827b03d233c46fe8dd11bea05f481841e982ae04bc490803d287e1134023818d05560c9c73393d322d61da48e74157825e02e405a844d02ae07a48bc817b19e237442fe917f006a49dc20a9197247e37d20f4c12f007a45e493b8e67237a04b20bdcb8d1b9d05c60c6813527aa12144bf869926c2083c28284fb0a02044420f84b482af02f4097c12f02ae00f493a842d012a1b7405f4157825e49d42168415012a49dc808803d12b6113405b8c791bfa50046fa8cf10022035c6e88773206104be01e86dd025d052636e803c828702544a5412f825e00f405b8dfb18f2370c22685fd2332025403a8275054e22346fc902922d638042b1868909ae03a42bc84450ce22df4949847f08d636b40b58143022e04e49258cf0828741f45cf842b09f904be04a8097889a252a008c5fd1192004404b412980ce2c0a04bc44d0bfa46648dc90088123166c94940759282252a01ec00100ea0244479803d1d3e3b8c04b8129025749fc195412980023c8c3719108812f02444798001007a3b8c74f80751bee02d43a98f22807b024404b80bd007a49d420a9277202204ac048927f012f00f4044807500ce025405f945d012e034e2238ea0812f024401e808911e601d40338095017e517493a841506b244240d4403d812249d420a927711e601d403385fd012e04a406983b7016e39bc7498e9d1cbe3a8401e80d702d6068475487b31815025e0489275082a49dc80880bd016a025a069c0750066024493a841524ee4044479806701a604a405b812f1e523c840f48f16825f024493a841524ee40444798075221205c40bd8ee0825316fc6e140d3812201d42fe83b702ae370a048c0750bfa113400080911d3e3f1406990a91dc6032c19540d3800202447e28e9f00ea37dc05a8f230286401c7e1409180ea11342fe8091016a02f48bf9277082a10ac04b812901a63a4c74e84911d49034e03a844d0bfa42a406980cb02570eec8268075089a17f4422825507f104a62268091016a02f493b917f082a10ac04b80750bfa3e547dd84911fa9034e03a844d0bfa3b8476b84911dd1025e03a844d0bfa36546f48df51bfa00cc0a4409180ea019c0488089012e111c3e68ea0812f024404b835900ea0f94018812e812f01d4048808900ce1f32048c0750bfa11348cc809719363a8c7378d952492069404080b70f1e1e442228e9303da243440880911d42158c2a38707055e4fb431b902922d63aa42bc8689256e4a4c4734091a2f249dc0488ea51d3a42dc12a92352035025e03a85fd089a466404b8129010202dc222812b1e4e3c940698133a4ee3c82069cf17194a01348208ec703223c1c06991951e2504ae03a80b70bfa11340408445233204cc803812b03d649dc7dd41eb999601342068ee703223d3c0698932826700cc07b8fcc812f01d4019844d0bfa032c8bc927708be105404b8f271e5204cc1b84075800207ac03a853b24ea10b40f88d27016a33c40f9c44718d107c603a9275085a49dc6ac88f31a3210346834075800201d40f5cd5b017200040598df7065600047918e9f089a17f40658ee3081a51347db407580ea030468340758bfa113403a81eb018205e20f5c0cb24ee4e4468c816d1ab226dc6af4075858201d48bf842d083e356203ac075089a17f4028917f082a10b48488d5f1a4e357438390cb034a06b62b191c280eb11342fe80cb035a4e4468c8d5f00ea349a0f4c17d105d073e14393ea834f0a9436241438bfa51746388142812f11342fe941926d6442491f8ef0801b000406580b9016a33a467a8cf70186069c93b827b012e1e34a4b9213055633b40068cea835f22ec78d41ad889a17f493b845f019610b468d8cf31ad234a40618167016e460c62d906a832b11342fe8537113224548044191855a1b120bec0d70ee503de430941881af115c07b9275087e035a0bdc11908364dac884803d0ef23b5c7728eed121a05d498341719f9e243c7de416fa88a4daa0abc4570a0649dc22f8df5082a03dc3b9936a829348fc417414380ce14a2099c03308be105405b94191b8504be2e7941882573c5c8038f94825337ec6e190071bf1048608c81a52492434c98241079c0e49dc70740f7889a1b8c8be40d7882a428a060c42d22fd01d606181670ffd01962d080d68097069495b401f8002356a001c49718261064595400180ca012c001801f01ee041c0008fd11ea63e6412780751f7e10645ed87730fd60d5c6098fd680eb012c08380010006007c03a8ea71fa23e647a98cd319aa112487383811fb63bac20e80c124721dcc7bb9005257e30447eb40758006041c00f804b01ee00047cc8f53049e0a3c7e88031009a047444d806b1eee1dd43b98781200a4f8c4b991b702d9000608380030002007c04a8cd519a63f449558f990242))) (q (q (ReplayFast.packedGroup 6 0x2348f5844702ca191c7e189911f950546000821c804b01ac0a18621000202547e380251e9605447c89467051607fe5cb8f6e82a3000403580251e96050c026815104b6084a0a8c00100d600947a58621012a2784195402580023f1c0188621041632e49cb82531ede3edc301844929223e440dc8a31052a1b5c3448593004a19ac1589017082a09da0a1c04b00023a7a035c00100223f24008844700d63f4407bc7050de101ae0258ea680331c2c00c8214809709bc0a1804b089200dc03580f70582007a035c2c10002356c0a88011009600040f88fc71f923f14035928a82a3004400082c51fc60b14025842102a2025404482c1017e307c2249495009a00040ff85db059a089c7a542cd80023dfa162c04b0842054404a8089058202fc60f8449292a0044000927512f63f9c7ac8cb91f0101ae0a182b900d50b06a26804a8567021432942818ad23ff2137d2770095050e0258151000249dc791404b8096050c0a883588287050c03381510112025405f804b02a209bc02582d927de054465389408287012c0a181511a4d09d60088f2a84df000479141438286012c0a8801101763cac2238151006e03440448f251e2e409445d878d0f020896046937707cd050e02581511e41012e0258011028609bc11280bb1ac5089600885bb1dd608942848cd300023f240288173023209d47eb8be70c7e0a1c2b4857b1fbd09d622586e302dd09be02580bb028616ec028800104de356c68c8c6718ca02140bc82751abe0f34131847d219109d663280011ab62f9c8e282870af63592137c14300960004137832b22220eec028827507ca111c8e2827ba68a3f4a13ad11124ea00dc00084152832111c7e68fc320223f3a137c143222200dc000826f082a4daca0c877306ae3f542158fc484df012c110c45f086e4a7a0a1c01100963efc2238fb9017635640a18f6d057232e40358f4927523ef20a1c4471f7200447df804b009a4afc5298fbb238a3f02025c04b209a050c008804b088e05cc06880951f26413c30e8f708287111c0258ee5009616ec7dc404b802209bc0258143044205cc01b80891f7650e43c687810f5602343699283116908860b980370b764094098878d0f020234143828f26ee1c1476591a71dd104c615b86450261050e00081431f6e00042dd82208287112c0a880890285012e0258fbf1fbe16ec8fe8eea809709bc7df817300a2413c0258fd7257e3dda025c04b21a6432a137c26f1f3609d47cc8f8f00a247147ca427580023e4409285030896111444f826f196a1274131426f82a20224000809504de112c4a58f9084df00047c88f8f00a2054404480950df2252c936828717ce3e52131c93d215908ae8a58435129504c68058597221901ae08c804d006e409c09887930f1e204c0f6806b0bb2171c31442278572408485042159fee1c2c9fd92c682a3111c1138151042a00447e84227888e085405e8f92844b00441114151888e054210ccce308964dd20a8c151042b064c10a81eb8e0a14d421a845e82a307ac10c804d20461e343c0816d27c60a3c14587ab1ee23b940a88f4c843307ac02690230f26204c15b82d90432004406880950c3a08947e790111eba3f347198fd2844b013481187930fa2095432290891ee108660f88001043208869bb8ee2843307ac00090a924fe3f1210ac219042a10ac20f8415044202f400881eb012a08947c68f8f23a64e5c3fa8f450f2a4aac813422583d600dc6688fbd199e3e5c7f8860b0f1e1fbc8bb8595139a26ea110c219042a10ac20a81eb017a0eec7c683f8843302f40088223042a10ac20f8011082a07ac01b8fbf1fb63e644178773200a0d5c8338fd727b242a4775845d01950856000821500223f2210ac41503d6000410a8219082a07ac05e82a300023e44a3c8f4a8433105410c81eb00023dbc65c8f4b043b111c2c789dd1f8508660f58001042b02f47e38f8d1f21084e0008f6f1f8e3f147e582b90403190c8f441ff8002111c7f041eb817207aa0f9c0011f9107ae05e81eb03fe0ac400880d1012a18740b68d190186460c0f941ff853e00446b18037050238a44e180bd06de34c40b68d191a9a0a3c04680c3056e1dfc8c19001133a49cc6ae41eb8022358c6a082b9017a353414584471aba4ddc4ce816d0d2234620dbc64516d506b637992ac829309540a480052799052615a864504aa0bc49e687cf001209ba095c24f006a07b43de82152825044e0d281ad249100f68ca8e90802300040088113016a37dc09580010022044c05a8df706560044000803d0226439c7e38fc5016a37dc05c8d5b0062114c05e937708be3e447718415036d044e0088001029237dc1958149007a0254a2e88de807b0044000844d03d6044c01e86091f6e07fc7c880b91ab6117c20a8431108a093c5618f4a83ff02f40f5403d822607ac008803d000233047db8f6f017a3e4422389291f863d2c15583c083d7044c0f58011007a00040fac44727d23f0a0f5c01100023c8c089801103fe07ac0fa8001002200f46608fc51dc605a4969884883ff044c01e8095053207d600881f180020caa0f5c0011f6d044e0a48112825f00046fb4113800237dc008d2770021015609c818306520152060c42d027200fc24292f9241a083c08980fa802304bc01e91790bfa11340608011199e32ec632841b108a) (ReplayFast.packedGroup 6 0x21e3448603010e1884002809520220f3493a928107160f4407485cd1c0103a635d84e9125a155a045c0bd0dae06e434482950c06021c3108005000238546e38c7f0116383c1e685db1b623844a1d928107160e5c0b5864307a22aea045c005017a00046e38e150e12044c05d8cf480fb3ffc896406b8f2a44f2031c2ad216e0114301893724de131c1c782fd124d012e20d8902803f0dbc0a591288017001400580b51b2a001405c8cf1006600446ff8095202202f46fe8de928ce19149848ff11f1a0a1c6fa8793082a1c2c7fb8813108216544058ddc80170014008807d001602d4114400b85b202e409a895b0022001404a800b016a33c47f8878f0fde40445cb8dfd1ba2519c86b9479050e37d420a88410e15002e002800b089602d463c8c7b19e23fc43c687c523fe37440c6832721d208cc45291b8801702d46ee4005888e03a407880630096022c002801f202201ac005943f1ee23f3c145946681d3018c0258005003e111c00580bd287e3e4a005c00b01e2018c0258005003e4044225806b0c42025493a8951082a107c080850326f60cb40a880e91ef23f044818fdc82a31214281937b12b6229422288b7002e184c2ff826309d613a42d5830d065e0cec66785d113b6099a080c063083e10540788005003e40440358f7102023f3a005c0f100c6012c002801f2022112c0358621010a4fe428788a51ee23f3c662927500161054080c9031f7103c6002801f0dc6001400f80870c060f3495f80630096022c018901100d6188404a80f103d202f45cb860b135d03c6002801f010e180c1e692bf03520544002801f257e03c42238005003e4afc025808b00d6188404a8cc3198e3c9408080bd0f022e5c7c980251e9903c6031808b00d6001400f910724ea1e3c20f84470fde03c20a8c005003e4afc03190110775012e0458063000a007c808844b00d6012c93a8415083e326c64e8e9d1d4a32b49cb89031d2639f474481b915a61932045c04b000a341c0028179000a4fa400f406383e2001400f804b00024fa474f400b883e1c2c031844b292a1284990855307ae1c7c99490df10f1001605d800b085a0014025808b24ea3a8a06bc44b2721034e79483e11fb9022e00580f7001610b4002927507c9002e00280011f8a000402581f51d3d001600080051f22002c002800101723c8a005c0050016015600881f2801750e43c687c50f561e0415b81a50392001429d804b00020254045844701a63d2c74f8fc300aa09c40fc800b25fa3b8a02ac00100960014a1c878d0f02069422380d31e96188402a40d38096000486e802502d23a7c7b78fc3262e3b8a045c621000a012c000828f05163d2c02ac001012a07fc74f402580723c3a002c00502a2111c07b8f92800b02e40028025088e03dc7924025809639ba002c53b017200440258095000a0094143828f0516084c64d8c9d1cfa3a2402084c7210a2662012c01f000a012c06980050022012c0448ea7056e4ddc72f83e70d210016002801101ee088a002c1a501120adca1c878d0f021f1401290dd051609c42238005011a279407b8f4c804b50e43c687810022025422380f71ee200945cb828f1e9900967b88b9700aa07a40be401f8116035c00f804b088e06240128ca11cbe44ac77240258096111c01293771d410096025801f01ae022c2238189012a4fe46648cc5017a00940d38d1e804b007c9fc804b01ae022c0c48095057a00920c4ced71d264fe47c941018062013402580010eea1e340804025804a0fd4035408b80d6007c01280d7033608549fc8ff10f1a1e04018844701160234147828b1e9a46ec7b8408b888e01ac00f802501ae06240cd821527f23fc43c9881305b201343108089012a059404594671f9e10ac10e86471fa6117c3598435017e265488f81ef20e1087615b91eb0c52317c1258595288e3f4a10ac01f01ae066c9bb82138096034a0cdc04b1cbe03dc0d44189803e035c0cd84470311066e0258ea283133b9c9fc8fcc81e3435c7dc40d781ae0094078877f200a441c60880bd1e4d03c606b80bd0312012c737818901e20094026801f00d6433c0b493e30f1e0a1c3f7804b0e0a49dc936845f20f6105475291d31d39062607880f7003d03c600f80d7004a111c0358fcd18221e3c3c887ef102203c47e78171a1ae49dc7dc40f1888e02f479293a304f5035e223804b01e23a8403580250062111c07881710f1e07b4149801f0c42062406b8f4d19720a3c1278f7123da191c6868fd281af04d40c689e91cce207c0cd801b24c6035c4258fb8831303c41fc41719fe230447d540f18112025405f801f0096064c0b880f10e0a4f4415583b50a6a11f4283928f193a46e20b8c193003e00940358189248a05c20c4c151031210ac0f5c19303d5062602594231cfa012c1478549292247b48cf86471d8505460258e92804b009400f8143a4ee3562012c02518ce050c895817882870a4c6af81430f1e1fbc3c98813004a007c0358621017a353415b8151085606246b287090c8e4c4ca0f85611ab906264be817882a30adc02883f70c4235842cb8645080218b429e8af88287014403590251abe35348658188804b012c683401f803e01ac0128143000205447c882131ec23d2a109c00119723dbca4b81f082a3000465f8031009a3fc415b878d0f0205447a5828f049e)) (q (ReplayFast.packedGroup 6 0x461477d8287012602cc75e8d7b02ea28fa098c03d00d604c40a14051801602cc01e806b028649d420a92091ac2050c099803d00d649d420a9209204a1e3c0f68051001642f436e8ea4828701540a192771f79050e02a814324ee007c7dd414d816635a20a1c00b00aa02cc01e806b24ea49dc20a81431f1a464a0a1c14300a9018e77f92bd1ec500f602a803d24ee3e3a01ec03d00aa002c225907b016601ac0088133012a49d420a8d4d1f2e4e5c88889031d263d145cb8f64807b3e5400fc01f001602cc36e814c803f002c0598133034a158c29d806b0022072404a82b7225a1e4448688110952007c01e82d102fa476c8ca818700c604cc803941d1a41018e168829d23b602cc6898063117e3a141278aeb05d62bca0c3c13303c6436c0ba8e68807b01ac09981a5225a1e4440884a9003e24343c687c5056e002c0598563030e078c86d816502ea42dc36e8e851cd247fc01e418780d604cc0d282b70a7607240058095030e4af415481bf15ea0bac57e418780d604cc0d2912d0f222044254878d0f8a0adc00586dd030e34f468991ff283a352c8ca8d20830f04cc00586dd200e3aa200fc1330ac601ac0d2912d0f2220442a382b700aa004404a8d0d05a2007c5e383d90e0e0bb431192770ebe2c8c5e286b304d5007e09981c90a7602540d2806b056e158c0088d0d05a22beca45912d0f22243400580b303c607945dd8165022e51c485b834504c22c8c5e382e9003e149c1d08bca82fb0f4c89882d4829b04cc6a690071d2501ae03586dd001501ae035817d029a0154008816f889641ec7ed414d826601ac0c3804d27620044775814d00d6106c0c3817d0266112c287816e830f0044753417d802204cc75390071fad053602a927700223efa03ec8b7031a154a035c01100d6358a02ac055001602dc099814d00160004035807d1aa201349d886dd1d2d01f60a68133034205ac41b807d001600048968c0b0f1a1eac3e290390dba39fc75991ff1a1a3a2a0a6c00b0dba05f40a68133039200040358d51233a04cc000814d02fa3a5c0ba8ed90c420724005809500ce401c09f8fa50896143c2cc82d11ece0ae40c389f0829b053400580010312066c0d380b31a89069e16c862100160254954861c833702cc68e4189829a062409982d90c42002c0008b210232066c36e8e608337000404a86dd0c3a3a2a0c4c07d0266002c04080011d9a3d049548603016639fc1e68d35200e3d620a6c07d000205347f8878d0f8a47fc7a5414d801600040598d5a80fb002c972800b016606240008ee300aa04cc00580b7000206840cd8007009a053403e8d50833704cc00093b11d3d063628686cf0889062695e800a826704cc00580010b6d04ce00580b5026606220bec0b7001504ce0358d2702fa3ca413a8ff10f1e1fbc86b813282fb05f40c4c00b016e3c5a0bec00b02fa10ac22f82af20c505f613a817d0312066c652806b0b1a162478a818d0f1a1f144438f06833706248ca800a831b0adc8058ff118c20acc694418984ea0adc7638189283a493c0054189a0223c9a0bec00b02f70ab40af406b8166002a00fca9f171e0764512400b8022001400f8dfb00d6021c005806da4ea10b4294401f800a00046fb806b00da0014155815f003e37a20afc42b15bd007e0af801f017204bc002817b1c4633e4384864721c905ee32280051c024494678415f803e02e409780051eba49dc6868ddd1bfa37d443e8cf080db007c03580b9025e001404a806d056e057c7ae86fb1a1a09940bd82d102f9057e097806d056e0014700853b0e121584323941e80db007c03580b90a7604bc002809519de06247cd87090ac20634215845f086a429c6d587a700da057c168872317990636132817b16e2423445992d516da2dbc3a08b368313007c03580b9000a04bc04a8f5d0df63434132817b05a233940becb230a3a2c9a0a7c0051bd1044e93b8dea803f05f40028d0d1c0205f49e2829f02020694301812f00d6145c0028001012a1c242548113101a20543d58795287237b463b8cef0dd20c5c6d58deb02d605340a78051003d05f603580051bd204bc0be80051b860014a1c878d0f8a37748ff8dd082fb01ac0028095010e37a46e19439034a1e4440882ab0952380437d926d129504be0028dfe81e310ac2c787f080d7001403580111bfd022e0088e1280d700140008df700d60014045901124ea49dc20a8df5000a240c6fe408b800a37ec0029277013a03c4924878f0f221fbc408808b025e054686b8df4825f00149a28dfc820300146e140f1800a02f46e1409d800a02ec678408b800a0694080406b80d600146ee406b8dae1bec0354087800a04ba035c0bd0dae0a5430181b90d124eec00280f1010e273c14182b1004e081c045806b18ea373415993250e1215846e2819f0a8e481404e406b834a052c03584a882970014700408b800a1264045806b020312a4700406b80d62052045c0051b9a3b1c2b08eb8810f03c4310829503724eec36b80bd0116021c86186030406145c00280950d9a0dec24c81bf06ee0e5c0a58c751b9a1c240a88a85038604043b6414b8dae06e41cb837b012a02f414a808b010e06fc07884990c42430c0a541518e122c4454286430ee1052e0028dad1c0205ac3848a848203437c9a740f183720a5436b80bd0116021c074c0051bf5) (q (ReplayFast.packedGroup 6 0x1d691784e517e90186028800d08be10d403085350002191c03a4061801a014422f84370c8a191c030807d800200347268e51214a1acc45540618002117c21a944d017249d4323862100d601b40398061245e14c403ac6f91ca101ce0008e3080db0004725406b8002391a030d44d00c6125c030406380023912030c56700c206140df901516090186000806114b6046c7134061828201e45e182e316bd0146056804d800238ea025c4970a86427a00fc6210a7615a4572401380023922008c34b0d2e036a006c0011aba02b4724400b80fa1112002c3eb11b50006006804b000210dc63840018022003405b80630392012c04080950002001465a93770026140c4a8893f0015004e000845f083e10ac20a800d00964ddc00280b3016e018c009801f1aaa345c9038d4e803f0034031845f000210ac20a8005016e007c01a86dd009a3a6ca0c8fb0809b007c01a80130002117c20f8415000a003405b806304a64e5c8da8f9e8027000422f842b082a0014008800d016602dc031801f1aae3ed45f08fb28017140c4a880e904c61112002c001000a002c008800d016631cc684804a80170014000800d0096117c20a842b083e002c37c8ff51a11002e009800d0166018c025801f0416002c9048d6d04be014495f814c80270034059801f041609b4494825e801700340598063009635246be92bf00a235ea002c01f00161524002400b803e218491c400590c2007c1278035009a000400880630096003404a9413236a1dd43b982190f5600147c48cb300c20d5c7be40058022018c025800d257e0a84301915701963afc48290391df90006008800d016602dc031804b003e082c0058005000202540098fa91ae6093c01a8861247246d47c292bf1fcd018e006804b0016025400f820b000a018c00980b5194e3422031c00d002202d4795404b8096018c0058d5c80c70044005800d138a018c03992490f1a1f14035800d003e002c590805123fe046436e806c80e701ac031800d003e002c03980751642046493a86dd1d6901d6006800b138901ce039800d003e002c20a842b083e51e405b8fad272e3e72039c00d003e002c0008fe124ea1054a3c80b71f4501b67468d0d1d75018e005800d016a3c92025c0b3001b01b400f820b001a021c0028c79009610ac95186551281012e110800d801600140008095009600440028dff00c601b40c987050a6a10fc21a80b9262649fc0028073001a339a039c14f00c6007c03681930e0a14d421a854880db002c0028df880a30144a1c4063802200146ff81010016001404a806318ee32d46f780f726ee364c6d5806d1bd601cc6f8844b00e901ce0618167000a0a0449a8f9b1a1a3392036c3f70225018e93b82b7003e002c00280631c0a40943c687930f8a1f448ff8de11a1a38741f0864722160bd470b825120223862031c2b7003e001407b937700da136404d878d0f561f148ff94971bc636a43698d90807b112c4a5401f803e00f4031920300e503a624e88a0813b1e944d587a52372475a049c6010dda186a045c6f912be186c7fa909d294901ce05b800b1f2602cc0058d5d00e6002c7f8878f0fde05c4005817b1f9d01ce008806b80163f42031d203001600047e1405580e625d2028c7931026191c15b8c5e807b002c0028001012a00f4025c3ff011500f600580051bf200140318de900d6015415b803d085a018c0088005012a4e440259275086e0b4481287930fa2204c0288bc70126052c04e876f20c64cf414388b327ea1cec5ea409d8b2e41d4074409387ee1be483f80f10ede47245e84051800a1914028406b80aa001403586470c8a49dc705876f18fa257a035c055056e00f405c842d00c600440028001012a49dc0259275020e371416881a515fa4ddc0df405980b2121409c906d084e196471540698cd619642c5938e807b00f40028cf080c700f404e4055802204ba01ec011000a37fc01e800500a31dbc4ee403d807a012e14d8832807b00146ee8005007a053c43e92771be900f601e82b9000a0a9463c804b0af649dc02680050002041c1008e0a807b16d40088005003249d420a89031be9006620f8018803f00146e8801f001624ec7a6401f803e00146e8401f816e002c7a680111ea6007c05a8f06803f02cc7a7801f0dba39f200fcf451a6250e4090878d1eaa1eac37c86d324f23b2a005c00b016e01ac02a800b003e00f402890110166024c7f8878d0f8a018c0bd806923fe3dca034c05500a2404400f8f4e80c7014402a800b00c641ec21b86b3007a01ac0598093202210ac00f82a1277a2464151861b0b121b9c25c811716423d3a031c00b00c64654031805105460154808801f1fb200f4035800b0266015415b80510166024c7f887930fa2404400f856f07c2191c86d82f5049e3b42031c03d00d60254005813300aa004415b80510166024c7f887930fa24044215801f05a21b740318647177e0f840e48131125e0bd403492e31465018e005813300d6007c01e805500a2404436e80b301263fc43c687c5009a3e2c76091ff2762018a098cbbd0c8e3f62049c01f00aa01448088d5e80a301ac01e801f0016050c81287930f1e204c3f78051012602cc09890d7210234346a3413180a2007c7ea409380a200f40358133028640943c8890d056e007c00581311fda15bc1f0864721b6) (ReplayFast.packedGroup 6 0x944683878725724e920d3c39f0a69068604e8d630272020c47681a11ab9027609c81c5034e04e404e81c5815633c204ec09d292e350204ec1df1a9a080c09c844f0106319c63287050432349c0e28d1902d22dec69882ab00d206a46838037018602343bf878320021e6c8758d5f114a43c404e84731c82356a10cc0af0271080e09c844f18ce3194145828f1a820df469841c583be353409c844f0a120714145882b1a81071628481df1a9a349c09c844f18ce31941c0882b1a0e35040b98037011a1e1c3e882030c8a191c6b08d650df20712101c1df1a9a0ad417983e123fa35920efc0b10271071616c8d2721ce049c20a842b027235646ad80ab19e2071400681df1abe159c24b880910b5077e0e2800d027202ac678895d11de05946a08b7b10ee34c20e2c139034302ac18d418991422d5a093d407022f011405f409191e61c0404884d6820f2b8c5fe839f1759035e9f5812d2051001600280d7202249dc0be80f5010602ac63c8ccf196a111c6328cc5197632b44768cd281af035c002c127022e022408082d9000a11344a5830f0622001484d8101020e0624216841f024e045c0448ccf18ca32bc65d8031051626b43ba84470f02331407b8224832345341ee4189a2fe0012093c0af02f9045e08980ab18f1044e022814c820f45e4002c005020332d407ac0b102f90016002844f20f6334c19d82d9067203d49e282ce81eb198c00282d9067219a4392833b065e02b413480f50202045c1718bcd0c462f12080cb6b16d2188c5b840f5800a02ac33180f5015a04046408ce118da32b466d4101800a02b4337833d0cc603d425a83390cd21c94667833b065e0b641348645024e095463240f5883e4f5a002c2d9067219a4392833b067a062408082d5000a03d40e281070226198c0d086450ac6227457e8b0f0c4e2c42083c191020e19a435986fb201d068616c833906760b5408081130cc6191408bcc3d1886189c5e340058322041c16c833906760b5408086690e4a0cbc05c8117000a044c33182690c8a09545c18b790c4e2c92002c3390cd21c94002419185b20ce419d82d502020624334872506220c3c384864717aa0fcc6444187808a111c0a64185a43a0e0c1e780a6825f190c05acb8316fe1ca45c040558156011605a8073008a0154157916b0e0240a405a844d010217f4222919911224f04949857909ad011602a85fd18e2004c02a85fd010204bc4508203008a0abc8b586ef20524fb422691990166054c0be8143038615bc0908253016e0134132864916d504be10181850431011602a82af205217f463893ed016a11340408445233202cc10c8045016e46bc57b819115a601cc09c8119025e06160bd81a100d904be0978185029e077c0c3405580aa050210cc6dd0295066ea118b8716320bac59b4055816e0152099ca231436188c50e41318102020c0a6408796861cb45a04055816604e436e804d055e02cc3108087026216d43228255026602d491a80732382018c22490d101fe107c02a806b027e066c00940ff8c06473407f840e82670abc0598087026216d4132804d04aa1884168885702e208640a94131810e013415780b30c4204c410e8133246a05c40a9828923fe093c3e387bd20f64e048a3413385a204ca10ec131016a18840a5812100e640440368d0d0c3a050c140817a82630abc31081310c0602d40a5806b00e6186c36d8d0d0c3a1c140a1817b002615ac0b3879e82670994a118e5702663d4410cc289162504c631082d1010e013415780b30296215c0b8815300d60a2408e8a25016a04fa043c04d0262086432381210286163c0434219855e02cc05a8045216e188426381310432057c0904131855e011485b8621098e0134098821d24ee018a10ec04d055e011485b8621098e191405a80b3043304fc10c413190fa4c24019813084330b44039918110ae28ca02ac5170112015210ac5631431084e05a8072840f2c340a141b9837204e20cdc56d0336297a101c0b30271080680f847b0c2d07fe2e5896883f3488492090f083eb17f482e41f3854e187c93a83e9017610c42f5876083e3026405f41ef830603e20f1c687076106e620c8062835301a42518ae90b2223620d3c44700190696041895282930a2c0a441a18ac61b4c0d187a8800300044b0419b8002248a0c9c001191d06260008c92830f00047174185800238fa0bec001191905ee0008e2c82e3000471b4153800238d20a7c0011ca905360008d80829700047134143800239420a0c0011c9d04e60008cfe8267000471c413180023892097c0011ca504860008e4c822f000462e411380023252083c001193104060008c9681eb000464340f1a8861b4a04dc12b0f05025600d800f01e9021e37d82af0c3d01f626e807d184a1354527407d89a2134c5354075800249d428b8067017601440308087012a000405d80870a2e019c030845f086e10d4a2692750df2186c298853500ea01f42b38c37092e391203ec0010166360403580010176021c28b806700c2014422f8437086a513404480b924ea188404d87270df241fc30d822b26f6270403a84831c8a389c03e828702ca00dc2da8597011a47243c3877f187a30ec40990010a7e14f4315862d0da62c3c71b82b11c5a054c3368a5c8137000404ace510c420f8438485692189021e00092751c95))))) (q (q (q (ReplayFast.packedGroup 6 0x184109814d184600dc026809d004617f48bf87b127c63b3c3c1806b03da107c417806280470184039809d0242052c109814d184601340a08cad00c601dc133828b02e203fc0114077809a04840a08cad00c64f8c090804d04aa1e0c0f691ef24ee01aa032c04500ed01860e4804500ca018403bd45d012d01860e4805702960184032927700c602740c9817d02824444090842b1282049a032c045029a015c0a58061013a05cc03681c900d650ac078806302f622e405b80be80c301140a6817300da01940358061089a17f406580f102f50186030812101760504022814d02e6013432280f102f6062c4b682d110ae2aaa032c42d22fe045a030c42f00c245e408b4061808a05340b9806b0176046c02680f102f61c148fe88770286054c8d489310049015e03081130112015c225821d11da06548bf814b043a01ac4e8811b028615c481e886a80c3006422586c10032112c9c8812100ae044c0a58141003201ac93a84150846018c03082910099018608d803702e6140c2258061011a1dfc3c187850fd61e6c48683fb1db61254003855501ba067c87e406188960a2c458817080af14ec07a40418a661c0c29c402180ae090c0108e8102f6019401f80b3017202ec0a6807300820aac12c404182d201340908245096e054c133802504a21e1c3bf87d10ec60bdc0a18041028216a40318221258201b2020c251004a1e1c3e882f702862dec686817080430084032823f096e015c03d80850102033c03080770172108c05d807f008204840a5807302a6013408d8251142a134450f4077810a019411f805701ca01fc02080b9017604840a5806300e6054c02684170236094450a4061896e0194010807b0102033c042812102960184031841700ee292405c811b00e5018625b8065004201ec04080cf0a2e021403384230e2e02ec0a0806100f9033e19983450d7e033c071917f0cb6196487885ab095e494a072c081010a01ec0108065096e038c03bc423096e015c52c810d00ed038e211805706660d14067853122be01de03b89ca810302cc040814c810b12dc0714081888e004a03dc021096e01ec0718131010a020405c8817033a225c42684cf111d01ee010833300f5038e05c935e819f1a0435f407b888214c421c84b708be01ec85a813c8043019411f8245096e0cfc1a280e3084612c405c80bb00f601dc22e80730042123407385ab019e02142208443024a06f49a588cf0aaa1f5433a81a6819f12dc2468345048e11a424780cf0d164c6a010c0650172038c05d842301660534039845d00ee01ec25b824300ae0cfc19d8347068a3a040de8021048e039407688fb0afe15e4222852b0c2d03b625b833f068a06f4010824701ca032419993f1048a410c625848b0b561a2c07683ef0d5e24940ab814e81db08843ac8b7d0c5d008611f8245004211043ea8125119e0e841cf83990a6a42bc08140e38172038a073c66b0cb2123a071c0e7096e038c9af40e7866612dc03293f1068a039c96e84c281cf12dc1a28f0924a5038e11f8057016605340328243068a3a0401f807f264e03b407180e724a649d427340e7896e4b74073807302d205ea032c065017201ca032c0b3029a111c03241f385c22d32032c0670486091411f8065001a10bc08bc075028103d6039821d00d902de22488eb013a050400c807300da49dc035927701ea02dc09040f5824210740188a5313c205c40a9828d04a625ac3ba87bb23f6451a05bc11f24ee11240a187090c86246c5b288728033044c0c380130112087405f9275016e140c225889f003216d421880f51281006610e8073016e16d400c806b016e49d420a8141013a045c95f81c782e205240264117882a16d400c8031257e045c37c91a112ba05940e390510d0a1afc1f682d7060e0a1c152808d02a61e0c1298222822f16d400c81f91236050a05bc187013a09bc08b81210026112c22f8415043a02dc0a680730062112c22f842100c609b411a80630ee61fac3d184950e0a4a7c0f98601116d045e10e811684df4044090426d824209ae215806a81ff0a7c224841f16c603fa133c04d051e054a131c2e505c22c7212fd1f502b5058e0b1801b24e1096e300824a8053020c0029199207e0aec2d2928d0051092e041844f088908ce2fe8c4681d303a437c931e844f1fa41639487053e4974015890b003a4c0a112cfc91ede411c7a540ab888e089c055811f046502ae0c38225044e02ac056821d1bee095416c85b50ada37fc32281b714be21b42ad4233844a061c0558df68453145c2b68625281a2952113c187015608741df4225830e505472d80ab030d088e0f6896a843b02bc0c3821c84431c4c412883b0c72110c302810d10410876057927f002503a649e80050896140c22280e912b108664e9834a8407269c44141fd8cde00144c541df93f227fc3a189fa838b0d9c1a98374834328640e2842b0342287c3a48a1c834306845109227143a1d3c50941c5838a28743a4874f143e1d5c50941c5944206863a18a1c82f316bc31c4087810e1d1c39d8b888273020c436826520921fdc02e81fd01c503c60d180f0821751bc61f409d80aa33c40bc805519e202746b1813907ba02c46a685fd0342357c6338c65015e142410187af0e0a525c9098d271a32358430b909d1a82068c0b48585136a34c408580250072) (ReplayFast.packedGroup 6 0x20d4c00d0c69065600688708327456c0004191a10e00020c7c7e90001062e4188000830f06cc000417d801a085a053c0a700010286050800080bb0174000405b80b600020bdc45b000105e60098de882e3004c7d1416780263e420b1c0131e2d05860098cb682b3004c7ca415780263e4a0a9c0131d25037e00680de829f004c7cc414d80260b3a0a5c0131dad051e165800082870b240004141858e000209ec01307dd04d60098f968263004c788412585860002090c0131f1d047600982688237004c13040ad815a0002029c0530001045e00982648227004c7a2411180263c12016c00d005904360da8000821706ec00041038362000204fc09f0001028e0518000814b029400040ff8026370207ac459000103ce22a800081db113c000405f80be0002074c787247a1e0a072c2550bba435a071ca1f1432130450b40a9878e0f2c054823081bb004c199833f07dd036600086fb0321025e0008605012d033e81485fd03ed032e00093e5014d03060098df11c3e378c71090471bad02fe0008159014d02f600992d100d902ee00080130146091412f40b9a80e000205bc3a5000102ce00682ab0351002e000800d089e140c00540af815e0002058c0010d3a1a7c6668cd522f649f466840598a76370c6fb81a30ac60162054c60502f102667a78f070ad23d5204bd4330495022608e8f22810b02a4000408381b20002040c33521d901fe000850f036a0f440b18e8280f72fcc55e807b0e8e1cfc5fd407b957a2ff43a68c5480eb26f43974073a0de1a9c0b0865722cd01b60008335068206c406d406b864607ba034c11f0ae2297a032c06514d628742e28a6680cb019450d85bd143d01962e085d714d1018e2b0856b1e650186000851304b501666fd91ad1be9015e00080ad027e366c0ce8057000202b404e80b1023227ec4fc80590ade474202cc9f9082a38347f28fa30096077c3a489f3038a27f202bcead088e3662028c41b1f1d011602284b7009b01540114045843a0d642238045043a2a6a022c013008a3e4a025c2eb05da49349f140458002087402280ad013a047c25b813f11e6143c0da848d1fa2012c52f8001015a027408f8013036a08743fe8a57141a07542668a430ff629aa025c6470c8a3f4c7e787e1255e3dc45bd8f4c808b0004056821d096e205c044819d1d42046c0098045006e027409f89f513f627e47c9848d13ee13344fe804b084217c47dc89ef046a0ba44dc404b9f9e0274767825505d60b7c4f789f323be27c2022c001015a3a8408d821d0112067440b84b7027e12344fb84cb13f100f68a280008047000424680ad043a37e409f8dc3045237da010c001001a06942ff8459114a140c44f800501d1007e0d78dc680330004056809c802702c4000400d8106000600080130132004c05c800100260504217806700e6061c03a800c802700f4022814d003e0274009806b00420064011806c804300f404e8045029a004c00f806b0042008ea1580568043000401e809d008a053400981f502a6007c0358193006201b407a85db11e608d40b8817b0eea0a340b483b28027004c01e809d07ee007c03581b90002013400f806b007a01140108c1300da08740f84021807a013c00087f50efa504c5618152802702740008023007a0fdc022814d003e061c00c8141032601ac0be804d002601b40dc84972856080c039824f031e43d40a9814305464aac2b2864722a5000600f804b024205040358021017202f4000402180f6008c03993e900f6012c090803d003e01ac20b81410b2e0fdc022814d004601b424b942b0ace202404e817b0042231c4a18c34809717f403d803d07ee007c035804b22fe10c405c80730ae2159c0a181ff00d9012e03d8705024200f400f806b082e113403d85fd019605ec1fb80230c2e11dc383804b27d201b2025c01f00d600f4022814d092e012c404804f00e602e404e4021807a0fdc01085b0807b00f403190e7024100f601e814100b201ec2da801f004611342fe80cb00a207240c780bd08be013407a806101e61be443d87150cfe0fac0f181aa80c316d400f81430d4a1594324810a80a301eca2e804522fe02fc2118062807b01ec01e80bd007a007c05c806b0003027410e8045029a000403680511a1a071a028c1430c8616d4624403d8c42011403180610a4a008c31080610b6a007c04e803f007a494c8e586a1028e4b64035862100a216d43318045029a00842d6807302f605c40b48b7b00d2054a02cc01f00d500f601182990649007e0c380130046121400f818f104e41ec01e80130046007c9ea818f090a2d24107403d8026008c00f818f12fe141409a821d090a13ec280841f096a044434c401f802601fc0328141007a016400f80bb0031016601184850176027493b812122961be4031843f0a824e5c0a9401f80ca05040908073028601b4321801e807b044c0448023090a08ac0328113011200f405f8023007e10b40608059239500f60898089007901fe808806d0026008c9fc902b22f2050401193f9037e121421584f7000a2594368820700e501f649283910dea07640ed8a0680f7061c0094023830e008c009407782ce03c2030c045029a02ec05b40238046018402bc0bd00e5008e030805700da052c039802321ce018c05c809d27fa09ac0f5402380c201cc05c81210296)) (q (ReplayFast.packedGroup 6 0x7241318019023e09a402c8415083a37ec00080031bfa059409a81c51866031c05d81af04ca067c40a87b903c901660e482630026006408f8269000602f424a80591bf600046fe8165026a052c0e3877b0ef21f44486880103ca137c0cf8473035e1a9c94a82b106f637440d282ee817b072413180130032047c1348c7b036a03cc2108c79000237f40b281350296071c06392c30ef61de43e8890d03ca067c0d786a7132a0ac405d837b0a220bd4177810f0ce2192414381ad0419000e0e482630032047c1348dfb000237d409a800308e609da02cc1c904c612dc00c811f04d20164917800104ee04d202cc4b710d2500c0e482630026006408f826918f603b42108c33038a37fc2d1800102ca04d409080bb1bba02f412d82b520be01ac0a68bb6800307241318019023e09a46fd800108e601646fe841d02961edc0d18dad03064a5404e8a9080b337ec6fc8019026601646d64133800211cc0e48dfb1bf2098c00c811f04d209dc619813304e509de6fd8df5123a4a546e84273884206bc0da819f092a446202cc11f096e072402c81a30842446424a81b482670724000847304c6004c00c811f04d231ec06380a3039237fc00c811f096e03b40c192950d4e02ec6e8837906f641bc1278213017a051409f8132800300641318dfb023e000c6fa805f1bf2004c0768001186637f420e814b038e1edc3ba877b0ef2067c0d187c50fa2243440080a703fe26c427082b11bba1a8c40286db22d60a1c17b830b04e500060e4801904c6047c0098dff04ee37f40a58645185a297c00081b684ef00641318dfb023e000c8738df484d312dc00c848d281a047452a42638ada159c70b42559452289c1768a10829b0d9409f414586660cc40a64023837623cc48f802280cf019c218413f80ce0512024c06700910476033813e8237019c08e411780ce046a04ec067022d00fe01f809c80a7014c04e402982f600a2129c17b1b19065e30a819680e71a74039424985ba098a048c09103bd02ae05580128463001498f408b800a022a054c33f0151032e21a80ca81a7034c009415d897a0572113c17b04d1086e7678012841b40dc009412792de004a05ec33d017902fe21a80be80f3052c8f8400180f20002056c0ad024d05260a4801283fb00144af41c791a2004a0d2d4a1002506360a591c082f3052c80d406d867a01b203fc07f116505b6295821a82cf05ec118416380aa1dba0b0ccad0025056643e801282af0174124415381ea06320a7c17b2331043e02f810e821b04348b7414b84aa004a079c05f01e6104a09acdad1b8605ac6e5412186f6031c0c1857301761a9c21f828504b6153400ac01524cd044e301829f0c3103c6301820c81cf10fc84a90ac802707f40ab80f100260564010c1bf0041004e07381fd02ae03c4056809d01da41ec09a801300aa05e49bb80f702a605b4090804f0e0a0584080853b0296077c06b909d050e0c541298112829707f40ab80f126ee03dc0a980ed20f604d40a580ad013a039c090814f21ae1fb43d586d302c503c60788163815e058a078c16700aa05e40fe81570e0a039c09080f102b24fa498d90f102a6052c23980371c821e743bc8235003103c6073812128560062073c1fd02ae03b40b0810101ce056407880ad00aa02740bc80af02c60e040a5816901ee059c4b187b50f024b4c9f140f183fa055c382815301ce05640fe815700aa02bc0bc816302e64c6c0a580f124ee059a073c05f03fa055c0768101043a140c93b80ad02c602740e381af23f2064c02a81a90356063438f8179006206940a981730dfa47f4878814b08e6039c921838d0f3a1e1404682870c3d06960fe8157034a0584080822713aa43c2113c1fd0df2055a0e3c227038d07860cc86fd12b9071e056809d24ee059c0e3805502f1071e3d98797021a052c0cf821d02c6047c0fe8157034a0584080803102d207842b881c7234211cc4ea924302a5089e086814b033e400410e816303fa055c81c93e902a507f602a844702f100e601c80551be901c6076907a8073006401c80af1e4100e6826824f00720a3c0768071197a32ec7db80b712d61dd43c08381011a05a47704071a09a4fe41278039051e03b47708169011a1e0c0f6886100e1039632280e4837306e42ab4181810e060209cc33d03f90146018828f00a103a611381de80a303a401240138026014200fc013003d00360068f6880030004009813884eb003436a421984320002093c013024d092e1258000830b06140004029805200020c4c00d031106960d28000844f089c000426f801a0ff20c6c00d0319004600880008253004c094426d80261daa135d261000109a6006881c84cf003488b4265a2920002130ce1b0001097e00688fa84b7278c000425993420002128d2bb0001091e3728000848b2fdc00042438f5e0002115cc27000108a648580008447003418042218b72000210bc7fd0001084e00990ba840f0afc00042038c8200020ffd303000107e6009892e802f003400b41f7a952000206dc0db000107d600986aa83e3003445041efa31200020f5c0130ff5078e0098f4281c3003407041df87ba00020e3c0131f3507169eb8000837f003447641bda3b200020ddc8ad000106e687d8000836b340400041b3a20200020d8ce590001045608a8000835f253400041aba4e2) (q (ReplayFast.packedGroup 6 0x1a6c2778683108614c436f8181213a04a2004c727004203b4382927700e200ec13380b9015e015400380191b860014a4b807b01ba239400482ab0b16058c04980e3029604bc6414009818204a42b48c4c800f1c140038727001249dc0388021001600ee096915c801701540049377015e1c1437883e7004201c4003872701da099c058800b00f631441cf92ad0c36024c2ff82308017002438280b9004201c400380b10e4e03b413380190026001427785390a624a74956909d10860e7ca118180801302e400387270e0a00240df90f127d2002c328867d010a01ea004c70526ee001c00c80130e4e02bc07694970012099c01d88f9008207e47fc803700a202142c68087174a0a2c1478f3e810f0214382861107320e7c1258539012a314a042c7050c2e187c21f81a680a31c142f5836727b64a72020c72710ce01d42f88087049e026201dc72701da00241339377015e525c38281b1006e219c7358279253900de0fc8d0f289e029a004c727000a1c142fe81df22d64574121946f029e0aec84e825300f616941cf89df0d1a0102003c013015e525c0038f13000e525c3828cb11ef247f400c80b91da610540b48009050e0a3c95683c11e7e14c474488f908e6030c08c81091ee90026a4b91fd1da605a400c8cb1000a03b40048f3f055602cc47c808b1d123dd410d8f6e80130064018949723fa3b4c0b4808d0f0607b405c8415049e04ac4b5858503fa3dba003c019001200dc00380050e0a02142da814b19b23f7c0ef81bf00764574096909d1dda161493b8f5502d23f2c08f8050810b002401b8007000a3f7c1218fdc800f0a2c00291fd003202e420a8007010a23e412190e71ea63bac7df824f02d210ca042c0b9082a006401891fd000a1c147ed8ee922ba08ac0b485851ea2026c04640078e0a3fd400c91fd051602bc0028055292e001c10580850b0a185c8ae81fd253a275411283e704363a9a003c019029602e420a87051fea47f400280ed000e3d4c77582ab016605a40458ea704363f22003c019006200140df822b1d963d3c0b4808d062a1dfc003900125f9021600c814b017210548fe828b015e015499f812b0f7e1e0c3bd802512d605a41f380f71dc500de004828b015e001407680550e0a02148fe801901723fd420a8f2b0bfa457411585851e0e04ac0fd87830f8e0094138816507ce0ac429c825f0af24072004c009006d02160578f2c806f02bc00c80b9082a052404288f921ce3c1c79091ff049e0dcc44140098c42001407687050012006401b91fd01723fd420a8149027203dc0f0931503322754240825f20fe19942bc8589201e04cc9f84139815e01541f38ea516f623e473e4037801204e401b8eec827300140768cd907023aa201bc009000a03b40b48b7b19b23aa40598f5480130a2c01b8173011a1e1c3c187cb03da40640048019015e42f420a80ac82670cd435b84af01e6019a087c10f1e410406199836b046617da071d09d263d02160578f28808708f408d403f86da04fa017c17f03bd00160578ca5008607bc01f8005065e02bc19e8019027e02e402a808501c6108409c81930146027c0ca802f02020c441878c791976327c11a81690eea1e049f18287051609f465740e3823e197419d832f0cde0cf408d86bf199e052c03280ef01c502160028cbe8087001419780af003202e402a865d00861afc2108ca5197e332c63c942b1975010e002803f015e0064021832f067a04fc05c8415020219a432e83390cde0c3c186831301da02141ec86fd0c1a403c0e08cbf1696123c0cc8095231e4a6c0538287056225a42c28ca9049e04ac3e782ee810b0014057801900860cbc19e813f067219bc3b090710ebe02145a58cbe810b0014197803f015e0cf400c813f0cba0ce4337830f061a03b4247852f02da398c04a81a90382029a021c66906721c84197833d027e0ce409e865d0d7a040465f8ca519ae047c1f08a4714861cc4522403f807e00141978019067a02bc09f93e1197e3294021811f14a9010e662855f0ada332c10e8ca4807f0014099804300a600fc0ca4043800a04cc9f0832f067a0c341898085027e03ec0218cde810b021466f4133998a32fc23a8c9a815302a41e4825082430cbc19c813c821f10647914089811239ba084c14b0f31031e1b1811a818b09d40c240bf92ee17bc8b640bd85d6075416e8afc817704241b684ed027d0046023819507aa08f408d821900220314109817d0c6617ca000c0011bed01b62f3806c80e7216403981f317d101ce17182e5166101b611f836b023501ae59e87471701016680e857920aa16bc02e80be8007060c3538379269210fc00280c702860d3c86f859b06520572000c0030392000409a8059000207340b281c9096e004c1f08e0107b2098c00c811f04d231ec039806b1bfa01b40a580a301760cd41a2811b15e102ee0e48263003231ec08f84b7002609a402c83e11c020f64000816500e601ac03680a30176072425b801300b20f841ec82630032047c1348c7b000238040b281cd00e601ac6fe814b15e101b600c8dfd029612dc076806d017644e459140bba91a4acc04e406b818e31e40768421186606d40e28dff0176168c036825b0242417c0358ddd291a0ad442c4073818e31e400c8415083a07146fe859d0b46167c03980bb04b61ad437d875a80b3) (ReplayFast.packedGroup 6 0x234628403b8042000c009872725aa037400680f11a1e06bc2be842b0162018c60082e318dd000e3938121011200340ef916b0cf60aec1cf8c51000600fc01d8012807f001c8ae857903be163494981e88077001c39381df0cf600348b5839f18a20aac1c3915d00aa008400c9423173e02d435386491d6d000e003872703be19ec006916b073e314461c82ab0042015400c80891b860004009802b02d605d401d80b50c9204d46ca80031bf900ee12781291b1e000c6d3402b800e37e2010c0190e4e09b41b2800d007e052c01d80510e4e0f24052806b0e861cb439f8c5700560082035c72704da0d6c051809517ae01ac62a409587b21d2426d8be3020a0f8c0834051814601445e5806b188101460518051179230fc035c2e30025014639e8c010e7a1a4c393826d06b60d940a5803b069a0f2405280a317be2f1c1848257046e2e8c1cf838715ce2f9406a8223077a48ac2a887d310aa30da01dc03b00a229c43a48a6c80a31d0c39f8a6a807f1c9c1e4800d016200ac0528021849617f407b400d8e4e03b400c80af00aa008402890b3007e018c006806b012a026406e81f906ce038c7a3814d078a1af49ed80a7035e19b432d86730d06006c007801d095a16cc07d828504fa0e7c21f808d15522b5c5658acf15222b545598acd158e1b0c231862704710266393802100a200fc006806b02210256393802100a200fc00680d300d7218c0c5849a801b02bc01f80ed0e4e01ac006811080d70d9c136403f80a20084057872700d600fc088810b0e4e00ac13080ed0e4e03da01fc727015e00840288055003203b401f809501ee1c9c057806b00aa18240a0818b03fe080c00e836d04fe0e4c03e8098812b1c9c057802100a201ac088403f80d603b4198812504d64f6c053801b001e00fa035c1f906ce07ac071826d0d7a155c135825c80a3001c01080af00320014076872700a201ac1b381eb01c609b47a383c50aae029c336818b08a24a9c05d84e909f204c2035c0070196008403581ff003a08a402d818b028218240288013015e0014076869b04b2081c1b6836106f60e4c552809503ed032e0358051004203b4393811107a202e4274845101ee21bc6038949035501ae028810b00d603b4393812c80d70144051809f00421824065826080a30084076872700d60144069c18f004101ae39380af00d6038c391811080d701c4010872700d6218c1eb818b211901ae010818f022200840928331015e03b4393826d0262029a010c021025e04ac03581390032052c057872701a617ac05641398032052c5f881090bd602e2010d15d004101ae0358b6a8267091c01580a6825f0084057872706ce07ac7a387668257004c003802100aa02bc00c80050d361c9c324916b22ba077c2fe82870b0a00cc126834f057640740a988f315a60ac40c487711ea2508c8bf841502561e0c3e793e305de0f846e140338bfa30cc93b943a804304bc19f80330e4e02bc68783cb079206bc07680a70262003c00d801906620d04002869b0172146c215814d21661af407d865b131606e403180210266298a010c0af00420062099ca5f0e562992098c01900261c9c36f820f0d060e24a11807517062e043968b6a80eb004c01ec6490c8e3f6a019c12f06620154057801901da1c9c01980750172099c1eb83d50356146c0d7801b001e004c01f86490c8e05ba019c007025e0cc402a80af003203b439380330172099c1eb83d50356146c0d7801b001e004c01f901109ea13a410780fb007a06746cd8aa4807f001c0098331068242cc01f86bd01f6196c022898b1bee00f442e819d154904be05780ed0e4e038c096c0f7022300cc03ac73700e9042600380af1e5215bc7e740ff97d61cac5f640f78446054c38f40e386ce04f2061c0c301fe04c41468110818722ec6df82891b790306003801f02ee05c41478f568167004c0d28f3f05163742058c9a31899026e00387e680c7001ca188063000e50c479c85651e610266003809386b2370a046c00702ca0d42045cb9b0e69022619b8343027900ce01980750e8e1cec62c40878e762cf2042c4e9017101de5c18b6b0e761cca019c07517fe1cb45fe40099b2a00cc004406f8b3a0712028c00d10c6062a010d181011100266fe8df5031a37fa003c70500aa02bc003800926ee1bc493b80710172008400c84151b8637f46fa8dad1b2a37ec0a5804f0da600cc801806e8013001c057800500aa525c6fb80190172370c20a800911f2090c2108041802637d46ee8dd11bfe013c01a91ff06e6264a004c70500123fd400c8007000a03b402a8051008200d40198dd101663652028c007001247f402a8dad015e370c6fb91a1262a37ec03b8d948083001c02a8df7015e002400c8dc3017210546fe81270eea1eec3bb94971bba47f46d687051fea001407684731c82365405983c113aa374414386a920fd0026003805500123802005ca4114be0bb450c4009800e02bc02a87050e4e00646e180091bee047c2b8800b2166010405c807506060ec40cc90e11482298c3a28a5e8083002c004872701720144732400b815e015400380191b8600246fb8571023e1c9c382800b03f2053401dca6314be1cf4530400b8e0a01ea004c7050172002494e808509de01ea004c727004203b4382927700e200ec13380b90032001c00280550012)))) (q (q (ReplayFast.packedGroup 6 0x27401e8067096e006c1d183ab075206740cd80d121be068401383e10e9e030c58e402796522bbc59a81d30245006e5488a970e9e1d2454581eb1531003e003800f0d3a005402a80af000a003400c817b00061c9c0ef81330036016c02e8033250a0cc401383ab007e0672019c0070bfa407438081df00921a7400288f30a1622042a5847b0af2166c8b280cf013a014a007c01500aa0014006801902f6000c39381df0bfa407409980e900be006c007805b00ba004c01983a3075604dc1f880b300ed00ce013926702da0d7a013c69d0696045c1e58aa4802b001c02a80af000a003400c817b00061c9c0b2803307420e540ef85fd0dde1c048cd806908ce08043388073002a407409980130b36006c007809f013a056c0294015800e00340018033072a077c0348467013617f4100870123360014377867100e618540b28727243618cc08a85830366009c00a4073800e17f40b28055015e00643b3834f0146004c2cd86a7013a00f4039877080d3001c00681df233600cc00186150e0217f41ca83a7015e0e8402a8005003201440348767174e051c03d8d9b01220274009803d1d6e01ce324807280f7059400280030e4e03e486f88530b9901a600381df02ca05ec00187270266486c31988f31102366c998858280a3001c0b28055015e006c007809f02b6170a019c00d00aa00cc07480b280670034393805100d201d481485fd006609341a74069800e014402a80af000a003400187270d3a077c8148069007e135c5cf921b0bc6004c03bc07700f62e641248b9080f70bb44844077963a2c4c1728b1480d3001c81481df00061b1c34e801911e6142c0e18013013a01a203ac08b173a2ec43a58bae80a3001c057805500a2366c393808900060e740b28005001a00640ef90290bfa1bbc0b381f5027a03e41b184670386004c034c03d15261dc2028c727015e0224001838b02ca0014006810d007f40a404882f8801b006400680b8807b508c009400d800e000c006803f015e01540288727007a10ac009806300ea093c78383e1000201dc5f883a3074207e47fc8ad1174601a406040778026093c3238f5280eb000c5b5935116e223843988b6c807b004ca11803d00e701dc001406b815e03b403d40518006014430a800d007e087404c86ef000a183c07a80170a162a1c0099423011a01d40358b8306ce021c0cd405180061c04377800d007e087404c808d06661c9c04a836106ce0db402886b90026508c93b85b100ea02c405283ab154a28749a881d900e502c600280a3028a2cb48fb40a5800e508c16d807307c215bc58f8b4316722ca459d8b150c4e08447af407380aa08746e18f2b1e4205840844051801a00fc10e8099011a02541b38361000601548088113028a439c00980730bca085c02882db014a3cac7838647087a3c4a052c0070ade15c47e14051800e1bbc002821d07560144552858318964cc46cd4073800e004c089814520220db41b383610666087400185f700e604042d9810f0c32312c1f083ab01f228e40228e9e812b003401f821d013202341998095014a17d430c85fb084208ca052c09500061c0401f821d013202341998005014a18648559365094e03ca052c01328460254006803f043a02640468333000616c403a85d1167e2dd458e8f51073a084459740998e4e1a6c04485cc811b000c39380a50119025604a8002811b000c04680958742026203dc72700f5023601f80030e4e023404a8099014b1f9441a4099807e173204ac43f043a1c9c13691f6811b000c002872703e21fe441a806a80f709b47a380a680d700fc006801300ea508c5bf94b1170500fe00680030e4e1a7445986c71d06225403f86d907a206ac10e8c070672006c007801300aa00fc335866d0bfe092c02987f905b652cc03a942323622cf405e80c280a7001c1d383ab154a02e46cd84f102da03f201fc69d00061c9c4598e8306721b1c01f80518e02184c0f88670807f1c9c0018e83067e22cc0d5805f0b660ce419880130d8e301c07a86d9001a1c044408017007e01d4a118b25163a0b7459e403f80061c9c3f285f4801b000c393800d11663a0c0d5833f0662045c029400d8032027401f800d0b9900fe3938363015e037408b8018800702bc001803f06c61c9c06e813d0032008443b8116807f004c01f805100aa02bc1df4051800e02bc0288f2480cb099c0d580f680a3004c01fc3e1016e006407680030e4e01ec1b588430c3e4574155809d022e0cfc2f880f701fe2fa2010c33f0662046a006c5f10171000e0578003001a01ea001c007001a008400c80550006004c01f8065042e155c058814b00a210ac27194230ee231441cf839b033a46fc2758ab080a3000c010803f00ca47dc285843f001a02c42ab82170026006439381f900a203bc4c5834f035e108468782972845019693a8002807f02e439383cb01ba000c076802101ee00ec01f85fd203a307430b4051800e0154022899f033a2b9a01fc0030e4e03b41e580f702a607d409080890c6618c40d48189000e000c448801300aa008400c800d255a0e7c573803f03d2370a01fc0070ee219240a5806503962bca01dc05f044e06ba001c03b0006004c39392d50032003401f8075284602d201fc02101da1c9c00180f11a1e029c00e801b25aa015400682ab255a25dc8df83850736) (ReplayFast.packedGroup 6 0xb74023804303ba075c5d183ab15a1010e007804314be076c4fd404381be0eac514402d801e2f1c0ed81dd005900ce105800f07b60f7c06882eb05ca012c0ed81dd009a00cc02180df144900ce172820b001e0f6c1ef80d1074e087c02883190066037c515405180061f4c3ec884710361c3434a86450c46193c3258587179d013655780df146d012e0018bcd171e2f141d386230fae2eca01dc3d90012002c008801f0032004c25b80d10ea200ec02582eb05ca01345e48b8f007e0e9c5d9404d8012006425b80d1001e07741d58b93144a00fc0758b8a8097002406884b7003200ec007804903ba0eac02582dd1fde28cc01f80eb1769012e0688bab145200fc0758b94809330fc5e3803f05ba2f7c1d38ba28077003c01d83a7008601240ed8bc705ba2e8a024caab05ba2a82021c00f05d60b9454f81db171d00ee007803b05ca00cc01f8bc903b62ab2019c033001d00ee007803b007e2f7c0ed8ab4807700ec007403f800623c418f85b50416027201dcae103b630fa019cbb303b62a8a008d32b003203b4021823d11b61acc21581170142028c008400b803e004c1ec932b00161d7c01783d5006e028c00781db03aa00cc0048005007e028406f824121bd00ce0518a7f05da29ca017c00f00260f64017400b803e003c00983d9001600be01981db154a0eac03b82e7005d002e007801307b2012401d81d1008e002a024c0a3002600fc023c4f5017100fe00781dd03aa011a00fc01900260f643b086b3003e010c1ec875d07aa1d84359932b0012001400783df006e076c0ea81dd0142028c01f8047941a0bb4500403f800612dc06890df264e090407080df14f229d4541851908f100de01b803b80760bb401ec0a3160d00ee0518af0806f0024002800f07b207440e6800b21be017412080df15220bb4568401f87b21d84359875d001e0064009801f07ae00841dc81d5006700cc17682e5164500ce5e382e116d500b655580df1465007e00f80ed000a0f6499580db001e00643b086ad0d661d7400481c90066046c04e805d0476011c066802d243e032438889cd0ce100ce00f83d90ec21ab43ae932b00120014019895b0e220884338820502ad00ce00f83d90ec21ab43ae932b0012001405c906509d2039c125901d20e5007e00380ed000a0f6499580db24ee1d843598033003e0d1408185b1012e16ba019c3d90ec21ab43ae932b001200144ad87110a9e19c42bf824a803f007c1ec932b000a0d2c07680db001e1d84356875d0392020c05c806120ca459c64885a70ce100be16e82eb1649007e1ec80850ec1007600380008013001c0048055001e006400b801d003e00bc01980371f863f3468692af285601247dc806f037900de223801c8067001c00781c9002e006402a8013003e00bc8c0811d003a127c1ec84150096297c4fd81d5033a283437d806102aa061c3ae81df0e4900be0038045005352dc7e1401f80e2002200ec00f00aa002403880288013001c02a800f0032005c1ec801d0296007c6fc8d95023200a493b86fb017200248ae916b0ec217f42e582ab09ea37ec04e82148053001c0268000803f001c00c801d001e072402a849f002e007c2238027800e00c40a58fb9009e106c0c68315039e3f4200fc0070032007400781c900aa127c00b84471d42001c0098d0d24ee3dc418e8fc2803b001c02a9368802f000c00b801b80aa380200bc00700061b2a007c0af001d005600284ab0d61003e0038055012500360038fd0800702bc001800f073a00341558015002e003c39380dd024202240068003071649bc1ce82ab0e021bbc2c7860f2372006c076801903e2065c01b80c712ed006e2c781df005e00a200bc007001e1c9c090808900060e2c1ce83a3001a0aac3778055244e005c2c791b9003605ec0ef802f0152065c237846708d619d406b81f5231e06d45d28a5900ae007a00dc0030c1e489c3938121011249bc36c80ed049607c40cb846700c600dc0288ad8802f000c007839d001a0aac00ac32122da01aa007c007001a0aac00180550e4e003c561858f01da02bc30c85ff21ce0054808822d045e173403f8065003a02fca4183a920b50056007800d0b1e2b0c15580030e4e22cc00a822d0b990056007800d0556057a007c00f001a0aac001872701da001405780170036023c00a869b1086083c41a819715a625dc3e181450102029a00ac0150b99006e00b843f24ca003200bc00d0556003c00a80ed00061c0439380171272173200ac019000a03b400187270d3a22cc7418065004225e45698016801f003415580030e021bbc39381df0bfa40a4002919b15a600a406b903b048a46ca006c003001a00640028055002a003c0ef85fd0dde1c043b3834f0142051c00d8027074e0eac019859b013a00f454e8a970e722a2a019c18f069e08245d3919b0032000c393867108ce11bc016804901f2437c4298abe804f006c007800d0bfa0d3c0c7800300aa40a42ae85df016601d200dc00d001e17f41a78003019e15142ae400f800e003400a8013001e18c439380032436028c34e80af000a00640ef87010a16220405680270ff2244c80883a1074e0eac0b68ab92662483c2f8836d008a006c03e824f1e15009e003800d002a004c00780af0e4e000c90d81df015a028c01d8147151a23cc29d814302821a7402a80050032)) (q (ReplayFast.packedGroup 5 0x129437d8d0d00224574010938b003d00060058055001e009c6fb856d023e072400180091bfa049c3bc890d0002001c011801c800731ec0018df7004e007493a826f0df634349578415084200142fe8040804f01540578dc2800f001c09a4005800a0622012c007173d008600381e2803f001c7b8401b800e3f3a000c00103cd00560038fb88023001c7a6400380063802007c00700aa37e2005c0030002001c005844700263f4c7e18fb9015e3c948738fcf029601e420e877b0ee61f443b18d0d1ee20a2c0a482ef1fa20ac44d28767035e3f34383819f0ace151a005c0af088e001c79280071f86000c0038013006250ac11a87750f023f4c7e68d0d008a3dc40dd828b03d24f8a004c41d1bf90006003800f0032005402a8017002600046fc803100163f342b3942b1f7200247a6828f049e34347b880111f9e107409381490eea3f443dd938b01b100460038013001e30cc2108fd1036a47fc5bd84950f9207343704009800e000400780551bf2005400c800b1f9a50ac7dc805f002e00241ec83270df64ebc0c1801a8017001c02a80011bf2006400b8009001e07241ec81bb03d2002c7a6832700223f3c013805f0df6006a008c0070002002c7a692af002d002e003800f039201540008df9001206ec0f48019006233240098015023e005c1ec80250f0607b411a8079007200447e74001800e005402a8019002e002c00783d9088e000463d801f002237d420c80210df63c3468680408043005c957801f800e111c02a800b001e000401181c9026a00542b68019002e00241ec8dfd083a049c3b987eb003e1bec7868dff02a2017c193801a803f006402a8dfd0296004c04e8a91036e066c6ff83ab1e19006e0768d0d018a0eba00ac007001601540144011884207142d181b500de001425386eb0029002e001800700163f4c22380030036002e0048019096e034400783d90026002c09d86b70ec20044172801f005e0d7401081dd179200fc5d94021946a00fc515401f80120064009801105da0bac1ec800b0d6e1d8409d800f265612dc068801f0042076c0ea8033005a27bc1d58254805b0d7401f802c8067028c507402d81462812010c01f001204ec1988019096e034401b8a6106ba00fc51d401f8662003c0048019096e03440ee81d1006e0d740518b09007e2bfa008c009001604ec0078011003e07740e8803c803f003c52f81d501462832008c3d900161adc3b080090276003c00c8013096e0344017804906ba077451e803f14d5002e004801900260f64995800501da003c0e4801f0016004401d875f11b601b4010811b013a01741a2823b019a020c29d8033005a) (q (ReplayFast.packedGroup 3 0x4c0048563000219146ff4001801600140a58001002e01c45b589810139002e2c280070a76001402a80030002005c05c841524ee004c0388df501ca37fc00584a5000601546ee8007000249dc6fa804f015e370c0158563000a052c05c8415002601c404e8dd101662dac01a898d2825002e2fe81df0322050402c8024800f00140018001002e02e420a9277002601c402a80070b0a37d46fd80e51bfe17f42e54007802e343400b80d90012001c00180551bf50026001800e800f00140018055015637740ac8dfe800b0154001800100e237f2001c0310002005c93b8071088e006c00a814b02c205e400687750f76) (ReplayFast.packedGroup 0 0x19002e002c06c8007000a02bc02a80031b86)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33960 : (runProg 6 (evenMask 217) (s33960,get4 s33960 0) p33960).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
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
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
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
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h8 h34 h38 h72 h94 h98 h104 h112 h118 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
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
  have u54 := (R u118 Z2753 118)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33960 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3729,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z866 65),Z4921,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R Z1791 u33 33) u39 39),Z5750,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u118 (R u101 Z2734 101) 118),(R (R Z7000 u34 34) u98 98),(R u118 (R u101 Z2734 101) 118),(R u118 (R u101 Z2734 101) 118)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4132,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1092,Z5070,Z1092,Z1092⟩,⟨Z2150,Z6082,Z2150,Z2150⟩,⟨(R u121 Z2973 121),Z7209,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4356 u120 120),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u72 Z1239 72),(R Z5261 u112 112),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R Z2275 u112 112),Z6748,(R Z2275 u112 112),(R Z2275 u112 112)⟩,⟨(R u118 (R u94 Z3202 94) 118),Z7394,(R u118 (R u94 Z3202 94) 118),(R u118 (R u94 Z3202 94) 118)⟩⟩,⟨⟨Z702,(R Z4574 u120 120),Z702,Z702⟩,⟨Z1487,(R Z5413 u120 120),Z1487,Z1487⟩,⟨(R u121 Z2529 121),(R (R Z6891 u34 34) u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3373,Z7613,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3818,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z924,Z4950,Z924,Z924⟩,⟨(R u104 Z1850 104),Z5780,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2806,Z7029,Z2806,Z2806⟩⟩,⟨⟨(R u72 Z332 72),(R Z4176 u120 120),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u118 Z1131 118),(R Z5098 u120 120),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z2201,(R (R Z6256 u34 34) u98 98),Z2201,Z2201⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7251 u34 34) u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z584,(R Z4408 u120 120),Z584,Z584⟩,⟨(R u94 Z1344 94),Z5330,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2345,Z6778,Z2345,Z2345⟩,⟨Z3260,(R (R Z7444 u34 34) u98 98),Z3260,Z3260⟩⟩,⟨⟨Z726,Z4616,Z726,Z726⟩,⟨(R u94 Z1541 94),(R Z5469 u120 120),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2627,Z6915,Z2627,Z2627⟩,⟨Z3432,Z7656,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z973 91),(R Z5005 u112 112),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1902 101),(R (R Z5848 u112 112) u120 120),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2858,Z7113,Z2858,Z2858⟩⟩,⟨⟨Z406,Z4234,Z406,Z406⟩,⟨Z1187,Z5148,Z1187,Z1187⟩,⟨Z2229,(R (R Z6544 u34 34) u98 98),Z2229,Z2229⟩,⟨Z3103,Z7286,Z3103,Z3103⟩⟩,⟨⟨Z614,Z4458,Z614,Z614⟩,⟨(R u91 Z1388 91),Z5371,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2392,(R (R Z6808 u34 34) u98 98),Z2392,Z2392⟩,⟨Z3277,Z7494,Z3277,Z3277⟩⟩,⟨⟨Z773,(R Z4666 u112 112),Z773,Z773⟩,⟨(R u27 Z1570 27),(R Z5552 u112 112),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2654,Z6934,Z2654,Z2654⟩,⟨Z3512,(R (R Z7740 u34 34) u98 98),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4078,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1036,(R Z5039 u112 112),Z1036,Z1036⟩,⟨Z2064,Z5972,Z2064,Z2064⟩,⟨(R u121 Z2937 121),Z7181,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z488,Z4296,Z488,Z488⟩,⟨Z1206,(R Z5187 u120 120),Z1206,Z1206⟩,⟨Z2249,Z6674,Z2249,Z2249⟩,⟨(R (R Z3182 u30 30) u54 54),(R (R Z7353 u34 34) u98 98),(R (R Z3182 u30 30) u54 54),(R (R Z3182 u30 30) u54 54)⟩⟩,⟨⟨Z669,(R Z4528 u112 112),Z669,Z669⟩,⟨(R u91 Z1424 91),Z5392,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2438,(R (R Z6844 u34 34) u98 98),Z2438,Z2438⟩,⟨(R (R Z3316 u112 112) u120 120),Z7557,(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨(R Z799 u8 8),(R Z4720 u120 120),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1626,(R Z5643 u120 120),Z1626,Z1626⟩,⟨Z2676,Z6965,Z2676,Z2676⟩,⟨Z3589,Z7818,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3749,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z878,Z4929,Z878,Z878⟩,⟨Z1811,(R Z5754 u112 112),Z1811,Z1811⟩,⟨(R u101 Z2742 101),Z7005,(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨Z247,Z4148,Z247,Z247⟩,⟨Z1096,Z5074,Z1096,Z1096⟩,⟨Z2162,Z6118,Z2162,Z2162⟩,⟨(R u121 Z2977 121),(R (R Z7217 u34 34) u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4368,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5295 u112 112),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2311 101),Z6757,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3219,Z7402,Z3219,Z3219⟩⟩,⟨⟨Z706,Z4584,Z706,Z706⟩,⟨(R u94 Z1529 94),Z5417,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u118 Z2568 118),Z6897,(R u118 Z2568 118),(R u118 Z2568 118)⟩,⟨Z3380,Z7625,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3825,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z929,(R Z4962 u120 120),Z929,Z929⟩,⟨Z1854,(R Z5789 u112 112),Z1854,Z1854⟩,⟨(R (R Z2829 u39 39) u53 53),Z7049,(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨(R u72 Z381 72),Z4184,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R u94 Z1138 94),(R Z5108 u112 112),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2211,(R (R Z6362 u34 34) u98 98),Z2211,Z2211⟩,⟨Z3075,(R (R Z7256 u34 34) u98 98),Z3075,Z3075⟩⟩,⟨⟨Z591,Z4416,Z591,Z591⟩,⟨(R u94 Z1352 94),Z5341,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R Z2352 u45 45),Z6784,(R Z2352 u45 45),(R Z2352 u45 45)⟩,⟨Z3265,(R (R Z7449 u34 34) u98 98),Z3265,Z3265⟩⟩,⟨⟨Z751,Z4630,Z751,Z751⟩,⟨(R u94 Z1545 94),(R Z5499 u120 120),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2639,Z6919,Z2639,Z2639⟩,⟨Z3441,Z7671,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3881,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z985,Z5012,Z985,Z985⟩,⟨(R u104 (R u101 Z1985 101) 104),(R Z5852 u112 112),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2877,(R (R Z7131 u34 34) u98 98),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z441 65),Z4250,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1193,(R Z5161 u120 120),Z1193,Z1193⟩,⟨Z2233,(R (R Z6548 u34 34) u98 98),Z2233,Z2233⟩,⟨(R u121 Z3136 121),Z7301,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z618,Z4474,Z618,Z618⟩,⟨(R u91 Z1392 91),Z5376,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2407 u39 39),Z6814,(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨Z3281,(R (R Z7522 u34 34) u98 98),Z3281,Z3281⟩⟩,⟨⟨Z777,(R Z4678 u120 120),Z777,Z777⟩,⟨(R u91 Z1585 91),(R Z5569 u112 112),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2658,Z6940,Z2658,Z2658⟩,⟨Z3522,(R (R Z7752 u34 34) u98 98),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z161,Z4090,Z161,Z161⟩,⟨Z1040,Z5048,Z1040,Z1040⟩,⟨(R u121 Z2100 121),Z6002,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2941 121),Z7187,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z496,Z4304,Z496,Z496⟩,⟨Z1214,Z5191,Z1214,Z1214⟩,⟨Z2257,Z6715,Z2257,Z2257⟩,⟨Z3187,(R (R Z7358 u34 34) u98 98),Z3187,Z3187⟩⟩,⟨⟨Z673,(R Z4540 u120 120),Z673,Z673⟩,⟨(R u91 Z1428 91),(R Z5398 u112 112),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2445,Z6851,Z2445,Z2445⟩,⟨Z3331,Z7572,Z3331,Z3331⟩⟩,⟨⟨(R u72 Z805 72),Z4728,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R u94 Z1647 94),(R Z5713 u120 120),(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2683,(R (R Z6972 u34 34) u98 98),Z2683,Z2683⟩,⟨Z3620,Z7836,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3754,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z901,Z4937,Z901,Z901⟩,⟨Z1815,(R Z5761 u112 112),Z1815,Z1815⟩,⟨(R u118 Z2786 118),Z7018,(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨(R u72 Z287 72),Z4156,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1122,(R Z5081 u112 112),Z1122,Z1122⟩,⟨(R Z2168 u98 98),Z6146,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2982 121),Z7226,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4382,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5309 u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2320 101),Z6762,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3240,Z7411,Z3240,Z3240⟩⟩,⟨⟨Z712,(R Z4596 u112 112),Z712,Z712⟩,⟨(R u94 Z1533 94),(R Z5427 u120 120),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u118 Z2585 118),Z6904,(R u118 Z2585 118),(R u118 Z2585 118)⟩,⟨Z3386,(R (R Z7645 u34 34) u98 98),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z933,(R Z4972 u112 112),Z933,Z933⟩,⟨(R Z1868 u98 98),(R Z5807 u120 120),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2847,(R (R Z7072 u34 34) u98 98),Z2847,Z2847⟩⟩,⟨⟨(R u104 (R u72 Z389 72) 104),Z4202,(R u104 (R u72 Z389 72) 104),(R u104 (R u72 Z389 72) 104)⟩,⟨Z1148,Z5116,Z1148,Z1148⟩,⟨Z2220,(R (R Z6412 u34 34) u98 98),Z2220,Z2220⟩,⟨Z3094,Z7276,Z3094,Z3094⟩⟩,⟨⟨Z602,Z4434,Z602,Z602⟩,⟨(R u91 Z1379 91),Z5363,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2376 u102 102) u112 112),(R (R Z6796 u34 34) u98 98),(R (R Z2376 u102 102) u112 112),(R (R Z2376 u102 102) u112 112)⟩,⟨Z3269,Z7468,Z3269,Z3269⟩⟩,⟨⟨Z761,Z4642,Z761,Z761⟩,⟨(R u94 Z1549 94),Z5507,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2645,Z6925,Z2645,Z2645⟩,⟨Z3449,Z7678,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4054,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1002,Z5018,Z1002,Z1002⟩,⟨(R u101 Z1995 101),(R Z5863 u120 120),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2924 57),(R (R Z7136 u34 34) u98 98),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z459,Z4260,Z459,Z459⟩,⟨Z1197,(R (R Z5174 u112 112) u120 120),Z1197,Z1197⟩,⟨Z2237,(R (R Z6556 u34 34) u98 98),Z2237,Z2237⟩,⟨(R u121 Z3143 121),Z7315,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z4496,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R u27 Z1396 27),Z5381,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2427,Z6822,Z2427,Z2427⟩,⟨Z3291,(R (R Z7527 u34 34) u98 98),Z3291,Z3291⟩⟩,⟨⟨Z783,(R Z4696 u120 120),Z783,Z783⟩,⟨(R u91 Z1592 91),(R Z5577 u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2662,(R (R Z6949 u34 34) u98 98),Z2662,Z2662⟩,⟨Z3550,(R (R Z7757 u34 34) u98 98),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4102,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R (R Z1065 u5 5) u53 53),Z5054,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨Z2112,Z6016,Z2112,Z2112⟩,⟨(R u121 Z2945 121),Z7193,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z500,Z4314,Z500,Z500⟩,⟨(R Z1224 u8 8),(R Z5201 u112 112),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2264,(R (R Z6721 u34 34) u98 98),Z2264,Z2264⟩,⟨(R u94 Z3194 94),Z7365,(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨Z680,Z4548,Z680,Z680⟩,⟨Z1461,(R Z5402 u112 112),Z1461,Z1461⟩,⟨Z2454,Z6865,Z2454,Z2454⟩,⟨Z3341,(R (R Z7591 u34 34) u98 98),Z3341,Z3341⟩⟩,⟨⟨(R u72 Z814 72),Z4907,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z5734 u112 112) u120 120),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2693,Z6977,Z2693,Z2693⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3764,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z914,(R Z4945 u112 112),Z914,Z914⟩,⟨Z1827,(R Z5771 u112 112),Z1827,Z1827⟩,⟨(R (R u118 (R Z2802 u102 102) 118) u120 120),Z7023,(R (R u118 (R Z2802 u102 102) 118) u120 120),(R (R u118 (R Z2802 u102 102) 118) u120 120)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R Z4164 u112 112),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1127,Z5085,Z1127,Z1127⟩,⟨Z2191,Z6166,Z2191,Z2191⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7233,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z576,Z4392,Z576,Z576⟩,⟨(R Z1328 u30 30),(R Z5320 u112 112),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z2341,(R (R Z6769 u34 34) u98 98),Z2341,Z2341⟩,⟨Z3251,Z7425,Z3251,Z3251⟩⟩,⟨⟨(R u94 Z716 94),(R Z4606 u120 120),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u94 Z1537 94),(R Z5460 u120 120),(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2616,Z6910,Z2616,Z2616⟩,⟨Z3413,(R (R Z7650 u34 34) u98 98),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u27 Z945 27),Z4980,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1897 101),(R Z5820 u112 112),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2854 u120 120),Z7103,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u104 (R u72 Z397 72) 104),Z4218,(R u104 (R u72 Z397 72) 104),(R u104 (R u72 Z397 72) 104)⟩,⟨Z1164,(R Z5141 u112 112),Z1164,Z1164⟩,⟨Z2224,Z6486,Z2224,Z2224⟩,⟨Z3099,Z7281,Z3099,Z3099⟩⟩,⟨⟨Z606,Z4446,Z606,Z606⟩,⟨(R u91 Z1383 91),Z5367,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R Z2381 u102 102) u112 112),Z6801,(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,⟨Z3273,Z7474,Z3273,Z3273⟩⟩,⟨⟨Z768,(R (R Z4658 u112 112) u120 120),Z768,Z768⟩,⟨(R u27 Z1554 27),Z5533,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2649,Z6930,Z2649,Z2649⟩,⟨Z3475,(R (R Z7735 u34 34) u98 98),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4066,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1018,Z5026,Z1018,Z1018⟩,⟨(R u101 Z1999 101),(R Z5871 u120 120),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2932 121),Z7173,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z475,Z4280,Z475,Z475⟩,⟨Z1201,(R Z5179 u120 120),Z1201,Z1201⟩,⟨Z2241,(R (R Z6568 u34 34) u98 98),Z2241,Z2241⟩,⟨Z3155,Z7336,Z3155,Z3155⟩⟩,⟨⟨Z660,Z4516,Z660,Z660⟩,⟨(R u27 Z1403 27),(R Z5386 u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2432 u112 112),(R (R Z6839 u34 34) u98 98),(R Z2432 u112 112),(R Z2432 u112 112)⟩,⟨(R (R Z3311 u112 112) u120 120),Z7547,(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨Z790,(R Z4712 u120 120),Z790,Z790⟩,⟨Z1606,Z5599,Z1606,Z1606⟩,⟨Z2666,Z6958,Z2666,Z2666⟩,⟨Z3568,(R (R Z7762 u34 34) u98 98),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4114,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1070,Z5064,Z1070,Z1070⟩,⟨Z2140,(R (R Z6062 u34 34) u98 98),Z2140,Z2140⟩,⟨(R u57 Z2950 57),Z7200,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z508,Z4328,Z508,Z508⟩,⟨(R u72 Z1230 72),Z5225,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R Z2271 u112 112),Z6727,(R Z2271 u112 112),(R Z2271 u112 112)⟩,⟨(R u118 Z3198 118),Z7387,(R u118 Z3198 118),(R u118 Z3198 118)⟩⟩,⟨⟨Z689,(R Z4562 u112 112),Z689,Z689⟩,⟨(R u94 Z1476 94),(R Z5408 u120 120),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u121 Z2516 121),Z6872,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3355,(R (R Z7596 u34 34) u98 98),Z3355,Z3355⟩⟩,⟨⟨Z830,(R Z4914 u112 112),Z830,Z830⟩,⟨Z1773,(R Z5743 u120 120),Z1773,Z1773⟩,⟨(R Z2698 u120 120),(R (R Z6995 u34 34) u98 98),(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3742,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z868 65),Z4923,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨Z1799,Z5751,Z1799,Z1799⟩,⟨(R u118 (R u101 Z2736 101) 118),Z7002,(R u118 (R u101 Z2736 101) 118),(R u118 (R u101 Z2736 101) 118)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4134,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1093,Z5071,Z1093,Z1093⟩,⟨Z2155,Z6096,Z2155,Z2155⟩,⟨(R u121 Z2974 121),Z7211,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4358,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u72 Z1241 72),(R Z5264 u120 120),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u101 Z2304 101),Z6750,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u94 Z3203 94),Z7397,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4576 u120 120),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1499,(R Z5414 u120 120),Z1499,Z1499⟩,⟨Z2537,Z6892,Z2537,Z2537⟩,⟨Z3375,Z7614,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3820,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z925,Z4951,Z925,Z925⟩,⟨(R u104 Z1851 104),Z5782,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2811,Z7033,Z2811,Z2811⟩⟩,⟨⟨(R u72 Z334 72),Z4178,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u94 Z1132 94),Z5102,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z2203,Z6274,Z2203,Z2203⟩,⟨Z3066,(R (R Z7252 u34 34) u98 98),Z3066,Z3066⟩⟩,⟨⟨Z588,Z4410,Z588,Z588⟩,⟨(R u94 Z1345 94),(R Z5333 u112 112),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u38 Z2347 38),Z6779,(R u38 Z2347 38),(R u38 Z2347 38)⟩,⟨Z3262,(R (R Z7446 u34 34) u98 98),Z3262,Z3262⟩⟩,⟨⟨Z728,Z4618,Z728,Z728⟩,⟨(R u94 Z1542 94),(R (R Z5490 u112 112) u120 120),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2630,Z6916,Z2630,Z2630⟩,⟨Z3433,Z7667,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3876,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z977 91),(R Z5008 u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1903 101),(R (R Z5849 u112 112) u120 120),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2864,Z7114,Z2864,Z2864⟩⟩,⟨⟨(R u1 Z411 1),(R Z4238 u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1188,(R Z5153 u120 120),Z1188,Z1188⟩,⟨Z2230,(R (R Z6545 u34 34) u98 98),Z2230,Z2230⟩,⟨(R u57 Z3106 57),Z7289,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z615,Z4462,Z615,Z615⟩,⟨(R u91 Z1389 91),Z5372,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2403 u39 39) u45 45),Z6809,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨Z3278,Z7495,Z3278,Z3278⟩⟩,⟨⟨Z774,(R Z4668 u112 112),Z774,Z774⟩,⟨(R u27 Z1572 27),(R Z5559 u112 112),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2655,(R (R Z6936 u34 34) u98 98),Z2655,Z2655⟩,⟨Z3517,(R (R Z7748 u34 34) u98 98),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4082,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1037,(R Z5040 u112 112),Z1037,Z1037⟩,⟨(R u57 Z2067 57),Z5974,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2938 121),Z7182,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z489,(R Z4298 u120 120),Z489,Z489⟩,⟨Z1208,(R Z5188 u120 120),Z1208,Z1208⟩,⟨Z2251,Z6684,Z2251,Z2251⟩,⟨(R (R Z3183 u30 30) u54 54),(R (R Z7355 u34 34) u98 98),(R (R Z3183 u30 30) u54 54),(R (R Z3183 u30 30) u54 54)⟩⟩,⟨⟨Z670,Z4530,Z670,Z670⟩,⟨(R u91 Z1425 91),(R Z5393 u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2439,(R (R Z6846 u34 34) u98 98),Z2439,Z2439⟩,⟨Z3319,Z7560,Z3319,Z3319⟩⟩,⟨⟨(R Z801 u8 8),Z4722,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R Z1627 u30 30),(R Z5648 u120 120),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2677,Z6966,Z2677,Z2677⟩,⟨Z3613,Z7821,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3750,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z883,(R Z4930 u112 112),Z883,Z883⟩,⟨Z1812,Z5756,Z1812,Z1812⟩,⟨(R u101 Z2745 101),Z7008,(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨(R u38 Z267 38),Z4150,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1098,Z5077,Z1098,Z1098⟩,⟨(R Z2164 u98 98),Z6122,(R Z2164 u98 98),(R Z2164 u98 98)⟩,⟨(R u121 Z2978 121),Z7220,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4372,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5296 u112 112),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2313 101),Z6758,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3234,Z7404,Z3234,Z3234⟩⟩,⟨⟨(R u94 Z707 94),Z4586,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u94 Z1530 94),Z5418,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u118 Z2574 118),Z6901,(R u118 Z2574 118),(R u118 Z2574 118)⟩,⟨Z3382,Z7626,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3830,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z930,Z4966,Z930,Z930⟩,⟨(R u104 Z1861 104),Z5793,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R (R Z2830 u39 39) u53 53),Z7056,(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z4188,(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨(R u118 (R u94 Z1139 94) 118),(R Z5111 u120 120),(R u118 (R u94 Z1139 94) 118),(R u118 (R u94 Z1139 94) 118)⟩,⟨Z2214,(R (R Z6364 u34 34) u98 98),Z2214,Z2214⟩,⟨Z3076,Z7261,Z3076,Z3076⟩⟩,⟨⟨Z592,Z4420,Z592,Z592⟩,⟨Z1357,Z5342,Z1357,Z1357⟩,⟨Z2361,Z6788,Z2361,Z2361⟩,⟨Z3266,(R (R Z7451 u34 34) u98 98),Z3266,Z3266⟩⟩,⟨⟨Z753,(R Z4634 u120 120),Z753,Z753⟩,⟨(R u94 Z1546 94),(R Z5503 u120 120),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2641,Z6920,Z2641,Z2641⟩,⟨Z3443,Z7673,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z88,Z3883,Z88,Z88⟩,⟨Z989,Z5013,Z989,Z989⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z5853 u120 120),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u57 Z2915 57),(R (R Z7132 u34 34) u98 98),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4254,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1194,(R Z5165 u112 112),Z1194,Z1194⟩,⟨Z2234,(R (R Z6550 u34 34) u98 98),Z2234,Z2234⟩,⟨(R u121 Z3137 121),(R (R Z7310 u34 34) u98 98),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z630,Z4478,Z630,Z630⟩,⟨(R u91 Z1393 91),Z5377,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2420,Z6817,Z2420,Z2420⟩,⟨Z3282,(R (R Z7524 u34 34) u98 98),Z3282,Z3282⟩⟩,⟨⟨Z778,(R Z4680 u120 120),Z778,Z778⟩,⟨(R u91 Z1586 91),(R Z5570 u112 112),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2659,Z6942,Z2659,Z2659⟩,⟨Z3524,(R (R Z7753 u34 34) u98 98),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4094 u112 112),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1041,(R Z5051 u120 120),Z1041,Z1041⟩,⟨(R u121 Z2102 121),Z6004,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2942 121),Z7188,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z497,Z4306,Z497,Z497⟩,⟨Z1216,Z5193,Z1216,Z1216⟩,⟨Z2258,Z6717,Z2258,Z2258⟩,⟨(R u94 Z3188 94),(R (R Z7360 u34 34) u98 98),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨Z675,Z4542,Z675,Z675⟩,⟨(R u91 Z1429 91),(R (R Z5399 u112 112) u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2447,Z6852,Z2447,Z2447⟩,⟨Z3333,Z7574,Z3333,Z3333⟩⟩,⟨⟨(R u72 Z808 72),Z4730,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u94 Z1648 94),Z5715,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2687,Z6973,Z2687,Z2687⟩,⟨Z3642,Z7839,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z904,Z4941,Z904,Z904⟩,⟨Z1817,Z5765,Z1817,Z1817⟩,⟨(R u118 Z2788 118),Z7020,(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨(R Z298 u102 102),Z4158,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u94 Z1123 94),Z5082,(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨(R Z2169 u98 98),Z6150,(R Z2169 u98 98),(R Z2169 u98 98)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7228 u34 34) u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4384,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5313,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2322 101),Z6763,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3245,(R (R Z7413 u34 34) u98 98),Z3245,Z3245⟩⟩,⟨⟨(R u94 Z713 94),Z4598,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u94 Z1534 94),Z5428,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R Z2591 u98 98),Z6905,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3388,(R (R Z7646 u34 34) u98 98),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3859,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z934,(R Z4975 u120 120),Z934,Z934⟩,⟨(R u101 Z1894 101),(R Z5811 u120 120),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2850,Z7078,Z2850,Z2850⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z4210,(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨Z1151,(R Z5120 u112 112),Z1151,Z1151⟩,⟨Z2221,Z6442,Z2221,Z2221⟩,⟨Z3095,Z7277,Z3095,Z3095⟩⟩,⟨⟨Z603,Z4436,Z603,Z603⟩,⟨(R u91 Z1380 91),Z5364,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2377 u102 102) u112 112),Z6797,(R (R Z2377 u102 102) u112 112),(R (R Z2377 u102 102) u112 112)⟩,⟨Z3270,Z7469,Z3270,Z3270⟩⟩,⟨⟨Z764,Z4646,Z764,Z764⟩,⟨(R u94 Z1550 94),(R Z5514 u112 112),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2646,Z6926,Z2646,Z2646⟩,⟨Z3469,Z7680,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4058,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1005,Z5021,Z1005,Z1005⟩,⟨(R u101 Z1996 101),(R Z5865 u120 120),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2929 57),Z7158,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z462,Z4270,Z462,Z462⟩,⟨Z1198,(R Z5175 u112 112),Z1198,Z1198⟩,⟨Z2238,(R (R Z6562 u34 34) u98 98),Z2238,Z2238⟩,⟨(R u121 Z3144 121),(R (R Z7322 u34 34) u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z647,(R Z4498 u120 120),Z647,Z647⟩,⟨(R u27 Z1397 27),Z5382,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2429 u112 112),Z6823,(R Z2429 u112 112),(R Z2429 u112 112)⟩,⟨Z3294,(R (R Z7529 u34 34) u98 98),Z3294,Z3294⟩⟩,⟨⟨Z784,Z4700,Z784,Z784⟩,⟨(R u91 Z1596 91),(R Z5581 u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2663,Z6950,Z2663,Z2663⟩,⟨Z3563,(R (R Z7758 u34 34) u98 98),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4106 u120 120),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R (R Z1066 u5 5) u53 53),Z5057,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨Z2117,Z6024,Z2117,Z2117⟩,⟨Z2946,Z7196,Z2946,Z2946⟩⟩,⟨⟨Z505,Z4316,Z505,Z505⟩,⟨(R Z1225 u8 8),(R Z5204 u120 120),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2265,Z6722,Z2265,Z2265⟩,⟨(R u118 Z3195 118),Z7383,(R u118 Z3195 118),(R u118 Z3195 118)⟩⟩,⟨⟨Z682,Z4550,Z682,Z682⟩,⟨Z1467,Z5403,Z1467,Z1467⟩,⟨(R Z2460 u40 40),Z6867,(R Z2460 u40 40),(R Z2460 u40 40)⟩,⟨Z3351,(R (R Z7592 u34 34) u98 98),Z3351,Z3351⟩⟩,⟨⟨(R u72 Z817 72),Z4910,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5735 u112 112),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2694 u120 120),Z6978,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3780,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z916,Z4947,Z916,Z916⟩,⟨Z1828,(R Z5775 u120 120),Z1828,Z1828⟩,⟨(R (R u118 (R Z2803 u102 102) 118) u120 120),Z7025,(R (R u118 (R Z2803 u102 102) 118) u120 120),(R (R u118 (R Z2803 u102 102) 118) u120 120)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z4168,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R u118 Z1128 118),Z5086,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z2193,(R (R Z6194 u34 34) u98 98),Z2193,Z2193⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7234,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z578,(R Z4394 u112 112),Z578,Z578⟩,⟨(R Z1329 u30 30),Z5322,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2342,Z6770,Z2342,Z2342⟩,⟨Z3257,Z7427,Z3257,Z3257⟩⟩,⟨⟨(R u94 Z717 94),Z4610,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u94 Z1538 94),Z5461,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2621,Z6911,Z2621,Z2621⟩,⟨Z3415,(R (R Z7651 u34 34) u98 98),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z964 91),(R Z4984 u112 112),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1898 101),(R Z5828 u120 120),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2855 u120 120),(R (R Z7108 u34 34) u98 98),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u104 (R u72 Z398 72) 104),Z4222,(R u104 (R u72 Z398 72) 104),(R u104 (R u72 Z398 72) 104)⟩,⟨Z1175,(R Z5144 u120 120),Z1175,Z1175⟩,⟨Z2226,(R (R Z6534 u34 34) u98 98),Z2226,Z2226⟩,⟨Z3100,Z7282,Z3100,Z3100⟩⟩,⟨⟨Z607,Z4452,Z607,Z607⟩,⟨(R u91 Z1384 91),Z5368,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2382,Z6802,Z2382,Z2382⟩,⟨Z3274,Z7475,Z3274,Z3274⟩⟩,⟨⟨Z770,(R (R Z4660 u112 112) u120 120),Z770,Z770⟩,⟨(R u27 Z1560 27),(R Z5535 u112 112),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2651,Z6931,Z2651,Z2651⟩,⟨Z3489,(R (R Z7736 u34 34) u98 98),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4070,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1028,(R Z5029 u112 112),Z1028,Z1028⟩,⟨(R u101 Z2000 101),Z5872,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2933 121),Z7174,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z478,(R Z4286 u112 112),Z478,Z478⟩,⟨Z1202,Z5180,Z1202,Z1202⟩,⟨Z2242,Z6582,Z2242,Z2242⟩,⟨Z3158,Z7338,Z3158,Z3158⟩⟩,⟨⟨Z665,Z4518,Z665,Z665⟩,⟨(R u91 Z1421 91),Z5387,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2433 u112 112),(R (R Z6841 u34 34) u98 98),(R Z2433 u112 112),(R Z2433 u112 112)⟩,⟨(R Z3312 u120 120),Z7552,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z793,(R Z4714 u120 120),Z793,Z793⟩,⟨Z1614,Z5612,Z1614,Z1614⟩,⟨Z2667,Z6959,Z2667,Z2667⟩,⟨Z3569,(R (R Z7764 u34 34) u98 98),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4122,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1073,Z5065,Z1073,Z1073⟩,⟨(R Z2143 u34 34),(R (R Z6064 u34 34) u98 98),(R Z2143 u34 34),(R Z2143 u34 34)⟩,⟨(R u57 Z2952 57),Z7203,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z509,(R Z4342 u112 112),Z509,Z509⟩,⟨Z1232,(R Z5228 u112 112),Z1232,Z1232⟩,⟨(R Z2272 u112 112),Z6730,(R Z2272 u112 112),(R Z2272 u112 112)⟩,⟨(R u118 (R u94 Z3199 94) 118),Z7388,(R u118 (R u94 Z3199 94) 118),(R u118 (R u94 Z3199 94) 118)⟩⟩,⟨⟨Z698,(R Z4564 u112 112),Z698,Z698⟩,⟨(R u94 Z1481 94),Z5409,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u121 Z2519 121),Z6874,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3357,Z7599,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z836 1),(R Z4917 u120 120),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R (R Z1786 u33 33) u39 39),(R Z5747 u120 120),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R Z2699 u120 120),(R (R Z6996 u34 34) u98 98),(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3743,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z872 65),Z4924,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1800,Z5752,Z1800,Z1800⟩,⟨(R u101 Z2738 101),Z7003,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4136,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1094,Z5072,Z1094,Z1094⟩,⟨Z2156,Z6106,Z2156,Z2156⟩,⟨(R u121 Z2975 121),Z7214,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4360,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u72 Z1244 72),(R Z5285 u112 112),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u101 Z2307 101),Z6752,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u118 (R u94 Z3204 94) 118),Z7399,(R u118 (R u94 Z3204 94) 118),(R u118 (R u94 Z3204 94) 118)⟩⟩,⟨⟨Z704,Z4578,Z704,Z704⟩,⟨(R u94 Z1527 94),Z5415,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2541,Z6894,Z2541,Z2541⟩,⟨Z3376,Z7616,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z927,Z4952,Z927,Z927⟩,⟨Z1852,(R Z5783 u120 120),Z1852,Z1852⟩,⟨Z2813,Z7040,Z2813,Z2813⟩⟩,⟨⟨(R u72 Z335 72),Z4180,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u118 Z1134 118),Z5104,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2205,(R (R Z6310 u34 34) u98 98),Z2205,Z2205⟩,⟨Z3069,(R (R Z7253 u34 34) u98 98),Z3069,Z3069⟩⟩,⟨⟨Z589,Z4412,Z589,Z589⟩,⟨Z1347,(R Z5336 u120 120),Z1347,Z1347⟩,⟨Z2348,Z6781,Z2348,Z2348⟩,⟨Z3263,(R (R Z7447 u34 34) u98 98),Z3263,Z3263⟩⟩,⟨⟨Z733,(R Z4622 u112 112),Z733,Z733⟩,⟨(R u94 Z1543 94),(R Z5491 u112 112),(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2632,Z6917,Z2632,Z2632⟩,⟨Z3437,Z7668,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3879,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z980 91),Z5009,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R u101 Z1904 101) u102 102),(R Z5850 u112 112),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2866,(R (R Z7128 u34 34) u98 98),Z2866,Z2866⟩⟩,⟨⟨(R u65 Z434 65),Z4242,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1189,Z5154,Z1189,Z1189⟩,⟨Z2231,(R (R Z6546 u34 34) u98 98),Z2231,Z2231⟩,⟨(R u57 Z3112 57),Z7292,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z616,Z4466,Z616,Z616⟩,⟨(R u91 Z1390 91),Z5373,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2404 u39 39) u45 45),Z6811,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3279,(R (R Z7502 u34 34) u98 98),Z3279,Z3279⟩⟩,⟨⟨Z775,(R Z4670 u112 112),Z775,Z775⟩,⟨(R u91 Z1580 91),(R Z5567 u112 112),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2656,Z6937,Z2656,Z2656⟩,⟨Z3519,(R (R Z7749 u34 34) u98 98),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z139,Z4086,Z139,Z139⟩,⟨Z1038,(R Z5041 u112 112),Z1038,Z1038⟩,⟨(R u121 Z2093 121),(R (R Z5990 u34 34) u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2939 121),Z7184,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z492,(R Z4300 u120 120),Z492,Z492⟩,⟨Z1210,(R Z5189 u120 120),Z1210,Z1210⟩,⟨Z2252,Z6713,Z2252,Z2252⟩,⟨(R (R Z3184 u30 30) u54 54),(R (R Z7356 u34 34) u98 98),(R (R Z3184 u30 30) u54 54),(R (R Z3184 u30 30) u54 54)⟩⟩,⟨⟨Z671,Z4536,Z671,Z671⟩,⟨(R u91 Z1426 91),Z5394,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2441,(R (R Z6847 u34 34) u98 98),Z2441,Z2441⟩,⟨Z3321,(R (R Z7568 u34 34) u98 98),Z3321,Z3321⟩⟩,⟨⟨(R Z802 u8 8),Z4724,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R Z1628 u30 30),(R (R Z5689 u112 112) u120 120),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2681,Z6967,Z2681,Z2681⟩,⟨Z3614,Z7822,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3752,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z894,(R Z4933 u120 120),Z894,Z894⟩,⟨Z1813,(R Z5757 u120 120),Z1813,Z1813⟩,⟨(R u101 Z2746 101),Z7016,(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨(R (R Z268 u5 5) u8 8),Z4152,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1101,Z5078,Z1101,Z1101⟩,⟨(R Z2165 u98 98),(R (R Z6130 u34 34) u98 98),(R Z2165 u98 98),(R Z2165 u98 98)⟩,⟨(R u121 Z2980 121),Z7221,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4378,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5297 u112 112),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2316 101),Z6759,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3236,Z7406,Z3236,Z3236⟩⟩,⟨⟨(R u94 Z709 94),Z4592,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u94 Z1531 94),Z5420,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨(R u118 Z2578 118),Z6902,(R u118 Z2578 118),(R u118 Z2578 118)⟩,⟨Z3384,Z7628,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3833,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z931,Z4968,Z931,Z931⟩,⟨(R u104 Z1862 104),(R (R Z5798 u112 112) u120 120),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R Z2831 u39 39),(R (R Z7058 u34 34) u98 98),(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z4190,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨(R u118 Z1140 118),Z5112,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2217,Z6402,Z2217,Z2217⟩,⟨Z3090,Z7272,Z3090,Z3090⟩⟩,⟨⟨Z593,Z4426,Z593,Z593⟩,⟨(R u27 Z1377 27),Z5347,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2365,Z6789,Z2365,Z2365⟩,⟨Z3267,(R (R Z7452 u34 34) u98 98),Z3267,Z3267⟩⟩,⟨⟨Z757,Z4638,Z757,Z757⟩,⟨(R u94 Z1547 94),(R Z5504 u120 120),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2642,(R (R Z6922 u34 34) u98 98),Z2642,Z2642⟩,⟨Z3445,Z7674,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4050,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z999,(R Z5014 u112 112),Z999,Z999⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5854,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u57 Z2917 57),(R (R Z7133 u34 34) u98 98),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z450 65),Z4256,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1195,(R Z5172 u112 112),Z1195,Z1195⟩,⟨Z2235,(R (R Z6552 u34 34) u98 98),Z2235,Z2235⟩,⟨(R u121 Z3138 121),Z7313,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z4482,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨Z1394,(R Z5378 u120 120),Z1394,Z1394⟩,⟨Z2421,(R (R Z6819 u34 34) u98 98),Z2421,Z2421⟩,⟨Z3283,(R (R Z7525 u34 34) u98 98),Z3283,Z3283⟩⟩,⟨⟨Z780,Z4684,Z780,Z780⟩,⟨(R u91 Z1590 91),(R Z5571 u112 112),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2660,Z6945,Z2660,Z2660⟩,⟨Z3545,(R (R Z7754 u34 34) u98 98),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4096 u112 112),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1042,(R Z5052 u120 120),Z1042,Z1042⟩,⟨(R u121 Z2106 121),Z6010,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2943 121),Z7190,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z498,Z4308,Z498,Z498⟩,⟨Z1219,Z5194,Z1219,Z1219⟩,⟨Z2259,Z6718,Z2259,Z2259⟩,⟨(R u118 Z3192 118),(R (R Z7361 u34 34) u98 98),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z676,Z4544,Z676,Z676⟩,⟨(R u91 Z1430 91),(R Z5400 u112 112),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2448,Z6855,Z2448,Z2448⟩,⟨Z3337,(R (R Z7588 u34 34) u98 98),Z3337,Z3337⟩⟩,⟨⟨Z809,Z4904,Z809,Z809⟩,⟨Z1650,Z5716,Z1650,Z1650⟩,⟨Z2688,Z6975,Z2688,Z2688⟩,⟨Z3644,Z7845,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3757,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z906,Z4942,Z906,Z906⟩,⟨Z1818,(R Z5769 u112 112),Z1818,Z1818⟩,⟨(R u118 Z2797 118),Z7021,(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨Z300,Z4160,Z300,Z300⟩,⟨(R u118 Z1125 118),Z5083,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z2170,Z6154,Z2170,Z2170⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7229,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z560,Z4386,Z560,Z560⟩,⟨Z1307,Z5316,Z1307,Z1307⟩,⟨Z2325,Z6765,Z2325,Z2325⟩,⟨Z3246,Z7417,Z3246,Z3246⟩⟩,⟨⟨(R u94 Z714 94),Z4602,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u94 Z1535 94),(R Z5439 u120 120),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2594,(R (R Z6907 u34 34) u98 98),Z2594,Z2594⟩,⟨Z3390,(R (R Z7647 u34 34) u98 98),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z935,Z4976,Z935,Z935⟩,⟨(R u101 Z1895 101),(R Z5818 u112 112),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2852,(R (R Z7085 u34 34) u98 98),Z2852,Z2852⟩⟩,⟨⟨(R u104 (R u72 Z394 72) 104),Z4212,(R u104 (R u72 Z394 72) 104),(R u104 (R u72 Z394 72) 104)⟩,⟨Z1152,(R Z5123 u120 120),Z1152,Z1152⟩,⟨Z2222,(R (R Z6454 u34 34) u98 98),Z2222,Z2222⟩,⟨Z3096,Z7278,Z3096,Z3096⟩⟩,⟨⟨Z604,Z4438,Z604,Z604⟩,⟨(R u91 Z1381 91),Z5365,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2379 u102 102) u112 112),Z6799,(R (R Z2379 u102 102) u112 112),(R (R Z2379 u102 102) u112 112)⟩,⟨Z3271,Z7470,Z3271,Z3271⟩⟩,⟨⟨Z765,(R Z4650 u112 112),Z765,Z765⟩,⟨(R u94 Z1551 94),(R Z5517 u120 120),(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2647,Z6927,Z2647,Z2647⟩,⟨Z3470,Z7683,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4062,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1008,(R Z5022 u112 112),Z1008,Z1008⟩,⟨(R u101 Z1997 101),(R Z5869 u120 120),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2930 121),Z7162,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z471,Z4272,Z471,Z471⟩,⟨Z1199,(R Z5176 u112 112),Z1199,Z1199⟩,⟨Z2239,(R (R Z6564 u34 34) u98 98),Z2239,Z2239⟩,⟨(R u121 Z3149 121),Z7326,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z648,Z4502,Z648,Z648⟩,⟨(R u27 Z1398 27),(R Z5383 u112 112),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2430 u112 112),Z6825,(R Z2430 u112 112),(R Z2430 u112 112)⟩,⟨Z3297,(R (R Z7530 u34 34) u98 98),Z3297,Z3297⟩⟩,⟨⟨Z787,Z4704,Z787,Z787⟩,⟨(R u91 Z1597 91),(R Z5583 u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2664,Z6952,Z2664,Z2664⟩,⟨Z3564,(R (R Z7759 u34 34) u98 98),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4110,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R (R Z1068 u5 5) u53 53),Z5060,(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨Z2130,Z6044,Z2130,Z2130⟩,⟨(R u57 Z2947 57),Z7197,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z506,Z4320,Z506,Z506⟩,⟨(R Z1226 u8 8),Z5208,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2269,Z6724,Z2269,Z2269⟩,⟨Z3196,Z7384,Z3196,Z3196⟩⟩,⟨⟨Z684,Z4552,Z684,Z684⟩,⟨(R Z1470 u30 30),(R Z5404 u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2488,Z6869,Z2488,Z2488⟩,⟨Z3352,(R (R Z7593 u34 34) u98 98),Z3352,Z3352⟩⟩,⟨⟨(R u72 Z820 72),Z4911,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5736 u112 112),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2695 u120 120),(R (R Z6992 u34 34) u98 98),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3786,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z918,(R Z4948 u120 120),Z918,Z918⟩,⟨Z1838,Z5776,Z1838,Z1838⟩,⟨(R u118 (R Z2804 u102 102) 118),Z7026,(R u118 (R Z2804 u102 102) 118),(R u118 (R Z2804 u102 102) 118)⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z4172,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R u94 Z1129 94),Z5087,(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z2197,(R (R Z6196 u34 34) u98 98),Z2197,Z2197⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7248 u34 34) u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z580,Z4404,Z580,Z580⟩,⟨(R Z1330 u30 30),(R Z5323 u120 120),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u38 Z2343 38),Z6772,(R u38 Z2343 38),(R u38 Z2343 38)⟩,⟨Z3258,Z7429,Z3258,Z3258⟩⟩,⟨⟨Z719,Z4612,Z719,Z719⟩,⟨(R u94 Z1539 94),Z5463,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2623,Z6912,Z2623,Z2623⟩,⟨Z3417,Z7654,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3873,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z967 91),(R Z4987 u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1899 101),(R (R Z5843 u112 112) u120 120),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2856 u120 120),Z7111,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u104 (R u72 Z399 72) 104),(R Z4226 u112 112),(R u104 (R u72 Z399 72) 104),(R u104 (R u72 Z399 72) 104)⟩,⟨Z1176,Z5145,Z1176,Z1176⟩,⟨Z2227,(R (R Z6536 u34 34) u98 98),Z2227,Z2227⟩,⟨Z3101,Z7283,Z3101,Z3101⟩⟩,⟨⟨Z612,(R Z4454 u120 120),Z612,Z612⟩,⟨(R u91 Z1385 91),(R Z5369 u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2388,Z6805,Z2388,Z2388⟩,⟨Z3275,Z7489,Z3275,Z3275⟩⟩,⟨⟨Z771,(R Z4662 u112 112),Z771,Z771⟩,⟨(R u27 Z1564 27),(R Z5538 u120 120),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2652,Z6932,Z2652,Z2652⟩,⟨Z3491,(R (R Z7737 u34 34) u98 98),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4072,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1030,Z5033,Z1030,Z1030⟩,⟨(R u104 (R u72 Z2044 72) 104),Z5958,(R u104 (R u72 Z2044 72) 104),(R u104 (R u72 Z2044 72) 104)⟩,⟨(R u121 Z2934 121),Z7176,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z481,(R Z4288 u112 112),Z481,Z481⟩,⟨Z1203,(R Z5183 u120 120),Z1203,Z1203⟩,⟨Z2243,Z6598,Z2243,Z2243⟩,⟨(R (R Z3180 u30 30) u54 54),Z7339,(R (R Z3180 u30 30) u54 54),(R (R Z3180 u30 30) u54 54)⟩⟩,⟨⟨Z666,Z4522,Z666,Z666⟩,⟨(R u91 Z1422 91),Z5388,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2434,(R (R Z6842 u34 34) u98 98),Z2434,Z2434⟩,⟨(R (R Z3314 u112 112) u120 120),Z7553,(R (R Z3314 u112 112) u120 120),(R (R Z3314 u112 112) u120 120)⟩⟩,⟨⟨Z796,(R Z4716 u120 120),Z796,Z796⟩,⟨Z1616,(R Z5613 u120 120),Z1616,Z1616⟩,⟨Z2670,(R (R Z6961 u34 34) u98 98),Z2670,Z2670⟩,⟨Z3570,(R (R Z7765 u34 34) u98 98),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4124,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1089,(R Z5066 u112 112),Z1089,Z1089⟩,⟨Z2144,Z6066,Z2144,Z2144⟩,⟨(R u57 Z2953 57),(R (R Z7205 u34 34) u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z510,(R Z4344 u112 112),Z510,Z510⟩,⟨(R u72 Z1233 72),(R Z5231 u120 120),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2273,Z6731,Z2273,Z2273⟩,⟨(R u94 Z3200 94),Z7390,(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩,⟨⟨(R u94 Z700 94),Z4566,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u94 Z1482 94),Z5411,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u121 Z2523 121),Z6880,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3359,Z7603,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z859 65),Z4918,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R Z1787 u33 33) u39 39),(R Z5748 u120 120),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u118 (R u101 Z2729 101) 118),(R (R Z6997 u34 34) u98 98),(R u118 (R u101 Z2729 101) 118),(R u118 (R u101 Z2729 101) 118)⟩,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3745,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z875 65),Z4926,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨Z1801,Z5753,Z1801,Z1801⟩,⟨(R u101 Z2740 101),Z7004,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z4140,(R u101 (R u65 Z239 65) 101),(R u101 (R u65 Z239 65) 101)⟩,⟨Z1095,Z5073,Z1095,Z1095⟩,⟨Z2159,Z6110,Z2159,Z2159⟩,⟨(R u121 Z2976 121),Z7215,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4362,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1249 u120 120),(R (R Z5294 u112 112) u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u101 Z2310 101),(R (R Z6754 u34 34) u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3211,(R (R Z7401 u34 34) u98 98),Z3211,Z3211⟩⟩,⟨⟨(R u94 Z705 94),Z4582,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 Z1528 94),Z5416,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R Z2563 u54 54),Z6896,(R Z2563 u54 54),(R Z2563 u54 54)⟩,⟨Z3378,Z7618,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3824,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z928,Z4955,Z928,Z928⟩,⟨Z1853,(R Z5785 u120 120),Z1853,Z1853⟩,⟨Z2824,(R (R Z7043 u34 34) u98 98),Z2824,Z2824⟩⟩,⟨⟨Z352,Z4182,Z352,Z352⟩,⟨(R u118 (R u94 Z1136 94) 118),Z5106,(R u118 (R u94 Z1136 94) 118),(R u118 (R u94 Z1136 94) 118)⟩,⟨Z2207,(R (R Z6312 u34 34) u98 98),Z2207,Z2207⟩,⟨Z3074,(R (R Z7255 u34 34) u98 98),Z3074,Z3074⟩⟩,⟨⟨Z590,Z4414,Z590,Z590⟩,⟨(R u94 Z1350 94),Z5338,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u38 Z2349 38),(R (R Z6783 u34 34) u98 98),(R u38 Z2349 38),(R u38 Z2349 38)⟩,⟨Z3264,(R (R Z7448 u34 34) u98 98),Z3264,Z3264⟩⟩,⟨⟨Z739,(R Z4624 u112 112),Z739,Z739⟩,⟨(R u94 Z1544 94),(R Z5493 u112 112),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2633,Z6918,Z2633,Z2633⟩,⟨Z3439,Z7669,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z982 91),Z5011,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u38 (R u37 Z1914 37) 38),(R Z5851 u112 112),(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨Z2868,(R (R Z7130 u34 34) u98 98),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z437 65),Z4246,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1190,(R Z5158 u112 112),Z1190,Z1190⟩,⟨Z2232,(R (R Z6547 u34 34) u98 98),Z2232,Z2232⟩,⟨(R u121 Z3132 121),(R (R Z7297 u34 34) u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z617,Z4470,Z617,Z617⟩,⟨(R u91 Z1391 91),(R Z5375 u112 112),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2406 u39 39) u45 45),Z6813,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3280,Z7506,Z3280,Z3280⟩⟩,⟨⟨Z776,Z4676,Z776,Z776⟩,⟨(R u91 Z1584 91),(R (R Z5568 u112 112) u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2657,Z6939,Z2657,Z2657⟩,⟨Z3521,(R (R Z7750 u34 34) u98 98),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z141,Z4088,Z141,Z141⟩,⟨Z1039,(R Z5047 u120 120),Z1039,Z1039⟩,⟨(R u121 Z2096 121),(R (R Z5992 u34 34) u98 98),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2940 121),Z7186,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z495,Z4302,Z495,Z495⟩,⟨Z1212,Z5190,Z1212,Z1212⟩,⟨Z2253,Z6714,Z2253,Z2253⟩,⟨(R u118 Z3186 118),(R (R Z7357 u34 34) u98 98),(R u118 Z3186 118),(R u118 Z3186 118)⟩⟩,⟨⟨Z672,(R Z4538 u120 120),Z672,Z672⟩,⟨(R u91 Z1427 91),(R Z5397 u112 112),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2442,Z6849,Z2442,Z2442⟩,⟨Z3326,Z7571,Z3326,Z3326⟩⟩,⟨⟨(R Z803 u8 8),Z4726,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u94 Z1646 94),Z5712,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2682,Z6970,Z2682,Z2682⟩,⟨Z3615,Z7825,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3753,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z898,Z4934,Z898,Z898⟩,⟨Z1814,Z5758,Z1814,Z1814⟩,⟨(R u118 Z2784 118),Z7017,(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨(R u72 Z284 72),Z4154,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1107,Z5079,Z1107,Z1107⟩,⟨(R Z2167 u98 98),(R (R Z6132 u34 34) u98 98),(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨(R u121 Z2981 121),Z7223,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4380,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5303 u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2317 101),Z6760,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3239,Z7407,Z3239,Z3239⟩⟩,⟨⟨Z710,(R Z4594 u112 112),Z710,Z710⟩,⟨(R u94 Z1532 94),(R Z5424 u112 112),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u118 Z2580 118),Z6903,(R u118 Z2580 118),(R u118 Z2580 118)⟩,⟨Z3385,(R (R Z7643 u34 34) u98 98),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z35,Z3835,Z35,Z35⟩,⟨Z932,Z4970,Z932,Z932⟩,⟨(R u104 Z1863 104),(R Z5799 u112 112),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2843,Z7062,Z2843,Z2843⟩⟩,⟨⟨(R u104 (R u72 Z388 72) 104),Z4198,(R u104 (R u72 Z388 72) 104),(R u104 (R u72 Z388 72) 104)⟩,⟨(R u118 (R u94 Z1141 94) 118),Z5114,(R u118 (R u94 Z1141 94) 118),(R u118 (R u94 Z1141 94) 118)⟩,⟨Z2219,(R (R Z6410 u34 34) u98 98),Z2219,Z2219⟩,⟨Z3092,Z7274,Z3092,Z3092⟩⟩,⟨⟨Z595,Z4430,Z595,Z595⟩,⟨(R u91 Z1378 91),(R Z5348 u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2374,Z6794,Z2374,Z2374⟩,⟨Z3268,Z7456,Z3268,Z3268⟩⟩,⟨⟨Z760,Z4640,Z760,Z760⟩,⟨(R u94 Z1548 94),(R Z5505 u120 120),(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2644,Z6923,Z2644,Z2644⟩,⟨Z3446,Z7676,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4052,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1001,(R Z5017 u120 120),Z1001,Z1001⟩,⟨(R u104 (R u101 Z1988 101) 104),(R Z5857 u120 120),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u57 Z2923 57),(R (R Z7135 u34 34) u98 98),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z455,Z4258,Z455,Z455⟩,⟨Z1196,(R Z5173 u112 112),Z1196,Z1196⟩,⟨Z2236,(R (R Z6554 u34 34) u98 98),Z2236,Z2236⟩,⟨(R u121 Z3142 121),Z7314,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),(R Z4486 u112 112),(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R u27 Z1395 27),Z5379,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2424,Z6820,Z2424,Z2424⟩,⟨Z3284,(R (R Z7526 u34 34) u98 98),Z3284,Z3284⟩⟩,⟨⟨Z781,Z4686,Z781,Z781⟩,⟨(R u91 Z1591 91),Z5572,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2661,Z6947,Z2661,Z2661⟩,⟨Z3547,(R (R Z7755 u34 34) u98 98),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4098,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1044,(R Z5053 u120 120),Z1044,Z1044⟩,⟨(R u121 Z2109 121),Z6014,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2944 121),(R (R Z7192 u34 34) u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z499,Z4312,Z499,Z499⟩,⟨(R Z1222 u8 8),Z5197,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2263,Z6719,Z2263,Z2263⟩,⟨(R u118 (R u94 Z3193 94) 118),Z7364,(R u118 (R u94 Z3193 94) 118),(R u118 (R u94 Z3193 94) 118)⟩⟩,⟨⟨Z678,Z4546,Z678,Z678⟩,⟨Z1447,(R Z5401 u112 112),Z1447,Z1447⟩,⟨Z2451,Z6864,Z2451,Z2451⟩,⟨Z3339,(R (R Z7590 u34 34) u98 98),Z3339,Z3339⟩⟩,⟨⟨(R u72 Z811 72),Z4905,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1657,(R Z5721 u120 120),Z1657,Z1657⟩,⟨Z2689,Z6976,Z2689,Z2689⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z913,Z4944,Z913,Z913⟩,⟨Z1826,(R (R Z5770 u112 112) u120 120),Z1826,Z1826⟩,⟨(R (R u118 (R Z2800 u102 102) 118) u120 120),Z7022,(R (R u118 (R Z2800 u102 102) 118) u120 120),(R (R u118 (R Z2800 u102 102) 118) u120 120)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R Z4162 u112 112),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R u94 Z1126 94),(R Z5084 u120 120),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z2175,Z6162,Z2175,Z2175⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7231,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z565,Z4390,Z565,Z565⟩,⟨Z1323,Z5317,Z1323,Z1323⟩,⟨Z2329,Z6767,Z2329,Z2329⟩,⟨Z3247,(R (R Z7424 u34 34) u98 98),Z3247,Z3247⟩⟩,⟨⟨Z715,Z4604,Z715,Z715⟩,⟨(R u94 Z1536 94),(R Z5457 u112 112),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2600,Z6908,Z2600,Z2600⟩,⟨Z3412,(R (R Z7648 u34 34) u98 98),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u27 Z941 27),Z4978,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1896 101),(R (R Z5819 u112 112) u120 120),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2853 u120 120),(R (R Z7097 u34 34) u98 98),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u104 (R u72 Z395 72) 104),Z4216,(R u104 (R u72 Z395 72) 104),(R u104 (R u72 Z395 72) 104)⟩,⟨Z1158,Z5139,Z1158,Z1158⟩,⟨Z2223,(R (R Z6456 u34 34) u98 98),Z2223,Z2223⟩,⟨Z3097,Z7279,Z3097,Z3097⟩⟩,⟨⟨Z605,(R Z4442 u112 112),Z605,Z605⟩,⟨(R u91 Z1382 91),(R Z5366 u112 112),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2380 u102 102),Z6800,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3272,Z7472,Z3272,Z3272⟩⟩,⟨⟨Z766,(R Z4656 u112 112),Z766,Z766⟩,⟨(R u94 Z1552 94),Z5532,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2648,Z6928,Z2648,Z2648⟩,⟨Z3472,(R (R Z7734 u34 34) u98 98),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4064,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1011,(R Z5025 u120 120),Z1011,Z1011⟩,⟨(R u101 Z1998 101),(R Z5870 u120 120),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2931 121),Z7168,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z472,Z4278,Z472,Z472⟩,⟨Z1200,(R Z5177 u112 112),Z1200,Z1200⟩,⟨Z2240,(R (R Z6566 u34 34) u98 98),Z2240,Z2240⟩,⟨(R u121 Z3150 121),(R (R Z7333 u34 34) u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z654,Z4514,Z654,Z654⟩,⟨(R u27 Z1402 27),Z5385,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2431 u112 112),Z6827,(R Z2431 u112 112),(R Z2431 u112 112)⟩,⟨Z3303,Z7546,Z3303,Z3303⟩⟩,⟨⟨Z789,(R Z4710 u120 120),Z789,Z789⟩,⟨(R u91 Z1598 91),Z5584,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2665,Z6954,Z2665,Z2665⟩,⟨Z3566,(R (R Z7761 u34 34) u98 98),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4112,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1069,Z5062,Z1069,Z1069⟩,⟨Z2136,Z6056,Z2136,Z2136⟩,⟨(R u57 Z2948 57),Z7198,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z507,Z4326,Z507,Z507⟩,⟨(R Z1227 u8 8),Z5224,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2270 u112 112),Z6726,(R Z2270 u112 112),(R Z2270 u112 112)⟩,⟨(R u94 Z3197 94),Z7386,(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨Z686,Z4554,Z686,Z686⟩,⟨(R u94 Z1475 94),Z5405,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u57 Z2490 57),Z6870,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3353,(R (R Z7595 u34 34) u98 98),Z3353,Z3353⟩⟩,⟨⟨(R Z826 u112 112),Z4912,(R Z826 u112 112),(R Z826 u112 112)⟩,⟨Z1765,(R Z5737 u112 112),Z1765,Z1765⟩,⟨(R Z2696 u120 120),(R (R Z6994 u34 34) u98 98),(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3799,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z922,Z4949,Z922,Z922⟩,⟨(R u104 Z1849 104),(R Z5779 u120 120),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R (R u118 (R Z2805 u102 102) 118) u120 120),Z7027,(R (R u118 (R Z2805 u102 102) 118) u120 120),(R (R u118 (R Z2805 u102 102) 118) u120 120)⟩⟩,⟨⟨(R u72 Z331 72),(R Z4174 u120 120),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u118 (R u94 Z1130 94) 118),Z5088,(R u118 (R u94 Z1130 94) 118),(R u118 (R u94 Z1130 94) 118)⟩,⟨Z2198,(R (R Z6254 u34 34) u98 98),Z2198,Z2198⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7250 u34 34) u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z583,(R Z4406 u120 120),Z583,Z583⟩,⟨Z1331,Z5329,Z1331,Z1331⟩,⟨(R u38 Z2344 38),Z6775,(R u38 Z2344 38),(R u38 Z2344 38)⟩,⟨Z3259,Z7430,Z3259,Z3259⟩⟩,⟨⟨Z724,Z4614,Z724,Z724⟩,⟨(R u94 Z1540 94),Z5468,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2626,Z6913,Z2626,Z2626⟩,⟨Z3420,Z7655,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z971 91),Z5003,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1901 101),(R (R Z5847 u112 112) u120 120),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2857 u120 120),Z7112,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u72 Z400 72),(R Z4228 u112 112),(R u72 Z400 72),(R u72 Z400 72)⟩,⟨Z1186,Z5147,Z1186,Z1186⟩,⟨Z2228,(R (R Z6542 u34 34) u98 98),Z2228,Z2228⟩,⟨Z3102,Z7285,Z3102,Z3102⟩⟩,⟨⟨Z613,(R Z4456 u120 120),Z613,Z613⟩,⟨(R u91 Z1387 91),Z5370,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2389,Z6806,Z2389,Z2389⟩,⟨Z3276,(R (R Z7491 u34 34) u98 98),Z3276,Z3276⟩⟩,⟨⟨Z772,(R Z4664 u112 112),Z772,Z772⟩,⟨(R u27 Z1566 27),(R Z5547 u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2653,Z6933,Z2653,Z2653⟩,⟨Z3495,(R (R Z7739 u34 34) u98 98),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4074,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1031,(R (R Z5038 u112 112) u120 120),Z1031,Z1031⟩,⟨(R (R (R u104 (R Z2058 u102 102) 104) u112 112) u120 120),Z5963,(R (R (R u104 (R Z2058 u102 102) 104) u112 112) u120 120),(R (R (R u104 (R Z2058 u102 102) 104) u112 112) u120 120)⟩,⟨(R u121 Z2936 121),(R (R Z7178 u34 34) u98 98),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z486,Z4292,Z486,Z486⟩,⟨Z1205,Z5184,Z1205,Z1205⟩,⟨Z2245,Z6654,Z2245,Z2245⟩,⟨(R Z3181 u30 30),Z7341,(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z668,(R Z4526 u112 112),Z668,Z668⟩,⟨(R u91 Z1423 91),(R Z5390 u112 112),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2436,(R (R Z6843 u34 34) u98 98),Z2436,Z2436⟩,⟨(R (R Z3315 u112 112) u120 120),Z7555,(R (R Z3315 u112 112) u120 120),(R (R Z3315 u112 112) u120 120)⟩⟩,⟨⟨(R Z798 u8 8),(R Z4718 u120 120),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1623,(R (R Z5634 u112 112) u120 120),Z1623,Z1623⟩,⟨Z2675,Z6964,Z2675,Z2675⟩,⟨Z3572,(R (R Z7768 u34 34) u98 98),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z191,Z4128,Z191,Z191⟩,⟨Z1091,(R Z5069 u120 120),Z1091,Z1091⟩,⟨Z2147,Z6076,Z2147,Z2147⟩,⟨(R u57 Z2956 57),Z7208,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z511,(R Z4354 u120 120),Z511,Z511⟩,⟨(R u72 Z1235 72),(R Z5240 u112 112),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R Z2274 u112 112),(R (R Z6738 u34 34) u98 98),(R Z2274 u112 112),(R Z2274 u112 112)⟩,⟨(R u118 Z3201 118),Z7391,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z701,Z4570,Z701,Z701⟩,⟨(R u94 Z1483 94),(R Z5412 u120 120),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u121 Z2525 121),Z6884,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3372,Z7612,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z862 65),Z4919,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z5749 u120 120),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u118 (R u101 Z2732 101) 118),(R (R Z6999 u34 34) u98 98),(R u118 (R u101 Z2732 101) 118),(R u118 (R u101 Z2732 101) 118)⟩,Z3725⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33960 ok33960)
