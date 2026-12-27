import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s38984 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249018081) (lf 846761396367867930) (lf 57349)) (node (lf 128105521225897) (lf 878297596123529256) (lf 128105521225897) (lf 128105521225897)) (node (lf 127007083520135) (lf 1144040757645852700) (lf 127007083520135) (lf 127007083520135)) (node (lf 9003056068993060733092) (lf 87971265249306) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1204243) (lf 3473723) (lf 8560181070686570725444) (lf 1204243)) (node (lf 1532083) (lf 1116991672963498036) (lf 1532083) (lf 1532083)) (node (lf 16040714383) (lf 8412724199592309817390) (lf 16040714383) (lf 16040714383)) (node (lf 15906726117) (lf 127556503011396) (lf 15906726117) (lf 15906726117))) (node (node (lf 981886983952621706) (lf 3408231) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 9150449853405299277976) (lf 1035944471856726100) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14295834777) (lf 9298194964217533874272) (lf 14295834777) (lf 14295834777)) (node (lf 8121131061) (lf 87970325807136) (lf 8121131061) (lf 8121131061))) (node (node (lf 6509830169) (lf 1116976279800709144) (lf 6509830169) (lf 6509830169)) (node (lf 17114325167) (lf 837761893560287260) (lf 17114325167) (lf 17114325167)) (node (lf 9371954918371161129118) (lf 792721498770374688) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304224768221) (lf 8117234003248553295886) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 1335435) (lf 3178773) (lf 1071944679626719264) (lf 1335435)) (node (lf 4094042149) (lf 1026927928699289640) (lf 4094042149) (lf 4094042149)) (node (lf 15638012101) (lf 9298167906335885885470) (lf 15638012101) (lf 15638012101)) (node (lf 131407143526567) (lf 103364830920736) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 83418980840616371656237060) (lf 3162439) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134702322458773) (lf 1026927929907249210) (lf 134702322458773) (lf 134702322458773)) (node (lf 51132995510293) (lf 8265096210403906191418) (lf 51132995510293) (lf 51132995510293)) (node (lf 16040911055) (lf 17180917840) (lf 16040911055) (lf 16040911055))) (node (node (lf 10478164998020038606868) (lf 3391859) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575931) (lf 1135024763170685014) (lf 4362575931) (lf 4362575931)) (node (lf 6376087579) (lf 10737836064) (lf 6376087579) (lf 6376087579)) (node (lf 16443416757) (lf 990882087370981412) (lf 16443416757) (lf 16443416757))) (node (node (lf 1017911383462019235) (lf 105562444922908) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 141300197744817) (lf 1116988373152940060) (lf 141300197744817) (lf 141300197744817)) (node (lf 12987084341976316379168) (lf 1112511168515915868) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 9445872513900345000124) (lf 8560172033800502018062) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 882795696851353733) (lf 3490077) (lf 8560280132286187012132) (lf 882795696851353733)) (node (lf 97318524477583) (lf 954858787842981934) (lf 97318524477583) (lf 97318524477583)) (node (lf 1925315) (lf 9150449844055423057960) (lf 1925315) (lf 1925315)) (node (lf 57731139051561) (lf 130852890460196) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 10268893331) (lf 3342673) (lf 10268893331) (lf 10268893331)) (node (lf 1515687) (lf 1026926277485690944) (lf 1515687) (lf 1515687)) (node (lf 16443416725) (lf 9371954901322555981888) (lf 16443416725) (lf 16443416725)) (node (lf 17248886961) (lf 720654015100354574) (lf 17248886961) (lf 17248886961))) (node (node (lf 105014166282383) (lf 3539325) (lf 105014166282383) (lf 105014166282383)) (node (lf 8389107765) (lf 1117018061242564708) (lf 8389107765) (lf 8389107765)) (node (lf 68725987057693) (lf 16577691740) (lf 68725987057693) (lf 68725987057693)) (node (lf 13872528070710259417144) (lf 999895883695505456) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1026913085091496068) (lf 136352529055772) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 9445602263833815416992) (lf 1144016568389681180) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15772475619) (lf 15838838892) (lf 15772475619) (lf 15772475619)) (node (lf 9445881521099733975230) (lf 720657309608706068) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 9463480452) (lf 3457327) (lf 882802289357127728) (lf 9463480452)) (node (lf 35737416622121) (lf 837768496066019380) (lf 35737416622121) (lf 35737416622121)) (node (lf 15906480269) (lf 9150593959243499175976) (lf 15906480269) (lf 15906480269)) (node (lf 15638012073) (lf 120958090969136) (lf 15638012073) (lf 15638012073))) (node (node (lf 10805780631) (lf 3342685) (lf 10805780631) (lf 10805780631)) (node (lf 4362543145) (lf 1026930675532202056) (lf 4362543145) (lf 4362543145)) (node (lf 122609976631495) (lf 9150611991234194735176) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056437) (lf 1044916486806503444) (lf 2056437) (lf 2056437))) (node (node (lf 2214846493) (lf 810731505138958360) (lf 2214846493) (lf 2214846493)) (node (lf 4362592287) (lf 1144052853146370172) (lf 4362592287) (lf 4362592287)) (node (lf 53332690001951) (lf 135802303643708) (lf 53332690001951) (lf 53332690001951)) (node (lf 17114816699) (lf 1044943974597197894) (lf 17114816699) (lf 17114816699))) (node (node (lf 15503515783) (lf 900827138461597726) (lf 15503515783) (lf 15503515783)) (node (lf 125908377215173) (lf 1135023662652096540) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108474425541) (lf 130851414065166) (lf 128108474425541) (lf 128108474425541)) (node (lf 14167680482238152835136) (lf 8117450179329202356244) (lf 14167680482238152835136) (lf 14167680482238152835136))))) (node (node (node (node (lf 548883) (lf 9482770506747171569856) (lf 7231970438291049119770) (lf 548883)) (node (lf 1044936279962468516) (lf 878304193193394216) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8486430125394151096454) (lf 6420223629252828135454) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273482311) (lf 103364428267546) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 14161191059) (lf 3375425) (lf 8560280149878373056580) (lf 14161191059)) (node (lf 33538661720085) (lf 1144013270727770164) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728595) (lf 7084387492795500675124) (lf 1728595) (lf 1728595)) (node (lf 15906676941) (lf 13288210502) (lf 15906676941) (lf 15906676941))) (node (node (lf 33537319477275) (lf 3309929) (lf 33537319477275) (lf 33537319477275)) (node (lf 94905178124558541550665770) (lf 1135023663659057236) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711950489) (lf 9150621013826612281444) (lf 16711950489) (lf 16711950489)) (node (lf 7852564565) (lf 891800696545394720) (lf 7852564565) (lf 7852564565))) (node (node (lf 123705863954585) (lf 1143997877564981272) (lf 123705863954585) (lf 123705863954585)) (node (lf 70922862567457) (lf 1008898681950502940) (lf 70922862567457) (lf 70922862567457)) (node (lf 53332690051153) (lf 12013142058) (lf 53332690051153) (lf 53332690051153)) (node (lf 139105067049149) (lf 8781343811501069385742) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1597603) (lf 3326229) (lf 999887084515360800) (lf 1597603)) (node (lf 1433647) (lf 1116999921246863400) (lf 1433647) (lf 1433647)) (node (lf 876635) (lf 6862972514117985091624) (lf 876635) (lf 876635)) (node (lf 9076843046387410583718) (lf 129753110380576) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 117110136316053) (lf 3457353) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002839869819446395028) (lf 1135009370007896122) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544308434414017740820) (lf 8486529196882861523002) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 131407411994799) (lf 130856648556636) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 18144022421519) (lf 3375481) (lf 18144022421519) (lf 18144022421519)) (node (lf 33539064504349) (lf 1026943869671735392) (lf 33539064504349) (lf 33539064504349)) (node (lf 14832853147) (lf 11006828580) (lf 14832853147) (lf 14832853147)) (node (lf 974935) (lf 103363488743466) (lf 974935) (lf 974935))) (node (node (lf 6778331173) (lf 116557561364508) (lf 6778331173) (lf 6778331173)) (node (lf 106115557105825) (lf 864790088797028380) (lf 106115557105825) (lf 106115557105825)) (node (lf 17248821471) (lf 10335911962) (lf 17248821471) (lf 17248821471)) (node (lf 70927023726687) (lf 8560289127390813863950) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 10134610055) (lf 3490079) (lf 1044931877552914474) (lf 10134610055)) (node (lf 131403519221903) (lf 1008913530592428078) (lf 131403519221903) (lf 131403519221903)) (node (lf 8634058124478226382986) (lf 8412616109902717845544) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 13282196222757367775272) (lf 13153894442) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 10671546503) (lf 3539285) (lf 10671546503) (lf 10671546503)) (node (lf 1564839) (lf 1116998270033264704) (lf 1564839) (lf 1564839)) (node (lf 9003002017000365523092) (lf 9372081002112122585152) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140753462198448) (lf 891790800940744718) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 105014032031887) (lf 3441023) (lf 105014032031887) (lf 105014032031887)) (node (lf 139101174472891) (lf 1144039659006836836) (lf 139101174472891) (lf 139101174472891)) (node (lf 105181121531399715726917660) (lf 16577822828) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 16712016057) (lf 891816089708183612) (lf 16712016057) (lf 16712016057))) (node (node (lf 1368103) (lf 139647305891868) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 954873077803057180) (lf 1614019) (lf 1614019)) (node (lf 57731139264581) (lf 84671925010446) (lf 57731139264581) (lf 57731139264581)) (node (lf 70927023841401) (lf 6936714443421567451156) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 112159649513604) (lf 3473717) (lf 990888681219424304) (lf 112159649513604)) (node (lf 401449) (lf 900818890849321012) (lf 401449) (lf 401449)) (node (lf 7449747535) (lf 9150611973642008690728) (lf 7449747535) (lf 7449747535)) (node (lf 7449960547) (lf 130853695766576) (lf 7449960547) (lf 7449960547))) (node (node (lf 12416458905) (lf 3293535) (lf 12416458905) (lf 12416458905)) (node (lf 8120639529) (lf 1117002668079775816) (lf 8120639529) (lf 8120639529)) (node (lf 16711868629) (lf 9371981927318366765128) (lf 16711868629) (lf 16711868629)) (node (lf 2056439) (lf 84671790923802) (lf 2056439) (lf 2056439))) (node (node (lf 35736342749209) (lf 878307490654584856) (lf 35736342749209) (lf 35736342749209)) (node (lf 8523341883) (lf 756691601501437980) (lf 8523341883) (lf 8523341883)) (node (lf 105785658228184424664186958) (lf 135804585345118) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 2072701) (lf 1044956069225103452) (lf 2072701) (lf 2072701))) (node (node (lf 10920724719606218145828) (lf 1008893187278503966) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8412670170696942895236) (lf 1144031961552699420) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 125909316706469) (lf 9932455956) (lf 125909316706469) (lf 125909316706469)) (node (lf 141304359002305) (lf 1062930883168305172) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 990876586591518746) (lf 1204357)) (node (lf 3959808043) (lf 900827139132686376) (lf 3959808043) (lf 3959808043)) (node (lf 44535120453701) (lf 9297915704756752678942) (lf 44535120453701) (lf 44535120453701)) (node (lf 108203214755541699262988326) (lf 122056126218266) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1220629) (lf 3506497) (lf 8781695121958818873412) (lf 1220629)) (node (lf 93091568007182266614972436) (lf 900822189384204346) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14698586323) (lf 9298023803242437673012) (lf 14698586323) (lf 14698586323)) (node (lf 69826438291503) (lf 129755660517446) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 51131384569883) (lf 3162479) (lf 51131384569883) (lf 51131384569883)) (node (lf 138001394393243) (lf 1008923973604081750) (lf 138001394393243) (lf 138001394393243)) (node (lf 1117015867253227672) (lf 9372063007504822370404) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16712114405) (lf 1044923083876270112) (lf 16712114405) (lf 16712114405))) (node (node (lf 123156108132504) (lf 92368305192988) (lf 123156108132504) (lf 123156108132504)) (node (lf 96718788228421268288241696) (lf 1134999473395925020) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 53332689952801) (lf 1112497972765573188) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304224653501) (lf 720654011073822734) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 4630683653) (lf 3473689) (lf 7231916400593078714404) (lf 4630683653)) (node (lf 61026184060943) (lf 1144021519011135528) (lf 61026184060943) (lf 61026184060943)) (node (lf 1794253) (lf 9150368779262130241576) (lf 1794253) (lf 1794253)) (node (lf 66527500755045) (lf 103365099356196) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 954862087250813074) (lf 3260747) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 466967) (lf 900825487919087680) (lf 466967) (lf 466967)) (node (lf 14295916693) (lf 9150620990736868098106) (lf 14295916693) (lf 14295916693)) (node (lf 17248936173) (lf 130856782774366) (lf 17248936173) (lf 17248936173))) (node (node (lf 86441664369572614550798358) (lf 3473785) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723570860061) (lf 1117015862219309152) (lf 68723570860061) (lf 68723570860061)) (node (lf 14698569883) (lf 16577331248) (lf 14698569883) (lf 14698569883)) (node (lf 2023639) (lf 120955675050026) (lf 2023639) (lf 2023639))) (node (node (lf 125905424130211) (lf 123154631229468) (lf 125905424130211) (lf 125905424130211)) (node (lf 141300197695665) (lf 864793387331960860) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101304993) (lf 11812306992) (lf 15101304993) (lf 15101304993)) (node (lf 115457138711704186634747966) (lf 6936669407425293664276) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 13356032135) (lf 3457321) (lf 990899676335603754) (lf 13356032135)) (node (lf 1071961176731410598) (lf 1035935128356700206) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6241755205) (lf 9371846801737359360040) (lf 6241755205) (lf 6241755205)) (node (lf 15638257865) (lf 14898937898) (lf 15638257865) (lf 15638257865))) (node (node (lf 10330428900450345598996) (lf 3473751) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 2023591) (lf 1144019867797536832) (lf 2023591) (lf 2023591)) (node (lf 12618104422856248672278) (lf 9371900862525073948744) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 958563) (lf 720657313635237908) (lf 958563) (lf 958563))) (node (node (lf 7010483411371519295630) (lf 3309953) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1135012671898730676) (lf 1135033559263707238) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 9298167940976811344076) (lf 135799619289108) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8389615675) (lf 107761535418436) (lf 8389615675) (lf 8389615675))) (node (node (lf 11342766243) (lf 783713205909569566) (lf 11342766243) (lf 11342766243)) (node (lf 1613893) (lf 1035937872303685660) (lf 1613893) (lf 1613893)) (node (lf 59930430971941) (lf 103363622961166) (lf 59930430971941) (lf 59930430971941)) (node (lf 70927023808577) (lf 8560027921910960783380) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 783713206178758790) (lf 3408183) (lf 8191345257408394657840) (lf 783713206178758790)) (node (lf 11879702697) (lf 963869285632622644) (lf 11879702697) (lf 11879702697)) (node (lf 5302181903) (lf 9298194933431208296488) (lf 5302181903) (lf 5302181903)) (node (lf 15906726115) (lf 120958896275516) (lf 15906726115) (lf 15906726115))) (node (node (lf 50031738724379) (lf 3440993) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416622745) (lf 1144024265844047944) (lf 12416622745) (lf 12416622745)) (node (lf 15101255833) (lf 8412724220483030745172) (lf 15101255833) (lf 15101255833)) (node (lf 2056371) (lf 891797398010511386) (lf 2056371) (lf 2056371))) (node (node (lf 53330676293663) (lf 954870333587488792) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575611) (lf 963857187447488540) (lf 12953575611) (lf 12953575611)) (node (lf 123710025195679) (lf 720654009127665678) (lf 123710025195679) (lf 123710025195679)) (node (lf 70926889492573) (lf 1044957168736731230) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10920940896786848227366) (lf 1035914785042776094) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 56630687948871) (lf 1135030259721961500) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108474179749) (lf 108861583835156) (lf 128108474179749) (lf 128108474179749)) (node (lf 17249067233) (lf 8707908119275567382548) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 8191093047033168429088) (lf 1204359)) (node (lf 7315267627) (lf 963877533915988008) (lf 7315267627) (lf 7315267627)) (node (lf 1477237857281687620) (lf 9150422816960100646942) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 128108608643239) (lf 140747824168986) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 46732801187861) (lf 3195205) (lf 1062977062656868432) (lf 46732801187861)) (node (lf 134702591025301) (lf 963872584167505978) (lf 134702591025301) (lf 134702591025301)) (node (lf 14698569875) (lf 8486403096093294919738) (lf 14698569875) (lf 14698569875)) (node (lf 13503584176538181550126) (lf 14898937936) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 51131384569877) (lf 3285391) (lf 51131384569877) (lf 51131384569877)) (node (lf 1126003273486450842) (lf 1035945571368353878) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1794139) (lf 2023564) (lf 1794139) (lf 1794139)) (node (lf 16980549845) (lf 90169349062692) (lf 16980549845) (lf 16980549845))) (node (node (lf 123158188531864) (lf 98965375057948) (lf 123158188531864) (lf 123158188531864)) (node (lf 106115691421873) (lf 954858784151683100) (lf 106115691421873) (lf 106115691421873)) (node (lf 70925010214945) (lf 1112519962998456388) (lf 70925010214945) (lf 70925010214945)) (node (lf 139104664395965) (lf 7231970431693979353102) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 13221601413) (lf 3195163) (lf 8117450188125295378468) (lf 13221601413)) (node (lf 91276186993368266130636814) (lf 864786795295408174) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1794255) (lf 8412553059507934543912) (lf 1794255) (lf 1794255)) (node (lf 66527500754985) (lf 120957285662756) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1237015) (lf 3211601) (lf 1237015) (lf 1237015)) (node (lf 974871) (lf 963875882702389312) (lf 974871) (lf 974871)) (node (lf 16443482325) (lf 9298059838636526469184) (lf 16443482325) (lf 16443482325)) (node (lf 17248936113) (lf 130857722298476) (lf 17248936113) (lf 17248936113))) (node (node (lf 105014166282395) (lf 3219847) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362575901) (lf 1144037459983581280) (lf 4362575901) (lf 4362575901)) (node (lf 68725987057755) (lf 13288128563) (lf 68725987057755) (lf 68725987057755)) (node (lf 13872528070710259515496) (lf 846773496364630064) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 125905424130181) (lf 125357412614172) (lf 125905424130181) (lf 125905424130181)) (node (lf 9445602264933595545776) (lf 1026922976333217820) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1859683) (lf 1146960) (lf 1859683) (lf 1859683)) (node (lf 140204578824415) (lf 6051252713483388846100) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 352267) (lf 3457325) (lf 129749620490282) (lf 352267)) (node (lf 1450033) (lf 1135014320159031342) (lf 1450033) (lf 1450033)) (node (lf 15906480325) (lf 8265105207707556298792) (lf 15906480325) (lf 15906480325)) (node (lf 15638241449) (lf 103365904662576) (lf 15638241449) (lf 15638241449))) (node (node (lf 1261038684137005078) (lf 3195229) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 4362543157) (lf 963880280748900424) (lf 4362543157) (lf 4362543157)) (node (lf 14430134471) (lf 9150593976835685220424) (lf 14430134471) (lf 14430134471)) (node (lf 811091) (lf 846758103201841172) (lf 811091) (lf 811091))) (node (node (lf 8191210140627843072142) (lf 711652313336627224) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 138551351550132) (lf 1135043454868357240) (lf 138551351550132) (lf 138551351550132)) (node (lf 1135028616763703500) (lf 135800693030948) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 16980599019) (lf 1062957273595084868) (lf 16980599019) (lf 16980599019))) (node (node (lf 11745419427) (lf 837756401438113822) (lf 11745419427) (lf 11745419427)) (node (lf 97926681079912863791333380) (lf 1008922871206674460) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076773038304280612) (lf 120955809267726) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70926889394241) (lf 7231970434992514236436) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 7600842271574514024582) (lf 3522871) (lf 8560172059089269456956) (lf 7600842271574514024582)) (node (lf 1466419) (lf 1026919680415924276) (lf 1466419) (lf 1466419)) (node (lf 16040714439) (lf 9150485876150976970798) (lf 16040714439) (lf 16040714439)) (node (lf 1941613) (lf 108864805060676) (lf 1941613) (lf 1941613))) (node (node (lf 85232590957989897410068490) (lf 3391845) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711688377) (lf 1008922874092453972) (lf 16711688377) (lf 16711688377)) (node (lf 15101239497) (lf 9298276022413756923988) (lf 15101239497) (lf 15101239497)) (node (lf 2007157) (lf 1044919785341386778) (lf 2007157) (lf 2007157))) (node (node (lf 4362346525) (lf 1026904287253135384) (lf 4362346525) (lf 4362346525)) (node (lf 12819325103) (lf 1116979577059786780) (lf 12819325103) (lf 12819325103)) (node (lf 140202699579551) (lf 1112496870032703508) (lf 140202699579551) (lf 140202699579551)) (node (lf 68726792364093) (lf 1071984264059142248) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 128104984289447) (lf 1135014319085289502) (lf 128104984289447) (lf 128104984289447)) (node (lf 98531217821735768159698950) (lf 1135032458745249820) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 134705543946405) (lf 127553281785876) (lf 134705543946405) (lf 134705543946405)) (node (lf 141304224751809) (lf 7231844337501482516506) (lf 141304224751809) (lf 141304224751809)))))) (node (node (node (node (node (lf 90117) (lf 17249018049) (lf 1071941381091835930) (lf 90117)) (node (lf 828759099802173604) (lf 810740301231980584) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 127008023044231) (lf 1135043453861691420) (lf 127008023044231) (lf 127008023044231)) (node (lf 9003074083391570215076) (lf 90170288537626) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1812111379) (lf 3506491) (lf 8707755023276515573828) (lf 1812111379)) (node (lf 1466531) (lf 1116999922052169780) (lf 1466531) (lf 1466531)) (node (lf 5436465225) (lf 9298167915131978907694) (lf 5436465225) (lf 5436465225)) (node (lf 16980484331) (lf 129755526299716) (lf 16980484331) (lf 16980484331))) (node (node (lf 981886983751221386) (lf 3424615) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1531963) (lf 1035944475614822484) (lf 1531963) (lf 1531963)) (node (lf 16711852185) (lf 9298276029010826690656) (lf 16711852185) (lf 16711852185)) (node (lf 8389566565) (lf 792721504743063584) (lf 8389566565) (lf 8389566565))) (node (node (lf 53330676293657) (lf 1116999920173121560) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114325151) (lf 900812289282998300) (lf 17114325151) (lf 17114325151)) (node (lf 9371954918370892693662) (lf 1071944679626792992) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304224768189) (lf 5903651735997144842254) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 1597579) (lf 3195157) (lf 8117360113933724549152) (lf 1597579)) (node (lf 7315267621) (lf 1035920282600914984) (lf 7315267621) (lf 7315267621)) (node (lf 127556839325892) (lf 9150620975343705309214) (lf 127556839325892) (lf 127556839325892)) (node (lf 131407143297191) (lf 120957017227296) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 99516071190675) (lf 3211591) (lf 99516071190675) (lf 99516071190675)) (node (lf 6936804533563976614036) (lf 1035930178205564986) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135043605) (lf 9150539925943575281722) (lf 64327135043605) (lf 64327135043605)) (node (lf 16040911023) (lf 122060555403356) (lf 16040911023) (lf 16040911023))) (node (node (lf 1302559) (lf 3506547) (lf 1302559) (lf 1302559)) (node (lf 35738222026781) (lf 1135024766928781398) (lf 35738222026781) (lf 35738222026781)) (node (lf 14967087323) (lf 12013797408) (lf 14967087323) (lf 14967087323)) (node (lf 991351) (lf 1044925282899525668) (lf 991351) (lf 991351))) (node (node (lf 1351717) (lf 107215269134364) (lf 1351717) (lf 1351717)) (node (lf 141300197744801) (lf 1135002771930857500) (lf 141300197744801) (lf 141300197744801)) (node (lf 15101321437) (lf 1153057309057876060) (lf 15101321437) (lf 15101321437)) (node (lf 9445872513899808129212) (lf 8781532962685419290638) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1105927) (lf 3359007) (lf 8707854084876131860516) (lf 1105927)) (node (lf 131403519221927) (lf 954870335063883822) (lf 131403519221927) (lf 131403519221927)) (node (lf 1925339) (lf 9371810772940340330536) (lf 1925339) (lf 1925339)) (node (lf 66527500509225) (lf 140748495257636) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10671562903) (lf 3375445) (lf 10671562903) (lf 10671562903)) (node (lf 1515671) (lf 1026927930309902400) (lf 1515671) (lf 1515671)) (node (lf 134705007206597) (lf 9298185939426093072448) (lf 134705007206597) (lf 134705007206597)) (node (lf 140753462198504) (lf 78074721157134) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 122606352326799) (lf 3359103) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723570810909) (lf 1117018065000661092) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725718556701) (lf 16577708126) (lf 68725718556701) (lf 68725718556701)) (node (lf 16712114361) (lf 1062946278478807088) (lf 16712114361) (lf 16712114361))) (node (node (lf 8412526037914533249156) (lf 138546786828299) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1597507) (lf 900825483422728220) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 15973056622) (lf 15504007331) (lf 15504007331)) (node (lf 9445881518900173848766) (lf 8191075026037589147668) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 112159649513604) (lf 3375413) (lf 8117450194722365145136) (lf 112159649513604)) (node (lf 3288719401) (lf 878304193998700596) (lf 3288719401) (lf 3288719401)) (node (lf 1062970472097415308) (lf 9298167911833444024360) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9150634525732254580904) (lf 122057602613296) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 101715631349909) (lf 3162463) (lf 101715631349909) (lf 101715631349909)) (node (lf 4362543129) (lf 1026930679290298440) (lf 4362543129) (lf 4362543129)) (node (lf 9076798001593970114710) (lf 9371972920119112007752) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007267) (lf 1062930885316018196) (lf 2007267) (lf 2007267))) (node (node (lf 35736342749213) (lf 878300893584719896) (lf 35736342749213) (lf 35736342749213)) (node (lf 8523358271) (lf 1144052856904466556) (lf 8523358271) (lf 8523358271)) (node (lf 69825498701855) (lf 135802840514628) (lf 69825498701855) (lf 69825498701855)) (node (lf 16846250171) (lf 127552744915024) (lf 16846250171) (lf 16846250171))) (node (node (lf 8486285992611741450374) (lf 954849991749959710) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670172896167502018) (lf 1144030862041055260) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 128108474425509) (lf 84672327663636) (lf 128108474425509) (lf 128108474425509)) (node (lf 141304359002361) (lf 8560181044298291658772) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162371) (lf 8191201130125690634266) (lf 77978150488493595035746308)) (node (lf 1044936280432255142) (lf 864783496760524840) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 8486466154191170060422) (lf 7379454321087469649950) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731273482279) (lf 108861986488346) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 10403111059) (lf 3408193) (lf 8707854102468317904964) (lf 10403111059)) (node (lf 93089501971846011145191444) (lf 1144021519816441908) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5839167571) (lf 7379535397975390371892) (lf 5839167571) (lf 5839167571)) (node (lf 16980484301) (lf 120959567364166) (lf 16980484301) (lf 16980484301))) (node (node (lf 51129505521691) (lf 3178861) (lf 51129505521691) (lf 51129505521691)) (node (lf 94905178124558541550665754) (lf 1135023667417153620) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711753881) (lf 9298194966416557129828) (lf 16711753881) (lf 16711753881)) (node (lf 7852564533) (lf 87970326118432) (lf 7852564533) (lf 7852564533))) (node (node (lf 123708011454623) (lf 1144021517937393688) (lf 123708011454623) (lf 123708011454623)) (node (lf 70922862469153) (lf 1026913080728420380) (lf 70922862469153) (lf 70922862469153)) (node (lf 70925010329693) (lf 135804584968234) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224719069) (lf 720654008523685902) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 7158066364012550996100) (lf 3375385) (lf 8781641058972081029152) (lf 7158066364012550996100)) (node (lf 26941189349391) (lf 1134999474403246120) (lf 26941189349391) (lf 26941189349391)) (node (lf 99740291233317385855844362) (lf 7379481348182792060968) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 9076870068535266164902) (lf 130852622024736) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117110136283269) (lf 3162443) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857884217955877012) (lf 1135014320964337722) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12544308438262509764628) (lf 9150611983537613340730) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 140203773452463) (lf 140752253354076) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 52229017165839) (lf 3408249) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723570860085) (lf 1026943873429831776) (lf 68723570860085) (lf 68723570860085)) (node (lf 14967070931) (lf 1466410) (lf 14967070931) (lf 14967070931)) (node (lf 2040055) (lf 107761535320106) (lf 2040055) (lf 2040055))) (node (node (lf 55528894308389) (lf 116561319460892) (lf 55528894308389) (lf 55528894308389)) (node (lf 141300197728433) (lf 900818886352863260) (lf 141300197728433) (lf 141300197728433)) (node (lf 15101321377) (lf 10738565152) (lf 15101321377) (lf 15101321377)) (node (lf 70927023726655) (lf 8781650056275731136526) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 11208351879) (lf 3375401) (lf 882808885621522474) (lf 11208351879)) (node (lf 131403384938639) (lf 1026916381881040942) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436448837) (lf 8486403086197690269736) (lf 5436448837) (lf 5436448837)) (node (lf 15638257893) (lf 13288128554) (lf 15638257893) (lf 15638257893))) (node (node (lf 14429708439) (lf 3359063) (lf 14429708439) (lf 14429708439)) (node (lf 1564823) (lf 1116999922857476160) (lf 1564823) (lf 1564823)) (node (lf 1761367) (lf 8265096218100487585864) (lf 1761367) (lf 1761367)) (node (lf 140753462165680) (lf 1044913188271620110) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 122606218076303) (lf 3473791) (lf 122606218076303) (lf 122606218076303)) (node (lf 139100906021045) (lf 1144039662764933220) (lf 139100906021045) (lf 139100906021045)) (node (lf 105181121517887267174711324) (lf 135799216635918) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 9445854497302812360888) (lf 990895281510514748) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3154452519) (lf 139651063988252) (lf 3154452519) (lf 3154452519)) (node (lf 1630403) (lf 963880277192015900) (lf 1630403) (lf 1630403)) (node (lf 59930162520133) (lf 87970459942926) (lf 59930162520133) (lf 59930162520133)) (node (lf 70927023841377) (lf 7231862348601457147924) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1171471) (lf 3506485) (lf 999895880608383024) (lf 1171471)) (node (lf 532529) (lf 900827139937992756) (lf 532529) (lf 532529)) (node (lf 5436465167) (lf 9298185926231953539112) (lf 5436465167) (lf 5436465167)) (node (lf 8255299691) (lf 140749300564016) (lf 8255299691) (lf 8255299691))) (node (node (lf 828750302635278484) (lf 3318163) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8120639513) (lf 1117002671837872200) (lf 8120639513) (lf 8120639513)) (node (lf 14430150809) (lf 9298276015816687157320) (lf 14430150809) (lf 14430150809)) (node (lf 2023651) (lf 792718206208180250) (lf 2023651) (lf 2023651))) (node (node (lf 53328528793625) (lf 900803497686532120) (lf 53328528793625) (lf 53328528793625)) (node (lf 4228243487) (lf 837756396002066460) (lf 4228243487) (lf 4228243487)) (node (lf 105784551419033653416149022) (lf 135805256433768) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926889607277) (lf 1062970467734618204) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 89464347826477860678582308) (lf 1008913529518686238) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 8412670172895966150788) (lf 1026943867054456860) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 134706081112293) (lf 96766955749396) (lf 134706081112293) (lf 134706081112293)) (node (lf 17249067257) (lf 8191345242015231868948) (lf 17249067257) (lf 17249067257))))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1062934181703188506) (lf 1335429)) (node (lf 90068884532267569981440010) (lf 954855489308098600) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729259987013) (lf 8264925058224903012382) (lf 57729259987013) (lf 57729259987013)) (node (lf 108203214782563847118569510) (lf 127553684439066) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 29139004497941) (lf 3522881) (lf 1062958370958999622) (lf 29139004497941)) (node (lf 103916265447589) (lf 900827140340645946) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295916691) (lf 9298059832039456702516) (lf 14295916691) (lf 14295916691)) (node (lf 13503584176538450182222) (lf 130855172161606) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 33537319477269) (lf 3211631) (lf 33537319477269) (lf 33537319477269)) (node (lf 855787295844221082) (lf 1008923977362178134) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1117010369560772760) (lf 1146931) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 16712114389) (lf 1062937482385784864) (lf 16712114389) (lf 16712114389))) (node (node (lf 1008911880453079192) (lf 107213658325020) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 96718788228421268288176160) (lf 1144006672784883740) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 70925010313297) (lf 107764152664132) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224522429) (lf 8117288046444081840142) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 4630814725) (lf 3490073) (lf 7231970443788607258660) (lf 4630814725)) (node (lf 25841409253391) (lf 810743599766863918) (lf 25841409253391) (lf 25841409253391)) (node (lf 1925325) (lf 9297942731852075089960) (lf 1925325) (lf 1925325)) (node (lf 57731273498697) (lf 107763145932836) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7822230218758660702340) (lf 3293515) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 417815) (lf 900827140743299136) (lf 417815) (lf 417815)) (node (lf 121510330785989) (lf 9298194943326812946490) (lf 121510330785989) (lf 121510330785989)) (node (lf 16040960177) (lf 140752387571806) (lf 16040960177) (lf 16040960177))) (node (node (lf 86441664369572614550765582) (lf 3506553) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4362575925) (lf 1117015865977405536) (lf 4362575925) (lf 4362575925)) (node (lf 16846119067) (lf 12617932860) (lf 16846119067) (lf 16846119067)) (node (lf 2039929) (lf 122055186694186) (lf 2039929) (lf 2039929))) (node (node (lf 125906229436579) (lf 123151745310748) (lf 125906229436579) (lf 125906229436579)) (node (lf 141300197695649) (lf 900822184887795740) (lf 141300197695649) (lf 141300197695649)) (node (lf 141302345474209) (lf 12617613372) (lf 141302345474209) (lf 141302345474209)) (node (lf 115457138711704186634616894) (lf 693635711844433940) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 891803995751956615) (lf 3506473) (lf 1044942872669356074) (lf 891803995751956615)) (node (lf 1071953480082833550) (lf 1116988374428614702) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 7315497029) (lf 8265096200508301541416) (lf 7315497029) (lf 7315497029)) (node (lf 15638257833) (lf 15570108458) (lf 15638257833) (lf 15638257833))) (node (node (lf 1261025489527685140) (lf 3490135) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 2023575) (lf 1144021520621748288) (lf 2023575) (lf 2023575)) (node (lf 12618104419007622332438) (lf 9371909869724328706120) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 958547) (lf 738671712144752660) (lf 958547) (lf 958547))) (node (node (lf 8191075032088930599054) (lf 107215269134347) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1135012671898730676) (lf 1135033563021803622) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1008927827197329612) (lf 98416626597914) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 8523833435) (lf 990899679557025860) (lf 8523833435) (lf 8523833435))) (node (node (lf 11745435815) (lf 878297595452440606) (lf 11745435815) (lf 11745435815)) (node (lf 55531042054213) (lf 1117002666804314140) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731139018789) (lf 107761669537806) (lf 57731139018789) (lf 57731139018789)) (node (lf 70927023611969) (lf 846758097832984596) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 927828394254614662) (lf 3424567) (lf 8707854091473201627184) (lf 927828394254614662)) (node (lf 12953460911) (lf 963877534721294388) (lf 12953460911) (lf 12953460911)) (node (lf 7449862223) (lf 9371981909726180720680) (lf 7449862223) (lf 7449862223)) (node (lf 16846266603) (lf 122058407919676) (lf 16846266603) (lf 16846266603))) (node (node (lf 85232590831888008332066826) (lf 3490145) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622837) (lf 1144024269602144328) (lf 16711622837) (lf 16711622837)) (node (lf 16711868617) (lf 9298167936022699835476) (lf 16711868617) (lf 16711868617)) (node (lf 1859795) (lf 84671791235098) (lf 1859795) (lf 1859795))) (node (node (lf 2214830105) (lf 963853892469833752) (lf 2214830105) (lf 2214830105)) (node (lf 12953575599) (lf 1008893184392282140) (lf 12953575599) (lf 12953575599)) (node (lf 140202833862871) (lf 98416223141908) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889492541) (lf 1062971567246245982) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10920940896786848227364) (lf 1116979578335592478) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 98531217821735768226848834) (lf 1144037459110920220) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 134706081079493) (lf 9932767252) (lf 134706081079493) (lf 134706081079493)) (node (lf 17249067201) (lf 720660605593452570) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 1335431) (lf 3162383) (lf 87966299275296) (lf 1335431)) (node (lf 4093992997) (lf 1008898684836642856) (lf 4093992997) (lf 4093992997)) (node (lf 13490512069) (lf 8486403080700132130846) (lf 13490512069) (lf 13490512069)) (node (lf 131407277777095) (lf 90170691190816) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 83417800140907063963435012) (lf 3227973) (lf 9445732885811436437596) (lf 83417800140907063963435012)) (node (lf 103915996881045) (lf 1008908580441292858) (lf 103915996881045) (lf 103915996881045)) (node (lf 8043744303020015894674) (lf 9150485882748046737466) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16040943847) (lf 15570108496) (lf 16040943847) (lf 16040943847))) (node (node (lf 10478020867438799962132) (lf 3309935) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1126004372998078618) (lf 1035945575126450262) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6376104027) (lf 12013649934) (lf 6376104027) (lf 6376104027)) (node (lf 16980549813) (lf 792723703766319140) (lf 16980549813) (lf 16980549813))) (node (node (lf 2885984291) (lf 107214463729692) (lf 2885984291) (lf 2885984291)) (node (lf 106115691421857) (lf 1008901980485435420) (lf 106115691421857) (lf 106115691421857)) (node (lf 12986944728738600452128) (lf 1112511167039520838) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 139104127525053) (lf 8117414147233648443406) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 11074183301) (lf 3244315) (lf 8560172045895129923620) (lf 11074183301)) (node (lf 91277957943850287122169894) (lf 878307492130979886) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1925327) (lf 9150422822457658785832) (lf 1925327) (lf 1925327)) (node (lf 57731273269289) (lf 122056797306916) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 2080579607) (lf 3244369) (lf 2080579607) (lf 2080579607)) (node (lf 93696104730989123072213014) (lf 963877535526600768) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14832803989) (lf 9371846814931498893376) (lf 14832803989) (lf 14832803989)) (node (lf 17248919785) (lf 140753327095916) (lf 17248919785) (lf 17248919785))) (node (node (lf 122606352326811) (lf 3375485) (lf 122606352326811) (lf 122606352326811)) (node (lf 8389140541) (lf 1144037463741677664) (lf 8389140541) (lf 8389140541)) (node (lf 53332555816989) (lf 13289021510) (lf 53332555816989) (lf 53332555816989)) (node (lf 113643749955258445950943288) (lf 882802293383659568) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 125906229436549) (lf 126453166161948) (lf 125906229436549) (lf 125906229436549)) (node (lf 9445602264933595545760) (lf 1035930175722176540) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6913040483) (lf 14765097052) (lf 6913040483) (lf 6913040483)) (node (lf 140203773386943) (lf 6493974571253223391252) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1155211) (lf 3359023) (lf 1062970465587003434) (lf 1155211)) (node (lf 3288719401) (lf 1144009972192886830) (lf 3288719401) (lf 3288719401)) (node (lf 13758931085) (lf 9150548923247225389096) (lf 13758931085) (lf 13758931085)) (node (lf 136904835899561) (lf 107763951239216) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1261038684137005076) (lf 3244381) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 3825639465) (lf 963880284506996808) (lf 3825639465) (lf 3825639465)) (node (lf 14967038151) (lf 9298167929425630068808) (lf 14967038151) (lf 14967038151)) (node (lf 811059) (lf 882786900220870676) (lf 811059) (lf 811059))) (node (node (lf 8191210140077751713934) (lf 756688309610414104) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564735) (lf 1135043458626453624) (lf 1564735) (lf 1564735)) (node (lf 1135030266232471756) (lf 12013633578) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 16980599003) (lf 1071964472849842244) (lf 16980599003) (lf 16980599003))) (node (node (lf 15503515811) (lf 864777999202385950) (lf 15503515811) (lf 15503515811)) (node (lf 97926681115943859833552900) (lf 1026937269984591900) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 107598678058756990325784612) (lf 122055320911886) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 70926620958785) (lf 7305757411287486660628) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 5436088335) (lf 3359035) (lf 8781532987974186729532) (lf 5436088335)) (node (lf 434227) (lf 1026927929504596020) (lf 434227) (lf 434227)) (node (lf 13893165199) (lf 9371846805035894243374) (lf 13893165199) (lf 13893165199)) (node (lf 68726792478821) (lf 13153992772) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 102815008776339) (lf 3424613) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416524441) (lf 1008922877850550356) (lf 12416524441) (lf 12416524441)) (node (lf 16711950549) (lf 9150621006130030886998) (lf 16711950549) (lf 16711950549)) (node (lf 8389599349) (lf 1062934183850901530) (lf 8389599349) (lf 8389599349))) (node (node (lf 6509830173) (lf 1026927927625547800) (lf 6509830173) (lf 6509830173)) (node (lf 12819325087) (lf 1134993975837704220) (lf 12819325087) (lf 12819325087)) (node (lf 9371954918371161194702) (lf 882803943590625306) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 114852675792889672658419772) (lf 5682263785514463297550) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 101716705222821) (lf 1144001176099864606) (lf 101716705222821) (lf 101716705222821)) (node (lf 113812943986823) (lf 1144039658134208540) (lf 113812943986823) (lf 113812943986823)) (node (lf 9003074085041039229124) (lf 129752305074196) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 17249050849) (lf 720660608143589402) (lf 17249050849) (lf 17249050849)))))) (node (node (node (node (node (lf 90119) (lf 141303956119745) (lf 8117360110635189665818) (lf 90119)) (node (lf 8560118009301034123428) (lf 878300894658461736) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8486466157489772093634) (lf 1144050653250650140) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9003074085041038983332) (lf 10335109146) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10134659219) (lf 3522875) (lf 8781541999571487998020) (lf 10134659219)) (node (lf 1466515) (lf 1135006071473012788) (lf 1466515) (lf 1466515)) (node (lf 6510223433) (lf 9150611976940543574062) (lf 6510223433) (lf 6510223433)) (node (lf 139104127639781) (lf 130855037943876) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 8043618172539877081226) (lf 3457383) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 33539064422427) (lf 1117009265149542484) (lf 33539064422427) (lf 33539064422427)) (node (lf 16711950537) (lf 9372063005305799114848) (lf 16711950537) (lf 16711950537)) (node (lf 8389566549) (lf 846764700271607840) (lf 8389566549) (lf 8389566549))) (node (node (lf 6510092321) (lf 1134990678310223896) (lf 6510092321) (lf 6510092321)) (node (lf 1581121) (lf 954855485616750620) (lf 1581121) (lf 1581121)) (node (lf 9371950412022486253726) (lf 1112496871106445348) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 139105067180253) (lf 6936669404126758780942) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1335443) (lf 3227925) (lf 882793493264105504) (lf 1335443)) (node (lf 7315365925) (lf 1035935127954047016) (lf 7315365925) (lf 7315365925)) (node (lf 745549) (lf 9298275992726942973982) (lf 745549) (lf 745549)) (node (lf 9076870068535266394310) (lf 122056528871456) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 117110136283283) (lf 3227975) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424759972) (lf 1116994971498381370) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308438262509879364) (lf 8412724206189379584058) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 17114718415) (lf 127558113624156) (lf 17114718415) (lf 17114718415))) (node (node (lf 18144022454287) (lf 3539315) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723839311931) (lf 1144031962425442390) (lf 68723839311931) (lf 68723839311931)) (node (lf 14832853203) (lf 11006271524) (lf 14832853203) (lf 14832853203)) (node (lf 1040503) (lf 1062939681409040420) (lf 1040503) (lf 1040503))) (node (node (lf 55528894275619) (lf 109960491499548) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115557171377) (lf 1144009971319816220) (lf 106115557171377) (lf 106115557171377)) (node (lf 141302345490653) (lf 9530605582) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445872510601273245884) (lf 8191345238716696985614) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 4764852231) (lf 3408159) (lf 990888681219162154) (lf 4764852231)) (node (lf 105015240155279) (lf 963865987097739310) (lf 105015240155279) (lf 105015240155279)) (node (lf 1794187) (lf 7822320299542938452008) (lf 1794187) (lf 1794187)) (node (lf 13282196222757368004680) (lf 11811553322) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 10671546515) (lf 3391829) (lf 10671546515) (lf 10671546515)) (node (lf 2023609) (lf 1035933476740448320) (lf 2023609) (lf 2023609)) (node (lf 121510330671253) (lf 9298276011418640646208) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153052362330144944) (lf 846754804666957838) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 122608365609119) (lf 3383707) (lf 122608365609119) (lf 122608365609119)) (node (lf 8389107741) (lf 1135032459752079460) (lf 8389107741) (lf 8389107741)) (node (lf 105181121531399715726983244) (lf 15570722920) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 17249018089) (lf 1153018271026380848) (lf 17249018089) (lf 17249018089))) (node (node (lf 1026919682161262724) (lf 138547794247708) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 565315) (lf 1008911876090232860) (lf 565315) (lf 565315)) (node (lf 8634112179769926238370) (lf 17181016192) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9408965512754617893054) (lf 8560009907512451268628) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 112159649513604) (lf 3391797) (lf 8560172052492199690288) (lf 112159649513604)) (node (lf 4362477615) (lf 864790093830291508) (lf 4362477615) (lf 4362477615)) (node (lf 5436465223) (lf 9371954888128416448552) (lf 5436465223) (lf 5436465223)) (node (lf 7449976939) (lf 127555160834096) (lf 7449976939) (lf 7449976939))) (node (node (lf 10805780629) (lf 3211615) (lf 10805780629) (lf 10805780629)) (node (lf 8120705081) (lf 1035937874786959432) (lf 8120705081) (lf 8120705081)) (node (lf 15101255893) (lf 9150620998433449492552) (lf 15101255893) (lf 15101255893)) (node (lf 2007251) (lf 720660612170121242) (lf 2007251) (lf 2007251))) (node (node (lf 53328528793629) (lf 837753102903230488) (lf 53328528793629) (lf 53328528793629)) (node (lf 4228341807) (lf 8265042148516679974936) (lf 4228341807) (lf 4228341807)) (node (lf 69825364451415) (lf 16577036368) (lf 69825364451415) (lf 69825364451415)) (node (lf 16846119099) (lf 140746884644944) (lf 16846119099) (lf 16846119099))) (node (node (lf 1384489) (lf 954870333990141982) (lf 1384489) (lf 1384489)) (node (lf 7822338331541218279556) (lf 1008923970718318620) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 130307497681093) (lf 87970862596116) (lf 130307497681093) (lf 130307497681093)) (node (lf 17249067261) (lf 8781541973183208931348) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 8117450182627737239578) (lf 1106053)) (node (lf 1044936280432255140) (lf 878307491728326696) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 8486466157489704943750) (lf 8264898036627138740254) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61029942616135) (lf 10335420442) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 14161240211) (lf 3440961) (lf 8560289157077627813956) (lf 14161240211)) (node (lf 93091568025198314593337380) (lf 864793392365174842) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6107603027) (lf 9297996781644673400884) (lf 6107603027) (lf 6107603027)) (node (lf 1135037413930598604) (lf 122059079008326) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 33537051025429) (lf 3195245) (lf 33537051025429) (lf 33537051025429)) (node (lf 105016045559963) (lf 1144030862913814612) (lf 105016045559963) (lf 105016045559963)) (node (lf 1117015867253227720) (lf 9371981942711529554020) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 7852433461) (lf 990879888347725856) (lf 7852433461) (lf 7852433461))) (node (node (lf 123708011454617) (lf 86870746972188) (lf 123708011454617) (lf 123708011454617)) (node (lf 96716463925156082222497824) (lf 1035920280117379100) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 53332690051105) (lf 1112496871911751728) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224719037) (lf 6936696425724523053070) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1089541) (lf 3408153) (lf 846766893926006820) (lf 1089541)) (node (lf 61026184060971) (lf 1135014319756378152) (lf 61026184060971) (lf 61026184060971)) (node (lf 1695949) (lf 8264925063722461151272) (lf 1695949) (lf 1695949)) (node (lf 9076870067985174806694) (lf 11006197796) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 810731505810817156) (lf 3195211) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 516153) (lf 1144016569262653498) (lf 516153) (lf 516153)) (node (lf 14832804051) (lf 9298185936127558189114) (lf 14832804051) (lf 14832804051)) (node (lf 9372022478413690945710) (lf 127558247841886) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 17044242358287) (lf 3424633) (lf 17044242358287) (lf 17044242358287)) (node (lf 4094124061) (lf 1035951068926492768) (lf 4094124061) (lf 4094124061)) (node (lf 16846151899) (lf 2023466) (lf 16846151899) (lf 16846151899)) (node (lf 2089207) (lf 108861046964266) (lf 2089207) (lf 2089207))) (node (node (lf 6778429477) (lf 117657073008668) (lf 6778429477) (lf 6778429477)) (node (lf 141300197728417) (lf 1116991671687872540) (lf 141300197728417) (lf 141300197728417)) (node (lf 141302345490593) (lf 11007000612) (lf 141302345490593) (lf 141302345490593)) (node (lf 70927023595583) (lf 5903651739295679725588) (lf 70927023595583) (lf 70927023595583)))) (node (node (node (lf 13355835527) (lf 3408169) (lf 891820483057057834) (lf 13355835527)) (node (lf 131404458745999) (lf 1026927929101942830) (lf 131404458745999) (lf 131404458745999)) (node (lf 6241787981) (lf 9150485872852442087464) (lf 6241787981) (lf 6241787981)) (node (lf 136904835916005) (lf 655402) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7895918115861830975622) (lf 3408215) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023615) (lf 1135012668542779456) (lf 2023615) (lf 2023615)) (node (lf 52232641470535) (lf 9150539933640156676168) (lf 52232641470535) (lf 52232641470535)) (node (lf 140753327947952) (lf 1152999579328708622) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 122606218043535) (lf 3506559) (lf 122606218043535) (lf 122606218043535)) (node (lf 139101174472885) (lf 1117019160754192486) (lf 139101174472885) (lf 139101174472885)) (node (lf 105181121531399715324264476) (lf 81373256114196) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 2056315) (lf 1044938477039059004) (lf 2056315) (lf 2056315))) (node (node (lf 6912548903) (lf 756691608145297438) (lf 6912548903) (lf 6912548903)) (node (lf 1728707) (lf 1008916274136809500) (lf 1728707) (lf 1728707)) (node (lf 55531981545509) (lf 90169483231246) (lf 55531981545509) (lf 55531981545509)) (node (lf 70927023841345) (lf 738671708118220820) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 3154370575) (lf 3522869) (lf 1044931877553176624) (lf 3154370575)) (node (lf 4362477609) (lf 954862086377865268) (lf 4362477609) (lf 4362477609)) (node (lf 6375989319) (lf 9371972902526925963304) (lf 6375989319) (lf 6375989319)) (node (lf 7449960491) (lf 107764756545596) (lf 7449960491) (lf 7449960491))) (node (node (lf 1269787) (lf 3342687) (lf 1269787) (lf 1269787)) (node (lf 12953526453) (lf 1135017066589290568) (lf 12953526453) (lf 12953526453)) (node (lf 15101255881) (lf 9372062992111659581512) (lf 15101255881) (lf 15101255881)) (node (lf 2056419) (lf 846761401736724506) (lf 2056419) (lf 2056419))) (node (node (lf 4362346527) (lf 900827138058944536) (lf 4362346527) (lf 4362346527)) (node (lf 8523341871) (lf 900806791724777500) (lf 8523341871) (lf 8523341871)) (node (lf 105785658228184424664121374) (lf 135805524869228) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889607261) (lf 1071977666989375580) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 10920940892388331929636) (lf 1026907585788018718) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1630279) (lf 1035951066443415580) (lf 1630279) (lf 1630279)) (node (lf 130307766132933) (lf 103364025614356) (lf 130307766132933) (lf 130307766132933)) (node (lf 141304358969569) (lf 8560280123490093989908) (lf 141304358969569) (lf 141304358969569))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 738678302637850656) (lf 1597573)) (node (lf 3288686629) (lf 954870334661230632) (lf 3288686629) (lf 3288686629)) (node (lf 57729796874311) (lf 9150368773764572102686) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407277777123) (lf 129752707727386) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 46731190542357) (lf 3547567) (lf 8707908146763358076998) (lf 46731190542357)) (node (lf 103916265447573) (lf 954865384912748602) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698602707) (lf 9371846808334429126708) (lf 14698602707) (lf 14698602707)) (node (lf 13503516619794991923246) (lf 140750776959046) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 51129505521685) (lf 3244399) (lf 51129505521685) (lf 51129505521685)) (node (lf 1126004373065261234) (lf 1026938372113596502) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1117015867253129368) (lf 1466508) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16712114357) (lf 1071944681640542240) (lf 16712114357) (lf 16712114357))) (node (node (lf 123158188531870) (lf 95666840125468) (lf 123158188531870) (lf 123158188531870)) (node (lf 96718788228421268019740704) (lf 837765192095219740) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 53332555735073) (lf 1112511166905303108) (lf 53332555735073) (lf 53332555735073)) (node (lf 139104664527069) (lf 8191075022739054264334) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 10000375941) (lf 3522841) (lf 846766895268331556) (lf 10000375941)) (node (lf 61026049810447) (lf 878300895061114926) (lf 61026049810447) (lf 61026049810447)) (node (lf 1679499) (lf 7379535391378320605224) (lf 1679499) (lf 1679499)) (node (lf 57731273498665) (lf 108862657576996) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 954862087049461892) (lf 3342667) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 516119) (lf 954868683447631936) (lf 516119) (lf 516119)) (node (lf 121510330785941) (lf 9298276008120105762874) (lf 121510330785941) (lf 121510330785941)) (node (lf 17248936169) (lf 129757942218856) (lf 17248936169) (lf 17248936169))) (node (node (lf 88521357615255) (lf 3539321) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738221977629) (lf 1135030260728823904) (lf 35738221977629) (lf 35738221977629)) (node (lf 9224371956933029675162) (lf 16577429564) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926621122665) (lf 127552744914986) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 99517145063557) (lf 123158389325852) (lf 99517145063557) (lf 99517145063557)) (node (lf 141300197630113) (lf 954865381221548060) (lf 141300197630113) (lf 141300197630113)) (node (lf 17248821409) (lf 13154484292) (lf 17248821409) (lf 17248821409)) (node (lf 115457138711701987074490430) (lf 8117261028144852451348) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 122891) (lf 3522857) (lf 1071964470836232234) (lf 122891)) (node (lf 1071961176731410574) (lf 1116999921649516590) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7315628109) (lf 9150539916047970631720) (lf 7315628109) (lf 7315628109)) (node (lf 16712016101) (lf 15838576682) (lf 16712016101) (lf 16712016101))) (node (node (lf 10330428900450345598996) (lf 3539287) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9076653869361316282518) (lf 954873081494143048) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12618104422856248573974) (lf 8412724213885960978504) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 958515) (lf 81373256040468) (lf 958515) (lf 958515))) (node (node (lf 8191210140627843104918) (lf 83572212072472) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 138551351550138) (lf 1144040758518464614) (lf 138551351550138) (lf 138551351550138)) (node (lf 1135030266232520916) (lf 135800021942298) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8523833403) (lf 999906878811783236) (lf 8523833403) (lf 8523833403))) (node (node (lf 11342766215) (lf 810734803673841694) (lf 11342766215) (lf 11342766215)) (node (lf 97926681115943860034904130) (lf 1135017065582231580) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 59930162274341) (lf 108861181181966) (lf 59930162274341) (lf 59930162274341)) (node (lf 70926889590881) (lf 7231916391796985692180) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 927837190347636870) (lf 3473719) (lf 7305793462074738245692) (lf 927837190347636870)) (node (lf 12953460905) (lf 1008905281906409524) (lf 12953460905) (lf 12953460905)) (node (lf 7449731087) (lf 9298275998224501112872) (lf 7449731087) (lf 7449731087)) (node (lf 16040943843) (lf 129754989428796) (lf 16040943843) (lf 16040943843))) (node (node (lf 85232590957989897477251082) (lf 3514795) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953526441) (lf 963886877818667092) (lf 12953526441) (lf 12953526441)) (node (lf 14430052505) (lf 9298185950421209350228) (lf 14430052505) (lf 14430052505)) (node (lf 1859763) (lf 990876589812842522) (lf 1859763) (lf 1859763))) (node (node (lf 35736342732825) (lf 1008889888743620632) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575583) (lf 1026907583170199580) (lf 12953575583) (lf 12953575583)) (node (lf 123710025162911) (lf 846758101792555028) (lf 123710025162911) (lf 123710025162911)) (node (lf 70926889361469) (lf 1153043559793819742) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 97318121824421) (lf 1116999920575774750) (lf 97318121824421) (lf 97318121824421)) (node (lf 98530627489893313900199942) (lf 1035953265466703900) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 134706081079461) (lf 120956211920916) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304358772929) (lf 6493974574551758274586) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1597575) (lf 3211535) (lf 990879885126090784) (lf 1597575)) (node (lf 7315218469) (lf 1008913530189774888) (lf 7315218469) (lf 7315218469)) (node (lf 128106595147973) (lf 9150485867354883948574) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108608413863) (lf 10737762336) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 83418980732527781374738436) (lf 3260741) (lf 8781713150650979549278) (lf 83418980732527781374738436)) (node (lf 134702859460773) (lf 1008913531397734458) (lf 134702859460773) (lf 134702859460773)) (node (lf 1744981) (lf 9298059835337991585850) (lf 1744981) (lf 1744981)) (node (lf 17114718443) (lf 15838576720) (lf 17114718443) (lf 17114718443))) (node (node (lf 85837127663781805736280084) (lf 3482023) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548349) (lf 1117010364661170262) (lf 1548349) (lf 1548349)) (node (lf 6241869851) (lf 9933086740) (lf 6241869851) (lf 6241869851)) (node (lf 16443547861) (lf 846766899294863396) (lf 16443547861) (lf 16443547861))) (node (node (lf 11208532131) (lf 102263909990428) (lf 11208532131) (lf 11208532131)) (node (lf 141300197744829) (lf 1026916379263352860) (lf 141300197744829) (lf 141300197744829)) (node (lf 12987084341976450695200) (lf 1112516664597741638) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445872513900345131228) (lf 7305793436785970806798) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13221666949) (lf 3277083) (lf 999889283538616356) (lf 13221666949)) (node (lf 91277957943850287122137102) (lf 900815592314437678) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1695883) (lf 9297996775047603634216) (lf 1695883) (lf 1695883)) (node (lf 66527500738633) (lf 127554355527716) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5838675991) (lf 3260753) (lf 5838675991) (lf 5838675991)) (node (lf 1515699) (lf 1008911878976176192) (lf 1515699) (lf 1515699)) (node (lf 16443416773) (lf 9150593972437638709312) (lf 16443416773) (lf 16443416773)) (node (lf 15906709681) (lf 666610819571810318) (lf 15906709681) (lf 15906709681))) (node (node (lf 88521357582479) (lf 3391869) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723839311901) (lf 1035953267949748324) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725987057749) (lf 16577511494) (lf 68725987057749) (lf 68725987057749)) (node (lf 13872528070710259515448) (lf 891809492638416944) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 810740302977712260) (lf 126456924258332) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 9445602264933595480224) (lf 1116994970222805020) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15504023779) (lf 14899314782) (lf 15504023779) (lf 15504023779)) (node (lf 9445881521099734106334) (lf 6936696429023057936404) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1171595) (lf 3408175) (lf 1153049056546455594) (lf 1171595)) (node (lf 4362477615) (lf 1144009971319988270) (lf 4362477615) (lf 4362477615)) (node (lf 15906611405) (lf 9298122875837170237480) (lf 15906611405) (lf 15906611405)) (node (lf 16712016073) (lf 108863462883376) (lf 16712016073) (lf 16712016073))) (node (node (lf 88520954929301) (lf 3277149) (lf 88520954929301) (lf 88520954929301)) (node (lf 3825639449) (lf 1008916277022687304) (lf 3825639449) (lf 3825639449)) (node (lf 14967038103) (lf 9371954905720602493000) (lf 14967038103) (lf 14967038103)) (node (lf 111830139851395718072385586) (lf 81373256351764) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1318945) (lf 878294296514854936) (lf 1318945) (lf 1318945)) (node (lf 4362592315) (lf 1144050654123114616) (lf 4362592315) (lf 4362592315)) (node (lf 1826911) (lf 16577036330) (lf 1826911) (lf 1826911)) (node (lf 16980598971) (lf 108861047046214) (lf 16980598971) (lf 16980598971))) (node (node (lf 11745419399) (lf 878307491057238046) (lf 11745419399) (lf 11745419399)) (node (lf 125907840344261) (lf 1035944469373550620) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076773038304034852) (lf 127552879132686) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 14167680482238421467232) (lf 8117414150532183326740) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 5436219407) (lf 3391803) (lf 9445615774628938547260) (lf 5436219407)) (node (lf 483379) (lf 1035926879670681652) (lf 483379) (lf 483379)) (node (lf 16040845519) (lf 8265096203806836424750) (lf 16040845519) (lf 16040845519)) (node (lf 8389501029) (lf 120959433146436) (lf 8389501029) (lf 8389501029))) (node (node (lf 837756402512576650) (lf 3457381) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 16711622825) (lf 1026937272601968724) (lf 16711622825) (lf 16711622825)) (node (lf 15101239449) (lf 9298185957018279116896) (lf 15101239449) (lf 15101239449)) (node (lf 8121131109) (lf 1153006176398475290) (lf 8121131109) (lf 8121131109))) (node (node (lf 53330676293661) (lf 1035911486507892760) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114325179) (lf 1144001175226662940) (lf 17114325179) (lf 17114325179)) (node (lf 8265145767599913156766) (lf 1112511164086730778) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 114852675792889672658288700) (lf 5903624714399380570126) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 128104984289445) (lf 1144021518340046878) (lf 128104984289445) (lf 128104984289445)) (node (lf 127008023060679) (lf 1117019159478976540) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003074085041039229092) (lf 130851816718356) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 17249050817) (lf 8191075029336124031002) (lf 17249050817) (lf 17249050817)))))) (node (node (node (node (node (lf 155655) (lf 17248821441) (lf 8781442897289941483546) (lf 155655)) (node (lf 1044931881915957412) (lf 837761898996252712) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 7896134315035445444742) (lf 1144052852273938460) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892455) (lf 96767358402586) (lf 1892455) (lf 1892455))) (node (node (lf 10403094675) (lf 3350935) (lf 1062957271447371844) (lf 10403094675)) (node (lf 1482805) (lf 1135014320561684532) (lf 1482805) (lf 1482805)) (node (lf 12396644407632502292552) (lf 9371972905825460846638) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16980484325) (lf 140750642741316) (lf 16980484325) (lf 16980484325))) (node (node (lf 18143888236565) (lf 3539303) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576050203) (lf 1117009268907638868) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101141145) (lf 9372081019704308629600) (lf 15101141145) (lf 15101141145)) (node (lf 8389566517) (lf 882793497290637344) (lf 8389566517) (lf 8389566517))) (node (node (lf 106113677910169) (lf 1135014318682636312) (lf 106113677910169) (lf 106113677910169)) (node (lf 70922862567473) (lf 963862685005709340) (lf 70922862567473) (lf 70922862567473)) (node (lf 1843297) (lf 98417297195044) (lf 1843297) (lf 1843297)) (node (lf 139105067180221) (lf 8117261024846317568014) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1597587) (lf 3277077) (lf 990879885126402080) (lf 1597587)) (node (lf 1351139265865973796) (lf 1116985075893731368) (lf 1351139265865973796) (lf 1351139265865973796)) (node (lf 876621) (lf 9372062969021915398174) (lf 876621) (lf 876621)) (node (lf 9076870068535266394278) (lf 127554087092256) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 99516071190661) (lf 3293511) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424759956) (lf 1116999922454822970) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308438262509879316) (lf 9150593969139103825978) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17114718383) (lf 129757136912476) (lf 17114718383) (lf 17114718383))) (node (node (lf 52229017165851) (lf 3252619) (lf 52229017165851) (lf 52229017165851)) (node (lf 4094124085) (lf 1144031966183538774) (lf 4094124085) (lf 4094124085)) (node (lf 16846135515) (lf 12013830180) (lf 16846135515) (lf 16846135515)) (node (lf 974951) (lf 96766418878506) (lf 974951) (lf 974951))) (node (node (lf 3557105701) (lf 109964249595932) (lf 3557105701) (lf 3557105701)) (node (lf 106115557171361) (lf 837768490630152220) (lf 106115557171361) (lf 106115557171361)) (node (lf 123710025212065) (lf 9933258772) (lf 123710025212065) (lf 123710025212065)) (node (lf 2089087) (lf 9445723835731228196878) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4764917767) (lf 3440927) (lf 999895880608120874) (lf 4764917767)) (node (lf 131404458762415) (lf 1008901983371526190) (lf 131404458762415) (lf 131404458762415)) (node (lf 1925259) (lf 8265042157312772997160) (lf 1925259) (lf 1925259)) (node (lf 13282128667113555558440) (lf 12616957994) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 14429642899) (lf 3490133) (lf 14429642899) (lf 14429642899)) (node (lf 1564851) (lf 1035935129564659776) (lf 1564851) (lf 1564851)) (node (lf 134704470204565) (lf 9372062987713613070400) (lf 134704470204565) (lf 134704470204565)) (node (lf 130857723297968) (lf 882783601685987342) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 87421577519247) (lf 3408255) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557187765) (lf 1135032463510175844) (lf 106115557187765) (lf 106115557187765)) (node (lf 105180088500219139439820828) (lf 15839158380) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 17249018041) (lf 882808890453426236) (lf 17249018041) (lf 17249018041))) (node (node (lf 1026919682362613892) (lf 138551552344092) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 581699) (lf 1135012667535654940) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 81373390077966) (lf 1876069) (lf 1876069)) (node (lf 2105473) (lf 738671705568083988) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13691363466) (lf 3424565) (lf 8560181059691454447664) (lf 13691363466)) (node (lf 4362477609) (lf 878307492533633076) (lf 4362477609) (lf 4362477609)) (node (lf 6376005711) (lf 8486529186987256873000) (lf 6376005711) (lf 6376005711)) (node (lf 7315742763) (lf 129754184122416) (lf 7315742763) (lf 7315742763))) (node (node (lf 12416393365) (lf 3277151) (lf 12416393365) (lf 12416393365)) (node (lf 3825541145) (lf 1035937878545055816) (lf 3825541145) (lf 3825541145)) (node (lf 14430150857) (lf 9298194951023394340936) (lf 14430150857) (lf 14430150857)) (node (lf 2007219) (lf 738675010679635994) (lf 2007219) (lf 2007219))) (node (node (lf 2214846489) (lf 864774700667502616) (lf 2214846489) (lf 2214846489)) (node (lf 4228341791) (lf 9371846792941266337816) (lf 4228341791) (lf 4228341791)) (node (lf 69825364418591) (lf 135804451127388) (lf 69825364418591) (lf 69825364418591)) (node (lf 9372081034554964132026) (lf 999920072951316572) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 57727112241189) (lf 963857191004717086) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412634141899923931268) (lf 1117010363385823260) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307497681061) (lf 90169885884436) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304359002337) (lf 990873288056635412) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 8560172040397571784730) (lf 1138821)) (node (lf 3154468899) (lf 900812293779554344) (lf 3154468899) (lf 3154468899)) (node (lf 1646665) (lf 9150341752166807830558) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798886) (lf 120956614574106) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7748434236364146507923) (lf 3473729) (lf 8707908145663846449220) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 878307492936286266) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150867) (lf 7896071253637961613364) (lf 14430150867) (lf 14430150867)) (node (lf 1957999) (lf 127556637229126) (lf 1957999) (lf 1957999))) (node (node (lf 51129237069845) (lf 3309933) (lf 51129237069845) (lf 51129237069845)) (node (lf 138001528627387) (lf 1144030866671910996) (lf 138001528627387) (lf 138001528627387)) (node (lf 1008923978503880856) (lf 9298276031209849946212) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16980582645) (lf 999887087602483232) (lf 16980582645) (lf 16980582645))) (node (node (lf 105563922088088) (lf 107212987154460) (lf 105563922088088) (lf 105563922088088)) (node (lf 96718788228421268288241712) (lf 1116985074618007580) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 70925010329681) (lf 1112511166368432188) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224653533) (lf 7231844330904412749838) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 2483200005) (lf 3424537) (lf 882795691481841700) (lf 2483200005)) (node (lf 26941189316623) (lf 1144006673658003496) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679555) (lf 8412499016312405999656) (lf 1679555) (lf 1679555)) (node (lf 1908841) (lf 96768029491236) (lf 1908841) (lf 1908841))) (node (node (lf 954846693886673028) (lf 3244363) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 466983) (lf 1144021520219095098) (lf 466983) (lf 466983)) (node (lf 14295916741) (lf 9371972912422530613306) (lf 14295916741) (lf 14295916741)) (node (lf 16040960233) (lf 129757271130206) (lf 16040960233) (lf 16040960233))) (node (node (lf 52228882915343) (lf 3449251) (lf 52228882915343) (lf 52228882915343)) (node (lf 8389107771) (lf 1035951072684589152) (lf 8389107771) (lf 8389107771)) (node (lf 14967070875) (lf 12013928496) (lf 14967070875) (lf 14967070875)) (node (lf 2023655) (lf 9395896362) (lf 2023655) (lf 2023655))) (node (node (lf 99517145063587) (lf 117660831105052) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115288670369) (lf 1135006070465789980) (lf 106115288670369) (lf 106115288670369)) (node (lf 17248821469) (lf 1146922) (lf 17248821469) (lf 17248821469)) (node (lf 115457138711704186634747998) (lf 6493947549655459119124) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 13355901063) (lf 3424553) (lf 107757508788266) (lf 13355901063)) (node (lf 855780697969049742) (lf 1035923581135798318) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7315529805) (lf 9298059825442386935848) (lf 7315529805) (lf 7315529805)) (node (lf 16712016103) (lf 14764703786) (lf 16712016103) (lf 16712016103))) (node (node (lf 1253401) (lf 3424599) (lf 1253401) (lf 1253401)) (node (lf 1368215) (lf 1135014321366990912) (lf 1368215) (lf 1368215)) (node (lf 12618104422856248672326) (lf 9298113886230101524552) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1007733) (lf 693635715870965780) (lf 1007733) (lf 1007733))) (node (node (lf 122608365592719) (lf 3539327) (lf 122608365592719) (lf 122608365592719)) (node (lf 105565801365684) (lf 1117019164512288870) (lf 105565801365684) (lf 105565801365684)) (node (lf 139103322218709) (lf 98416223944724) (lf 139103322218709) (lf 139103322218709)) (node (lf 8523849851) (lf 891820487754694724) (lf 8523849851) (lf 8523849851))) (node (node (lf 6912598055) (lf 878294296917508126) (lf 6912598055) (lf 6912598055)) (node (lf 1859779) (lf 1026930672914726940) (lf 1859779) (lf 1859779)) (node (lf 59930430971973) (lf 9529802766) (lf 59930430971973) (lf 59930430971973)) (node (lf 70927023808609) (lf 8117306064141126238228) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 81605370723245044522893318) (lf 3359031) (lf 1062946276331094064) (lf 81605370723245044522893318)) (node (lf 106114751783081) (lf 954870335466537012) (lf 106114751783081) (lf 106114751783081)) (node (lf 7449731143) (lf 9150620980841263448104) (lf 7449731143) (lf 7449731143)) (node (lf 16040960235) (lf 12617121852) (lf 16040960235) (lf 16040960235))) (node (node (lf 32437673631771) (lf 3375457) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416622761) (lf 1135017070347386952) (lf 12416622761) (lf 12416622761)) (node (lf 16711950551) (lf 9372081006510169096264) (lf 16711950551) (lf 16711950551)) (node (lf 2056403) (lf 882790198755754010) (lf 2056403) (lf 2056403))) (node (node (lf 6509830175) (lf 954846693215076376) (lf 6509830175) (lf 6509830175)) (node (lf 8523341855) (lf 954849988058529820) (lf 8523341855) (lf 8523341855)) (node (lf 105785658228184424395685918) (lf 135805659086958) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70926889558109) (lf 1153042460282191964) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10920940896786378440740) (lf 1026927928028200990) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 56630687899719) (lf 1117015860944044060) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307766132901) (lf 107762072190996) (lf 130307766132901) (lf 130307766132901)) (node (lf 141304358969537) (lf 8707854076080038838292) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 738678305187987488) (lf 1138823)) (node (lf 4094042155) (lf 963862688562855976) (lf 4094042155) (lf 4094042155)) (node (lf 57729796874309) (lf 8264979101420431556638) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108608643271) (lf 130852219371546) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 46732801155093) (lf 3178821) (lf 1062971565098647632) (lf 46732801155093)) (node (lf 101716973625493) (lf 954870335869190202) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 9298023806540972556346) (lf 14430134419) (lf 14430134419)) (node (lf 13503584176538449985582) (lf 14764703824) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 51131384602653) (lf 3260783) (lf 51131384602653) (lf 51131384602653)) (node (lf 9224227824150620029082) (lf 1026938375871692886) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1117015867118911640) (lf 1146999) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 16980549861) (lf 1153009474933358624) (lf 16980549861) (lf 16980549861))) (node (node (lf 1008911880453079192) (lf 107214061027356) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 96718788228420168508112928) (lf 900815587817930780) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 70925010313249) (lf 1112516664463523908) (lf 70925010313249) (lf 70925010313249)) (node (lf 139104664527037) (lf 8117360104038119899150) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 11074117765) (lf 3162395) (lf 8560136017098110894116) (lf 11074117765)) (node (lf 61026049777679) (lf 837765197531136046) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695939) (lf 8264979106917989695528) (lf 1695939) (lf 1695939)) (node (lf 66527500755017) (lf 11006509092) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 954862087250813060) (lf 3178833) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 319511) (lf 954870336271843392) (lf 319511) (lf 319511)) (node (lf 14832804037) (lf 9150485886046581620800) (lf 14832804037) (lf 14832804037)) (node (lf 16040927409) (lf 140753058660456) (lf 16040927409) (lf 16040927409))) (node (node (lf 88521357615247) (lf 3187075) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723839311925) (lf 1135030264486920288) (lf 68723839311925) (lf 68723839311925)) (node (lf 1810525) (lf 13154803780) (lf 1810525) (lf 1810525)) (node (lf 70926621024313) (lf 129751768203306) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 125906229469349) (lf 125353654517788) (lf 125906229469349) (lf 125906229469349)) (node (lf 7121298999747529801888) (lf 1008908577555300380) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1153045214564941984) (lf 13288702022) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304358887647) (lf 8559982885914686996500) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 221195) (lf 3326251) (lf 1044943972181000234) (lf 221195)) (node (lf 1071961176664227982) (lf 1135002772938129454) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832738501) (lf 9298113868637915480104) (lf 14832738501) (lf 14832738501)) (node (lf 15638241481) (lf 15972810794) (lf 15638241481) (lf 15638241481))) (node (node (lf 1261038683667218452) (lf 3178845) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1515577) (lf 954873085252239432) (lf 1515577) (lf 1515577)) (node (lf 14967038163) (lf 8486511190180933402696) (lf 14967038163) (lf 14967038163)) (node (lf 1007699) (lf 792714907673296916) (lf 1007699) (lf 1007699))) (node (node (lf 8191210140627843104910) (lf 107212584484888) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 138551150198964) (lf 1144040762276560998) (lf 138551150198964) (lf 138551150198964)) (node (lf 1135030266232520908) (lf 135800424595488) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 17114833147) (lf 1044942875085570116) (lf 17114833147) (lf 17114833147))) (node (node (lf 15503532199) (lf 878300893987373086) (lf 15503532199) (lf 15503532199)) (node (lf 97926090784102505085681668) (lf 1144024264971190300) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076773038304280644) (lf 9530114062) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 70926889590849) (lf 8117360107336654782484) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 927837191354310794) (lf 3506487) (lf 8117450201319434911804) (lf 927837191354310794)) (node (lf 105564995961000) (lf 1008913530995081268) (lf 105564995961000) (lf 105564995961000)) (node (lf 14966972615) (lf 9372080988917983051816) (lf 14966972615) (lf 14966972615)) (node (lf 16846282987) (lf 140750105870396) (lf 16846282987) (lf 16846282987))) (node (node (lf 85232590957988797898440714) (lf 3375461) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953526425) (lf 963886881576763476) (lf 12953526425) (lf 12953526425)) (node (lf 16711868569) (lf 9298194957620464107604) (lf 16711868569) (lf 16711868569)) (node (lf 9224480056518695862450) (lf 999883789067599898) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 53328528777241) (lf 1008913529116033048) (lf 53328528777241) (lf 53328528777241)) (node (lf 17114341567) (lf 1035914782559158300) (lf 17114341567) (lf 17114341567)) (node (lf 140202833862815) (lf 882803943187972116) (lf 140202833862815) (lf 140202833862815)) (node (lf 68727329235005) (lf 1062977064804384872) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 128104447402149) (lf 1134993976845107230) (lf 128104447402149) (lf 128104447402149)) (node (lf 98531217785703672605851654) (lf 1117018059967332380) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307497435301) (lf 122055723565076) (lf 130307497435301) (lf 130307497435301)) (node (lf 17249050873) (lf 6936696432321592819738) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1204363) (lf 3326223) (lf 999887084515049504) (lf 1204363)) (node (lf 7315365931) (lf 1026913083346157608) (lf 7315365931) (lf 7315365931)) (node (lf 15638012103) (lf 8265096195010743402526) (lf 15638012103) (lf 15638012103)) (node (lf 131407143526599) (lf 96767761055776) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 83418980840616371454885892) (lf 3293509) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 134702859460757) (lf 1026922978950807610) (lf 134702859460757) (lf 134702859460757)) (node (lf 51132995625029) (lf 9371846811632964010042) (lf 51132995625029) (lf 51132995625029)) (node (lf 17114718439) (lf 15972810832) (lf 17114718439) (lf 17114718439))) (node (node (lf 10478164998020239958042) (lf 3359091) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 35738222026805) (lf 1117010368419266646) (lf 35738222026805) (lf 35738222026805)) (node (lf 8255168603) (lf 16577101844) (lf 8255168603) (lf 8255168603)) (node (lf 16443547829) (lf 882795696313892900) (lf 16443547829) (lf 16443547829))) (node (node (lf 15235063971) (lf 107214866432028) (lf 15235063971) (lf 15235063971)) (node (lf 106115691323553) (lf 1035923578652311580) (lf 106115691323553) (lf 106115691323553)) (node (lf 12987084341976450596896) (lf 135804450734160) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 9445872513900345131196) (lf 8117450176030667472910) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13221798021) (lf 3326235) (lf 1062939679261327396) (lf 13221798021)) (node (lf 91277957943849737030778894) (lf 900827139535339566) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1794243) (lf 8265006128515753967656) (lf 1794243) (lf 1794243)) (node (lf 66527500738601) (lf 129753378816036) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5838725143) (lf 3293521) (lf 5838725143) (lf 5838725143)) (node (lf 1564857) (lf 1008913531800387648) (lf 1564857) (lf 1564857)) (node (lf 14295802005) (lf 9298167925027583557696) (lf 14295802005) (lf 14295802005)) (node (lf 17248919729) (lf 693632417336082446) (lf 17248919729) (lf 17248919729))) (node (node (lf 122606352326807) (lf 3416479) (lf 122606352326807) (lf 122606352326807)) (node (lf 4094074909) (lf 1035953271707844708) (lf 4094074909) (lf 4094074909)) (node (lf 53332555767837) (lf 1466448) (lf 53332555767837) (lf 53332555767837)) (node (lf 13872496543863466164280) (lf 990888684440748080) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1026919682362613922) (lf 136348770959388) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 9445602264933327044768) (lf 1135009369000722460) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15369789603) (lf 15570403432) (lf 15369789603) (lf 15369789603)) (node (lf 9445881521099734106302) (lf 7231844334202947633172) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1269899) (lf 3440943) (lf 7305793455477668479024) (lf 1269899)) (node (lf 401455) (lf 1144021519413788718) (lf 401455) (lf 401455)) (node (lf 14832738445) (lf 8486511172588747358248) (lf 14832738445) (lf 14832738445)) (node (lf 16712016041) (lf 11811815472) (lf 16712016041) (lf 16712016041))) (node (node (lf 10268893333) (lf 3293533) (lf 10268893333) (lf 10268893333)) (node (lf 8120639541) (lf 1008916280780783688) (lf 8120639541) (lf 8120639541)) (node (lf 14430036119) (lf 8486529204579442917448) (lf 14430036119) (lf 14430036119)) (node (lf 2023669) (lf 990873291277959188) (lf 2023669) (lf 2023669))) (node (node (lf 18144022470681) (lf 783709907374686232) (lf 18144022470681) (lf 18144022470681)) (node (lf 4362592303) (lf 1144050657881211000) (lf 4362592303) (lf 4362592303)) (node (lf 69825498701911) (lf 135801498337328) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114816731) (lf 990900779068653638) (lf 17114816731) (lf 17114816731))) (node (node (lf 15503581351) (lf 900806796221415454) (lf 15503581351) (lf 15503581351)) (node (lf 112713432342661) (lf 1117009263874179100) (lf 112713432342661) (lf 112713432342661)) (node (lf 130307766132963) (lf 129751902421006) (lf 130307766132963) (lf 130307766132963)) (node (lf 14167680482238421270592) (lf 8560136008302017871892) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 5436219425) (lf 3440955) (lf 8117459212916736180292) (lf 5436219425)) (node (lf 1482931) (lf 1035935128759353396) (lf 1482931) (lf 1482931)) (node (lf 14966972559) (lf 9298113871936450363438) (lf 14966972559) (lf 14966972559)) (node (lf 13429788191944845590604) (lf 122058944790596) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 981871590588432522) (lf 3359079) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 16711622809) (lf 1026937276360065108) (lf 16711622809) (lf 16711622809)) (node (lf 16711852233) (lf 9150621011627589025888) (lf 16711852233) (lf 16711852233)) (node (lf 8121131093) (lf 738678309214519328) (lf 8121131093) (lf 8121131093))) (node (node (lf 4362346521) (lf 1035935126880305176) (lf 4362346521) (lf 4362346521)) (node (lf 12819226783) (lf 783718697226534940) (lf 12819226783) (lf 12819226783)) (node (lf 9371954918371161194654) (lf 87964353118240) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 114852565098911132447113276) (lf 6936642382528994508814) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 128105521160357) (lf 783718703467708456) (lf 128105521160357) (lf 128105521160357)) (node (lf 118210990497927) (lf 1135033558256893980) (lf 118210990497927) (lf 118210990497927)) (node (lf 8707908163813707907236) (lf 140747421515796) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 141304224555201) (lf 8560009910810986151962) (lf 141304224555201) (lf 141304224555201)))))))
set_option maxRecDepth 524288 in
private def p38984 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c3c517874b0eae0af415f82d705fe0bcc3e087bf0636256c501855d0d4e1a7c503818304f627fc511835d0e4e073c26a8a1709d215e450989cd012e02ec8b7c0d522db0aec85c882a89ab1c9c05e82bb10ee205446990b109aa284c1f784ff141d45ae8b48a1b0e56017c010801705f21d2c37086e70df21c4438787130e2a287c5158a1314061f2c13d8a2f06ee1f043df831b0aba1a9c34f8a071446078c3a887270b760b5405c84dd142e122c85fd0bf216145a639584350046007c007850909f614144ad8a1307ca283c8b48a0b05f21d2c3888715143e280c05983d3012e37ba8b4c72b09de10f400b80230a0a101c5078a170e5214244ad80bd09f6284c245800f02fe0b8c06c882b1032232c26983ef1446459c4ff835f216215744178811111a10d41f2805f00ba443c12c912d071a1acc34f831d145e1f342b38a2b139a1c3c3d1874b0b620afc0ab516783be1a8c315516581aa0e34417892f1119458e387874aa2c339ec8afce8908263a6a8aec3770eae456e8a587c0a2b3017c4e489fb14b62ab48abc0ef065a4006108900084ab44ac12a51558de20b528a9c2e703e20364428891d1061454684f8817120d453e00f801709ba04fc066514d96222cb41f78adca297111421e805f00ba008c0108017001e15f4060818702a1452638f82a8a28f017c02e8dc71bee04bc6f151458e5a0e043e087c30de2090c16a5143886a003c01183e715f22ca453a8add07a606ac719514181263f2289fce5f1cba104472d513d819a0b5289dc1e305a944e6768810b1dbd44de02d8da6a207041c6d44fe587de3f9287ec3ef0c253a1688790fd22061adc7425135902a20ca884ce37082238ca881c43d086a008c00b800f14a61954327865d07ce102487d8a3c9d0b44247428ae90cae440a898cb5921d22a92897c57902b5449627a85072109440e5a08a270042003c88150859662111421e8ac912961f6439691249d0b10f400b840f1d0a0f44842864b081244b2842ce8507a22d041e99085160944965ac87570f7a1efc1c1857ca10b103c21e8023002e44948968485080e13945984e85881e10f421a8023002e003c74284090c9644ba742c40f086a008c00791310c962d3474283e5210a4492899c2810e5a1d8437b5085890a421459883ef09ca2c72898c40f086a008c007912f87ce3a12896d1251d0a10448425109801e005c32e9125086a008c32a83e71d0a10f43278409210a1044884508580ba375472582351d253a1602e8e491ba608d47424f9d80ba2b145608ab91f3a2ad2826c2c70ded3e761f783d3210a3e7411a904ca25706a40d38a78a25306a4560512784fe0a92154c27f055140ae02e8f93203a08d4815512580ba3a7c6eb82351c99448e5158a0b0fb2286a890c975130a1f644b3511580b6445488fcf27223b08747a1511b86ca446610891178ea20c2613e8308a22b016c78d51138fb22d62887c05d00b6443c88b910d80b636c287ed0fd0d1e443435186a7088a10f402d911316ba446488a84f50a0e2c742bd8b310abe36f288cca2713020b9c5a68727039a18bc02e805b221e445432b8b41213e23fc40c884b03e2445e03e8da4a22b443c5a68a27087a10d402d8023002e003c5748409090a43ec59883e509ca2c741f782691e79444e21e84350046005c00786550cba0f9c20490fb221144461f78e78a21f016c6dc510d8d6e43f2885c1f111fe251442550fda21a43f4010800f0c9e192c8858a26a21b00840079109144e2ba432b910b9682440e0e09102a213008400786550cba2b840e08a0f220706a412a50fd80ba094c21e8017081e102488190fca20f251446551058eae1efa881c05b0d7a43ec2f882552203370487fc21d1b5d43f600b843d081e102421a8023001e0f9c87dc05b21f336e46da90f7882236da12ac05b1b59094e12982c904a943d62d890f381ca0662876d0ed013943c605180a9005610d41f550ef833a078a876c89d104f246441350eb8a5203fa3d2c281062a1ba416a42a384fe0a8a3d1c7a50dc21e8a874c2810eba0c62621c281062531061af83950576181685c88888bff1cbc0ed85c30c4d0f062ff86e30c090ef61e082bf077930fe6218c3f0f9e3102873c2bf05920822872c03900c51fd63fa83770f81438e17d820aa1b3016c86c43b187620e8416a490989b6101a323c89f0c8e2036406890880cb016c230803700c9226e493889aa1c30bd410590df85920ee286ec72909a9436e22f90d9806a018a11ec23d21af0aec42f892f10e510261e58408a1ab016c01c845b00c9252e5ae8b310fa62b223dac72506da1ed411e894b10c3247443050d383ae18aa103c20705820832060c0c3018215f4222802aa1a3017403a50cf8c6e190c51150cd83be432e2de8626a193283c31c8ae4a18f0bb41dd50c592322372861c3c508a6175401983d8a18319bc22450bf8dba233485ec93f1241228649b88a0a1770aec43190b9928a21ba857c3830eae42ba40dc937103542de49b8836a16b14f4382877c91e723d447950b386ba09f41088321061142c624584d0a15f1cb42bb87e70f8142b639781d705a942ae1be831aa1530df43b08316a14f120403c50a586c205c41ca46ab8e5a1aac851c1df0c59428616c827b035a0ccc14641f9840207e416a4cfb8e4e1ca467d509f8b76183a39cc7230e71) (ReplayFast.packedGroup 6 0x4bc0d589eca3230b0415f82bd05b609ec02f918f165a060c3ec80d916a220ac3ab881906361efc4378aa30d4e0d7452781cb0575463e34f862aa30f0b6c13d805f15622b743ec87d303062bb4578875706361efc548869f0d4e0d7418f8ae5147a07341308605857618141c6517f899610f400b8023080e259c890897512d61f4c4c487570f7e1a7c4be916b8c760fbc74742b98566132c00782ff05f21354143872b1d0a007c059850f057245ac4b7517b927e21928b5c955013244da8a1c2c3057e017c02e81510b56056a15cc00f086a008c1f284cb087a005c20382bf05b609ec39480bd05722ad457a8def01b220ac40c886f05760d8c1ae8361161a2a544f1857722471d843e04def85860afc02f805d02ba05a40a889e295eb07340e58b0122ce290215cc4cb087a005c011840705b6025c8ba82b8944f206443782ba857302f416182bf0e52017c02e80d71b8e378c4158819119642c42ae812f02b6277a159c72b1d0a10f421a8023003e005c00791430e960bfc17982b309f613bc28280b307ca2bd45388973080e2b6415ac09722e90ace742872b22861d2c51382b505660bcc17f82f905ae0afc26a82b909fe13cc57a8a71157225cc588870d012e45ec3ec87d303060c7c5908b25051e1d5c43287bf101e1a9c445916a85733a1439591430e96289c15b82b505e60bfc17c82d7057e135415c84e914e22ae44b98b1115b245ec3ec87d303060c7c5908b250eae1efc353869f148a2c64130863b071a07c4446892f109d0ae6395874b05e60bfc16182bf086a017c02e8023003e003c059850f07ca0ae453a8af912ea2b7404b80bb1bf237bc89189e885731cac3a582ff0a1e0bcc17c82c3057e017c02e9187057229944b087d301762a2489789d48573003c21a802307ca007c395874b05e60bfc05982f905860afc02f805d05722ad44b38ab1012e02ec8c889daa247463c0ad42b9801e10d401183e5003e1cac3a582f305fe02cc15c82b7056a0b0c15f805f00ba1f4c8bf80bb2246278c8978b0ca2ff1f4c17f82d7057e0af4395805f22fe25ac4c4863b0eae0c6c3df87c112ca1a3c35384d70af2257c37b8959063e09842dc8171071a183c4449193928a23fa891c05f00ba02ec04b912315e227ec8c8c15b1bf237bc8c7c4db22e5448e3ab87bf0f8215e44ef91230d3e27c28c3c01f001e02cc222843500be01748908551017645c48c28097230e2b344fb87d302b615e45b0518596121f6455a5171950a1f64532514389aa3a1422284350e221c3c3898715228629b45388a79150a13cc2778a6914ea1544320853d1d49450e0108715001e1c440e187130e1e13547428445086a007c8b884f309de13dc2a880b3228646148c6cafd15aa462e0d591898c8238f28c2d185035625e45a28097230f14f46fa5185a2d225e44c2896b0a7a1904820518393121f2c4c251818042005c3df87c10d4e1a7c26e913aa2e3008438a800f0e22070c389870f0dc21cac26a8e85088a10d457a8b15164206ac8b88b110aa21f643e5853d15722c9482083770c6a1efc34f8b18a2e31c4458a81ab0e262bd40108715001e070c00f8509016625cc8b4c0971bcd289e39584d5057e0b5c17c82ff22d2289c27484fb157225cc8bd8b1106ba0c7c3ec87d303062c8459280d90eae20bc3df88110d4e22348b5d16b1489289e26a916905fe0be416b82bf057a1cac02f8a2712de2bd455a84ef15f21f643e9818316122c3406c8757105e0c6c3df8811152a1a9c446835d063e29048b5c261071945a617982ff05f20b5c15f82bd0e56017c4b08a6514e213bc53a87d90fa6060c5428a8901b21d5c415831b0f7e206453086a70d3e21bc13e835d146629f40e58d1d8e4e0aea513c01f001e0bcc17f80b3144e1c9c8bf80971a39289e17c82c1057e1354742805d22e245a455c917b144e072c8c18a44a2d33a1426a917122d245fc04b801f001e0bcc17f80b30e860be421a8023004213cc1f2916b156237e43208ac10b7a45e60de8600a2d7003c00b82ff09e613bc74284d522e245a48bf80970e1a007c17980b305ae0b0c16082bf0e5610f402f805d004645ac37686290c4e24240ad91810d3e45e28c0d14713d145e63ec87d323021d745b05171a2d2007c00782f305fe02cc16182bf00be01748b8815b22f145ae15f82bd00be0c6c2778e8509aa45a48bf80970e1a0b5c160805d22d6460454d8a270396291c8c1c6a304ad460613d87d303062ab406a831f10660a3c40a886aa2d70afc395916aa2ff0bfc17c82bf0e56259c4be897309de45f64ba91210fa626243ab916b8d3e1efa8b4c01f001e0bcc17f80b305f20afc15e805f039a45a4513916b22f70afc15e805f15320c6c3b0875d164a1f34590517992fa27c48bbc097228d45c600f800f05e60bfc0598435004645c44be8b19012e13cc26d83e515ca45d66fc8def22e7104c6f85171803e003c17982ff01660be415f82bd00be07348b48a2722e245ae277916b12ca44843ae831aa2d7025c8b5517185860afc15e8445087a017c02e8a9906361d842bd85850b5605428b5c2bf057a017c27984ef22462b7454887d306361d84578516985fe0be455c896709e6025c55891238c7637e2513c70d04f60b5c1ae831f057621bc40c8863034e0a3226ace8500be289c3959169143645ac50591230fa6)) (q (ReplayFast.packedGroup 6 0x2cc417f8b1d0e62139c275848f15d2260468e8ac912961f640c18b590eae1bdc6c783810706294c4f981cb04c202ec8a9863b0c822d342de8b409b1f1cc46c587bf13e61a7c35380bb169a294c0e6863b04c2454a68ec4d505660bfc58e84eb13020b9c3988b310e4209fc74282ed1afa2d643e58b5d06ee46043b08aa51b1627cc05d816b01b220ac40c886f1a3a1f0c34f86a7169a294c39390409a3b1d845528d8b13e60d9c13e86ed0e62136c26e87b90c4a0b545a681c91a39362e02f805d019644ba6bec2ed0e4209fc010800f20890bfe1598b3104fe111421e805f09960bfc16686e90e5a0c6c2bd8b5d12962a943e5855f16b2362c6be834d060a363a17fc2b316621c8413f84d51d0a008400782ff05da3f445ae87cb16b241161a682a5054e12ec80ec7a30d0e07027e8c72909961c8402e83771fa2260405e901d0f7e1d84552904114a609cc129504184fa0b9c176827f03960d9415d886f10e22064407882b10fa41041dd82a702ba024406a501d8a2a26045988445087a10d401180170d3e1a9c2068a5320ae0d341a38b59137e155c552825b042205dc2a090450752407282bc2ed0e4209fc15384bf084541061b2831d069a44645ac4fd186ee0bb4265872104fe10f40118017015214048a582a715d2101c3e183470d3e1a9c5528b4d14a608441f7863b20ad0bfe2658b310e4209fc21e8023002e2b244a590850fb21a7c3538b59169a10345298757039a0d7c17f8fd1130202a428082a715d20d2c1f7863b154a084482b4fd18d4e294c1af869f169a07343ab82e10e522cc402f80bd03060364415881910de42ac15d827d15490bfe1708729166209fc02f82bf05e20c6c4c08aa5017a060c13e82b5857621bc40c882b01b10ace26a8e85087a008c00b872b0566132c15a82b905fe13fc38984fb080e29a43a58a7505820be48b58a6514fa1f4c315869f15110bfe74282b9056a0acc39584d51fa229d417f87110e960be453291710fa62a24343875715ea1e7217fc2b914ea29b42658023003e111424d872b088e008453c82ff0a16258405e90410e960af415f82f914ca45c43e98a890eae1bdc3df869f0b894106394872b0dc21c3c8b88a850f962a241bb87bf0f821a3c34f855d14fa42c40e68635213e234481cc91d12090bfe15c8a79004610d400783eb14ea29b439584450a1e29a417f864107a61d2c3878a850aa214f48444fd1857229b4265843d086a008c00b800f0a0a101c1f28a6922d629f46f7876d14f137be3958711232e0b043a5476d8c820f4c74042b98e561c54179874a856b0acc265872b09aa3a1421e84350046008400f8017001e0a1c15c874b0e221c4c1f581c30eda142428280b3080e46346f78979056a2b826f7c1ab207645a44b5476d80420a1c0078e850e560ae43a5871103861c4c38786f90dce1b8426a82db04f60acc394805f20721db46f78b0915fa1f2c0d58b0d06ee0c6c3df8a950d1e1a7c1958b01051a073431a915110d937be74284d505661cac15c874b0df21c44387871300420a1c00781c30eda40e421a84450aa2008c1f586e105b6132c00f8fd1168a1f2c5a483770f82452c0598979225637ba7e8c435088a1544265872b035640ec7e8850b15da1f2c578837722b53f460d582db050e007c00780b31bde26148c1853d06ee1efc82086351f9f1a7c4be4def84f61ca405e809705223f3c431858b103237ba3b6c435088a1544011800f07d60b6c143827b0e52007c57c8b29166a122c0d5903b15ba142c0598975012e0a447e78fd11f96218c3b685c9123d40e60118435001e0fac16d827b2072461457c8b29166a06ac19b828d10ca203c416903b15ba142c89080bd012e035a8c2d039004610d400783eb05b61f648c28b4503564644890850b15da40ee32083d32075464613d80bd012e060c148917da2fe03528bbc93f105940e621a84450aa2008c00783eb050e007c55a8abd15822b340d5853d20720f4c558850b0166448404b8fce923f206448f86dc9bdf232c8584af5888a10d42a942b98566132c011801f088a0ae427f849b0a0a0bfc3a182f9057a135416d872b1d0a111c21e84350042005c8bb840d22fa2bd489089750fa626243ab86f70b8a1a1c2a9879c95eb0afc15e82db04f61ca402f80bd23222be457a8def230a1f4c06c8b0d10561d5c40c831b10de2a541ae82baa32302f413d872900be122c386809701ae20ac4168819101e232c43288c521620a3c253831d063e162c6218a9aa2fb1ca455a8abd12ce122c3868097017a035c415882d1032203c46588c52162162c2535177857213fc28282ff0e860be416084d5050e0acc3958e8522fa45da8bfd17b105945f6010800f232e16f420d9178a2ef132c00f800f050e02cc16182bf0042070c8bf917d22ee1a7c8c3c2c1057e1efc3768626a2ef111421e805f00ba15ec0ad91870fa62be48bb89e8a30f2c348bb89faa2ff007c007828701662ad44b38ac1012e06ac6f342b985fe0be416082bf057a0a1c159872909961cac26a8e85087a008c0108017001e101c15c84fb22fe02f48c3916b23222b148cb81c323162b028c8c43d002e008c20382c305820afc222805f00ba46442bd815b232a465c59687d316a9465e2de8628a32b0a1c010800f038646543208b490fa62ca28cac05f00ba37747098ead1c7a) (q (ReplayFast.packedGroup 6 0x3edc13f834d069640ec4ba8a9b157a26c43e8817506ba099c59c838d0e5a223437b8811109e44841549115057e1efc34f86b707821712890c2e90042003c0d181c10b7a2cb431c81cd03d540ee13f805b0042003c3e787db15a2259c54689a10e5a05dc37b903b055207042f185bd158a18e4788503b8e5a017c02e82bf05861efc0a886a713b628e47e9c0ef04223fca7dbc31d0042003c0de8fb90fb63d9c53283491f6d3ee653a84d50c5e18fc1e08b289f6f016c3e78f6712c229844cc8a8902ee1cb41bb87bf0d4e28cc7d8c2111e013d9e0d384d50c5e18fc1e089b712f205dc0498fb89d37111421a85569d0b286c3ea8a2a9aeb2d6415984d496b329d43ea8a8489ab0ba4391827b0e02069c183c73f051a45ec49542ff85fe2cd43eb8abc85ff1f543ed8acc856718bc31c863f05661f545948fb716590ace5a28fb716a10a2e0d38fb883cf0cac6f6415796b2135415982ff15020b6c7428445086a26fc7b3815702ba16c42a98557096e12e474d8981012644c4540809305b609ec02f90e9154a0ca47ef8d751fa63ec481d830715d2139c58e80bd01aa20ac4168819101e21bc43282bb03ce0a2a74dcb59086a111417f8f6702ae16c42a984b9096e0acc26a8e850a022ba481d8ae91662121474d4f67803e003c25d80b482af0acc4df8b5905fe2a04742805f00ba3d9c0ab84b722422cc40bb816502fa26044f98ac901860dd40a85121887a008c00b84fd09f213944c08ae9080e024c8ba4157937e111421a805f00ba154c2d1815302c227ca0a9c1530596055a7b3c2b3137e2d6417f8a811d0a016c7b38ed0a07718ec3208b4d16823ede2de903a9ecf10f402d8023002e02640498b05130212dc2758501080e2ba47848f1108263c1a5acc2b305fe2a0402f805b1ece3edc5ac89bf2032024c4c084fd1662448489dd1192273043c772512180be016c2cb915aa033017c02d915096b3135415982ff1ece3edc8908b591d0a10f4011801f002e003c4df80ad09fa13ac06f8407203213ac58e84fd159242144a586a70d3e1d5c5298b4d04c245c280ccb1d16622a04222843d00be0174010800f037a069c892857b16ba054c2af89f302ca4062892c72d22b92d6600f800f16b202b427e84eb01ce2cc43e587d916ba2b2439683770776452c3e0876106ad44867db82ff003e003c855c50101593ede7b382b305fe3edc5408b052156007c00780b4a15726fc04c913b22413ede15982ff1ece3edc5ac8b051502007c00789bf016a02642a19120a077008400791789f6f3a1426a82b305fe2c14574800f086a008c1f2903b1ece2a0400f8717215602d47db5089834e38f27dbc05f00b626fc04c91391f6d3d9e17f82b309aa3a1421a8023001e44947b384eb09ea2c1457483e520764224897c7170d0e17ec376879ca0772a04010800f1682070c0d5903a9ecf44941598e8509aa0bfc8978b31087a10d40118017001e2c747b38ac9129642143ec8b590d3e1a9c3ab8b4d081a294c13091710a1a46143ce87172305461621a8023001e1a1c8c1c3eb084545c6280871915d21e741f7863b0d66419a7b3cb1d1662111421e818713e615f47b3856122e1449615984d505fe44944df51718b263a62892c98102ba2a0416d8093224a44c68988865101e20b406d4d8b8706362a898c31d05b609ec898512f82ba2a0416d827b137e44bc4c08093224a0c7406d882d101e2194898c1a7051544964df8a8100be44941a18329226144be2d584fd0312039458289f30132451a892c9bf1502016c00f800f130202b40498ed885ff0acc17f89be9ffb3ff4182901e9dbb1c6c3d0476d902e224a17fc2b30eda2ba417f8b05088a10d402d801f001e3b7405785071662154c29f8dba9dbb0acc3b68ae905fe2c14222843500ba016c89285530b62141c4c080951dba3b4403d8ebca24b0acc3b68ae905fe2c1402f805b224a44ba8adc1071de9448602f805b224144ee02f805b22b54496159876d15d20bfc582805b224a14fc5988507130202546d3512585661db457482ff160a09fc010801722e2260428382f109ea03847b38187224a252c39683830d3e1a9c89d4f67963a2cc4222843d00b627cc2be85611ecd45c604a8df4a25f44bc8adc53f1662141c4c0809522a344e4767512f80be016c88c817b1662141c4c08095224344e47da511980b63c323b6c2b31d0a135417f800f086a008c20783e5160a1db45a0871f001e10d4011840f07ca2c143b68b4100b642246df90ab8c762d3434385bd0bf542264df8b05088a10d402d8b590ab241062a18dba9fa324bc4174d1d803e003c05742ff84fe0acc26a8e85087a017c01180170e420bfc27e84f909ca26045748407163a02f4394916b169a347482090451fa22a9482bc3710625411602d8dbea0831c8402d8347154a36fc7e8c72f0c822d048b3919714a60b248204d1d85663a1426a82ff09ca2c7427c8ae9087a005c0118407001e13f44c0916b169a1cbc39480bd0e4200845648d1d16ba1f341b18b5922ce153c52981cb04c23f443ce8687168207040d491889fa31cbc17386ed0eba18a455282c104fa0aec43788191056212c06b81e91b1f02440d182a89a3b0acc74284d509ca2c7427c8ae9087a005c011840722d62d343978d1d0d3e1efc37686249a3b1cbc164918e85ff1c8413f82b309aa) (ReplayFast.packedGroup 6 0x27440b38daaa36f46bc8db82aaa373025480c51b784aa0ddc8da91b9236e46ee02f805d0aee054a8dcc05b02e636aa8dbc99d131a08440b38e1ca27b1cb400f80170f7e1f048c0914f0aee44f28dac05f23670a043b0831a84ab005c00783770e5a10d4011801f0b56062c3e087c3221e1b8437686f10ec2453c35b86b307520ebc16a80cd09da13941f280af0bf6213c12a51af86ee0aac0ab805d00b626148c8895f235e062c887895512b20ea41a2806d1d8946be4ad825b0396017c02d91af12c20bb41dd834712ca255410891b19e023cc40858ee8a35f1bec4ad82e904f6069c1a0828d235b2194407884d03d146ae32189a909f226928d4c0932031469e05e80bb13cd46960ae80d8a34702f405d8b211b1627da8d0c79d233f1acc8874903813214fc0778fb48557055c48190350556463e56887db16710aae0ab890305fe0aac39987571aea286c4ba8abd233e18bc321863f231e2b74594851107c244ba8cfc26705d21c8c8cc8a750e361e843ce831d06961a1c54d89b116520d740ba86fd071a1cfc8cec88d233724bc4965199866613526bac15705fe1d5c02f87db141635d4532915d09aa0c7419390e915194576396862f0c7218fc5628ac11f9f1a7c2de862705921efa6bac2e90eae1cb43918445087a09fc38d879d0cf21a1c8948ac10c7e1bf439f892b101e23e42ec85b90b761bdc562869f0f7e1ef46b9c38309ae15f2481c2ab02ae45744818b351aea1f546b9834705da3f3c4e24d739ae627126bac15712062cd474282ab22ba0c74399919916b21354321863f231e2b7459485110e3a0f846ba5199966a0d1c1768fcf1361463e396862f0c8618e431f8add165a2ca434f85bd07fa189259ad18f16721f2459a518f8faa1f3c5b04fcf9d0a016c7e787d5130a2aa40bb919114ae08448c7919587523c028c8c05d04e640da7e7c37700ba2a6c7e783a9231e40dc523518f80b6096c793c2111e4d453e01080170d3e1a9c0f14fcfa29e0efa6b9ce8522ba0c74010801f001e06f40568b5906ae463c7e783710e5a1d843df490382ae0aac8ae831d0042007c007834d069206f40568d73231e1cb41bb875712061efc4ce8fcf14c1463e007801f015a46348c887cf12ea463c53a519193122a248c7c093034e45c28c6c9b10f9e2722481c00f003e02b439683770eae1efc48184d51f9e18e434f89ba92071a3c17487230d3e1a9c53e8a330c72073412d821106ca08ec42d885f10322044494890323131cfc368860e9f9f069c26a863922e2024c7e7517180b63b4a6b9c00f003e055c155915d069a02b41a4895b1436264450187cf012628bc80c83770eae0e9c6b9515d8042003c82b915d0faa1f3c8b88a2b140e28bc3d187570d0e1e840e08a1f0e362644501832d230b06b481d5171a2ba1f543e7905722e22aa45568377230945c68ae87d50f9e0084007918306ee46144e2832d23120ee417681bd22e22d628c4c27322b6295a8c2c72d00b6008400787a30eae1a1c3d087bf03821c6c34f86af22563c8c31c863f1679460e02d8021001e27245b0832d0f461a1c0e08b4922f306a478e515da0ae2a6c02f89b1065a45748bc82ed20030ee41ba837313d2291c0779000a2f3286c010800f037a29d48b8c1a72075457682b8a9b04e6291c8adc2111c8d453e4ba8273148e05cc8a742ab888a10d41558552a2a301b46e5514f84223872890c06d047944560b589da9f9344d44994fb992b625844b2832709aa1a1c31f897884ab008400781bd04aa281c5018a13143e0c9c04b81ad1f913ede19384d48557055c25684bb096e12e41558fb71d361e243cd8fb9033140d63e787d115793ee618e8021001e0d341a483a907360e9c0de8157206a1f3c7dc8a1aa06b445402e8d7304b640d426a8a89146640de3538252a06b017431786390c7e0f0459e8a4b16921a7c1294d738042005c4ad8a07140628bc4c8872d0f82024c3df914f0d3e1a9c0f189ff05aa08446b94fb78042003c81b884f037a415c7db87d50f9e40d45158a03145e44843ab879f20761a1c0d68a1ea06b008400781bd00b6454481a91211e3945468a08d74a0af017c1409056a243017c8749131224226628a0c05f150a2d84193837718862aa2890c32d14c140d60d3912b206a2a2281dc05b1e393ede010800f037a3eda81bc05f05fe43a40c99037157a40ec3e88b390e5a1d5c1c1879f0d661efa81bc05f21d2008400787cf0fb62b445058a8d13421cb43ab8383065a1e7c3df86870d5e07048948ac10c7e40da81dc05b14362af454d826706423ce27dec1f10e7e3d9e428891d1261213e13f82ed054d0aae427805f086a11142ab90e900ba00840078f6704fe0aac15381c1057e0b0c17681511f7a1f3c3ed8ad1206b1d5c7fbc6870f3d3ef602f897513622a6c55e89e9067205d40778ff69ecf017c21a84450aae43a4010800f037a3d9c7dbca1b14ea25d44d881a7226245027b3c021001e06f402f90e90f9e1f6c7db8f67206a29944b389a102ee024c7de4f678eae1e1454491311ecd40d61de805f21d21e7c81d81a72242166481a9131867e0c9c4ce512180b63bfa81dca890d661cb41bb87be9f7b016c7684fb792b626445018177067e024c7de484f80b63a6c3c4879b109e256c50d89910fb605dc505834d1406024c768484f85d20c7422380230042)))) (q (q (ReplayFast.packedGroup 6 0x190c31c863f15e22d545a4872f0b7a1c5c343912f0bfa1b3420d81a304b2465c0e481e892cb0aac12a85b102ba08dc0ab8ad112ce282c4b28ab512e61bfc17587231446036c56088330c7e2054499873e94471bfc17587230e2e1a1c3d1879d063a1d343ae8a8d06d225cc06d882b1066206440a887b12660c2439f862f0c721b0c56286a3042228e24b9c095134125961758723087a008c00b84f909ca101c5588ab90c8602f406c882b1066206440a886f119624cc39f86d30daa1bf426884d315821eb41f782bb158a0724397864b232d1b66048872309f2139425f897284ab08dc15581570e46095436c80911a3a13e427284bf12ca1f441728a2f131225ce5788b250c8602f406b882b1066206440a88cb12661cfc36986fd09a62d241f7912f0c962d524b2cad112ce282c175872300be017427c84e515622ae432180bd01ae20ac4198819102a232c499873f0da613442ae856702a6276a36cc255087a008c0108017001e09e44d08967141646a480c86d914ca02544ed871b156a450c27c84e50552101c55881c10c8641142f890fa84f3016c02f87d1131227240ba827884ab017c02e801f001e168c2a78153015e09543e8898913922c344b289fa84ab007c00780af00be01740a989a1156a259c4af89da846f0aac0ab823704a9257e0af895e92cb05a44afc0950c111fd64ad801f001e0d3436dc991140602b48d446d980be016c4d0815f04f344ec80c423f94da46e44cc42378eae1cb411b85ab0fea1f041c1818e846f1d5c02f91bb047e08dc37c86fd0dfe1c0413c87a10f3a1a1c56089ed12f229e40b4834b136e2a7c0778e0084f346ec3ab872d00be168c2a787c1156a25bc4f189a906fa0e040b48a951fa6290211bc23f23761d5c396805f003e003c11b85a30a9e1f043de80af06b60df41c0869f04f21b644b3895912be25944aa897d04c203bc0b186391fea1adc7ff46d98db2276c4e889f113c62634130863902ea02547dd86b71f891b6636c816902be268236cc6090db2267404a8a948db302ec02f827d0db203bc04a8ff30422290236cc2e90e4626544dd81cb0c722412304c05f00ba3df47e1812f1f5909e600f800f015e017c4ad8a0b140e27344c88a1302d203bc04a8fac846f08fc8dd87570e5a1c8c13c835b06fa0e0451987bd0aba15cc304895b1416281c4ff89cd05d6469c13e8169046e206449486d90e7d08de421886f02660aec1198237204118263ab872d04f228cc3de857307020df41ad823f23761c8c17486090db61cfc494881910de288c4ac895f12e6072c05f82ba94471d5c39687bd0ae646ec8d38a2294671eec2db4a2385d20e041ad91bb0e461b6c39f89291266206440a886f10660aec0e58a3913a205a406c46db87021b6631791bc8c13017413d827d151a259451b89d914c209840b4871b1b0235fc6b8879d046a1acc6c14279847e46ec3ab872d0e4646d43df87c10d1e1a7c353855d0ae6182417591a704f21b6413d827d14662a3451b89d90e3609840b4879d0d66360213cca0b140e27fc4e68a2304fa0d740b481cf057621cc408884700da04ca11fd1bb0eae1cb439183770fea46448da87bf0aba168c2b9868f0d3e182417591a70db609e450389ff139a288c108827d06ca073c15d88731022217c036823e84f31cb43fa857323220ddc8da855d0f7e1a7c30491a705d61a3c36c827904f644f41768a328db31c8c36c8a4f15462c640e58365057621bc43b8819102a24a4469873f2162190c58084f921911b663918639039a1cfc494881910de232c47f82bb0c1e1b642688a9906ce279a519c723146629f453081cb06ca18e413e890585761cfc437882f928a24a236dc6f90dfa1c043d0879d069a1a1c53c46098e46256c4ac895f12fa25944b982e903960d9431c827d017e0aec43788771032205449488d30e7e1b4c26842558e5a0aac0ab8723105e0ddc12a91b50a6e16c42d191bb0fea1f0c37786f10e9a1a3c8c8869f229e241437d860912b625644af897d12ca0ba40e583650c7209f439f8929103221bc47f82bb0c2602e405f83ed09c625ca304c7230c1227344e889f113b2295c0e583650c7209f440c8aa911fe02e48d3861307da138a304c723017618245038a371546295c0e5836b0c72206455488ff0db6183a304c0bb05d61c8c13e8367155227fc51181cf057621bc43888771032203c40a89291242234c39f90cf141e13e42768a13142e122c36e860909a52aa6175872314ae206443782bb039a072c5274a5785d61c8c00f8017118624a439f86430c72432427c84ed1602033458c848b094e0b5404b82ed14f924163918a2b130a468c8df8aa913ee2d44174827d06ce18e415d886f10ea20644098929120a4622417c2ab02ae432c5158985159a099c8e091bf05d2468c396872301b2454c415882f0c5e18e431f881910222d445a2886f111a1a7c8d790cd14ad47060ae8169237627da8dfc05d039207340e58b5114ae44a634f838104ad432e0ab805d0fae1bec50591bf2196096412d90371471432e17487230e7e24c440988510e5a3ef40f981c9039a44a4562864b0d3e432a8dfca0b0e5a18bc31c863f158a2b0434f90cd237b09dc3654fbd85d21c8c7de51b7923a21428d7c05f06be072c1c682bb063a09e413e90a91551095615591b7235e016c8c882552376) (ReplayFast.packedGroup 6 0x1a1c3cf86ed0bf618bc35b89d915aa44b452049d985d21c8c37f873f125624c44078813118a214425381eb0916072c52249d5888a10f4437c5850b6d1b4e11f823709e210f400b80230a0e101c27e8157088a10d400f800f0ab2406406f80e7016a09fc369886f16121f5c37d87c9156a2c34396837723220b544ea83be90df055c11b84fd2032037c073827f0da60ba427885070e461bfc4ec886f0fae150c5588a2b157121be37f82e90e462bb45908acd0c861f4439f8a37125246ec8df881913ee21bc05f816306c2348415d49d982ae1bfc11b84fd2032037c073827f0da60ba427885070e46276451b87c915da2c84321848b0e7e24a44958819101e232c47f88c509520f4c5a290450c962d440e683ef0c261ea42674a378dfe0ba43918b6115e22c942a18a2b8c86122c39f84a7144724ac4ffc93f118927660ab823709fa037c073827f0da6008c28384f1087a005c203872d06ee0b541df86ff06ee09cc4eac25903921cb4010801703c61a7c3df86ed0c4a18bc7de46d3942628ac3eb87c90a86282c517837723221cb48dd82d513fe27348a78161205508fe11b823f0da6264211fc23709e2141c27e81570e460ba411f86d3135226944d686ff0c861cfc4948819119626142d5818d01d203844d087d104da443c4e48fbd228a072c4ca498589161c8c4af83ef13761cbc4b5898d017e42c42ae856713921d5c34f87bc92d7017c02e8153018615dc0a889c906ea1f444d04965817e04bc85849619f2210447c7495f80be017426984cf017e15740a9898c8feb3c2478384111e151b4e27e800f086a008c28383e509e210f400b840700be017402d86d304aa168c0a9895f020e3b047848f071e1e3c2c09787f492bf017c369805d04aa168c0a984fd001e10d4011850707ca13c421e8017080e016c7728ef71d7e3bc47798eef02561fd620889de8da716c402f805b1b76043c6d4423f846e141c27e8157088a10d42ac823f031a0aac3698b0915da2b3437f86430fa209b45b091bf1f791b4e02d87d720822ad2155c9c50fae268211fc435088a1564007802307ca08fc3eb86fb0f9209544e489a1134a0bdc1bb83bf2322190c12c899503963ef212ac05f00b644ec02f805b12c908fe21a84450ab2017c02d8b09138a259402f91190942043c7fc423782ae0aac11b823f04aa0bac36987f50fa21f245668a2b138a257c27c84e515da2c8432180bd226e024c4b08a8501b20bb439088310552204c0d1885104d207ca4afc9c5088a10d45848559012a40642d5818b228e27da3fac25505d61c8c5178b610fae1bec568895f09f213943fa8af1164a190c05e873f1266205441980d91392258602f805b2205257e5868a37161a2d84222843500be01742ac89c90a8640647da8f810b56062c7f5812f13f51b4e0ab8237047e0954155801f001e02443698a2f16c21bec05787f585d61c8c27c84e515e22c9432180bd0e7e1b667e480d68da7055c11b823f04aa0aac3e4801f001e02bc515809105d61c8c27c84e515da2c8432180bd208a035c41588331032205446589330e7e1b4c37e84d3168a0fbc3258b5084ab26143e48988847f0aac0ab801f001e095411f86d9015a35f405746d992aa017c02e86db12c21fd436c85a30a9e054c4b789590132256e0b086088db31b6c3fa896112aa256c80c809912de13e44b586430db220b618e84d48feb16c488783a90db3415c7dc87a2847f055c17582550556007c007823f0db21fd404880ad015e035c1a682ed09ca0eec1ba91a68feb095436d9137055609540ab82eb047e1b6402f805d00b620b48a1815306ea168c0a883bb01720c743fa80d912be259608381151de9257e4cc809723561352416c2eb105a263405d816701b120b604989d50176057c06c46d982ba062c06d80d9012202ec36d898d0126275211fc15704aa0aac00f800f105a203c43286d9093a08fc2d5818b015e1b6c88783a920ae257c04a80971331257e02f8ded228e378c6f4830513b108fe37f849d05d6007c00780af0db6127400f800f015e017c02e823f0b46054c4b2899912be27524b2c27b012e0a3c18e9057226108fe24e823f04f646a404b8991034e0a4236cc2550db2007c00780af13521b6c5368093226d1b6e13f834d05da1c6c15346d992ca1b6c0ab8255046e0aac2a782eb1446272436c8d7d23522a22511cd7d09f220cc40a893305d61c8c5118999134a1c04527c6430e7d288e27284f90a9e20cc40a89331056206446582eb0e46017c02e801f001e35f405691a914e229a405e86430e7e1b4c51184d10aba054a36dc2550556007c0078a130a9e35f436d496584aa08dc155805b0b56062c4b28a2f139a284c2728a170ace36f24b2c2ab04aa08dc0ab800f031616ac2d88833102a24cc415881911960bac391801f12ca293c39f86430c7e295c27c8d7d14d2277c4d280ad0126451a52bcafd221e1a1c1d487a2949f062c391801f001e1b4c37c8701144602bc536834d109d288e2728d7d234e2754538856709a125965868a231afa1c045444255846e0aac0ab872304aa05742d889650fa20b945178989149e2c3427c84e515e22c9432180bd01b220ac51188190da61bf446584d316920fbc5aa864b2089293e17285b102ba1bfc51180db146f02544e44a238e4620c44198813102a2144499873f0c5e)) (q (ReplayFast.packedGroup 6 0x21463788a0b0eae4572369c7cf0042003c17b83bb06ee0dcc5178a89155a296c19381a7042206f481642a5856604ac0ab8021001e286c36982a510a218bc31c863f165a2ca42de87170d0e06f42fe42a5825608dc15986d305ee111421a8021001e09fc38d8d7d069a0a942a9901c90a3286c53a882d20ae3edc54d46d382ae04ac50d82e9056608dc39186f1157a1cb43ab886d12c2099c369873f1262204c42881eb1206466453a495b86be0e32481c1a3088a10d438d82f1125a02a42a981a90f3a1a1c59446d385d21c8c36886f90dfa1bfc3808b2915f229d434384eb0a0209fc17880a9125a1e740d184ad03d61bdc42585bd10322cb48a688ff0c21166e159812b02ae1b4c378859b14362af4481895a92cb0aec85c884a92b71d5c4ad89618e5a18bc31c863f165a3f3c594495b84da21b47de492d8e360aa2481c59b0256055c36982b30de21d5c11b843d0046005c37c86fd0dfe2ca457c868709d614043ce840715ba12dc87d486d80ba07240e681cb165a44a4523459b8566055c09586d30de21d5c11b80e502ba1c8c02f805d0fb6282c174915d10da13ac27a8d8b12be2ad455889db0dfe1cfc496881111e212147068df31cf6375c250812f0b3521b63ab8a0b22ba1cb407080e9221e21b41c187bf229e1adc6a282d490db2ae4222843d00ba276c2be85610f7a451435b8a3900da3ea2378d035231d1b4e4e28237030e03a4159812b02ae111421a86d3231a44941bb875709d6205c2a987a08da7415c11b81870566039436d812b02ae111421a86f1224a1b4c2a98501087a11142be886d153627a45888a7516720ca42b38e7290db1f3c5448aad15e20ca42428e6e8da71e8c43686d3145d21b63e786d314351bc682b8237030e0acc07286db0256111421a84eb0aa61bc402f8a1b1426280c4e68903140d1bc61598435046e04ac22284eb0aa61e8c07286db0da7017c02d8021001e1a1c0e1912b207645c4304c10d02323bd2159c12b046e055c17f8e85166a0bdc39687a706ee1b4c43686f112b625840c388170c120b5413f8b590566271426a8345228118260958157166a08dc17f82f706ee25840c3881701ca46443968e8505d21c8c222843d0042005c0e481e3229e1f0c3df857d0dda13ac26d86090c4a18bc325873f1262204c4288965138a0ee412c912b03d527161d4910e92cb008400781c10551258611b86d302ae04ac436895b05fe2cd43788377236a46443968e8505d20bdc3918445087a017c02e8021002e0eec1df825502a209641ab827f01520b5430481c903c6453c3e187bf0afa1bb427a84db0c4a18bc325873f1262204c42881eb035243ec570495b81c2037c12a46f186ee1cb417b895b01c2257c8a587c10f861bc48a782d492bf10d4011800f09d613d41f2495b86ee46d48c8872d05ee10d40118021002e003c1dd835704fe095405480df21e20f9416a86570836078c8a785bd0c4921b64d887d51389095612a9018902f1cb4222843d0dc21b9c3e091810af91b4e0958e9a8c131bec37f8b0885570df48da428f902e21b211fc27b051d04ae11b84f10a0e13f40ab87230da626444d489a5135a0ba437f86430e7e24a440c88cb025615742d590b112d602fc4c6412b8c1208fc11b84fd0da626a427889ad0916055c37f899105d21c8c28389a50c861cfc4948819119604ac072898512be271415583ef0f9226ec4e4872f0d3e0ddc3e1412b89e226b427e89a90256256a304c1570da62644174823709fa26a437f87230a0e2694321873f1252206446584f1135a03a417b8985055504ae05c80e1018642c44c6812b0c11256e075914703122632369c23f046e1b4c07291368da708fc11b84f10a0e13f40ab801f001e1b4c4ea895b016a1c6c4ec89f712c11ef639687570f792586007843500460f9421e8017080e016c2db853702c225843fa8ad892c3003c21a802307ca1c8c05f8a170e5a1d5c3e087bd06b60df41c0868f146e25845078a911562259451e4a378e46284c55a8a9514822596174826d04fa072c8904961817e1c8c02f805d0dfe122c25388c31032232c269896112ca3fe42088ffa942f02fc3918a2b0dfe122c25388c3118a206440788cb125642c42b38a2f15e20ba452749f782461c6c011843d002e101c22285a30b0a1d5c3d0834b02c2003c21a802307ca017c02d89f7152203bc77249f780b61fd24ecc23702ae13f428384f1001e10d401183e513b2168c4fb8a1694572c343e88ab4942f273450585770fa228ba4fbc43d002e008c20389f70aee43ec57887d1156127de222843d0b0a277c3ab8643221e1e7435e904493b31c8c02f805d02a627344f189df13ce276c17486ff0c861f4439f89fb12521cb43ab88190f821ef447f83810d1e1a7c4e889f1039643f24adc72300be01744ad49d5847e08dc278850709fa055c391805f00ba27544add0190a6e168c0a989d905d2256c4f189df0dfe190c39f892b127e279c24588c5094d04ae02f805d0256049c7bd49d980be017480c85a302a6256c4e649d5846e0bdc36984fd001e13c421e844500be007c05a834d20ae0eec1bb83750b0a275450b8a07145e273407785671c21275600f800f046e13f405a827f05ee1c6c1a682a503460eec1b9837506ee0ef412c823f086a008c28383e509e210f400b840702ae00844ea85370382) (q (ReplayFast.packedGroup 6 0x29a635986af04d641b4833841120c9298639686530d3e434a4ecc9d9221d293e31b863d1679276621a815709f2003c011843d088e04ac38c854f09ca005c20389d9146e0f9c2d5859b04ea293c436c75710da1ef24ecc1570a9e27642db4a4785de082a4ecc15709ca10f400b802309f2101c2a787190256111c51b8a4713b21d5c3d0910f00ba0acc3968435001e008c1f380210d7a1acc88290e7038a0a6c12a89a5225a26524ecc12b0e32055c2a784f909ca291c21a800f004610f42238017080e28dc1f3859b221e09d413886b314c227643e88af1225a296a530cab1225a28e2523c435001e008c21e8447002e101c51b83e70b36111402e879d0dd21bb43ab8585148e194c52b86c90d5a0dfc4e24a5784ea293e52790fb15621f445744a4fa1f62bc2523c6cd0d8609c43568a4583ae18a251bc6870cb21e7436686c30dd21d5c1388a370d592906445838c947b007c00780e5015d196e1b9865a946f075c8cb4a2f87760b2c0754a1b817e122c2694a1787a6403a505c72b141527ce2d185ab1a3a27ca509c3d3201e3e84097908c94170bf48b149f384aa26fa4e6c72d0ae61f0416584e290bf024c408d17d047d196e0e9826f049d1356395865b0e9508de11b83be841b1cac8b1415782ae20441a6812b04ea0bd426a8021001e217c34381c50419217e408812b04ea13543664851925e211a408c8110256166c02e86f105660aac42889cd0706217c0ca805f13e62af451c89db042205940778ff293e7017c3ed89e9148e058c7e949cd8256166c37887570e5a13540ab8447088a10d401180210f7e1a7c505871b13e627348d04a0b8b361bc4155834e93e71d5c396827f0e3627cc501c6f70d0e17124f9c7570e5a09fc38d86f70f3a17142a984b7036e0f0242fc9b10fb62682408c12b0b36055c18e805f00ba2cc450186f115921d5c1598a5310be0aac4288a0b13e60e0c0a880c31302060c4084a0b8256166c5988a03159205c442f805d0de20acc5058a52941f12b437b4a0b80ba08440368f8a90bf04ac2cd805d14061bc41598a530eae055c18e815d14160d2c428819510230844564825d06be1bc43968d8b0706421458e87c10d1e1a7c394855d169a073c11d885b10ba217c40c880f1022222443e88cf071a42cc15886d709a1282e095859b14061bc40ab8195070646d41a74a078e2e1a1c3ce4a0393aa04aa4fbc211203d27160e9824e89ab04ac4ea812b0b36271438c871b09aa1bc4330850d1b1606524ecca53225a2ba2183c72305be0c1a4e2c12b0b36271439689d8938b04ac2cd89c513b31bc44eac275221d27362228435139927160118447004204ac32c86530b8a27543ab87bf138a41324eac6b7221d27362568552938b1d5c222843d0f7a35cc3df42b387021a9c0e9825682af04ac0ab82b31297197c15c42b38256055c13f82ef0e360a9c222843505661d5c3d084bb0aa521465528a8d0fb62a6a159c15702560bbc02f90e90de209d41dc837506e610f4222858100be456442882b3231a1f3c4f49157148d214655287cf15350ace02f8b3113e626fc19682b282af04ac0ab859b8e560bf4387859a82af017c874812b0042003c0ab8757054a443c1388817038a252c4e287db153629d45948851148d27160078021038a2a345328a39158208440d683272059252e0078021038a2a945408a5315922d04428c211063e06b481648178e2e3fda26ac445086a007c0078553016a09544d889a10fb626fa152c2f506ee09d41dc415782ae04ac378805f21d2111421a855309aa0a943d146f18de2252a2f1c3b9046f0b2410141578e32017c874812b0042003c11b85e30eae1e7c40b8aa5150226fc194868702ae2d0240bc72d102d178e09585e3129620b6395881785fa166a2f1c12b05ea1354395859b8cbe1d2a26ac2f5088a10f402f8b31154a2a044df8b5d065209d41dc837513e61604159c56301de402a11bc12b0e3208dc17a805f21d20acc3ab918d09aa166c54d832904ea40022cdc2f50f9e09d41dc837506e64562159c719046e1e7c15982a5a31a0a9426aca750f9e2a22152c05f21d2008400782a50f9e2ab43438329038a46145a442a580be43a4010800f15360ca415242b382560bd439683770f7e1acc1dc4237846e29d43ed8a64846f1bc43ab879f00be43a4010800f046e2a6c55e831f054b1a1c0e29185165108de02f90e90042003c3ed91310d0e2b040abc1c5230904ae02f8157046e04ac15982a50fb621442cd86f114161d5c2f190e9151a205c53289a10652135240bc445086a09fc38d82f1054e1e84369c0a90aa5178e15981570256166c37887570e5a0a943ed8a0b10a208dc222843d086a016c0118021002e003c4168a6504fe1c6c1788d750aa612b425d84eb0a021bdc1548ab9080e2ac40e085e30b7a2b141f78f608b3721440ab82a50f9e166c1598769025608dc222843500be205c51786d31afa0d34874855323062ab2369c7cf145e1b4c4168a8892c31c8c37f90b10e7e240e41788ca90a3055c15287db0f9e166c159812b046e111421e805f00ba18bc4288817145e190c31c863f15e22d545a484f50e5e16f438b86870af62c942fd8153083627ec8b3856114b605bc0368f94902f0bdc22284350e5a44941bb875709d6362c3df83bf102e154c436c6b30f391b4e02f90e90da5) (ReplayFast.packedGroup 6 0x2ac424487d115e21cb43ab87bd10da1f0435b871b083108ce095815713b209544ea85ab0b6205742cd844500ba016c011801f0a0e13b4330849b221e096413885b9147a09e4564896715722ad45688a3912e61c8c17580bd06da035475e8d4d1daa20ac1198a2684f309e41718737160a26fc58e85dd14a51cde1718a2b0fa2272452d8b250bbb025419c835f017a45922dcc021001e1cb43ab87bd0d3e21b43e089f70e2e10660e290e684f326043e8898884ab075c4ec812b0b36055c20c825504f2017c02e8153101d09e613c8123101d10662238445087a0bd413a83bf0e6e0ddc1ba85b70832161427689a484ab04ac0eb89d90b36055c21e84350046005c00785b90aba168c13c825507ca2ac45748ad5121212243e882e515c22bc42b98a6115b22b9405f863112c1095609185a30aba111421e805d0a0e13b468e89f30b0a095439182b3135226844aa89ad132a0d8405d806d216204cc42888ce84f3177428382788bbb2ac457489df0fa242bc57842798b4634744f982551342263485782788b7301740eb89d902ae017c0a985dd13be141c00f800f015e016c4c689e312b2025476841d793b2055c0958447087a10d402f805d00b6008c007840f07ca075c2d885a302a61cdc4078f0702ae075c02f85b100ba168c0a9812b087a111c39b880f13b216e2407c9e7134205b44c6473785ea09d41df83bd06ee0dcc3cd86cd0d92194c35645b980be01740a9800f086a008c20783e50bba278c1e985b913d9177602f805d00b63c3c772812f1d8116e6207843d00b6005c38b86870cb217ec2de84090fe9075e4ec800f086a008c20783e50256166c24481d7160a2d041e9800f086a008c20783e500b636d220cc01f001e0ef412a834d0169075e09589d9001e10d4011840f07ca12240ab801f03ae0b5c175873705ca0b7c20c85b904ea0ef41a680b504aa26622dcc00f086a008c20783e5087a016c00b8967156a13c42038ab915820f4c2dc8653158a0fbc7a745b980b63d5a244c659225d106600784350046103c1f28447087a017c00b89d512ce2ad453284f101ca062438d896b0552101c4d089db146e2a348878ac101de07f450b41d7825627540ab81d709e21cc44ec84191a3a09544d082790eae15cc3e08a330f79106640c81d713b2003c21a8023081e0f940ab812b087a016c00b815d0b56106455a84890812194c89789d089131bfc3988723088e10f44b78ac10c7a0f4c39f892b1266203c40a88c5106625cc06a84a901721224271441982ae16ac0eb873113b2003c21a8023081e0f940958447087a1f444658a2b14ea24ac498880f1026219446288f9115210642ee85b9169225be38b8a368b731bfc207859b088e10f402e863d07a616e447f8b550b76175c33c8a570d92271435648ff8ca629122dcc5b90dc61bb42eb86790f391776207843d00be017400b840909be194c0ad912f13f62d2431e8a1288331f44207843d002e17741f684090ca644bc5a4863d07a610622eec2cb057e1bfc3988447087a138c24486e50dde1e7451b8679169218f41e990a1095217746c78a88919716ac398840f087a005c3ab87c10f7a0afc16482cb0d3e102427186e50f3a21b4357820a9033055c0eb84f10e62276400784350046103c1f2812b088e10f400b896f0dfe27544b387d113121d5c2b987c10f7a0b2c34f840912fa293c2718a7d0dca24ac3ce8a37101e19e44bc88f907a616ec2eb41d7881e2764095859b02ae111421e801f001e144c17d88ff02ba075c40c858513e209d41df83bd06e60dc41a680b504aa26b44e4898d132a26742b3821104be411a40cc40f087a005c0118407003e111424d800f0e5a1e9c3ab8a6114fa24a44fb8819016a232c12a89a9130a26b24fbc4470046008413f871b14061e724f8c9e713421f444e449e782c205e44ed496b80be0d2c87441d78256055c4ec859b081e144c0ae843d002e008c203800f086a0f94223805f00ba007c85780c302a225ac1ba837f04aa28ac05a81790e3628e40eb8a370d5a3e7247fc12b13b2166c207851305f6055c222843d003e003c47f8275031a0efc1de837706ea0dcc1b8834d0b0a02d412a89ad139226344ca899d0ace27da47fc40f087a005c011840713b204ac2cd85130e46003c21a83e502ae23fc55c8ab50dfe075c5278ac50e7e0fbc499881511a6122c02f805d1436133c4ed855d0312054a0ebc05b0e5e194c0eb919713a329c456048ff881e10f400b8023080e2764095859b0a26003c21a83e502ae016c3e88a7d1252206447f8a6d13a227ec0c487f493a3103c21e80170046101c00f844509361c8c007843507ca01743ab82b3215e29844e8898d13ce293c53489f10f3a0fbc0e787170c2216ec4f64a6d9196103c21e80170046101c3918a6d135226b44e48a1b14c20fbc4dd4a7d8e46003c21a8023081e0f9453a875714c2293c39f86f90dfa1bfc3ce868715f9293e317912f149d29d6391800f086a008c20783e5161a1bfc39f862f0c7a44bc5a44a6d8e46003c21a8023081e0f9402d88cb14da2c345928a1b07de2d54329912f169229c631e83d31ead29b6207843d002e008c203801f088a126c3ab82ab14c229a43ce87a30e360d3a534c7570e5a003c21a8023081e0f942238021003e1a1c2e28a4f14d21ef488285ab058e095437b871b0169))))) (q (q (q (ReplayFast.packedGroup 6 0x2a49fc47b009a01e249ec61b081124e623d804d00e524de23f89f28c8f0f14323492f8dd2294a183c701060d1d1e3a487468b5b11f42d649278e52286a492c7271285248e10a911c921311dc4844921a19e432248ec727213d184639386108c271c9c309460f8e4e183a1ebc3c507ad084e02c821287b70f141ed43d5878a0f521ecc3c507b1133e39484ce89a31ca426848fb8e5242c239ec7230e791d0639187408e771c8c39d473f8e461cfa269c72909a51ece39287b28f5f1c943d747b18e4a1ec21fcc3c707f103e602b80f881ef015c07b40f580ae03d21f9c3c707e50fde1e383f681e7015c079428d84f60a32148c27b052101be02a806e87eb0f1c1fa48f58502279a44ac47f1455221644a888490ab225442a4835912a20d2405c92f1015221e49788fa90af221c42b483f910e20fa414c8871051207e443881e915724e445548d391ea234a463c8f5118d210647a884091fb247447e4859923a2162488c93f124123e649f893c91d724fc47c487d927e21f242dc94510b5210e4a2884291c723ac4a848a5924e229243ac93710e9002e49b800a916724dc48848b1926e238a36ec9250db922be49186dc885722c421548ad915e10aa455c8ad085521de459842a90eb22ac21542bb90ee0aea439c8750575202e43982ba8017202c0054b1180be01740a94b0d80c610c407f4a458e5e291247fc72f11fd2c26396910489ab0bf426a45838792160a582c72f22cd19363268dee96031cbc8cb42a58fe60a9257cc05f21d52bb639790cc95d31cbc869410180be040207ec05f01f9040e02f8102820b017c082440d87961032202c3cb080901c602e807095cb0174853407980ba01e218dc28106350c6614083188f8b1cb43e247bf8e5a1efa07fc05f01fd126e1e6849a80c3016c030474b8e561d2a1f2c3c907c91f0e39687c2811f0a1404742a784fe0a9a314c72f0c512b7639790a28c5b1cbc31646258e5e189256cc70b2141189e39786268c571cbc315440b8796102a203c3cb080d17161e785c487c70f241f143eb87920faa1f4c3c907d10f9e1e483e683430a0c0d0407380ba01ca031c05b00c5138e39884e289870f242614075890201d24acc3c912b1166e3fb859a82af1f1c0ab412b8f8e04aa56ac72319f52b462b68919922e239e48c88e6959b0b5407182970159130e01f8457098617e41f54ac98b622742562c47908912a362938a8c93a3115c4e84abd885a10e42a94ab9848243ba55ac24105a9246e475891a9563115c1e484b707d52ab63d48696955300ec0e04aa380b6117c0314a9b8cca1a5a54cc45700b64392438c3c908ae12dc01f83e484971de42a441ff85761b7485e8870838f07fc16a41bf838e004c0df407580ba012c1258074952b0bb417b80ac9523051c16a4a8d8a4a1bda43cc2bb112a21e241cc93910712a265448111022e3fea544d02702124042515c05d0a5e052c5154a859e0a3bb40858f4a95030f342244a7d879200fc1f34a75a0ee1dc483e4a7184323ca2536ca6d022204647bd4a6d9f0204347c3499d80be2672534c2812151299655f8ad30f9e2b2a46ec8dd12322272515ca2b01fd1d7e3af87c094c331d463187cf18ed296e7f884a1211d0c5e140837b062d295e52b8109022e3bd252bcf0d02223b92529c6ed0cee18a43564a4f8b2e152218ac281062920de41b809d126e208251ec0e5032128e60ca819105ee0ee2490c9210db928de061837f02a128ce00d81c094570064039484991ea212250bc05b21b5284e2a38a0391b222e2411c93910452096493882493f7466c47849f7906e24dc44b48cf925e233a4f9c4e70af927c622f806780b6019a33ac6770cea1bda03bc05d00ed22d629188b493d30a5c16a48c5a2ee23123dbc027089116b62d687b693cf1d7418a49e38892277e1e786f693b7162c2a449d9870209424e8c4b70aa5236649c88d8939301744cc800d00e5271629185809343017c04390ea933b021c29780fe9333117c02e806293131cc43968584930b10c421689818e621cb42bd47478e5a1d1c8c346478c8e0f624bec68b06b120f648c883c8f6f1edc2c049758f061e3437b49738e8e14524b7c0e5097e021c01e80ae87470e8c1d982d492cf0a14141802a80d3007c008846100d1256601e8457098a0f924aac13d02820b524a1c1cd213d243e475890e8b0700fc1f4457f8b0610e42bf46a58876110c2be469d8d4a1a7422449418e5a0df489147c18e5a1f02486c2fd04150c4e02f82810625205622284350976156217fc81505fe444c59848cb8b62155a45ac5a70aad22a645a842a91331cdc45c431386f60c4a449c377077121ee02e865a905f20bc4a145dd92722432119c05f00ba17720ebc233157a075c4ba423390f608cc4b3487b83064452436c7131059219e1bb87f3077d2196222843d22960ddc2bd430b84fa03bc185485184fa0c2a419c889103325144a1481585fe2b22409c72b05fa1d2a407c2cb077d1cde49c88988bbb0dfc12782cf02a116e64718937116d12264498895128103060ae805f004600840078017087a017424481530af20e0c0a880c102fe06144ba448982da06144f44419925e219a13cc097047d09564a2887a846705c44ac41d782d2060c4f441578256055c4ec81d704aa27542d585b10b3610d40118021001e08cc1f28ae9221e) (ReplayFast.packedGroup 6 0x17ea8fec6ff0e7947ee2a787190f3947e62bb83830f8547de39182eb0176202a8facb3123e700fc1f551f186720cfc1968c88a3df3ba410f8efa9eef030c0ad4e7b81523dda11ec1cf0479352e6a5807d1ac939e673c8e7aa3db1e4c2aa51eb907a22f28f4c4530b9e105c1ec51e79ea201f476351e58e621cac28851db9b4a476c6dc51e38e5e1cb43564f778e420aa2791cf230baa3dda6e9cdd300fa396a3bec74f23021df447c8946a3c312e454651df851e1b728eec55f11f523be40c88ee988309840e58c4088e30114238806e9cf3105c20a8e78993b0d0c1948c9ca3b701f46d851d9806246fa8ebc03b01594756008800d0199474e27183fd0a2d4746332846910e9473e0268908a173146c23388aa8ab7016485c45558aaa10c42ad51cda18a15328a1c103228603fa8e5c7a90ad947260088062a38f2c7404f832b0a95351628e8d44a38b16d41d6819891c320fc47051c387ae23742a351c188c243628dfc44b07ad46f614a80aca377003403151b98a3644da8dac46100c546be0de81c12357195415c51a98dfa1ce28d3c1df0c4d468e3218fbc92cf14bc08041d98056259c0ec82d48eb702ec0b580d88eb31d643ad84489ff700f420d8ffaa3431a2432b919787ba17ea8c8c36d0f61463e318891ca31b003400d81c4a31309340a08076a30f0f2422b84488fcf1d5c3f3879ca30b1c0439f51838eaa214274dc04d1d3546063a787b0a2fb1c14171833704f145de3f283810d4e2c2289ec7cd06c60e42670c69f0f85337e1b08390989b1bfc3e8913d0e79312e04b80d49893337c6268c4b0c62312266fcce10c7e18e466f4ce199ca18d467051718fae0b9439e919d0721459e3ab87c093b7146c4ed51658a4611f42245163951a1e142a84ab1807e2ac28a7c589090d446688c83d1084636cc7238e59229638c410e914ea2bb164c24351578b5e44528a7c6bd1ce945363b485508a7314e433f514b806e018a8a3c6a50af60e0c3df5145a36e21a2426c1eb109a17628a1c37b11e945060a18196909b23ac426512d8886154a88cd12d223144f68ce838ea27703a407082d4a26f10ac8628544a26304ec50d4f9d8a5e3e72896c4211cd944ae23f814300e544a628d9076a24b050c0ca512382760652890c3b5033112ce25986f69183207c460511d90ea22da88ccdb321aa108a88ac78f0aa12ac62fb8ab0a227121c45288baa20b280c2a651038a3a22aa87ec143128943ee09b8af89aeb050c6ba50f18a522b22875c52f02b11d8e3b18448933b052c4ce4b25964a21da872cd7d01ed436e7c0856a9f1711bc7c550d3956a433e0a68072a19b11fc03950cb8a5a11221edc0330baa0f6a864c66710e942f626f8406a173199c45550b180b241da853c451214e0f5a854c4510942378c853c8dd1ae5428e3b885970a9924f620f893ca1430f2c20f8908a13f020c816508f8ec20df43df4de38062378a842c5330a6241f62f285f30ded41de862842aa0db12dc20d83e4a0cf168c2a849e38a4611742d185530aae12e425687851f52278a832c47310e92ad60398ab521a1413624d86f6a08b0bc41535041829a053c16a4ab586fe2ad26b9c58d1ae540ee04381028ec7040c3b183148bc30f941f385e1095d40d60d9802aa05b049c29080f2a057120403950218092012c16a501f807e10c4299853116620faa529c46f14a52a460a48a90a033021c50d8559201f040c0a488f4915f231c457500b8916134425389ff119940061be876106293ffe01e8ffb88b212fc1f24ff98036070a7fbca27109607c27e2c3cb1f893fce02882d489af135c24d4ff183a6094249ec47912793f4e2c585449f9f18741284fc58cde2b127e1c46100cd3eee30e840a834b069404f4fb9815a1c8405743178eba0c5a7dbc4bb01613ed62d9855693cf12044f34fad88de18341f94fa98ce619c437b4f9d827603fa7cac1bd038217d41534f91951a1bdc33984489f1f19b443a4f8b8cda22aa7c3c63d171d3e0645588e49efb0f2422c84489ae311bc6b84a7d88b229f2554c025038129f62fb8a7c816f2aa415340b1816e00440584f7b81d2066275ec45d0bea179c75e46858f0a1bda1f0c4590bca17cc1f08a8d0ab21a142244ef18a621bda540c7950f0a2a3454086f69d8304dc50d45eb88ba17ac2ef8ebd951a155c2a98785141d378e2288de29d3711ec8684e85882637be2e983d89bc712841eb4d8f807e17dc1f547c586fa1d843e24d8b8b7a189a6c1c95500e601dc024824505a93606039804905a935fe35e86009afb20f42154d7588fe160225ec6730ce212be25784bd0ded35ce28d85469ae3174c20983d90c1a225c45083f69a3b34746a24d4d806e01826a2c083021e03ca064c0c5019200aa465c8f51195348601a80609a3b27dc596461b8c36101267dc8970a3a21d25b0c4db08092d762da819496b3107c2044b5590fa222a5a8c4390eca01dc1228314969b146c4544b39833a00aa4a7c51d01e92216442894e966b00f41f54b318bd217e437b45ad8a5e16b2596c4a107b52b3601d8acc964b246c34a4b21a16e147459080f29293202c4a44b21801221d258ec51d1633020c07b4a538c1a0fda515c3f70d2a229e48d88a69437021c07f49f388ae00f426283ea93cf092486840e381ba038c16a495188f2101a4a2c2491287120403b41a5834a)) (q (ReplayFast.packedGroup 6 0x1d5415582b315820d7409587c700ba0c4c0b8825d1112292c40c82530d1e1ec2189c2ab00b63ce2155c2b31582017c0608b4521d22a7c1ae812b0f8e017412c82ab1112095440c83130b6a2ca44008b490eaa49c4184855d0ac6157c4f68b150196056c1bf8211149520060608b450fca04aa189c8891032017c0608b4521d22a7c1ae812b252e16bc59483130fdb1f945a447af89760a9a189c12b0f8e49c42ae8563162227b2159c12b01821ff45a2417190022ca40608b4502561f1c12e8a4b02e20aca158c35d10022ca40608b4502561f1c15882b387220b943fb8b40856305f44db42ab80be03045a290e9153e04ac3e3835d071e0b841728a1f0b362d020ebc36924d9030609581d701821fcc56040c183ae04ac3f580c0846702f406c417182ba060c0b88979146e27b2060c23303ae0aac54f835d064a2d0406091708467075c1558a9f064a04ac3e387ed0f5e20045a0888d0df6466c39e41d785662b041588a4b03ae0c7419288ac83af0ac452582b31582075c1708a1f04e249ec88641d790120c4c59482b114960acc5608b4903ae44f412c815d02e208ca404c2b114962d241598ac106c61d3c09587c700ba16d42d487af162227b4400888910321ec4940868f0ace094c58a825909ca13bc57e8c4d1681200609585a90b6a2c444f687af0f8e05b466f42b196920acc560812b06760ac42da85a9162227b43d7880102da44f2400c12b0f8e22348cd880116821bec39e47af85ca0b8c5a0850912f10ac609582b30ed220245948ac116921d3c3e387af05620b8c4bc850309ee2bf458a90b523ba20ce883893a8f5f0acc560826503ad0c4e09582b30ed220245948b4915820d8c44487af10322bf494084e90abe2c520ebc12b05661da44048b2916922b041b1874f0f8e075c57e87af071e429418947af96920acc56083630e9e04ac3e388891116206447c9281216a158c189c31d064a27b41898a9e83af2ca45a48ac106c604ac3e38445087a13a42818b150af6075c2af839510661eca159c7af0566292a3d7cb490e9e04ac3e3805f00ba21ec1b98a1f100609cc5a08253049e1bec174868f059e1cf449488190f621ebc1b7855d24f10ace5a4836d0e9e04ac3e3805f00ba201c4018b2916821bec4ea8a1f05d21cf449488190f6615742b1855f13da2c541ba81578196056a095c447001e005c21e801f00ba4a340958157168a0acc5a487cd0f921f2c5608b411652196c17a894b0cbe142428284fb09de292c53c874b12f22b8457e80b3162a101c371809711fe2cf435686911fc90ace887928d025609d415582b3251a055c5a2812b15821f5c5a0894b06a10ace9468157168a04ac02e929f153e4a845a492a315821f5c5a082b312964a2c52552a3a5422d2494682a502554a869468157168a04ac3e687c915822d0432f827521c14a7e0ab8b450556415c5a487cd158122b64568a9ea53b140c056529b817a0352946c05b1b8908ce11989eca5134a2494652998e0e08fa94bc05f00b626dc1918a84a52b0b9437d83250ea20e44244c4890ef54a4e380828ca5230bb4947c71b224d4a3602d8021001e071477f528b94f2016c10883271e514a2602d8f01250f08747894a3780be017451b4ff38e023fca456c05f11594a163a88850a5070e043e152818f9a49fe3a787b2a4fb0de418d527b84be09ac1348a4b158221ec50f527982b627b293bc8f9125526ee31c89baa2e31bec8b852758f26155a939c2cf04ad49c63aa87b2a4df0bbc38f81b7055149b63aa85630f65075e0ae8b1103ad49ae17982a6a4d30bcc38a9126a4cf1bb42fd48ad86f2310a449c89b11591fbe17c87ef11252c3609b8b0d00c60064216807292331a6448c8568a4cb1e6437b526388821ab28e7c3cb239d498623d804d1272101c09184cb0ad5272623f814313910a8e17882a2a487013445f9243123610a43494b6188ee2d8292fc4db243542e622690b8a4bb0114529525b88d2164c92cc77522ba280c2a45257888200aa92ac2491d35447688e8486a4a70ce41c65251801a018265bc7d3196d28ce0068a32a49f006c2ff8408a49b16f4312524b819e161c0cb52498752066207bc305022203da09ac08b026a03fa923c29b0379487e336921ea48b17d42f386f68c931ccc15c86490c8a07942e381bea48711ec45f88b7123622c42b685690246132c03c840d0452181c34c524185be0a4291fc469089648f66f1889922b948ee03d8dde83d30b9c0f4523984fa0d9c43c5237839a184291ac19d159918462dd86108f6f017c29983110f6d03ce28e810b01e548ce08b858d0497146c22a824aa463108425b9200a45f117422186830ab148b603981970092012c1d1522ba17645f2914c64b15d9489e09b8938a44b050c49c51158796106c48445a58a46169488a52238a46455e22e915698970b7462544ab817e23ea06dc53d0e0a12aa069c0db0562034a7f9c2df0e793eee0288fba809f013c7f9522188b60f9290fc7a90d25487649a873ea437148c23b857aa43300e41f5521783d648567b3873ea42718f439f52118916129a907d1450521483631f8fbc958b0f2c56241ff8b7607fa905c04d08f6101a30dc4790c35482617b83baa40f1cfc475892a8f6f1edc0814ff9801a3fe2517c2f7145d481622b83eaa4071984103520188ae0f8a8ffc79b0f32) (q (ReplayFast.packedGroup 6 0x351c9878acd1cea020407b531385ea4c4a4e4c46508960f147578143139216ac8958ea7001a4cc475c8b0d1c2a015c28e819101ca37ec6f18e551f1f3e3c44b53318b56050c6a48d47231201d4997d13b032108b6116866d16494cb62ad88e4a1930164864531fa63e36c2995c77902221522994c8fd0bb12d6623d8b58a64f088c6d65325828616ac0c8514f88ce453a991c7e916114c863338daea63f370498ec2191b5d4c6e66f8de2a6330acc15393178e36155298ac3a7052a4c4e0cc84f901614c460e98204a5df0dcc1dc52dba5de4b6a987c29b20da00948eb48ab8cca11bc455530d842a4162980c80707794bee1bb87c2896312c498041478076051a977d2fb25dd4c1e6a68e2ea5f74c1c97d930b9a9a4c26717821d1c8947366f184a1022a473444e4aa3917242e45518e60a60f4bec73353058c46103233dc6070cf54c0e0438154a603022426b52ff824615b297ec19f0b89419602c9064a5f701fc97d52e780ae4b9a97dce290432387297cc5891c494bde026867b89b610322a2c4290e6e23641ea867b0a894bd62e383d4a5df4bbc6d852f3a07224c2978c05725614bbe03f8daaa5db24444808924a5d7052c49c52e980ae14847c0856aa5cf14748e852d9a5b2121a85fc0331bdd03ce41c80f287ef011c85f43f387ee0fcc3498005008e47443a98565217d4b9633292ae86f7030c16a40c5818a0dea4d0ca9113414b8e24e83d4a5c3119c2c88486a5bf0de412852c1804a06f24f4c29b01610526126893e828f01744d08087016a051c0a489e8a54711ec960410588fe052c9518104a5bb0f4c2a54d2380fe348a96dce5f1d3a08647265077a0ee48ca894d12924652b96126814f15c94b668e888b683ef0a4c0de41c783ee071a2b5c1270a4215aa96bc0570a4235f454f52d1822a4b4296ac08723ad4b4e28d811508564314968c4a11ae54b3e2948100a1b7146c2c690daa55f015c95752cd80fe38a25a4c93916923a6a1bdc37b01f605528afd2cd22bd3d8e7b184131eb94b3620b84111d1d1e668f085530f322a328f0c55723c21552965ce9d082e3ad2867c529207540d60dd90349553004455440498092433a964c72d0e62050c2c252c785364b161d483589b07360c16792c380962ad209ec04d127204f455a52c18e5e1cc4026840ca57f04dc080522f88ba48bc34648cb826e14a457c81010032232c95ec245028201c295dc51d0a3638424fbcde313ee351295cc46908ca3a4a759c5890b263aca95bc3a9076a39da0a6c46508ce3a3206fc5770af21442066c049029a137404280df01994ad6397840c9f2311747c852b388d2121a807c087201e286a958c467255f148443a50658a3619b483252ad83f64a42955c521024e03d2954c0c50186475a953c073028e2ad2952c47f029601ca951c01900e54a86043803b053602d2778c5331de14a7e21884430d194a5e23f814300ed4a5600a802903794a4e89d818ea5230a4c0df528d885a10ec346528b8e3e449a944d27b081936064aa8d80a50312b42ac527b8e62032c16a5279917e121a939c45d0f3622d2459c8b3116d2ab62398aaca4e347ac243526d99be0f62923c0c31569490614d81be89131f342444c4185c231022f0c4210bc134760188d1c9643015c59048098f7a202291bc7d72529487e239921ea3a3113c8e84f8b80b23e2a8aec46922b935c60198d7082e31c0c0b840f78a3a03da909c6fd24253a160198e84965b00c4596430784f60c1a442c3751109488616f9292a4330da493851ed8c6a48da8eec701248146f62d991ec87b7114c1ed518585be46128c4c4812311135e29584d68b5b04ec2d64b1d821e2c72492c6351249460e22f914aa2e30d34948513d80724882898c45b243139ee1788e7a89ab1c4426a510d92261a5a14ec6f7053a071205bc0b7037d43a62098a52a1cb14a42ab50b58a3615aa854c0e72379429638f85fa81c7038c05649098796242284fc139073e0652836c03b248d419e293907c9fcb148c8334f398a5215626c7c44b08d23a1466fc899090d313608a90a896bb0c3409c80fc96930dfc1284b458e6e244a5a0d19b10fd2cf620890c2967303fc21c8072965311cc5924b15814600aa30dc4db083e186a588c04d127927a645689e895fb146c2a44ae1809a4282560c44913bf0f344ef4a9f820e427a542c3c70a3611b443a4a798aee1f02525c52f226128de2f69230943f11646c749ed88ae41b24eac4db0a1d26de28d906492f310545294885830e48223d8c3690eaa0c2444287b092d7015c182866d21c9092e2c491d111ae092a49dc08701f922b61e58051167121ee30084590bf920263e1894106ee0d52244c74f091244f2400c70b047d04ae381812a8fdb017c02d84ab94ae2a12189c56109550ace39080a920890ac637e863f05570ba439d4171868206b4146412b8cfa1d44197877a818303045a2812b02e21ff4560417180be03045a28171063a43a454f8323136d05c60608b4502561fb409580c1168a05c43c8878305662b0402f82ab153e25ac18d89b706f627b40b18b5d25110aae1598ac106c604ac3e3805f00ba0ac43aa888904aa20648c192710f62157434782ab14960c4c4f6837f24e6056a189c0ef136d0aae3aa82b315820d8c158888904aa0844184417181822d1409587ed00be03045a290e9153e) (ReplayFast.packedGroup 6 0xf1c2c88a9f0a3e36a429491571b8a0e243d487e10d261cd433488af0949169695992e10b3236f42d28dc4a7031b046e2537f88b210842f683e29a6334c46dc8fc31d394df61128f46a6f70ba40f5454d8ef2153257ed06511ae2bf283bc51b0cce016483b502da16e22849ba902ca6f3113c9704ad18b221ea456848ed907e23b29bbcb2111ad4dd60038a52a12b425478f5099805e044c144809aa12b08747955093a12a42642099092a12b104420b9094809311fc0244d539aaa354c16a4d5b9aba356c16a4ad195a21a4a7b1c6eb03413d867b18411082e3d82787c4871e1e4b842cc8f749e1f3c5c9a58f0ea6e73d340848f10a6e304dc0c752658f36117479c84f921cb1e6c87247898f1249929a3c72b0e5e1b7c3759346978b2f145f887cd17e545563749154a6df0a6c1a744b5896a0224057536d8f364c3a9b5c1fb155143ae8758102a6d32e145ee863917bd4d9e0fd934ca6cb12b424d53638a464cc20fdc1fb03ea0b529b0c139061a4b3a925cde3113a431441384a113ee020c07b8123249602729afc2c1057e095a759ceb31d46163c755535d906a03524edc77513b527562d589d4a6b7110c2ac4fab88d23eaa9acc34b01694d5e3c98358a3ab1e6c22e868ca39711d4290812f2395091e3cd922e8487090c1234285850a47529aac27f050606f2123c24705a9491e9238072a6a707ec1d28276a0b709fc82d4af995522be29a8c8190f653a5675084111d294d3e3608e42848b4a5c12285ab02864cfc895804b08fe4d3a90bc2e9242d4d3e89d8d81075e45029a6c3a904ed4d2e2c78486a69304ec9984a41a2f62902496c355125a0d3a050c89d104e02829a3c6030cc54d1628e8e02a6871c7c82253418dde1e7267dccfb1bc54cf62ea85cf1c794ce6332867e8027009400980b4959b021c56653378a0614043315333a666066299ac04f12114cce0618194a3a312748de45398cca4acc29c91d0a663136c23b857c941f12e4507532f809a101a527c771149d4cb66fe84a11d514b5614d92d4a64b2264959531f870a063a981c6070cc52bf62c68afca3a712ec2d791d2810b021498153138c0e2d62987c5b109761552984c371069223d295fc529257d11b623692aea5b70f3c0cf802aa3ab09fc059451f8cd6147c43a44dd89ba4752965c91b25612ca63328b2891df23bc2ce430185260c02958c4691c8942762d88554a0b70bb416a504388ce42727e7c4cb0a19398e3a485149a3b147468e4b2980ae14845944b49809a11ec20489999d36077c5a440819332020474e8d319c6e08747264b0d852a02c24cccd4d133127264e48b0c9a5b11cc9574b1188fe050c03c49999b72020696d83c508964c7c040840f082e10446988999001a27248958e651cba399c7038e6316b22c4474d805708ce14843038e69045237aa4cccb0d1332381c7328e5d1cce398402b804d08f62c449128e9b08124aec7348d2d0452181c6f5c665164934ee07b88e11a8934c66988411081e34ec6f5804d08f624e474d84090282077c1284e458cca1a526f5c22320b534ee698841125963a4402689391d362d640a08fce9a63105c2088d31081e34ec01b82231c6a2c4471e4d3b961a266469d8deb2576391423389991bd6162422583c520860864725505b9a9a38d2821cb1124c24cb47294e459d1a2c447564deb9d4a2c447454d3b80ea46240a192250b5634f469d932e9a634b2c5888e909673378c46e80f69547048c49c49c9801a004409b8b388a8b410c10a905a81ef1474250810f0a8d020696d931f010203dc7338d2d1cd2151401b93088a8b112c1e28b0d1332381c73092e7112e22dc6f18487229e37ac2c38e6301ca4cf207bc4811cce27c473080f7001a00d40398deb024604dc4fb8e0681ef462403a8e45161a381c02b8d2f1a6244ec22583c50cce4c9473184670b122a8c243408181ee02044e485449a5b11a423392b9244a3ac24e4d30f08960f14586899925624cd495d89c908ce4cda2a2c44b078a3a4475c92251d5e27c4753914f116e419472a408181ee020422583c500c2003401b912b2666119c4f88d2c810301d48c484810896351c6a48e912662360489d8b1112723abc16189f11d6a048c09b84671d4e395470a85890a36453c4fb88b9116e37ec41c8737116242fc9308e3f01020a5c98940f781ee1514987846508960f1458689992562272499a851b266f453c45c88b70ab6395c9738e04a563050c2d5912b252e012c1288373032915164f880f708ca112c1e293370a8a003401b912b266634b69a1851b229e22e439b855b218638b22a2c0752312120422583c5161a4d0495885890a36453c45c88b70e6e156c6f18d2d1a5638146f48d8122764abc99c8544a563393c70780590cce4ac445b84870b1e1ad47555343844638e29a0c075231208647288d2d1a56050c2d5932ea67f1cc4396857ea67b050c0c8533b80ea4624240827f05da3602987c037261d4cde4f880752312120407b846508960f1499b93350a36453c45c87370ab6378c6968d2b1ca637a46c0913b0b9e0f5499cc49d218602c414b8e2ca66f272403a91890902050c2d58049043234b4695913b032e0e8c36653358432393a999c2231c754c3e11182191c59272610c8e5081ef11944e4844b13e23a9c2c480f71172121a07bc7371bc634846fd40819a92)))) (q (q (ReplayFast.packedGroup 6 0x146dc84a31b6a369c6db803108d2199423d804d1b7e105c8f4889f1136246c45d8e9b26f208a46de867b0d29128e6dc80051b6e11a4332804d09463a6c114851f117e246c98986948a3f4de45708dbc8947013423d84690cca103c99784090996181c5708dbd0b2224e474d812304521a5448b88e70ade1ea49c043ab822a3d4a0b3d145051900160028d21000236aa023d2e7116d00060008d21000900060028001008e103c6dc84151b7e3ffc6948dc10be2389a023c001000a36e40238dbf0c1a0eac6dd8595089a059a1d5cd151a3201741d58dc11562349428f8dac8757389c68a8d19129235c2023c46f0c8e36ec2268595090e22e422683ab1b5d000602380010d26128a000c047000236e46da8dbf1b76112c306859502cd011e1f690f9000236e400280470b4a36b21d5c66d00b20f1c7c590b90a3a36f44ce8da8808f36d423783c7089607f46dd85950d7a370424388b9116e1cdc9738da91a6236cc92092a10b8e4b8a000c0051b7235f434980011b6a1a4c1f68423089636b46df8e85006618342e98d8f113e225c2c3880d114219147d684bb0e663f3a000c0051afa36e401d83ed084614dc048868f1b6a36fc225860d15d20eac35f8daf1b8a166495988b9117e22dc39b891b101a228490f864921d23eb46728001008e1cd480591be87571b0c7218db305360eac9ab4e439a6237026bec0050d7a37046be8e27a1fe36b26becd7109762b426b8cdb31a63087c6d74ae995d249342ff81c09a5300f425f842107d12b4601d81fd05362b424a7c123129d349622c83c90f36256426289f307c22be621c855895a302d4012906c957307f42f8924092930a6c4ac84c513e6115c05885e90a0e1e62323c42112b1156e0ce80b6813714846be92aa800b001404d855b1f8638a22b2c6bd1c4d156e04d855b07ef386c10e8e1c8137156c2b280050c8e25241fb809b21aa2292529c44d217222e48a748a59f863a0a04dc4110066026c6fd8df91b1e166435f8dfe813700cc208844b114a18346b885d31d0a363c0c08007008e227c44b889d0b3216440bd880d1142209c3228fad013602747f9890311f522967e18eb487ef11bc71e8d291a4a379c7168e3f14a610541fb844b090e166435f8e428c8f00144a4864721aa1af47414753a1aa3a0a323c949114a1594208844b08de191c3a989490d7a3a9a4a4c0050ab61d4c2b28949153f294c86a821d1c91294e86a8e32929325246f389d1843a37a24a4c411089e11bc32389159c72087472748a58d7a37ea3a9c9f100091a4e20884151d01191e2ca931a8acb34c42adcd4d0009128e1f69160800b00146dc448d811a4d92089c2f1263100162378005089610440898dab1b4e344c68b8dbf006218342468dc10cca173c8f48647113e225c44d890f1236203445088bb26721a4c34a864521d24de43e4836d0e9e1ecc0e582e9008e2522246c4111b7e345c689844b1b5e0fdc45292b287ef19b430680310822112c23783c7117222fc45b87371f16246c45091bf07b2123434990e91f5a128c2e487530aca0fda1f9c44b0b2a4c946f14113800a1044225811308de36ac6d38031122a1af46e083f30b8e0f6444d88bb14a50fce33280311a2e344c0fe8411089611bc1e38daf153e22e445f88b70e6e156c48d91bf07b2123425185cb07e6181c4e8821f1b6527465198ab913a12a7e2378a53890e16649c049d19a2a346495689d11b524b5c25e8dbc93a34ab45488af887e72284332846f078e0fca48acda71b7648fc9c044bd88fe434a002c1131b562a7c6da8da71b7e105425e8dc1089e10546d3800525664b842c385951b7a36ec2c2c52313a10016332860d08de0f1c45c88bf116e20e448d88a10d26294c7d687a7000a132c45585190aca36f423f857b0b0a168c091814b1b7635146d444bd9a2a34642fb8a1f08b2127425b84bd1b761a3408a8595089a245254fcdab022611bc1e381fd1b6a369c01f85f10d7a36bc6e080590cda113c54f840f07ce0fa422b849d0d8236ec6e281150b2a1dc457e91371b7a14746d48a3325492a7e6da86bd1b82369c22785f1007e108445783e90d8236ec24e8dc5022a16548ae87712209278e22b84c3007e48142e385e90cfe2a348a64915a5661da488248af8be248c2089cdad1a62044c6d585a5115e104422580331b82369c6df85d5218635c43068d8f0c8e069c44e800702f60604413809a915f10440198dbf1b1e22962cc87e18d7e37122d2c6bd2201147e6d9821b1b5d129622e90e48227044c6d64427889a4572212c52520cd044e6dc81131b5644046dd8595089a1af46df860d082a059e95988b9117e22dc48d88a11f5a132c6d7846f078e19b47c590650d26146428e8dbd0f4e36a423f814b0b09044e6da8db9220211642378dab1b4e12dc9bf8dbf0c1a1054089879b1e723f946d48dbd020e049c290902d0d7e22dc6e28f0f084e2b42089c4b726fe369c0178dab1b660a240898425084e36cc68a8da71b56346402e81671b7a11fc4f141679b7e1054306846f0d7e37143d48ad10d26059c4898915104622949ba90988227044c25b937f1b7e105422c868f00ba169445c88bf116e208c41c891b11c622845298fad000e132c04f84a51b7a11fc29185a31fca3df48ab8785228d129620a88a11f5a122c52980050c1a345c689853708de) (q (ReplayFast.packedGroup 6 0x3c32622d15d188a2e34638914f18bd311631b8c2b188e2e0c6278c51188a0db4348853f0df61df61a2877ca2bb2e3c63a8c61229f0d140bd8f04a29b35bc82b82f106e20c548aa8a1b076e1d8c62180fb0dc20a9c05388ad04fe1ba40fd92090f4a078c8a3c6c10d72493405b51179ece1ce26b7c2f106e2286c13983b697d3355c6b680031add1d8e1788371062a310c3708763054d2df66ab8d67022e358250dc0e5222d1d8e50d8439087e10c43b14b7196e22df45f2856717e52df62b1856117d12dc65b98b710abe2df2896c04b048201c288bc2f106e20a9c882c6e1062944068f38f3aa1ff012c03850e985e203aa062c3710f4a061c0ac80c5009600ac01d80ea8f4b06743d24b15a06a4a2a42ec0a7162907460ea81d0871f0d7c1c7423b86ca097c108823b061221f442e50e5889e4b6286dcde3113622ec7c550a388aa428a86bc6a704a119de33b84489cc7146c9304b5588a2363a43bd13b1cc50f5643b911d10ea243c44b867f0a7a0f520e8c1d100550e3e12e90b316aa0e3a869c3c508a24192865d0d70471430602e8481218138c67188fc31ce938c67238d4d043a38c26c7c10f1b1d4266219912c8d2b08d434a45d19d021744719506d8b7e0682833c6f30dda14d2816c2eb25353f96061857702a93f3e0ed85c303412b060d58e3c8ec7310c18a80870a661d8a341c7850d061e5456045178572145a7dbc37507713ed62d5852f269123b66a288ed216935ce46b8d72991b175468e44b989723f922f0c4310792432c2f04c898396098c0f84c0185de4a3a3d7c2f30f5d0e5e13f82ef05a90e4e1b39116855b0e5c15683928fd71fac6be49b1972618ec600433f93620c9c1a0833f177d26c64d88ba7068a32324d8c32f065a2eba4d6c341065e32224c6c9ad131a15844d84f1ba23e3c6a7d6c32106760ccc6464f1d9cea3c7410e8f289f230f242f28f909a77114469d4e858b6a3a1265fc7d1197d330e22e8cc280030574000446d878e11b207bc45101ed2ce62288b389f1711348a7413da54604f27bdc35d246d3ce61e38f8a9a3b114468e4e7f8bce39fa574c2f915d1051e032814693431c344d0469386d21a4a246c52509192cb623f92c8834b1144596402f805e0692125c44d04951d8e02f876287c30f241f0491988e62462791c47324853c3e2b08e729dc3120476cc07523123602742c3b31ef5163601c858c9cff067c30f86709b271a8c9144d8f8062492a4aac27f05de2552453c3590eba0c6a34ad25d114e1834332846f0d2935f635383810f7d35c61bf8f769a8f0dcc1bf81969a5b1f2c65e4cbf8f921f3c65f4d2b84de0bd4977492d857e0e6c1bc892c9a533d3c0228ec69a47348c7914d259a463a0c2e88f1e9a47173c2e98f2499cb09c498846a988a24b422b7c6a903be15ba324c5330c912d665ac8f3899871e3c7da4c2da1ea17b48b8930e978f16f42044bb183b6170c3144b59810e4d648674b25817648e490e4ae9900619543a54ab9851a45140f749a185ba025c14849498e4e16ec97648e9a3e223a45d38321175123a61998327176120de01d829b038920367a58ed9021e3bb23a3c26904be30b2338c6710b891cd6868837f00e51bd67888f69022a3b82349c7550611125e2fb803f038104f623d813c818f125c063808e8cf70a0c6c94647809a11ec20445ed81ca3eda14cc2991a29116e22d90d88b831e6c2aa456b8cde11748b24281850209fc2b5458d88b217b420e83e68ad70ea41a744bd850209fc3cd8356894718a435642839a46345414182999f86351a141c6791a5e0a6469381478dea1b9c141827f006e43540a385fb03890a6610e8d2a828f00dc0fe9354820b11747e240e78a5e0412042cbc706562ec2023c0af05e202d2001c003001300146db40039b72128c0268009000644546df844f1b6a0f1420b80851b7626742ca8da9008e4aca042cd15009a11ec951868f09b6168c25d840d243612f407387470a21000e0048db909461a3c04292a3089e19946da8d151b7a36fc1e285cf082e4de445c88b70e6e34b486191e907aa36a46d68003093a051c85c8dba824f4df478f40f39cfe105c7564009809a11ec6dc844f08d2128c3328299083a25642048607024e4bac6dd8da90a3a015c49c8e9b024608a49588b25122600240794127894636e414c804d08f61074204861d0c2e4cbc26589590796017401e844f08d219946de8dbb024e36a4043802b0b8235c214cc04d2142128c6dc8db51b7a0f1414c8dbb083e11ec22784690cca4cbc2658939024636bc02c90da853336f42c8844f08d219946da83c51b7a3454026847b254619e45ac841f0976185c30e932f0996137c26c92e91b52433c4d0814701ce1d246d680b123a6175414a829905da37143238db2810b00f4026847b0796017425f841b07d2021420441278b1a049c974856b001203cc4724649810e0c44081454d822e1532323c6030dee0e243b9875d1985170655c81a0810b493c6c58aed00560b24042893e894700146db84a3009a44542e04645811a2cc22e0cdb90946013423d841b0812181c2348dbd0b2217046dd851b1d36498411492cb11d1170623d841b265e137c02684090cf21a3c22b84b710e248042de864b1b162bb42fe82c9127e1c5c79c81548b4b00fc4f64599906e35122b7c5c10c4d147e1c1893e8947) (ReplayFast.packedGroup 6 0xcb45dc8c8502f6039478b432d8f9e18bc3aa832d17162e745ed82e90c721bfc39e8bf5125217fc40c868f23210cb6642832d1ced32161da83b10ffa15545be4c81994a2fac6098c8097f7321c6578c1317f531e6396837720b5304e1088c1298df061c8744a238db61e94062827302ca35345118bb9173a230c8ad4a23944636ca62fc18701d5313e3ea909a985f028c96d885d079618a2315c40100a6250c3154aa584e62a9260ec3730e5e077c82d4aa584ea05943d2862f018a0acc1788d4d183a1c7c1538c4f154a2a9c5de8c3b185e326c31d8c5f196130be5de8aa7154a328c2838c2f194e14fc7988f4b068a087c65a86871ed531b650d815098c30dd41cf893b0955317e39785bd06da362c82d86b306ea0e7c2fd893b12b212aa627c7a51a9a313c1088c6f17412ff65e98b8f0c762ff2627c7a51a9a36ba623cc6b18050f7634483dd08c530be2aa8abd0ffa205c34387590dda465a60eccab190a08446a68bf718270cb479447b58dbe156e07282a682cb09d40b2423b82de3ff20b2c5c70f4a18bc0b287b5007e106c11d8bb1038108ee11d82b30b8e1e943da9131007e03148f9842d038206742198a1f0c5e304c904905b0ffa156a609c27306ee0e8460e47b584761e943da803b21d11ed60b285070f4a171c0e0819d02ca08ec61780c50f6a221490482cd06ee0dcc6094c2b8d8610b421986ac9827171c519807115524b6c0e082b304fe353407e8c4718264c5c6154c478c5e17fc27a86b3188e31242e78e751df604247894c499d063d1c10f8f2a988f15fc5b88f550b9e3dca615c62f18262af484c8a8d0aa6117460ec6ad0d85304e2558c1d1cee3d2c7768f291d8a3c1463b8597024a08446094c1d98563cbc7b28c1d1de530ae6058c2b00f63b9460e8f1698573b3475f8c1d860a31da605cf0100f63b0a3dac7a5018a09fc1d8872f0ffa35342adcc5f1ac1059611d85c70f4a18bc06282b305e2160c51980eb014e07046a6819d18721cbc5d885ff0d42416c20384f106ea09cc2ad8c670f6a18fc6238c0b1856059461a47b599b231e464d8c1d02cb05947d8455b8c8218f46188c3b18aa3184242821107a6413a11dc5c70f4a096406282b305e206341cf8187076a353462784310202156c13980e5054e1b6c08986df0dca1b8437187b50a1a416c11d8c488c13182476781111dbd156e3d2839f0b8e0bc463686e10ab64552636c4f504e61e946a683b5073e171c5198187031a031417880e5054e1b6c36f905b033a43bc0e0803f18d9313e3d28d4d076a061c1cf818d0b8e096406282b305e247cc1398a33155203f407282a70db6044c36f86e50dc21b8c82d90ef0f6a313c27a8c6d8c5e108c31187bf0afe31b431f8c711cee39bc7398a610b1e1f246324c7198e22e041978b9098e30d141968c3c98db31b46018cb518df0cb46d94c6d98d231ae2bf8b71177a0cbc7394c69868a36ca627c23b0a191ed6320863d18ea30ec6078b8f065e31c211dc1c918ce08ec31187bf0f6a18fc6238c4f0faa150475547b5999a33646758ced0a7e1f2c755423b8c5e1894271868f0d3e15743da8ceb18f2326c676874f068a08ea3dac63f188e313c6058c2b18a21f5403687b498cf2e0c31f8bd29873319c6244c33854e1b940474c2f8b8e1e943f6c00f004207023d2c2b322e21e9421a82a3088a1564178928b018249a413a8c2f01ca1fb2617c9bf0c7e26423d2c2f1224e1b8c36f82a30146029c8b89269251618bc06282b304fe1e9482d83b106ea0ddc1b980fd196630bc314862707963f3c42e840107d21acc0308f1d1a4a30ca617c06118de30bc6548bf51a12342c686832d0f9239da617cc690c7230e45c58c2f18d631b43a8832d039e335e348823a98d332ac6888c6917ee32146878751065a1a440e6823a98df317c73b8c6f0c6a18c45c78c3b181e31c60778eec98df31bc31f8c710f9231ca637d17918dd319e63386330c8218f46374c6798ce18dc31d8c6898cf319c3218d0899670bc431782088f4b0bc489386e30546028c053917124d24a2c06282c90f4a07441b6806119663c7462f8c329967039435f9208995b2ff431a8b8e98ef2edc5de87cf1781317e62f832f068a2e0431f8bbc98bf317c1968b910c7e300a62fccb30c6a30f2619c8c314470d141968cac943743ac07e48f594ae230e5fc832f17710db60ed836c8f4b09d4014801d0f4a09cc0f147a587960b2431786250d721d8e0729208818b0bc41b880c5220a449a374c5430a822bea1b6c1e110b90c568af8e80818b0dc482b82f104fe1e9450d9209076e1d8c47a9001062a310c37486e10dda1d348aa80fb03f60a9c05388ad1ade453400e81e1018a1ae41b686c11a9a36fa2d4d37b0df6445a1b6c2b30b5215542ae82f1054e024412c87c70c5e200c35f8d4d016e17ec1e8877d2342446406d88c306da2e4463b8c571866318c348853f1ed90db61a28b93170a2e241b68b7e91872e341a28c7081b7230c622834526d22ff45f6870505d2036c511873c988b15546808cf7188a2ffa461c5550c72230c6818c0319f2311629f8c5e91870d145ef8c0517de2e841b6c0db06da4d44461477d8aaa311466b863b0c722f4c63c8ced199a3364675854106da1a44382877c99af33fc66b8ce699ff190c5fe8cff090a05ec7854cd797a2335c2a08c5f82f6))) (q (ReplayFast.packedGroup 6 0x26564d489bf132207844ca4a1b943603141788bd1086240ec62f81009437017c09380db018a0acc1788a1b014624ec0818885030e059421c843f086214c429984f516ee1b0413f8423166a4a2c6b591f496ef09fc951804d16ee103250dc2f101d60bc4153871f0dbe0a8c062827f073e061c64346f5824e036c06282f104fe300450d8c9b16fa0a8c1538c6f194a1bd436f871f073e321e0fd8ca296fb286c06280a31276433c081818708622df250dcc9b1802036c50d818d01ca30be08986089803049c0628c010cae1b044428c9b1946321c65280e51936031460081270cae1b044428ca30d7a30bc6d94ca58a0e044a651c93b01fa2aa41514c9b9a9a018405382a2990f0bc406286c1110a321c09386570d7a30042558609073e029c82d8c991e3a36ec0888da8993306740e04c878dbe449c1538d4d12760b441668d671aa604446b04c61885e10fc2a94c01824e031415982f104fe07f460082a3224e141c05386df0aaa018463081f8990b03943044c81814603aa5e8cd4d21b20a8a5bec2f101d60314178827f014643646308b7d07ba416a5bbc36d0761256628381268543072c90b41e183964dec17486ff2429049e15082f1024e0a9c05180a7018a09cc8938d4d04ea036c159827f16ee32046428885241224ec16682c906ee286c5e88e9b00e201dc5198959085a2af41f2912f062a0782642c27318e71ae435f8c72990309cc35e86b71a9a31ce6228e9b18e6370c0018dc098e73c540028f08988b3694605cdb900f636aa5e9cc0b1e5d2f4650d8f11024b3b2c77c81251e692dde17881270ab5295e6b5905a85430bc40938bd3224d049e38d871f14ae3114053806101b6049c7a6871b0e3e295c62280a700c20acc1f482a1018a1b0435e8885127603942558b76824f1b7c38d871f14ae3114053806105660fa415080a301b60314178827f024e318482d8bd107bb24ec081818707ba05925e8c71b0e3e295c62282a101b6031415980a707d2018409380e50955049e0f08bd1024e1af47ab4c4584ea036c06282b3054631bc2c18d4d155203f43048bd303c22f447ab86bd18912f4e6a68db2901b2f345e987d517a91826304880c94af0bc452b871f0566480438d80c50542433c50b922f0aaa06345bb8f1d185f47bc0848daa96ef2ddc0938bd11e3930ae219935a97a3230c1e98bc8824f049c7414bc9976a0cbc5f04b7783c23c72552cbd70f922f4a52bc113031a03aa50dd3731df126c61978bbd172a2e040e585a88f4b1e9453a8e748f4b1dd43b9908a8efb2f245ea853d179912c622483cf17710496182812516d5036e31780db087b200c15c43dd88724b0a0f0cbd5065e2eca0b2c37518d9036e13a87a5018a0acc1788aa502ca1c7c1538d4d087a078406d888512760f7452b84b10d0e039490484ab06ee1df427a89b10ec51df649d8a1a89630acc0b2871f087a078406d8a57154a0f7444287a51a9a0bc415380c504ea12c463c877c94af155440b86ed0a4e46842a9477d92761e8c3be80e5143713d4255857f16e23dd23bec93b0efa26c649d80e509ea12ac2bf8b7118e231dc31c8ffd17da05bc5bb477d81ca13d425587638afe2dc473944b185921d8a1eec71f05e20a9c31780e50b7a482416486270c521acc1ee40db83c21e940b281b30e3e09d431782f10d7e036c2de914707bb106c2fd40db8f4a059438f8d4d03c210f415987fd0aaa0f743f986bf0d720ed41d087c705e209cc55282750c5e031413f80db0bf6108c375804f21de416a06dc4f505e21c7c15382b30aaa3534051825904fe106c88c80db14ae2df480f810281b71c7c15380911a9a0f443be827f01b612c40818a1b17d2407a258c71f054e09fc0a8815509622fa459840db812231c45b8863901b631143a88bba8efb15543a6915521de012c50d84ab02a22dc406d8c7083c310f43d281650e3e353417882a7037603141398aa504ea0acc13f89b10f4e07845e887630f8e0ed43fe877c97a3257c6a6862f059a0dd41cf83a112761a8425585551d7a499c40b495f97a218dc3218b8c8d43287c61583e483c310f417881650e3e0a9c3d281bb036618bc15985bd03c231cc16486270c5230bc35986a112be101a639c7a5056618bc21e81650e5e0bc438f82a7014606ec0d98275190126c621e87a502ca1c7c6a682f1054e028c0dd81b3018a09cc55282750c5e0acc4d8872f0b7a07846398c81a0b616f4072850d2412451c35f88ad12bf257c2fd4c7385920dd41bb9159185d07860f08629080614324d8c9b106ee1fcc3b14bd1970618e45e84c35993218e461a443d8f4a059438f82f1054e028c0dd80c504e62a9413a862f056609fc0c688072412221416682c906ee10f42838958936326c46398c7b1826327a639c6370c8631ca4d8c9b117ad2566278886f12b216f42f38bfb0d8611e4240805292b332042fd486f87ca2564216843110dd320634086870d66189c5dc843917f701dc20280529773126c3b386f6887b201c0c6920906ee0b2416682f10e3e0a9c05187a5037618bc062827f0a0e13c421e92db206a10fc22089df0ece288e1e489218d0e17ea21ec62f087a24842038b00865b10f422386ac82cb03143d28273154a09d40b282b304fe28cc51180a7038235340ce8c7917f60cb4283862f18722ec42ff847909e2101a196cc810f9e) (q (ReplayFast.packedGroup 6 0x20163e7882e8e8b1d144d888c3132a20124d8ce5914e239d2461c6bb1e99201672c8e7704be2e945d087cf17351d161788715054e200c1d8c0e507790a865be811303ea036c1508e5905e20ec412f8b9c87634a2c5388e750bde3d32150c113018a0bc4461871f054e0394178928b036e044c093837518f2036c1de82a1100a1d1427b857f07610a8606d83bd03460acc0628113179207d46298c5f1362300c1508b9093631f1c4d8832f04b62e0262fcb95065e2e8a629c6ff0e0a300a627cbbd065e300a623cf6718670ba4610c1cb03dd0a8612d82a096fb036c5be83bd01ca35341514c178faa1f2c6024b7d96fa029c0304c0197e22dec2b18c0697fb2edc1978bf092bf257c5fe4be796f201b45d04bd197a219047c34bd197ee190c5c54b7d85e209fc09382cd074603aa5bbd14b0545286e0938375018a286c218810095f31284679482f8e7220bc90c4a8998ce2f3a536cbef17d618fc5c44a1b818a049c1ba80fd03ea040421c801900f2004406d89bd80c6476a089c0db022626560c6930092b310b457c4113824e0dd406d80c50566044c1de89591276265425587fd0aa926a64d4853f0a8233d24d4ccf10a8633f24cac0c5024e0dd44ac893b01b6044c1de81f50566285c86c842d00ee1ff44d489bd132a04445448f8300fa3fd24dec16102f6307c2a18c20935326a40b0817b182e308419889bd1cb126a6811902700fa3e4a4cace591cde01f47c64959a1d2044e093837503ea036c06280e502260a8c4ac803700c610b42188077020226364c68995137a29b44d4807d1fcd26f67cd807d1cdd26a6536810d00fa40424cace591fae0434802498d931a265403e8e59023204447d7499594da3dfc0878f84931b39bc08c81111f6525660898dbb1b4e04646d948659cc21ed66ec807d1d2d1dfe706807d1b911bd6629854318c50e8621684310b01049e17880db024d07d606d82f106e6049e1db87b520b50496127902b04a1036e13980db131a0b2409282a301ca48243608c9b1b7d04964c682c903920494218812709ea256421680c5143623d43bf85a90afa0e84285842f086a1bd406d825905e2068c0ce81f521de217443282a70db60ed437c8ce11352311a4c6c1250862049c27a8959085a031450d88f50efe16a42be850b0dea09fc63c8b710ec6326c4c6486585e2217407545c38b8617fc20f862c8eff04941d0842d04e643421d0c12709ea25640928431085a286c37a83a1009631e42bd846300ee2dc46a181dc88c7061c1ba81548743049c06d89590742353409282b31b7e108423186db01ca3112231c5550d7a118a1d8cb711d590e8617891270dbe0e840eec37303ba416a1d0c0c519362564159917105e2449c37c86df054603949458275024e142c50d88f50dea036c12c827f10ca0e841d886c100963c442d4877e91eb0bc40518c32910b1b9415345a9830e0592092c1270a0e221413a827305e2049489386f90b520acc9458b3522e249a40518bd114361bd409380db04b2031427a80e510ca1fcc2118e9b02ca26f2442c27504e60bc409291270df245c4934928b0b522f4450d86f5024e036c12c80c505661b0428388658aaa221427a80e524120ddc3b188f5179231c44ca8865065e2eda4cacc03174606a415048658afe2dc4635853d189d20ce3e78c068627265c0e589928477014423c9304824b068c37a812701b60964159823b024a0f2c1e4831303fa108a092c125110a16a407283751436055406280a302ca11fc093805d106613d415982f116ee2c5459a86c10845049641985a901ca049c27a850704761ccc0d18bd114361bd406d8259018a0acc13f81250626219420f911904e6265442e819d18f22dc42bf898d9dee3ccc6b48305076231dc7ba48658b5220cc159825901b61bd40d1823b018a049c50d8bd101ca049418984f50a0e2df41b985a90146029c5e886f501b60bc452b837305a207644c688651d592df6159825901b61bd40d1823b018a049c50d8bd10b5203944198125062613d42838733132a21740ce8c79137b2dc42bf8f70824b09bc0fe8071024a3c42419c275106504960928f4c906728cc1398832929b4cfc5b88d429067049c27a85070dea036c419837506ee2dc42bf86571d5920ce2d480e517a231cc904477f9e9a295c02581248627264c4d583130dfe307490b81cd13790c4e4cb899303c226aa11dc5a914361bd409380c50566141c27a80e50a162f7c3bf8c7906261c14601823b0ffa482211dcbef17ce30142af8bbd06ea2de43b1857f04750c4e37a81270a16141c5f784f517ce1dfc63c8c050abe03145de82b317be03940488a1b10660dd45bc87630afe02fc1898ffd2016234c2cb894d243120ce37a80c5024e142c5de877f18f230142838bef09ea2f9c2af82b317be039404892090f8e48644a389ff242214f43fe8c028eff1bd406281270a162ef44e089bf05662f7c27a8be70a0e2fbc07280a301220b240ce920910ba1f1c025816516f202fc189856111a6253490c8c050fd2300c382853d201516a637a812701b6096406282b305e209fc15182a70db6068c36f86f90e2a1c7c28380eb073e061c1da84f5227607ec0e485a91352300c5bc8be717ee2fbc5de867d0ea20c4c197853d10661dfa4d4d21717022e445c4832f0faa39da2d4cbd917be2e145f087d50b51) (ReplayFast.packedGroup 6 0xffe20083ff0a8214f45c2440198ae318c29f8b9087ff1bd45c443fb888e495a1dbc445087e00aa150d2871dfd075e7b08f56836b10d42228558835f00dc1a681af031a13f46158053068e0bc413f80eb0a0e028c14d829f0a1213c42d781b503ae0efc1668377046e1b3433186150d9108de5468bb883af09fc1788037035e06341a684fd0a0e03ac051829b13e6142427885af102a168c1a381b5053e30ac029839903ae198c9a38ce120b60db430c843f1771075e01b834d035e063427e895905e2141c0758347142e14242d1827f01460a6c27885af102a06d41cc829f1856075c1688dbf18720db4670842f087e12c20ebd05b0e5e30e46b541b584ea08da0d7c037068e0d34178827f0aaa39ec054918301d612b40c3839b259e023c1db81af036a42b40b782d103ae0a842e291e0876f28cc1d49183069a0fec2ab842d076d0fee8c18439076f01cc8ed432d865a3be21cec12f1a750cb62008f688547031c04784930a19091e6ab8d5f00fe3592029c2a3006e014c1cd8fc302df346482d405380a6006c01b834d05e203ac14d91c105464a347b1905b07321cd48ed405385e203ac01b834d23824a3419680530d760efc1ba837302dd014e12382a3006e0bc4075832d069a0edc1d1885d068e4a7c054829f014631e4946827f00a60bc407591c114ad091e151803705e203ac14d832d04060d341db83a310ba0d1c94f903b0152091c14f91c1014631e413f862f087a0e7482d872f1aa6355c6b3810b07f50e76317929f251a014e1668375073a0dcc36589430cde014c35687670806187c826432d85e203ac05480a7065a00dc8e082a307321af413a905b087a1cbc6b58c3908464a8c62242a3806e0bc41ff83a905460a6c07542a385e200dc1ff83a9054613d605380ea854700dc73d82f1069a4a341ff8fc30d7a10f41d482a3076e0e8c19680eb06da36fc61c842309ea0144206444385a24b0a200c10b1e210ffe01b834d07464a341a382f11f86100405380a307fe16a41b7c04b06dd0ffe94683fe88033f0c946840081b7036c089440181d6061c1ffc30b23b50ff63ea83eb84d239aa1dbc435088e1a321b7c2c905a20dba1d1c42f08821a321b7c05d03b24342196c45907d50c2e0258072854709d415180a7036a39ec1038fc326fe0102151d1b505450aae0c68807077d0a8e01b81d303aa0d3494690d104ea476a089cbf917b614f45f540db82260a8c29e8bef176e2e6c06d8bec85472ed45ef88c317322f74108863120b9044e5d18bff177e300c06dc2110c62097c824403785e2036c08982c9076e061c01b81d321fe039415181b500c2476a150c435085e07420ebc44708820742062c367061500de17880db02260b241db818d03ae061c06280e505460a9c0ce871f0382328c01b8c2e83af0bc406d811305920ee43e383b7030e063406282b305420cb41d1836f176a2dbc5ec8bdf170a1bec15589291032075c3f98be286df0bc406d811305920edc0c683a3065a0a841dc8187018a1fcc1b743b193f616721b7c76918a61f1c1d88b6b17822edc5de836f10090ec63b48c5302ba1d441d88b7317de2fcc5c4836705d20aac4948931103246dc3d991810d1e0ff449c825319122e6a1fecb710aba0bc427180e511090ec629e83b116f230142b188ef03ad0ec629e876918a61ce449988f30b3a16845b88485076213d45eb43b196e2158c27a8b6c87470cb415082f101b6044c16483b7030e06341dc80c505661ff45df8be118a61fcc3a2432d85e2036c08982c9065a0eda150c2f101b6044c16483b705420cb638a855a85430a8417880db02260b241db8187031a0ee415983fb183a43fc19680e50db50cb65e88a8914da15541ff83fd16fe2e445b48b850a7a01b43f984f5105e15fc7d242a185e2036c08982c9076e1c7c2ad41f593f6167a089c2a10c5e10f4089416f80ee476a089c2a101b626c408940c1937203040154127934a269c015411387620a843178113024e0dd416681f501b60acc13f89950aaa0cb45e88a6d15120fec315807107fe0ff45bf8b9116d22e143ea853d00da05bc7d383a31f250ff631f8bf9173a2dd45ed853d00da0ff21ffcbdf18062e845f38b8f0a7a0ff61318f9687f70fec6568bf687f70fec5c5863117190fee31c863f17e90cb650d83b10566036c4ca82a10c5e23d4089812706ea0b340fa8c79018a0bc4945893f07fa0cb4200844307f601dc02983ff0ec6313c638863917760cbc5ff43fb87f6108c50f86c688870bc438f928b03760acc13f8b1525b610fc22084f5177110064df89bb13210cb6178928b143623d40938375059a07d463c82b30802110c34d832d20691a6e21b92628887250c02944018e3e09fc1e584790d5a111c2218675206a0ffc24d43fd8e3e09fc58085bd1b160f2c20083fd0d362c542228bb8927f036c150862f16fa044c093837503ea257c580893f23b529c628383e4936318bc87143b181b61b6c3fe83b085430a843fe80db05420ec436d48058ac62012461cbd90faa2f7a402c739100a24a45df881924fd20be5c9856316d11d166038c0117e2201460142a196fa044c093837503ea31e406d80c505421d14417899505662f243848c5f0aaa2ff4461853d1e7d230e5df8c07180220141088c03208e13dc2bf482f818a07d40898b7d01b631e43a2825f18bd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x306c07781c68543156c0ea818d03ba0bc401b91c101460d1c13f839920b60f7462241dd85e200dc0c684fd100e156c053829b00a60754344871f059a1bac1df850707ca08da0eac18d05e203ac053803705e20634030829b01460774184834704fe0a840d781d485430bc4283818d100e0b34168835b077d0776178818d100e16bc27e8037068e0d344ac855b142e433c2d1846303b906d601b81b50732063417885070ab6029c051834704fe0d6c1ee836c83ab07548d882a102163b9c10e8efa86db0184622435b806e0e6427880a705e2063427e88070b5e018414d80a300a61c7c1a38c7920b61cbc375836d046e21bc7ff8be90b5108de6bf8602836b063417884f10a0e156c053803709fa201c2d780610536028c184834704fe0efc43382cd05920dd40d781b5077e0dd416484f5038e042c1ad825f1e0506d605180530e3e00dc1a3834d04fe30ac4ac81b5046e0f3c2de85bf17f621721adcc2901de30220e3cee71dd2354c10a83991dd504860c682f101d610f42688037069a31d418e818d09fa31541a38c3b0612150c1ad8c312236220c420880705e209fc04880a3024203b40778c0f06ea16a423183bf038e41042d18d40887b13f4029871f006e10f42de864b0ab6029c14d887b14e2180221ec18d05e203ac1ad8309100e06342688037068e0d3418e82f1014e018421e8269077e219c1ba8f0302c2309460a8c271832308c0e5874f19ad15161348db086db1acc35b85fb0bfa00fc350435b85e2201c0c685ae8613201c0c682f10b5e0db45bf83090a0e2e5a184c037069a2e8c1a38b950ea213445d086fb031a201c18e82f10b4224a4495825511f2151412c83bf06b60ddc1848ba504321f243bd4545806e13445d0834d17461bec32188071f7a0d345d181c9039a31e45cf8ba50e5e1f2482d83991cd50db60c684d1006e0d1c1a6831d05e2097c1b68c03177a2e3c1b282112236072c4408861047201ac5f38c810b510db601b834d068e134427e859d06da141c30c831d0ac6072c12f8545234624a45ea8bb304aa446a1b6c59d006e0d340c682f1068e014c18e8b9113262e044c88b9304221f243d8868f0d222e343258d8b06da03aa2cec037069a134427e861905e20d1c403825f063a31e4278859d0392141c30a8b9117022da41b28211223601b4440886104711856391825f05d2468c30a461998a61bec5f0461584be2ecc5b68bcb04fa0d94108806d017e432a2b1c615177e2f845ea8c070422314c2b185a08c2b2a9437d87c9178216845a0911a8b5f0dcc13983be8b430ba4321873e8b3b0ddc0c685770f82118c32480ea8a8b0ba4283873d0e821bfc37d8643199d13d67908f3f042a3cc20eec077188907560ea8f2083b30dcc0ee81d8814300c40d284a101410eae78383ab1db504ae0958ef51dbe041c78644d180a61c7c574444588fe0c2a0b7ceef1ea6043c76d40db8102476a029c0db015200dc178844501b639ec0548053006e0bc4075839b075a05ba1b7d12b04a505be6a6836f02dd12c67a287711e85100e6068c590ace31921b7c2d123b64cec3644315817e15840988847108a233c43e84d10dae0312089c31522be39e206dc40306de044c053806101b60fa4029843d09623cec03f8f508963311421e808088070dbc08980a700c236aa1b7c0e5022506be49d903b0b522a4421c843f06dd044e178811301d504ae09591391da104ae08a810b1d9d044e25880db00a600dc1a3834d05e206341d4818707360eb40d78113025613d4089867d1b620864134825f1daa3cac6ad83ff0942074c63f4401a64e3c6a095c27f1a9a4354030806705520044006842d08621c5408180730256100c200412b844608643bf902f1f8e043c09541af806e061c1d481af1b760184033800d085a01cc43244b181b606bc029803705e243a40c683a9030e12c406d913d09e912c61cd83a9068e0d342588d4d00c2019c1548011001a10b42188715020601cc2d785450226167409585a10c2a150c29f8cda8c2b333c2a08cca8b430f4c2d045afa0de4c3481f45a1890a328460f80ef1c2916766e99086896335b47b58f591dc63d0c82d84a104d2097c1ff81d309622e622a2c54520e5158e49482550d2504ae3be83d30255156e0c690e889eb036c17883e907c60034053842d01d6111e8ed818700e504ae5f08bb517be230c31e812b24ee46a2222c3a901d510ee21c843b1771036e285803701b60ea4222844380c210f601b83a905e203ac0518399068e09fc622816f07bb0b441ee81c7225907567b5821d1e61071e2d4815508fe110a06dc43d0a0e06bc0298037068e0d34178827f088e061c1cd83ad01b6071c0ea8d4103ba36ec033842d00e61ed20eac7470f6a43fc94b905b1b42368c2c78d9e838f071c0e990ff0f69071e10582031a9a071a06dc50704d20ffc06d8d4d2405036e283826907fe42b412f81d5038e438c0e980db096312c4641853f18fd12c62a1854118f9071e21081c70927476c0408d6283ab080c0e981d500e2476a223c43d0a0e06bc01b834d05e2111403080eb053636ec134920307fd10f60298037087a1114030911f05e203ac14d8e2e888b0bc427a443d8a0e06bc0298037069a0bc413f83ad1cc2044c73384030802108436644038102175498391da880336348308dd31dc21b22089c9a90225) (ReplayFast.packedGroup 6 0xade3fb91aa852329643eb8a5481a30b7438581ab0c820a4418a886b056e44d4068476d84c6387a3b1c37506e601da36ac6ff0e7d1b3e05d8361144d12a624580d7118a12a22ded1b703e109be1b9826f077d123e38381a7051a4514610438f85ba024c383834310210ace35e87a28413232441a80d283a3200c416417d817a312a055c0bd0d2502966768763192a029449a876d197633743ed877f02f9029665d8cdd0fb60b945798af123fa33441598b6703061cf43a086fd0c5e338c1c78c5124de0bbc0db80a501560744104438f85ca1cf437e8ce30df633bc3a086d50d9e1c8413f87230c7233a43978d930b7a31ec1af826118820e5405e888919a6095424790b30f321bda159ccbb05ca33743ed91fd19a20acc3da8c510562338c18e82e50e7a1d0436786fb0c7233bc674834b1b26327c1c78c7a8f6b32ec17287db23fa3344054926f19c61bf439e476399da337465d87db1fe633b465d8cdd0ec61f6c49a876d02fb2f5c0be826b05591dee3b6877a8f6711a487247b1817a0f723ccc75d193d1dfe19c8bd68efb1c2c146477b84ca0d7c1ca4763866a2f5a3a3c71115d107be0e6863b03dd0476942811d1082220a3a2c3ef1d151ce6333911c8deb1ca415d88d321b904c607781308ddf408403c46eb85ba4a6236bc099012a258a083cedb020e3c1a364c70b03562ae2083c1071ddd1a8639386a087630ec439e46a1839e014a34ed2f30c1d1a4e380885e8d0b02ec91c4681a30a3f2406a40dd81ba00da338c72f03be0b52324c35f03960b847fb462b845608c482a440188023cdc4918f248a1f143c43685148c47050c49b437b83a60dea2d9c5b324e918668f08799095a1e22202c7310e5e1012212c425253d17ae22e879b0bd647842ab8617087219c400d84088c2b341468387d71981056616182bf02b117f604c823e896b030c1c190ac850b0a14546845d096a1a142ac45df807a115c2628b588b7f0bb417a81c28b5310bc00a80628b3b0e8c2c1c7870f2e277a2b1c51b0ee23f4a2b0c71b054d156e041851d0942378c44b889d216e209c86291c689eb0b2415f820a89a3073c348891c89631bf4906413186ce214409888491105118e28d8473226d0f561e2844d07a9110e3a880c4853b00fc598829c887b17c42108582887712741fe443585ea16ba201c73502a90ffe028862308110ff62268a13090d022e045936a87f709ec1b090bb05e50fae17c874a87cb0ddc3af437f8dfe122c488437b86fe0dea179c707066e0a3205bc2f30e2a02dc93443dd934245fc62543b78a5a15ea1d6c71524d50e6638a82f305510db637e873e86b706b438489a10bb623f443440d7817a035a18ac70b0356483c0f7430980b219b423788a88547199423a88a88507104486d42818c0e4ac20a3c18b00e5028e0518299028e0a046c3821d1b110a0614c814705020894693428185060a046994147828e3452150c47f0b4e050c4e241f58836191a0ecc63515810756022897881d730fc53087cd0fae1f6468240a39a7e34bc051807d1a35028e14c86790102028c68a40a78c6e2d0a051d0d51a6d02862bc838301961f0437784e280a70dac05d8a26806f0bc405080eb006e029c2214037806e0bc405080eb014e018414d80a90612028c029834d1b7636c413483ff0cb2081a050c05305e202846a68061014e4522050c03707520c240518053069a039493780a109d636ec2a283fe81fb2d0439f40a183aa014c072926f05e2452401b83ad030e0ea418480a309a20d3406780fd01420ffc5c48b8f06b62e42050c2870b8e09a476b8f3f01423cec50f85f10d9903f69379149075a0ea41a3834d03b20fac13f82691abe3b5c79f810f1dd603f44b38101011a3d04299901f0b16491479d84b115f107661ff8dba83ab014c17880e5229206ec9378037075a0e6c0c383a902ba0c2405184d1068e0d3418e8501221e0754150854503ea03bc18a836d143a10c408082a31dd635540ec874683eb303460881f5181d0db618e8367062a316450e8c63017e1d440628883109204c42ae84030ebe1a74404431586ce0c5462e81f518b50a866d8826905410d6e3ea8eaa854330dc61d8c3d03eb1f542a08f6e83ab07d41ad82a103aa2edc5de83fd17010d6e5bd8b7916e60ff45b441d584fa07d41b381d483eb2e0c40683ea83ab0a840ea8b8f03ea2fba150cbf1172207d624282691cbd07560ea81f5170e0ff45f241d592be0a8460e87d503aa39aa0fac0bf0df60d6c5c484850faa15840fa873886b71c8c174873f1252289c0e48c79129a416a184c0a309a2014c38f8037068e0d3417885551cf602a40d981bb230603ac28083a9030e0e6c96782a306b60edc0e3830886b7346482d804b23b50c262ab843520690a865f78b890c862f320eecf3b04323caa0eac26904be2dfa0e3c3cd079210bc2ab84c8836b06ec0d9871f04fe40d41fd83b7035f1d9c4ef40a385e2014c0c68807014606dc090c2750cb20efc1648204814700dc1a382f104fe156c05380a303ba141c0d781dd05e200dc1a6818d09fa201c2d7855b014e07548e0829b01460d1c02986810d1206d409083090e3e09fc1f282a1077e219c164837520da071c300864b09e22ee421d8bfb076d071e0c683bf06ea0b2443386810b5e16f42ef81c712b20cb635686ca838f0cb43218639186a)) (q (ReplayFast.packedGroup 6 0xf2400e843706e60ddc1ba8a0114621a6c03c86910c5508360b2862f086a08341c58687062a0f3c1e48029002a0f2c5a78b430c4a29143518a29038229540d4825b20610c561c58687014610d43178165088210bc1e78029002a008c21b87ef0c7e0c5439687571502160c76e81c511dd23ce34f862491df10bc1e4801504410c5634380a3106a23bc3e8888111e6289418a869b0d950c5617a8029002a0c540e28ce491e70f3c1e5872f0c52160c16090de91df0f3c1e58b57148a28c2440c3cf07962b1c5228a0c8fdf1a1c0518835079e0f2c59f872f0c4a18a434f858305820b245a583b90fa22b0a1c5c3cb0c5e0f3c0b28435041a0e2c3f786250d460f244408a5504b6417c830841510922baa440c3cb0c5e0f3c21a820d07161fbc312869f106a0f2432188f28fdf18bc1e483cb11dd0e2e10684350c5e059441a83c9003a10dc1c58b4f10da2d4c51287c90faa0bd45ab8b2f10ce062c7e1807322010e2e1e783cb07161892326c3cf07962cfc5228a2087170f3c1e58a450d3e28a451687c9146108363178441085e0f3c1e5838b0c521934160820d0d191d1e2118aee895328b43e68a30871718bc15c872b014610d41e48029002a29fc1c5868714161c3c2c181c1144a1f8c0d38881158d0e2e31782b9086a29fc41a8b530e0e0e2c5ab87cb165e142427d84ef12fe2c0c2548b1a871710d45a9872b014618bc0b2838b158e1fbc3a3859c87170ae453f8707106a0f2400a802705b21f6419b8b2f0a1213ec4bf80b3160609e404b886b1faa44d41c5817d09de2c6a373c72d0eae277a21ac4350dce18bc1d18a0b1092029a49fcacb0c622b0a49bca6b05e70b6417942a59a560a9434d4923888210dc444c77f05ea16bc35640a79112029c57148898c66222247ccad70c662bfa254c2dd095123d631d842315c51b9e21a80a30c5e05941e48029002a0e8c0e086e7144218c4514872b057208342c18a0505f206b45068881866640ca373c62f079218d431c8b430572083453d82f9034e2b0c1339030886b18bc0b28835085e0f2400a801d086e1a1c21a888500c61b9c5168a290f9228c4365910110c31a9c86846e78c5e0f241e584230dcd12a604b84a88dcf18e431d8aea886b218437384d50d0e05941e4801d086e019444083c90d4e396c41a83c9003a10dc47a8b5b16be479c13587cb00e62b2c599818b086923d6317883507920f2c31b88f388462172430c165085e0f2400a88610443018c7a38f3b04423c7a430c62f07920f3c300871f0dce1a1c30388610d4e22a60b283c9002a007421b91b51103434488048618c5e110421b86ad19ca0bd41ac485d95d62bbc3e48af28dcf18bc0b286ca85230a4451d41658d7a217434388610dce217434386bd0d66059441a83c9110a220443788f320f2211c45483cf079a23e45558acf06661f4454388f516c523e61e783cd06820cec3e48a67151e2b4c47ac71f226523ce4798639115121be4378a2c91532d6c19d8aca9103005400e843704e646d486888a910f62202479c3c9079641d4306907a91530f247ab46e790ba1a1c1e586bd079e1acc31283c9003a10dc4548a5111ea23cc86886e691eb20d426a827510d923ce1e483cb144a2214477cb4f0c862312442c3cf079200a400a8884915320d41e783c900520054138827310da22168d787110c01217600a86bd07960f3c3598625110a21748da8b3f07920e8c4548a0b169e18f4462c42315cd22a659f83c90052005451281c103523c7a442c3c9002a46d47ab485d888210bc34686bd110a0594454885c9187108c50848a9879200a400a83cb0382108c0898a0b15c622263188aea910b00548da485d879221747a3487d8052005415c886589aa06f2373d09120a608d47d041d7857a1b9c3a541658d7a20d41e481d71b2e05943598d9882cb0f241e58d910e5a1cac169872f087e10dc013860d169e2d5c3e487d10f522d4c5638d9507520d244c4800502c9075e35e842f0792005400e84370d66219443e827100c643440eb88811ead21b64368b5291030f241e58f4f1e563d6c4408ec683af10bc00a806307960f24442842f002a018c1e483cb03ad21f61e483cb022621f2442cf4f082a3d4243ec441085e028c2c1868d07920f3c30087110e3e0f2c3598625084621f2440cd290cda08d4306846e90fb28445758a6b15ce18e48444865888210bc35e80a30b061a343598029002a21848d7886490f70f241e5811290cb0f2c1e7862510c921be50687d7145121b65a787d7158d21961e483cb0846044c5088aeb15ce18e47404861906a0f241e584d504ea108c089885f95662bac3eb8aee90bb3c7c10d8f2a90930f2c1e48422901b10fc406484786420cbc56748458e5e0b34168872d049e1ab241ac5a91b8920be08684510062156a40cc9a3151e0cc4567467788fe01742968676901f0b0c4074085810a0c7c19b8bbe902b115c25b841b07c5204602f85290209203601380fe900f04ec4b348058bde36fa401c4d5235d0a1607284bb05091fe6233934a8fe711448e6449b801a004426c849b0872101a3f1c7f907d51ed629592448c5718ac7d1450d8e5614323ccc3c5089622a2237c46f14550dee17d837a83d31d5c38787e30f3d059e1738707034e059c0f4477f85ea09d4433470b8bfa058c5204315869a1ff4176827325dd) (q (ReplayFast.packedGroup 6 0x2be2574c83501821fbc5658a710a9e2c1c05b83cf07920f3413f834b154e0c8c5748af1130602546bc8af98f123f62578c71b04fe10bc1e783c9079a0bc482282a90f12452c6b14ae9802a009c57480ae86971c6c3ae834b0f3d2ba6178871b085e0f24553832315bb2b44893914b1e8d2b4621783c9002a2b020eec83501821fbc5658a71016e10bc1e48015079a1e8c0ee8719099223cc560c29b00c623aa0eec0b70f460304220842f0792005421b8e8315721edc031816f03ba2b444754a89802a009c05a8a8895732c1c05b80c1079200a400a80270f3a281c38d8b43150602d404c81c5154b06b47e54a89879210fc2178015004e040c53fc06302dd29c621f842f079200540138a5716661cb43ab80a313be1c6438d8553016a2c1c541853f14db02647f04a61879e0f2485241e9879e0f240f448658052005443281c494af295c59d87d11665295e3ed87d316bd294650e87db1451291650e87d3146128ae0518788943719641e04a1996561f6c5a148fd8f9e2b4a2edcac303460f3c01480150796299c0e1922111fe21a456388fd0c6216ec2ed49c587920f2c841877120fd26c61f784ef162d1f9e1c086a70cf709c47f84321a3f227e2143c01d086e01cc86886a723f107a638886550bf503063f780b7106a268c0f480c113820a1c3ec87d3138e272c38787570f390a1e143899b018227044da8509004e005427d80af073210bc8a582b9016e0f2401489b103fa46ba143c9b5018227040f487ef016e005401382870642255c056867b138e1e8c387879d0eba0d3a33dc287018227040f487ef134602dc41a83cf07920f343b487cd0f4a272c1a98e8322661dc43898fe1012e26aa190c0c10a122702060c1e90fde268c05b88350052005400e8437004e0b943eb87db0fa2271c4da89cb0f461f9c8bb90af0eae281c18e871b00f2265c4c780c113360c840b6c16d22a10c861af815d04ca0e34446841915b107a63f789a3106a10fc1e783c9079a007421b8027143207a44e087db0fa226d44e5872d22ee42bc3ab80a300f2265c07f898f0f12277c534871b133e266c18f89c483d31fbc4d18a19016e20d41e783cd0e560c844da87d31396028c3c481e886431fbc4d18a190e1e1cac1e783c9002a0f34013854f0a1202bc4d589570b6219ec3c489df075a1d744cd8321133d286641a843f085e155c4e385590fae13ec4e04a1781de3bba509c0bb1413025c34041c7887e1c4c0e349fb9aee1e224e2c06d1f3126fe1a690c68fdf16a43f749b981de057c70047ef8fde02dc4dc801d086e09cc8688c44937743442d48c448fdf02dc2d487ef075226e61e489b183ba3a0a4d4c0bb07b9250e2bb894091ef0f24479810782de16c408348f3802a009c05684fd016923ae84a8e8291530f3c1e588f28fdf02dc2d483c918911aae5168aef168e462c543425b84b62922341c6830d562cec3e48b368d571f3c3ea8b628d072d6c5af87cb1665051e00e8437028d175e05d838e82cb1c6426440b782ca09a405b42af879e0f2c3518adc83e703bc80441ed83e60abc0f644a9834e06a453d416582ca0e1e1e48e5a86fb0d6c5b187d3166d0d6e3ec87cd167508861be91b2841b250c5ad87db166d02de0b288350fde22a42548221041a02dc27d865f0bae287205bc0b706b6197c50a40b78e5600a413f858324d217bc32f80b686b7197c39583c9002a009c50285d7143a14244ae80b3012e0d6c1c38fd48baf1f4c8bb8a3086b70f247ec8d770b050c8618f80971fb1083625488a922ee23ac11084a911521fbc10681650cf220d421f842f079e0f2401184370796028c3578add0bae28a45a18b4f16be19842dd87d315d62ccc47b86830b061aac1f78b1f09e213944c18b0706b62a0c76e875d06422a9a47bc3c907961cc46c883ef163d175e17287d116962d5c37e85bb240e175a475c6870951088625488a904421fbc1068835141a197c8bb8acb0cf20f3c1e58ad30f9e1a1c33088ff157e2b0c5598ac70dfa16ec2eb88f711d6464c49589a886db0bac1b649a98dfa1cfc15782eb0c2225a41f784f11575269e1f78aba89531fbc18a84a8934b2d7c3e68b5a8d570f241e5905f070e41d2254c8a904421fbc1068679106a0f3c1e58a0d145a21bc25487d90d56287451286af0cba19548fc9283142228844e7855d0ae61c0c2dd8a190bae0fbc05f88f7220e43724c8c383161125fe41a89430fae1f348fc8b5e92cf20d45678acb0f921f5456991f9157d257e831905104563e7a190c3211cd90b5e86891da84431fbc11082d7062925660c581d302490c5632c83a285af088417a81650792005416b83b9236a028c6b1858285af059400e843706e60dd403c8251885e00544de42218fde05941e783c9005200541e582510442028c3578687144207048b88a05035a40c46c2858307720b243168314844309440b282c5057a0bb42c1842f0792005494a822084a31fbc1068165106a0f3c1e58a2d0d5e256451487c90faa28c450e83770f7e1f0c8fc874d0ec215742b989cf1412286413e80bf12be0b0416b82f705da18b44ae8a05144a461449486a104a228024afc37710ce0ee40ae831d0262264a4acc7ef088210bc32a868c929b1f5455f49438fae1f6459948ef93061f5c4b447ef841a18ae1e48e80886b044c559438b8ece49142ce4315944a) (ReplayFast.packedGroup 6 0x1fbc1e4835914e90c8e060816f002a009c05687ef085e0f244c38a8702ea024c19a8fd91f7e0d4c4a08f9d116a275a0b7c0f1018202dc41a843f085e0f3c1e48015079a009c1e58715057244cc08181070aae193c32e83290b5205bc05784e906462c8c577911116a50ca6060843f085e155c07880b7106a0f241e5850309ee0c8c5918b0b15de2cdc5a983ef0a7e41fa191c7d9138a2c4c56f83ef165d07ce8a58398820f03c4060842f002a009c28484fb015e0e648a58ac081e303043f780b7106a10fc1e4802701e2041c08181f3099a0ca4553827d06ba0c8c1c4820d16b63a0c45485a90ee221b43938ac101220a1c0bc811d01de27d41c191f90aee3ddc0ad86a711de02e414882e3039e09943024389899a03040838329154e0c8c0f98027087e040c41a83c914e20eac85789f501de35ec37383c30e360fc2194c4cd03e618ac194838904fe1ce638d86e68c57133441a87d703e6009c060843f020e040c07887ef016e083445485a910da18ac3188b4714c223da315c0f10c5513360f98027018210fc083810301e21fbc05b8835079e0f241e58acb151e1c8c13e8739159e206474188a90df61dac3b887d510da2afc5a089dd12ce0e0c05085770d1e1a9c55d87c105221b840e785fb158624fc2dd891d2102423448084cd12211ce63f78acb03e603c405186e70e2e1c6c5618a630c7e18c44404329802a009c50b8b0083e7009c060843f020e040c3f78835079207cc5658ad30f922b3c2d48739065223f40b743298fde07cc39c8a67159620d456987c9159e0aa400a80270a9e02d41944739906a1fbc0f985a915962b4c3e48acf142e2b720f9c8350fde0aa401380c1087e041c08180f1016e0f2400e81dd0e721f4455780a3129a254c0f989fd0b4616c436686c313ce054a4a9c3cf07920f343c491ff0e5e365c5a5863116ad25364a688fd0711253601380c1087e041c08183c90b52285c0b74739906a07743f782a9004e030421f8107020602dc21783c9002a2a9c19180a307560f0c1f885db95a229fa1f8c3c9079a2a2438c88f309910f0e06083cf079200541e6802715d2153c3c48a83016a2c1c04c8d788757030405b83c9002a009c3d18ae90a9e2a0c05a8b0701323f62083c0c10fde02dc41a83c9002a009c08382a9075607743ae834b23f602d41c48b071506026419a8ab913f63f621d5c8350fde041c15480c1016e0f2400a802715962b4c3e48acf0eba0d2c8fd8a67016a2adc380832901321e8c503831d0bb62a9456142a994ae2992083c7ef106a0f3c1e691331282041c154820d1596253456742a9818202dc21f842f07920054013834b0e3202d42a9806302de3e741d54107934a0882078c7ef106a041c58a8acb159e1f243ea8ad3157e269411080c10fde2c5441a8107159e2b2c3ea8abf0f922b4c4d280b707923a0c3b8876b0ee6254c21f842f07962a3c5a089dd12ce028434f86b70d4e2aec5638a3b12be156415483c907860f2c80490751cde412c07883ef07e2113c39c495f8792007421b90d112bd0aa606087ef020e0d4c58a8acf106a2b2c3e48ad3016e0f2474187730ed61dc43ea8abf134a2d044ee83830aee1f0437089670d3e2b1c1e580a1157613e4154885f07de2712154c42f097616c4560815522960aa25a0ca8f087e10bc1e480ef018a403444185591082047c0af8b1b89fa25a258ac42f002a018c58a42a985860aa258ac0c1106a041c10681dd134a23dc0608835020e08340ee89a50fde2b0414f8355018220d4083820d03ba269400e8437162a47e435b86a705ad2c561e48b150fae2a9c0f989f4962b0f2455581f313f10a7e1e783cd14d20a7c89949a5887e009c081894301fd07764d287d70fa22d8a083c62f018202dc41a843f0792009c0ee8a6304fe1c6c1a581030dce285c58a8a570b52041a58ac42f002a018c56ec7ef106a09fc38d86e715a61f3c55f8027018210fc05b834b02062b061e48106942f02dc1a580c10fde20d450b8ad10f45285e13f871b0dce009c21f8103085e0f2400a8add15a62a3c3e78abf0a9e02bc5608abf085e43641e48b15142e3c1c0848eee942f0f240c48a1713b92c561e48f4695bb09fc38d86e7004e10bc1e480150fa2295c557854f064602bc1788adc94c700540138a63160302d425d88fc95f31cb43ab80a313bd23f600a8027016a1c643f780b7106a1e74479875714ae23f455f4a6381821fbc05b83c9079a0e2453382df0e020ca43d1831d230a24ac8bd85fd02ca2ada194c8350fde0304051842f079200541948ad30f9e2afc2a78ab70132298a194c7570e5a10fc21783cf07920f34013878913be1c6455b8553013242bc7ec80ff065229a45474389906a0f3c1e483cd0fa20e2438c84c90a9e295c39687570146283a1c4c0c1085e0f2400a838915f22bc4580806307552c06060843f004e275c0818f9d12812be61e4842f002a298e0318eda93af0f24217801514fd0e260608835087e10bc1e4855315f2275c7ec8389066a0c8c7df8a8b14c6169c4a049d7887e0f240138af1215e03fc53489d703e6298c04c8a9683e70c8c0f949d793ae02644f24af9879e0f344fd8af10e5a28aa578cb0f01322a2a4fdc3cf07920f346bc89fa83bb03043f78835079e0f2400a83cd004e2b2c53881dd0a9e2c1c5748a83016a0cd404c8d791aee)))) (q (q (ReplayFast.packedGroup 6 0xae445481c314ee076459741f386be20d43ec80b7079e0f2c26a894b0cbe204c47f8b2b14ee1c4c597827b05b22bec39381cf07a62b7c28581f312ed05a60548153016e0f3c1e5850503ae0e8c27d81691296197c47f8509045e19f48498a3f13c22b9c535896d0e4e073c16c81ad01760fea117caff149a27bc59f8a7b12f60d7c39381cf04f60b640f9d17d017642ea0b4c0a902a613ec0eb8505016e05a4317864f03e62bfc52689ef15c6288459f84ef04ba0b840e58b17017e122c1f784d30b7a23420f9c7030cfa07cc1e9822e83e7284451f81f315cd08be5218a15160607ce12e82e1039606a42dd884c82d302a40a981d70a0a02dc1e58509057213ec0b4915f06762bcc5088a3f14d622a4170848f0c6a2b9a0b4caff13de25ec5108a7b02d202ec0d383dc83af135432a8884838f27bc1e989e482eb0f3c1e58ae711fe28420b1cdd50822375a0a9c8350fae2702099c07304a50476083869f0d4e21b40e78290820f072441a83cf079618b443681cf039a0a4443783810cf503061438152815320d43ec87d7070a0054013833d0182024408381d7041a07744d280a9015a260c057829f05c605d4553827d06ba04744fa838312fe13942bb8ce10d4e2c7c4368ad5052202f40e7916e823b02ec221887f1fa20352054c8350fb2041c0eb820d03ba26941c28091067a1f5c0b789f502c604741b080a909d62a0c0e38b1f04f60b6494c8aa70e5202fc431917b0ec225045138843111635f42ae8133071a08bc148411d82c6024419e8015004e02d4583829f0a862a9c1ae80ef0239075e0eb85030a12142c0f48ade83af024441a83cf002a0f340138fb9015e13ec27f84e906fa25dc2878b132266193c1718175143a1ca405e8a9d165e073406a827d06ba45b2083c015004e041c0eb82b92539075e0838091067a20d43eb8385079e0f3410681dd115221b439384c109fa13948998983163e2a9c1718175017a09f41ae80d5105609545138443039e27d414886a712fd071e048833d002a009c54180ad05b24a644318255088627d40b7c38303123f9208dc38314f1041e41a87d7070a10fc2178015004e156405a80af057208340ee8b071152150c436842f002a0f2c28384f110be2c7c1f780631ebd030641a87d7087e10bc08380c1038e20d410687d7023605bc2728a8309fa2c7c4c18175017a0e3a0e3c559160e150c0f940c1820e075c31781c70756030419e88350c9e197c32a81f30ee21dbc2a18a6f1606285457f82d9253216ec0d5932910d107ce217801500c63b7a0f4c0b715f619541e98b2a83af041c0e380c1016e0f2c0eb850503d245cc6fc41d783ae071c1d580c1067a20d43ec83850dd23f747f683530e5602dc41a83cf079a0df489987111656173c2ce8fee83d30cf441a87d915be29ac56b850905b24a64277896d10d62b6c0ba913502f9071e1d5842f03e60eb4395827f057218bc1cc88351dbe1dc477188050b39041e2178107038e0eac06081f303d21ba46dd41e9885e07cc1e483cb0a1214140f4809521f22b5a0f4c3c9079643e44b641c7906a1f5c1c280b7041a046c0b78b07012a23bc0e3871f16860f4c283885e838f07741c283cf079a44cc1aa904482df0f241e687210991046e41a820d070a10fc21783c9002a0f2c2ac85b109fa13e44c1885f02ea018c3fa4107906a1f6408380c101e2142453b809915f5041e3eb8385041a2a0c049809911de13f458340f18dae29bc0498970818313ec0e340b7906a0f2405b87ef018203c40b7810706460ca41d5834b1d06046c5b187711fc213ec578411b816e03c441a832906b607a406083230756041c3e68a87168e0b6419a8389130e05d4049880110d621044eb80ed02350e26078883502de0ca43f7850906950d6e06080f106520c8c1d581070fde02dc41a83c9159e299c74187711fc2024c04c89690a062ada1a5c37d15a62b3c3e58abe86530ca4078872b079e0f3451580f10e1e0c8c06080b7087e10bc1e48015004e1e7c3ae810300c63b6c7a3810d1ddd0ca6078870f0646030405b8441085e0f2400a84370f461e743db8a7e8647041c0788015004e0f0a083c0c1016e10fc21783c9002a009c083834b02060c8c2ed87a28647041c078871504fe1cac21f842f079e00541e680270f120eb43d780af0a12154a083c0f102de20d421f842f06460ca41ad8389020d0ca641a816f064603c415c864f0cba0f241e58b6315de2d4c3e98b3709de44445914107816e0f2441a816f06463a0c220843f01e21cac13f871513be1d9c060833d06b629d41888106864703c4395827f0e2a277c0b787ef016e20d4220843f085e0f2421b8ad3159e1f2c55f810709f63a0c3db85590ee629d20b7c0f101821fbc05b8835087e10bc1e783c9079a009c1e5832302de2b3c1948715057244cc0818a8f020e2afc2ab8541138a4034077865d0c9e27745598ac70142269a194c0f1002a009c19483c3a53a02d2194c7ef064605bc5338acf01e2030405b8835079e0f241e683ab0f4a0d4c8998713156e150c536432381e21c3c57c416f81e202dc21f842f07920c8c28185590652030400a816f004e03c41918503016a10bc21f855907922a1c58580991fc214fc59b89a513ad0c8e19180f1075602dc1e4832986523a0a1d5c43f085e155c1c4c4fb0ab10ca6060833d02de) (ReplayFast.packedGroup 6 0x74c19641eb858200a400e81e304e616bc0f4c14704a107460b18b5b150e1c0405b83cf07920f2c47f82af03a228b452c864b0396098c8d1874683a30f3c1e588ff145a2a1c0148015168e070c1e9863f03562bbc3288e3c830721740b18b5b0e02168449891b705be069c0f741718132271a0b1c7a7106a10fc2178015086e009c0b181710a16141432e84ff130e13cc59b82b916161544591857b150e02cc2af80bd012e0b7447d8feb11aa165c9ae417183ae058c5a387a7016e10fc21b83cb15de0f4c0f48b0b03d6193c2748b3716a62c8c2bd855f07de3a320b1c1d70146058c3d388350f9605c459584fb04ba14240eb8a7b0a0a2b8c27d8aff002a009c1e5897b0166025c0c1864f167e26c46f8418389f62bfc4bd809715c60f241e5917482e31d3c41a87cb0e4a02dc21f842f002a009c38181710a16141432e84ff12ee13cc15c8afb0aa22c4c53b80b30916025c0c18fed0dd226d20b8c8350f96058c3d38725087e10dc1e5817103ba07ac57d85030e2613a44bb83eb03a22c4c2bd864f143a02f459782e707de07348f68d391d1a241c3d6887883d7028c0b187a709f6097428484fb14de06b427d84ef15ee005401380b303ae0f3c1e581eb142a197c47f8b030c660fbc7f180f1135507ae5378029002a0f2c0f281c31c6a462c1f7864f1605077656f84fb15ad05c63a788350f96028c0b182f90f4e1c9405b849d07a62b7c0ee862f0c9e197c5738a1104ba29ac0b884ef15b505c60d582db039a20d43e580b707a62b7c381874f09160834147885502e20a340f5896d063a09644ca425d8e56110421f8015004e142438a89df0ece0d1c05783ac841b16ec39289070dba134413d827d147e29ac5498273068e4bba0eec0b707a6127438181d701461cac41a83c9002a009c28482b909de25b453580b315b609ec04b848b030605c446486dd2422172c3ba8a5b0b3a3f7a0b8c2dd051e05c20c1c27b0ba617248ef89a082c71e9c05480b7106a0d2c27d8ab702a7075c2828ac307a62aca054c0b7106a0e1405487a70f9a0d2c0ee850509f6075c5778b0b07a62d1a054c385106a02a45b1815316b6058c5a381830c5e18c4454886c830702a45b1883502a60e145ad82e502c62d1c37e820d0306464c494873e841b02a45b1883502a608341c28b5b05ca058c5a3825d10be13b459186fd0e4647e484789f915560d8413e80bf120a20d41e783cb03920764316886f10da19840e786cb04e20a4212ecb5b016e20d431e83d31616484c49489352326441c0c191f913f2423c555825d09ca2c8a12ec723017e48e40dbc835079e0f2c0e4862d10da073c1f7829121ba157494141838d1e1a9c34f829110da073c48e416382c620d41c2815301522d8c117886d041a2d6c1728183036e21bc0ec885f07021a9c6be87c323f21d842ae857313f22aac591836104fa0fbc05f86f482c720d41c2815301522d8c117886d041a2d6c1728183036e21bc0ec885f0c86007421b829104c207c412e868f23f227e403c816284bb215449a884b2326183c368873e82c702dc1e5806d02c508be32588a883b307340e5886d055e0a420dbc835079e0f2c47f886d036e073c3f38290836f2d6c41a885f079e0f2c47f886d0c6e076411781b7161508be31b86ff0e7e24a48c9910709e22c8c1f78613124e1a3c19041ff87de2c8a0eccb5b106a217c1e783cb11fe21b431b8723130e06dc58586d5126a144c1e58573014225044fc8685155506de32c83cf07920f3438e91330c022aac0d181b7108e0c1c543418387920f2c32b842282a7075c0548b47016e054c59b850515de0f4c27d8b0a82a702a45b1816916a62d1c05b83cf079a076432f865d145a2bbc1e98b0b0a061c4c4c391330306054c55541d981522d8c0b48b530e4e0ae4543827b05b207a457784ff1616076441684f30a161b8459189870fd602f40c18a5918960d7c0e7916c83b32a1c5a38029002a28b40e181d883d30ae45a380b70052005420783d316161c4c41681c30d5505a632788a882a70734393835d04fa140c4c382e309d22c8c05e916d046502a641a87d9015226d40b480a902a602dc27d81d70a0a0abc0f984ef07021a9c6be91f90f861b843a687610aba142441681e9038e0d841178a15160625c457b81ff152d08be1e98a21167e25ec58b8aa103ff0b840e680bd07de09f437a41e994222b5c571896d15b62a4c57382e1039a1c1405e8729091609f41ae81fe82d302a40a980b702d207a427d822f04ba141414fc1d703e5097605b84ef128647e408d874d0a1214140eb868f04ba284456b8ae315b62a4c34f8705091609f44a48ae684bb1a7c14f83d3149a288459f897b162e2a8413087270c76097214fca43142a2c0c4b888f915ee2a5c130872704bb02f412e422f816e135428281f302361b8441641f395e62d2c1e98b0e83d320d43ec80b7079e0f2c1be8a4901420d7c589872903d213544a5865f102623fc5958a770e262cbc13d82d915f6073c1e98adf0a1625dc05e922a83d320d41be8a1d045e0b840e582610c5e193c32a865d165e2cac56f83ef221618420b4c0a902a620d43ec816906fa29244f581f3143a07a4117c22f03ae2caa0f4c261106a0df41e783cd0c5e193c32e8b2f15be1c9c0f485030e2625dc89980bb153a097613e8648845f171c50e8029002a)) (q (ReplayFast.packedGroup 6 0x269411080ee815720d409887d500a602a40558ad3157e047c0b1c5ab1281047e41a81310faa02a40558abf00a62b4c391815d07962a3c13e811f12ce02840c486a70d3e2aec4b4829110da02f41758365039e0ad208fc0ab02620574077411d85d60362077c0a913ba2a3c3a888350faa2afc4d18819018a03bc43f88831082047c2a18ab716360d9c13e805301522b4c41a811d23ed02ae41a81310faa02ac0f489b4815720d409887d5087e009c0b881b503d21a0c53b8343015603fc0b141b586e20bb41a383b882e310bc00a8063106a04c43ea8171034e2a72055c2df02ba0f2c0c380a112ee02ac58941a7828e476a0b8c027087e040c41a8053036a10bc00a8063034e1a0c52f818b028e196c4fe8171146106d6217801500c6069c41a81310faa074413481eb036a03bc6d441eb94921f9c50e41d1885e0054031883502621f5421f83cb1dd603bc0da8557149227ac79f86a7030e028437492fb04a6188c28a41b58316051c81b89d282e303bc1348e068263014c0548acb16be0ddc09882ed02e20ee42d48347154e00740d38a550d4e0dbc94141a784be3c9a0b8c0a915960ea40298b5f0b5227041398a552002304c55341678396059a098ca8302620d0c4e0413181522b2c54181a7026205c44c186eb012627020b8cb3301522b2c0298b5f087e10bc00a8027030e27d407f89c10aae018c2a08163154e03bc77a416386ee46ca098c0a91596014c5af8377087e009c43182550262260c0c389f501fe270422191b3154d04c60298b5f079604c405d80bd13ea028458f413190d644d454182dd2349014e05488350f4e058c34181710f922b2c0988a8300a6069e0ae818b031a27d44c185d71381014e41a87c91506069c0da8052834f1c1c12c827304ea2954514834103960b6c0d391ad051906d61b88a83085e00a400a8027077e0bd417b8063138228a40de8983015a069c0498ed280a720d43e48a830e9e1c9421f83cf003a10dc01383cb154e0da40da89c10206014c51482f511fe248c2d783bf169e29541ba869113ea01e40779003200e08ac7c44053901e0cac383827b05b607ac52a81cb00a60efc1ba89f5018a03bc43f8e010832202c0af85fd017e260c58384eb163d014e13d82bf05ee260c049929910c6014c0e88a2683d70b6c195827b06e60abc2d78b4f05ee07344c180932532218c12a8a27018a074605e89f5163e15d40aa41b5950600a400a827304ea06f42d48a551452069c1088f188263058c054883502e21f2456587a70d060bb409885af030620d43e48aa714aa10bc00a80630422007421b90d117a5060e1768371068e0eea098c8350f9210fc013815d031606344fa80ff1306270405d8131154e0dc41a38c4282631d3c19880c501de04c4441856710822c7c08f854309ca2c1a0b8c83502c61e9c34180a9087e10bc00a8027159e2d6c0b88183161606d4283898705d607440ae818b00c627e407f8559138e02bc05d80950c12035418e834710562aac12a8755018907460548acf02e20bb40e4c5af003a10dc4dd41b583062c2c0548acf02e20bb441a81630f4e028c34180b7079e0f24011801d004e21741e98b470e3e06bc0e4818d006e0aac1dd82d3046e0d1c0da41c9938e1c7c58582ed002a008c00e8027130e02bc04a884f22920d1c68f81b48307058c5ad80a9159e20d43d38683030613e442e81c904ea16a451686431b7d07263d380a301522b3c0b88721035e0bb4220843f085e00541dc834700c61d9c68c89de835f110421f82cd06e206ba0c1c8350f4e058c34184f9106a1e9c0b1868302e213f439080a9159e0bb45ad80a3088210fc1e783cb03062d4c39788ff055e192c4ef8a2d14b22d1c3b381cb06e20d1c25882590771060e30388350f4e058c42e8b5b0d06110421b83cb130e0bac0c18a2d0392296435686911d2613940ff41c981522b3c217801504e6018c2a241838c5e02a4567817105da058c5ad88350f4e1a0c00e82750cb22d1c90989292326134452c837312b209ba0b8c16316b602a456788350f4e1a0c1e783cb150e0b7c38081d105ea09d447f8b5302e218bc32c8661168e217490989291256464c8bd84d114b20dcc69582ab063a261c11f8093138d05c60b18b5b106a1e9c1e783cb03a223fc5a9868302e22c2c27c885d0c6e02a4567827505ea2a1c38082df04f6060c0e4820a83a305c4585816316b62a1c38082df106a1e9c34183cb145a074427c885d0c86139439f8b23126245ac8db8b53055e322452c41d1945a05c45858163150e20d43d3868303a213e45168b470c5e2d6c16f885d0cc6484c157893114b246dc64441d18c5e05c4585816316b62a1c38082df04f620d43d386830c96195c5a9885d039a060e39284fd09ca1cfc4c38b23125202f41f79193144e1eac309417182c62a1c41a87a70d0607445a9817103d628b41028657030508165168b5b05be1c04317873f125645ec5a386630356141c4d0898683d720d40b187a7016e19643308b4707a621720b8c1d1150e02a4567883502c61e9c341817103d608120b8c1d116a62a1c0b18b5b145a18e40d38a8705be1c0439f892b22f605c48ee420581522b3c41a81630f4e028c3418441087e0f3417a8275040a068c10686cd077e0ef41668371071508360ae818b031a27e44d4898683d7110421b81eb04ea) (q (ReplayFast.packedGroup 6 0x28405583bf05da2a2c1de831d01822d7c17589cb02e61a4a098c081029649942db4121814202ac02980b7002a009c07689fd06ea047440783bf02a2055404082ed236a272c05685a30255047600e8437023709cc4dd4107803a10dc17b924681df030405080ab00a602dc41a83cf0796028c07782f504ea1dfc47f826f077e2d7c42e8b5714be0dd41b881af0e461bec31b81cf13fa2abc08d81f30e422a2c16f8b25020d046e13a82f5024219642fa86cc81df02ac06880ee81fb07348d140ef81de030405080ab00a620d45af885d14621bec174864301fa2a2c08d8a5f04e616bc1de82f7063a262c39f892b22f61bac04989ca8237014c41a80c110ba2d7c37d8a310396098c8d140fd80a603045af86fb0146028405582ed0e3e16bc0d78a5f077e072c08d40ef8146030405080ab00a602dc41a80ed16be07cc5a5885d14621bec07785af14be072c07e8a8b0e4206bc1df811b84b2468a07ec1ab01fa041e27e898a81fb18f4623836c81df2d2c5af863d146200a400a82f705da16fc4c58a8b06da462c0d589310cc646dc1578c3314bd03b605580d18b520a1c62240c5895228840d68a048183028417c80ab0391028602980a9016e0f3c1e68ad30182299c05081d702d2047c5618ac712d20b7406283d30c662adc3899133105a2a3c506832b039a1b22062c0a90142031455f811f12d2030421f842f156613fc2a8818101a1031605080a9017f13ec55b8153016d028605480c114ce1c1c13d805315a620d41e683cb15961f5416f8abf017e2504547832b018a2aec05084e309e2277427282cb12d22adc3e18ce104f21a9c43688630d420a42062c835015202ac0298ad30182299c3838acb05be1f5455f80bf12822a3c19580c510be1d44077810712ce05bc353869f01da0a4443683650c6e03f4428410781de02a456588350156014c56980c114ce1c1c16f87d5157e02fc4a08a8f0656031442f80b713ba13f455b83d3158608bc43683ef0c6e249c481873e81df20d405480ab00a62b4c0608a670e0e2b2c16f87d5157e02fc4a08a8f0656031442f80b712d203bc55b85b714ce0f2c25d89a306a6024c7ed84111cdd03be265849d0a25031627685b7157614dc28384f912d22adc04b82792422231c43540bf815220d456587d5157e030453382df0e0e09ec0298ad30aba15cc2bb8abb13ba02fc0778a8f0ea20cac0628969020e217c08e88fb023504760548acb05be23348bd8279023713e455b410781522b2c13d82df01de2a3c05f8723106a041c46a88d3247224cc0ec91850c5e18dc440410781522b2c05f872300a62b4c05b90dd07de104c5638b250d3e06da077c0bf01522b2c391883500a62b4c1e783cd0ec244cc8478d7d0d1e1a7c148886d06d6073c43982bb2072234c8c788fb15861c7455b40c58152014c569883515961f5455f8573157615dc4ee80bf0aba030453382df0e4609ec27e8ab711f6258446688d50c5e0dfc91c88a90c1621b2060c05301522b4c3968835079e0f3413f810715961f5455f89a30236277c899874d151e206408e8abb018215742bb89dd01de031405f815f10fe25a446784fd11f62ada060c0a900a62b4c0558107159620d43ea8abf134a04c406089dc82630f341e7805301522b4c08d9133020e2b2c4d1812302c203ba08ec3cd079e014c0548ad3023644cc0838acb106a1f5455f89a30796028427889dd01de057c4b4411b815202ac0838acb0df620d43ea8abf1346014c56980b7087e10bc37087210e3e046c55b8559158627742a183d310be13b42db8abb0aba141c05f900b012a25a2083c0a90572197455980a9134602ac05b843f085e075c08f8ac312d20f4c55b84fb157e155c2a081771c4502ae02980a9087e10bc1e5815d0156041c569811d157e05a4563811f1346064c2ab85410142034455d82b90cba1d14559411f83ae2b0c05b8503156e0f4c2858ab281a3299c0eb8ac3016e0054013896901a22adc059853d07a6025c559865d09e63fb455d85d30f6103460eb8ac307920f3438984ff099220b4559809101a2283208ec107015202ac27d8ab70e0a13bc55d815d1346150c28489a3156e122c4b480950412129a083c0ab00a610fc217810709f6156408e83a903d104760138015031a02bc2178063087e062c07f8609075a272c4cd89ab12ae29a404b81e7133d041e0558053087e0f3421b83cb020e0b2c163837706ea0dc40d7839b16762abc4fe85810e2a138c5458b2706563c3a083c10701560be41dc80ab020e075c1d185a9023a00a400a835712960704200411d8b5206d44328400820f0ea40558053005200540eb8275074607042d481072002272c1a28f1c820f047c78e40ab906a04c43ea80ab020e04741d4839f087e009c2d480ff188636cc08fc345065e267a08ec3a9031626d42d48c68820f02ac41a81310faa1c8c02980a9079e0f2400e8ad3157e047c4b482eb02c62a3c13e810712ce0e0c2bb811b0d1e1a9c34f86b70d66279c4d2815b0dc20a4443685fb01720d940e78ac310e640e48c74107815204c441a87d5157e047c4b48163151e09f4175805315a602ac12c872302ba277405d836702e2041c1b380bb04fa0bac39182bb226a04720b8c68f0d4e1a7c148886d00da08f20b1c0530152058c569411f906a04c43ea80a9157e014c569815d0312) (ReplayFast.packedGroup 6 0xf3418e8349020606f40a381510a120634061812b014635643c440c38176014c0a3815105ee00a40f28015037a007421b80271336267c4e085af04f60b6c1348723244243444cb831310c6030c1b28211144e216c4c78239025240520a8c1e5005200540de849d004e02d40a8899b22d2255a0a8c1e5005200540de80f11bcd051e0f28029002a06f41e783c9018a1c5c092c6870c05048636d87ff002a009c4df818d015d02ee02980bb0b3609d41e783cb11fe028c10287c7093a00740c586e702420a94491869b0736074c32d81252256051c0f181870a21048602982050176062c13a82f50f8e1274014801504120544090834d05a2071410142098cb21a1c3624121840a02ec0c5849d00a605441a6812082a309d417a87c70052005401383b902a20b2c0e28037015e213a0c5c0530052005436f87170e3604840e2815184ea1f1c17a85e2824309d40518053005200542d48583038a100205dc053079e0f3405d8a310e5a1d5c09080a30d3e054437b8a2523261c5c387871b125228845148a050c6246120a8c68f0eae1cb41e783cd014645dc34f86f71402289438b870f039e28848c78a28817706dc10287c700a6054450e82071452127400a80270c5e08240ae818d0316257405789cf13260bac04a80bb0db61a0450242098b52082462240c386ea030c63642098b52028c05b8053003a10dc8688273077a091c2c18080840f02dc0eb8505040e28820a8c7c7016e1f3c51481d702a2288432e820787a62842102c0530ffa20d20ffcd4b1abd07a65a18639167d024e1e483cb084610d2029c42f002a018c04980530792036c6da41338baa38a2049c1e90266024c35d8269036d024e099809304d228b20f4c1e900a6110421783c9079607c40ff809315de108c32b868c83ff07a402981f1079e0f241e586bb0d62108c3128ae71cca39743068e6883e30f241e5913e83d3014c217801503d202044de41eb92e205fc55b41e980a60e1a0f3ce9d03b701f46ef41d99c523a9c7578e83189a37ea099c1db02662bbc1e581d90792044a0e8c2c303a1078e1e683cb0196138a0e8c2cf0415062617582e3159504ce0ec83cb0792108c0c487a703b2014c09982c503a104ce05181d90312078c0f28053003a10dc43d81751566079c34786910d8e28fc33c81d303d20dec09941e98f4e25b40e8890d02fe0b8c1778aeb14d61bec19b848883cf06240f1805303b221ec55983630f4e024c3e39181128e45ec10381d103460bbc49b41e380a607640c487a705ea0742053c0a70c9a2b9c31e8b4e83a30f3c1e588ff0882007421b82070416074c86886ad23b60194363418983a20764029801d086e43440e981db03120f241e5811315e5076e0ec88488303076c0bf8181157d076e4b4818512ed0766029831504a2007421b90d10e6a3fc435a8081016d07460298250815346741ca405380a609d405486c100a609d405486bf0f8e00542178063086e007413890d104b20f241e581d10346108c0898c4515662bbc0ae833b055a2234447841910b20bcc5358a6115c619f411341d180a609d405486bf002a10bc03183c9143606be1e483cb0846044c5718d2311d502a60548093159d014e02980930d8206ba0e4c17f017a454a06cc0bd02fe03620d7c1af036f0f241e58113118506be02980930d7e0f240d781a3078206d61e483cb0226108c0d48ae2835f06bc02980930d7e06d45309294836b06d40d7c05301260f3c1e483cb1c7a028435c86bf0c4a0f0447a8b3e814318d432083cf07920f2c35c86251189014e1e783cb145a06bc5a381b700a6072471e863516a6189435c80a0839306bc5a381a91459014e0d78b47145a06a40298b5b0cba06dc1e483cb15de442471a41b7835e06d60148015038106be0298b5b079e0f2438881af036a17ec35f887c836b014c32a8b5a835f014c5ad8711079e0f2411b405380a606bc1e48029002a1afc3608a61037a0f02029c0a9159e09cc0548acf00a62d8c1bb872d035e28b4174872304b20f3c1e48029003a296405081cb211e1efc55586e104fa0d9411b822f03464a540f18b5320b618e405c896526f506be5168259168e06bc52c81cb096106be51681af039a0abc5a941af968e28b431f81af0f8e0ac449891b705d209640f841af815209cc56741898702435a0c1c7f1050d05de17d84b482e71bfc908417188aa158a0b7c70d0bf905a61e3830882cf118434641638e421eba0b0c33b1359057e31e836c82b31bfc2d0415583b6170a0a9c5a326c5054638787e2826311e41ff412186ee4c8a049c7690125026e02b809a823b114467d411b8a36092a083c451238503be22a854c81db105c1f9400382ba000a068c455149d03061e388aa8157039498a40a181260f241e586b702261d1a049c8350156028406080930d061cb405180d105ee219c2d481071889034605080ab003a10dc08d80a101560ef418e88350182024c341886705da0b043bf837721ae03443ea8983145229540c0876c81a3287453b89771492096c0b3409381de141c05080ab00a600a400a802701a203b44c5811d02420dc40c183bf1516272c05682f50126057c51881bd0515048602980ab01a203b44c58123101a272c4dc8aae81a302ac068812101de02840558053016e262c4fe811d06ea0ef41df813102b215d459380bd00a6))))) (q (q (q (ReplayFast.packedGroup 6 0x34d421f843713021cac39885370186048419a80f11ad104864e0899b139626bc17287010abe0ec2078ca8b0abe29ca061ca77066a26d2056c179030a26d2054d1e5006e060405080530f0210bc1e7801500c606640518d57141d029e02980a10f021e2c3c983cf079a09fc37b82c50ac2029c25d91e4814f10fc21786d2814310bc00a8063015a014c1e783cb014e02a438b870f018620d435c86c10141030e0f2803700a60aa48bb82768153029c05480a3015a00dc02986e7018620d415480f10cba04943e98120824b0f241e590f915e5048602980a3006e02b405380c3106a02a437382a901e219741e483cb21f22aca078c037106a0f241e580930846044c3e98af28187014c1e783c907961ae435f86c10fee17ec050c625018602840f440c38d8207940148015038206d471e40a7814602b401b805301861b9c0538a0d148a03c2053c0a300a61b9c01b83cf07920f2c138859b11fe0aa441a86bf0d8217ec34d83c90796108c08980a715e605d451f86911ef1030e056803700a60f3c014801507961c5c387871b01862b2c5618a0d14ce23fc0e28ac7035a24fc1838e3d063a1b0415940c380a61c6c38786f9015202b40c280c3150628143ed82e50e7a09c449a877b1469030e029870f015a030c52880f1906a1b040db40c385b202a40c280530e361c3c38b80ad04b209c406188350fb628640788a5515b20d7c52040c3805202b402987170e3600540e286bf0d8206ba054c037157e02a40bc89b4815300dc55f80ad00a6049453b80a90df21c5c3878b2b0242030c50e412184e229241af812081872ccc31f9198815300dc55f82d90146096402983cf079a1b9c59d836301861bdc3ae8a9d063e0e344468419025202a441a82a90b36075c50e8b2b03561df2094c68715b22caa092c0a3015a00dc029871b0dce049435f86bd106a0ae415441258146014c38d86e7006e2afc0568029002a02a441a82a9056e166c5958a1d038206a46d640a981461b9c59d836304b20f3c1e483cb0f8e1ae436087f70bf618945998b2b01522cba061cabf04b20f3c1e4872f0e5603145978b33106a0b9435f86c1072a17ec4468b2b2336030a090c2d904b20f3c1e48333071a223420c8ad9051a2cac0d18717046d03c61998a8281530b9405480c281bb0f3c1e4812481771ccc07840ad806e02b40cc81811b5502b601b8053002a009c056831d01761c643c6870f0e3620d415480b501ba04844d18ab714ce14fc04c8df48243005401380b50fb645dc58389c11506295429f809904ca3f5a06ec0370552014c55f89b515f62ccc53b817905ca05bc8bd917711162924132895a817702b401b805301762afc4da817901ba20d405b80c51a2a160c06d40dd806e2afc18e8053079e0f241e687c70f22028c4ba86e70e5e1cac59d8b2f16660d8c1728391111a466c0618b2b0bf618bc3a040c38dfa18c439d40bb815a014c1e783cd018602ec01b8053106a037401b811e8187014c0618835016e1f4c07885030a163454373829e81e300dc02980dd95f20aa2062c72b0e5a0aa2061c0ad00a60f3c1e680bb8f22028c4ba83c9092502b6056802700a610fc8a140ad806e02b425589a3136a06146d540ad990a02b2057cabb0abe2b4a056c053006e065418b89a3133e09ac01b89a300a6396418f80e501d215844cd4037806e007421b8735025100de061842f002a018c02980af006e02ec1df82bd018900de057812100a60d34061842f002a018c01b83c9079a009c05680dd0e3213243cd840100a600dc217801500c6030c1a6802901ba1c641e48027015a0f34264879b079e07140de86590bf503760138015015a26ac0788ed51aa23b5c6a782190b063b8a057c0c3085e00540318053015e1ffc0d383bc815f030c02980af018600dc029812b15f6051c58780dd07660be441a87cf160d051e0958c61006e26ac0618053003a1fa48b383b9147244ac09d8147131904ae094805302a20f241e6812a82a3014c06180dd028f00540138a9482571c6426480530e32030c217801500c611041e78023086e345409580b7077202041628a808257345421f83cf07920f343c08cc309261bda094c0c304a10486061842f002a018c00e8437088d03763fe83b8818b0d3416282f50b064a5420040c380a61ff4217801500c6014c05180dd0e321b9c1399309018603144e58a5f02422aba062c0c304ea014c41a842f002a018c01487cf0252075c8d79171018a36b2094c0c300a609cc984842f002a018c4e08aa714aa04860bd8c1304224652061c027087e014c139930902060484051842f002a018c1e783cd136a29240618a9c81bb028c06e41218146014c1e48029002a0f3413a80dd0a9e1c6426488f3069a40748b840dd804e10fc02982732612040c217801500c600dc1e783cd13562a5c52180c3982608441d48d5d0f1246c205dc7fd00a502be3fe83bc806f014c05d86db093a005401380af006e037416587fd137d02ee02987fd016e12740618c61085e005403180bb03ca00a409084a1037a051c790412180a6005424e8027016a02ec0f28029002a06f40a38de6818712740298015004e030c36d8121015e0b2c01b40c3802a02ec24e8053004e02d40618129028e0542094c0530ffe063451740c3802a127401380b5085e018c02987ff0176079421f83cf0052) (ReplayFast.packedGroup 6 0x2fe70d821b1c3902f628d83fc8177104459c40b98942151a05bd25113cd02be3b28318815b146c2c485488153123433a40a78dca14d2050c1fb03ed02660e081bf033e1c8437b4097821e156a04ac04d1d3611ec11482810819024e35d842280a742ac05a40378e621432014d23b1c51009e16282cd0771008e74c84111d19007674884111d39005604980a1106a008c01b8053003a005428284f90a0e2c1c3e88b0f215e45dc0c189e51486063c0b64015803a024c05080230b0e00dc02983c90796005427d85090b36075c27781dd03d625c450a8aff15ee044c1368641017a193c8a981cd1605005600e8093014220d40118053085e0f2400a83cb004e2c1c56b87d1161e42bc8bb818313ca029c52140278146008c029842f07920f3438c854f0dce132401390d907920f2c87c40278126028405c8834803b127404980a1016e20d40118095012e14242788099003a07cc3e88aeb07a62d0a00ec09500a6008c04b85090126028c0148015003a009c85791770dce1be438d80a915d6278451f8a6b05ca0d841328127066a1c2a054c0230306014c8bb90af093a028405b8095012e14242788099012610bc1e4801507960f4c0e38a4d014f05b42d587bd00c6044c35b91da8133028c02987170dce02640568af28133014c38b80a70c96196406e81a30126028441a83cb0fa22c7c5758a29169e122c170826d03e207bc1f786b710963a4c88387a9099d025e04a8093014220d401180a909de02ec04b80af13061f444c54097893a024c05080b7106a025c04c81f307a61f4457540bb8142008c02983cd07961d5c4e640af8126028c050883500a61c5c37380af01732bac3e88af2815f014c39880a3079e0f3438b86f70eba029c32586590c5e03740d1809305c6028441a8023079602b439287d114522d3c553817f04da07bc0e6827d1096454c36780b913ea15d427140ad80a61c5c053864b0cb2028c373809316be28c45ab86ff04da03f204cc09305c6127405180a1016e20d4011805307920f2c5a18ae302fe1f4408981f30c5e42bc37389ef14260262054c095093a024c05180a1016e008c02983cf07920f341e585130e561c3c2cd81d70dee1b9c103874d0eba07cc170826d0e4a025c0bf80a915c62c5c089862f0c9e07240e68b3e81530f4c3848a9315b609f42458233105620c448f91b70b9217340f6409792da0f4c4bd40958126008c28284ed0a0e025417182e51305025604980a1106a008c0298095012e1c5c04c8b4312f62c5c13d817f0fa202f40be8b4b141220ac85791770c5e27bc52688a90d422cfa04bc093014220d402983cf0792025c3e88b430d0e195c2fd40978146014c37380970cae2d2a04cc7170e3629ea04bc0a300a61b9c0538b4a812b0f241e580950c5e108a04ac0a9012a026404b8956812b02a438480ad130602544e040ad8126028c050883500a61f4439f8933226a02b40578b270e7229ca057c0d9012502b6051805312c61ce44c540a98e12024c0518053015202b439f8933226a02ec373871b14e602bc4b140bb814220d404987d1164e262c057c17f205902b604980a300a62a0c58f89830e3605fc05e86e701aa2d7c89a83631122270413592528153024c0548b1f130605fc05e81ad07b902a638480930e7e24ac8bd8ad88127028405b8023006e014c05f8acb0152024c37c87190e2e1c6c55b8ac314ce0f4c16f8ab309da141c39f8abb12d224ac05e809713fe258450481730aba057429b85b6812700dc0508023017e2b2c04980ad0cae2b0c37e8661141a0ba43288ac70146014c3738ad3015220d427c84ed0a0e1cfc55b8abb12d224a405e919312c21ea449240ad812600dc0508023017e2b2c05b805307920f3455980ad141a196456183d3156e153c26484e509fa024455d8969017a062436c815e815b00dc0498ab3015a2b1c0508023017e2b2c02983c9079a0794174866301ba068c0f7885310aa44d449a8159156e153c26484e509fa024455d80d712d102b601b80a1004602fc56583cf07960abc47f864b14762834561826303961bf48d14093806e024a054c0370142008c05f8053079e0f2431780a90e2e2482054c62f159624fc561863f1101029e02983cf1445028602987fb004700dc0538023106a014c05087810f162afc21f83cf079a10dc1e580a30fca1bdc398872f13022aec0578ac71b3602a41f78ab30a023182011c023006e029c0508053079e0f343e380c5016e028c3c480ad05522b2c3ab86e722ee205c38c871b14762b0c55b8a6707a62acc05d80c3141a18fc0d581e08187029c01b87c7016e014c05180ad05521b9c38c8ab7079e028406283cd0f121d5c40b8ac307a62acc38d8a67159645dc51d8023079623fc3308ac7127e073c8c289292326463c34786c281772b0c56583cf079609641318a0d11fe198456386c5127e16ec0e7868f0d3a4612056c0530e1e00dc05380bb15961f1c2178015023e060403181991b55008e050803700a6110421783cf004610dc3c78835018a028c54040a7814200dc029843f085e0f3c1e680a7018a02b418e80a30aa61c6437386f705521d740b188e8815b028c02980a1087e10bc2a98719015a00dc05380c5079e0f343c486e70552140c0cc8e20814f0284029842f079e00541e688350f261e2c3c080a701461b9c37b8063015a)) (q (ReplayFast.packedGroup 6 0x38c0f540eb85360d62071c06523b502d6007802110060bfa044c68b011102be15c8813037d022633786b303d6007c04480af04d60a4c23080a3039e11e41cd825e815f1ac400f80af12820d52057c6b308c2073c0f5801f0d660224337847901460a4c0538689146609b423080ae810b09bc0758085038e099c65f87d5199102be05184790339022634486b308c207ac23c918d037e022417a820b03a60b5a053c4f503a2082c85681d30d5902261ac801e810b02142c5859320d50216838858f20d1014e0e18ea0804f013c85e82d4803f07ac032801e804b1a9c28f875e803f07ac01285f50d6639fc33780a30d121a1c00f826b010a009c427910f1f8a02bc1104027803e009434481eb0bea1acc01382a7036606ec9a182c3057e00ec88781cf0332063c7e2857102b500ee02e804d033e047a013c0250d0e1a24359910f00a5007e35886b3003e009c35986b1003e07ac1de90e100764cec8ed403b81c600ea029cfc5015e029a00fc6b3003e4a8c0ff401f804a1a1c34480a303d61acc0298019003e02247e292450eca029c14b807380e6476a053c1611b65014e0f580a30d6611e401d8297014d00ee01d80b500a6475c09890e3037a006c0f94221867e36ca071c0112581029e0ce81ce810b017c113407388f201cc39a8268804b1ac4359847903d6443c012868b01e23f1476e918d23b6073c0399225014d009635986b104ca09cc27a90e1004a11e433c91db1a32073c02680731d3601d4110895502ba04dc35386091886038c0424273921a08ec279813084cb09940f584790d66073c68a81bf14660bc4136819c84cb09cc359826503d61acc3588375077209d617681be84e71acc0e7819904e308848ed41d78d16075c0df425f84c2476a053c137014d097624a84910a2108de063802a830b061464e8c8b0662324a071c0e317890886026847921a21a8c11b41c384be3ada0c2cbd517660cac5d54025804a07ac14b818501461acc23c866f04d6067676c91da829306447db8198828309741a283391971038e60b8833180502c623c869f0441009635980b1029202c433786b303d600ec13581850d62028c01281c321c203940c74025807600940ce80e28163061435980b10282476a058c1eb255219bc359803b04d6061435880a304e2070c87091db014611e40268e9b0d460dec20680b109ca0662138c025246909be30a8cbf1a061f3465e426d8e624ad2135c47925462112134c0a308f23a6c03a86a32511091e02682470c8d099649c91da84c301d46c041498292476a042ce7704c202145d68ba9175e3dec5d342639de203fa130ceab02223bf20b0cfad02c232441938c9684bf105c743425d97aa0cec5e1425ba4aa311212ac5911c45094e2e981cc84a3023c0154215842a3922125c4e72139091e273840c847f1e5c346423d842a392a11bc04d046d08e608b81191bc908de32384ed081908ce0a287bb0afd08be08c81068457165497c40ad889a02b2113cef11f8903e607c800700dd08862bc840c8423132c2b4420d8232276a104c25923b5081e2018072840b119c101c58911d9073622881cc83ef3f3c20641f389d625420e6c1a511ba02e20e5cf5d1d9201f479e41858d66073a0b7c16f0d663f0c0e7416f83d601946dc81e30cf20a640f580651a32017435783ed0cde36fc0c2841508ba07343588ab101fa047c6da85190a4e1494225924523aa36cc0b781cb1b4d05be6d78dc51b5236f4182810d02de1fe20c2c6af03d601940f184810cf20a6403a91891a323604161846507da07cc08981851b6a080c1d382930d6207dc6d3936f159a229a101c0650d6636cc6d782171b6107de6dd923d1b8907ce0f181eb0cf20a6403286af0d6607c668c809883df1acc8ed41ed91321fe2083c4a10062041a0f5c6b31f8607940f4cdad042a36ba0f2cfc31b61078e3598fc323b5078606482d483bb113492c41d781e23b720e7cdab1b6201fc6dc41cd88ba14a408f402f904a00ba0e5c5b108ba17b407281cb097609fc8f2842315ea2af41f08b34839716c498785ed01ca12ec3c78516832704dc0c941c9826e24ea0e3c267198a34b466341c580be021c01540a781e2029c3d041b780be421406e419f80561264047409980ba19bc2408f7d143e124401f85f708b21a3404c80f103a213d40cf84ae836b047c00a87b4833f067c2e28621072e07120c6c0e5031906be07292d482f7132c274817a835b12b491141ab8f7224ba0d4ca7d09f2287a0d3c4af0f720eda0d1c4c3007e481497e84b2831b12fc4f4418b8536475c0588025093a4bd441b41898a3a4caa0c3c31102010616225844d1ea5058e33981628307108453e40d18216147406841818b6a44820bfc4250ab104fe070813f09b905f608881191b5225bc6d3417ba6060fe20bcce411cae086c71841758b2a03520b9c82f256e363a0b7d1eb163105b66e7821f1ba1058e29680dc82bf111496f4159843e39420a8c6bd1bb9051e3ca84b8825712740b841299bbe001475c4127822e042c704412580ae440a090c4171bdd036602280d8802b005433b40c9802a032208fc015218103f600a856a81e300543ac40dd802a1122015c0150055026600a868d0eb2026206cc2350cda11ba06ac0d51b55035e714821f1c3903567e18e291c3a03166a6821d1c35030e70e821f1c41) (q (ReplayFast.packedGroup 6 0x246c4588607155a10342148210804316c40104079882e07b403c40b58cda36ba058d0b9221902be8328e2c814f16c42f680e5052e0522007c6af001d029622880b8813311f40d540978062025a00fc057003d021622a818880f3112c090402588ba051a010c41f0bd5007e1e2811c802b0154151400f8d6207ac032867902de003c14c801f002a1e6c35980ae802b07ac33c816f001e0a6400f81ef00ba021434380210d661204337868b00f2047c00a80b103a213d401280b50a56029a042c6790532007c0f7868703d60084359848100ba19bc345811f07ca021403cc1bf069a075a010c1eb00ca00840f781eb0d6619e414c81f080431acc010847d00f219e40b7800f0532007c0f5866f0396017404c8dbf0d16058c06e852b014a074427a80b1016a1bdc97e8621160a0e5c8c690d0816b1e5c05740b1858a0b4410540a78dee4bf43108b05072e463458840a5884630e451981cf160a2c4204cc2b9141606fa010c1eb00ca0294359802102de003c0e5848103d61acc33c8299003e19bc27a809922ce0b1405340a58d6605bc00780af0cf2003c14c801f0f0e1e5c35981eb03de12040108a0b00f219bc21184f522ce029c05882c505f64634345811f21a22c1497e80a4804301e433c800f0532007c0f5866f037e02d424b8bb101d6019401040eb8f0a1e6c4f981a3058a1582010c6b3039e07ac33c8299003e02d424b802114fa287c34581ef0902047c07884910a6a06a42808192816b07ac03281ef00f207ac240816f001e06fc15c8a3308463a3c61c8b0521a101e633c82990d0e007e358801f0cde01e40f1868d001e07ac0b780ea80f303f400f847d03d619bc05a814105ea1acc3448025014e050c03c4141816a10c407e801f03d61acc34481bf14660bb457283bf028616ac03c8d74816b003c230816f016903f6358801f001e07ac33781e301fa108c3598a1f0bee06a428081672282073a07ec66f01fa059c35981cf028203f40f1801f02861acc27a847d0cde4a7c596816101620bbc35386ee82c307ac8c6912a8283007c0f180fd03d619bc0b3847d001e06fc51982b921a22c1461c8dbe820b16ac6ba40fd83d6007c0f1800f02de1a24075cd3d036902d635981ca803f1ac400f40af9e923cf410b8f2c814b1bdc24a84910a25007e00780a5084619bc00f84590d19029600f86b3014a07ac3378167001e05bc05a81ca814b029405781eb0cde007c0b3800f0d6605bc0e5866f251a03ac17a827481d71d8c05383bf04c21cbc61c8d9c80f30ddc39684810d4e01e437782f5146502960f5866f003e059c35980a523b602d603a84810d4e43448c68a471465029600786b303d6029400f866f02ce02d4946866f0d1a07ac0b3800f02de25f405882931466072c68c81cf0e6a0982058c2ef014d02be15c81eb0cde007c0b3800f0d6605bc05781cb090201d44868ff910c102be0f5866f003e059c00786b302de072c24082b9015e06fc3a180a6814b103c53e8112803f07ac032801e80e702940398cbf196d007e35981eb0bea179c34480b1003e07ac00785f70226108c0b781cb1a32073c240876304c24cec1d381851b65007e359800f02de19bc0e58d19023e3bc400f40b18d1205bc00786b303d617dc08984230bea179c33781cb1a32073c240811f23123bc4130801f016202d60a08db281630a4c1a8407399ba336c3e48cd8803f12044a0876506360b2412684a2801f1abc00f800f233e03f2012c80f09ea0bd48568888801f07ac00780651a29003e359801f08ba07ac73f84790cde0094058801f0d66003c337807302ce073a039c1eb004a01ca007c00f03d6007c337802508ba1acc73f84790d1a028c058d10f1501009616680b4801f0094058801f059a07ac73f85f5058e2a340828021001e0afc359828509ea3e52058c0b1016b11e433782d12546478c359824e8163007c33c82990d6607ac039c5f51cfe2a348878104804b07ac00f86b3230612f401280b523b500960f5801f097a1e6c2fa881108ba39fc23c8355004a0b341878a8d25024912012c5b10f3611742e08557151a0b4c95184050a02056c0cb401f83d6007c73f866f004a1acc07580b10d1a028c3cb878700e606c4270852b04762b1410587ec80e719bc0f5868d0f0e1e5c0518e7f058a1bdc295807281d71acc01281eb0162067c0b040b188c21acc0e780b10b560092058c6b3004a07ac00f8e7f0cde03ac0ce868d01461e5c3c380b1036309ac37b40b188f21384295857d158a15ec00b80b0833b06740cfc06503d506760f580eb0d6600940b0cd1523b64a8c0da40eb88c21acc0e786b308c2009421891db1aea1a9c74d40e3852606cc0dd81e0811300c46d3403b88f204c42028026804b07ac032801f0d663454044803b004a1ac423c81ef009a02d44078206816b4a8c23c83a71db1021617a80a6804b07ac01280650d6609c2012c1eb00ca0224359803b004a1ac46e240738cde443c562403b83d6007c73f866f00be452c7e2826b0a6214cc68a8ef1248a08fa012c6b303d6007c04486b10cde009434687970f0e02bc01d8fc50a6a125411d825d21c64a44519806500e500ee00780210de2070427a9166804b1a1c0f5801f01d602240f5801f0d6202d47e285f50d66038c0128161010a06e40d881d10075058615c874b06a20afc3b2831a81c7) (ReplayFast.packedGroup 6 0x9146de413980ae0f1c35e8dbf082a04c605a8a52820b028c071cd190371001e6db80e308ca0f1c2268dc31b6636a4088851d1b5e087c4b58f391b82001c45186bd12f236fa071cdb701c600fa07ec1371d822d440e440e39b8636cc2268daf00b219b40828dbd0b122a1445b88d7018636fc0be89db2701022e7028e4725ce052201fd0d5007e022c6db80e30b26005a071cda51b52015435b80c18a3a003c6e08465078e11346df84150201022e01f80a3011502c646b90c91b9d022e6db8c450116164c2c48dc50b5a36f2045cc451b4a11ac02a86b7078e003c6e0844d1b7e105424388b9016236bc72186671b6642e46de847d011502c600780b0807f00fc95c844d1b8636946db8da900aa14740718dc10182228c0ea8dbf01fa164c9c040fd9b4a113402a851d0182228c0ea8dbf12260f1c00a881f0cca311402287b3081e36bc11a821d00de1a5c6d68123025e1e9c0fe843d0be236f40bd85ab0afd038e6e192b901c6164c3f040e39b6e36942268027804e036635e8dbe81871054959403f807e370c6db8c45011e16ac7218db30752448a047cda50d7a01466df860d082a03646d7403fa57236dc6e1844d1b4a36f402a85890a36009c6df86bd1b82199406089130d8236bc6e282351559009e0ea84152225004e0d990d50366004c92a81b30026028c01f8027083606d201fc1b30026013495280130146370c013803f000737040018daa807f009c115841b0c8e482c30384cb1b7a1afc74d851b1b8a08a43d48918804f14dc912813d244e3a6c49c82c30246009c01f808f099601446fe8eb1040a385a028d225244e24e40918537027a009c01f8e9b0586023c265846900a201b4114841b0c8e181c958891711ce069c6de406d9d5e38541018dfa80a314dc912805103e900fe25f81ba804f370c913893902460ebc91292bb089a14dc23480270c1200fc6e08665018636cc3bc806d0a91030e29b8e851d6501b646b8b21043e381201fc5371d360b0c0478e9b083603a4323819909ca06da013ce9b0836009c3234013a1aa004a01dc07b0185004e03680a3038e370c0e18012802f1ae46e24013988a0ea468c85371b4a370401d8da91b5e08746d686b91b8a004c3b88da7030e005c6de403b9b820ea429b805f1b5e08746d6803f083600ec07e81310bf204e407183590f3a0c441a741c78386068e7218db2802f068c00b41c3801e370a036d0d500d9070603d83f6837f08e471081151bd9063673a8e3f01f7086c72a40e19bda37dc6f292331bf502b63b89380811b1624757406d81461a3c6228017188a3694051806d1b7a02346d4841b015a369c7ff818d0163389c6e040ad825e146c2c4844d021e351441c883f11ca472c6e285b50d7e37044d98014811b36f46d280a3011a1af46e086651b5e08d43608dc5155a08744898dad11b204ac21e408d988a01b468c868f015a02c46e08daf043a36b4361803f807e017c1d491c50b6a3a140708195213e0b540fd88ad1932023407d8b310f060d52058c06d1b7a146c2c48da500aa3464234868f083629f46d786bf0cda08d46e288090f522ab4058891714ba239c9af892d0ad2013c12b84cb03be102a056c96f188901b60df8db3188a1a3c0568dc1002e01b46de41bf9b66390c622806d1f6a36f2036c1bf1b4e36946d986bd1b7e1f8428d8589023211a42268775041a07743d488df11ae246c47188b10fba15b431b806d0d3106fe62281bf1b6625bc056c7790cca11a4347844d1b4a36a408880171b7a04bc9bb80ac837f3fec6e0403d880a00f20dec5b9034d014674d922708f6017435e91a70ade01420ddc13d01d22c32047c47b009a0174905840d083a469c2ff856f0de6419c06e808f07be00aa0dbc45926fe2bb41f14051a0ce3df201ec4590be606da013c41b007a12fc6c983e8802f005c20d8477222a136c2d58b61080a00340288d8b0c4e0f9c3768431266215ec0a287bf266a44ec4b94017883a11dc88a84db0b5610140288017028a21dc01341b9875204dc9b8912d22764af400c8b5c820b14bc0739001020906de7d481b6834f119c2c490b4802f11dc2d5911509b64cc400680170d4a17820d1c47d034e106c2024187821e068a07ec4790836101401d85e90bf23bc413181870c8900ee20d803f255a0f9c01d843101f9022e09d852f1f3a26240c3808d166214bc07e808b1f39004e963829b26de1d743ce86e50dc6131c009829c834f106c09884790b56136c5b082330c3e44ec0d389d4836706cc6da41b5836a482a0d9c1b3114905062c4893902463514476883d099622f40a0920a836b11ec02684df09b6081a0d9ce491a9a087471941b1a4a224f20b5c0830062147408581cd034a34740b590ec817b162405e41ab88d601bc460848681f3148409780f882df119c0b741a9955a22cc3fc41a3825e351447080ac833f113c232841119be2cf20b2c1650e324d020cec54b013e0cac0c9c51d0106351458e854b013a027c1c982dd10fe3f443ad4189874e0e6c16a4185880e493c11b41078b12146c208810682df11ac7d5416788362d220b0c42d087216ca0a4c8d70109051e70192e51c8105062078f8a8243132c04a411f8b12095208ecf8b140602b2080d321223903f609c830d020103c6715807b1bc103ae5518d3a817311ec026858f08e61ea445f88b71e46)))) (q (q (ReplayFast.packedGroup 6 0x398c72840f588960f149968e571d62016433380f481c303846f48df721a6235a06bce31006a1de41e290d91a9a03542188117201e270c0be811b02fd00d61158035037e00f47e18eb91bf63abc06b8e54817f37f40028df0807b38ac7128e1d024e379201ac06b006a00f48da81288077061c44a80f10076019405f80ed80f6371c0768150817f02fc710412982523a420c3c99d238206160148d4d02df07040b6cdcf043a37320acc00f1c6249544a280d51c963a440a580590cce05348948e8c824f146c86988d7014903d623391b8807b01349528d4d0079035e86980c391ae1aa2045cdbb0026023c073800701863114035844b078a370c0028db31b5e36ac0bd8db7022e01349528dbd15fa1dd43f04013824e004c042ce711c9e3f0c10f8ea68027049c047801301ce001c7e18085007700a401d816c810b38c40458175010a05bc7024085928a048c92a844b0a3a021410f83051d22007407a846524e1021692a844b1caa392c04284650822431445e84868117112c1e280d70b2a022c0ac816f843e38520acc06b00ae147410f83051d7204a4234866d1d2210ac49c883d129d022e72b808b1ca9049e0478c45000e039c04780c30026370c0028dbb08d2112c1e28db31b5236bc6db80570a3a0c1433689390856048c41e80f481f3380403d8dc88027004c7388e230212383a009c013024e3882064c40f239e3a4a047c0e7000e032404780f913e2068c07e845d119614a4661800f089636f46d28dc31b5e37143368235035103e606489f101f1054e0ac8eae81f336cc04780e7000e36a46d78dbd060a054c6d280f91b86003c0b740f98a42119c02b866d046a1e6440f883f01f1054e6de8da908960f441e28153081e105c87c8dbf24aa191c74d86bd1b86181c1148b291b81054e6d4815302df087c6e041539b7a1484233805708960f140078dc30cda44742c787e0811f023c06489f11b65023e06489f11a62023a08cc6b71b85023e06489f10192039c0518dc1001e091408c8dc3011e36da08cc00f08ba1afc09c8153132222d2086cda9021a369a064c1191c620464064816e82ff395c10e8e4082fb394410e8e3a82df05bc6a6821f044a38b20b7cd4d0319058e332844b078a1474973890b11ae4b7433f41198192068a085c6c11b7d03267e180c8820f16241ce40c981ce001c06480fd882e0362064c00f02c603f40b78dbb1b66370c6de85890a3608bc6d3851b0b1203940c08dc5084e1ea445f88b711c622c497f80c881fb058c085922701fa36ec6d98dbd1b4e36dc08c810682c7042c0078a4b1b8636ec6d3923f0fc1057e3ba811c8217003c2258dbb1b66370c6d481110a3a1afc92d8dc4820b36ec6d9882f1b4d039e0f28e67261636c2069d2e711ae03da025d12b05424a5c02589d88127247c41580d301262d92064c775263e1f7a05cc0b90ff102a674d847f255a364c97b408795524cdc84c84d725fa1e2202dc5a706aa155445a908f063613ac21683b6807b11ec02692a300b600d401e92a708f6013401a8087008e07147e78246807b013423d8939040e032c0fb80c8806f07f485085ef1465001e003803721aa396a01bc0071b61002601e8184800f00240038e7d13e236d4004c00702162a6400380370216028c004800f01ce03540be805d09021adc6db83c708ca279c68c8dc11b7e36bc021844f082a0164333815f1b4e058c6de81050b224b5c45b821d223a36a44508dad0a320fd42619187099602a20afc00f01ce03546db8dc102fa36bc333844f078e1adc0af8da902c636f408292f1116d05f662280e79b6e346423283c7001e370422780e71b7a12dc2d890f11b5214846d78667219205fa073c523159100260038037021605f407380091b85039e0038037030e042c0518dc11b5e2ac46d68d19043636cc25b80e6830f370c051810b02fa09146db8665089e34646d78dbd096e16c48788da908da05fe485821d13c636b20becdc302fa37046db8a3700a301446d2417d9b8636dc0be8da51b7e36bc20a869482fb36bc10e88af1b59042e86a8dba806f435401b40c19c4601ec6ec40378146001c6dd80371a32369402e847b0182042c6e040c18b4a389a01bc0a3000e36ec0358037188a03046e0403780d6001c6dd8c450146115c20d89ed096e2054438800d1b5a00dc1128db282f736940018dc282c7168c2c2415f898a115c29485df20310526272920a804b117423d805d0a4600940a9813902c603747d4814f035a1efa0a0c3a90b4e449209cc5a324bd04ae2349042821727b420d8815096e126c2f98f9081cf115c3cd817e818312dc4f6841b102a16c424d80c0806f16c401b8619157a2f1a068c7c510121e441aa40c18bca17cc25b8459006e458c83e4007800e396c86a80071b6100fe94b815f01cd005e23381408027045c0888e00800f06cc00990d5007e11346db8465000e003c240824900ee048c06080d51b8236bc333812b1b52042c59088d701a2005a095c00f1b8236bc33380590492120403b844d029636f454288b70d6e04166df841525c1030e00781a281830924240807721fa1adc09b8da91b7a015c2c480c0800f36dc01f8007000a370a003cdb7007e028c00381051b8636a409c8dc102920f1c6e192e711ae22dc2268589018636fc6d7821d1b5a1b0421e812b1b8904e66d481390293) (q (ReplayFast.packedGroup 6 0x16c41d480271b6e065409190f501120f140a091231b4e37046d28da900aa0114041804f0d6e36fc8f488971036002c238820f1b5d013e2258013004e36dc0a08da5008a16c41d48195028a066468c913b1b82448c091933308ca370c02886c103f209dc11481df00de36bc02d881d043a1da42ee8dad2672171c04340278b620ea41e8800f0f3649cc35f92c501a21af40898423057201cc6e240138752112c00980271b7636dc20880371b7a162428d80ee806f16ac01b40278026112c027800f1b864ae46dd8db71b4a36f42c48026809f43dc2d583a9089600de87991230135004e1d4844b078a091401b8dbb1b6e36f428d84110b1234646e081b91b52026c02b87b31b86279c0098ee0806f00dc01dc6bd22bd00de122800f0d7e3acc0a683a9089636ec6de8dc301c6371495d84270f52026c45b80e511624bfc0c740259d16382c5aa8df08043000c07383a9000e028c0108fc300c23534008800d00ce10b4218803b081e105c2418485080e137c012922716ba03fc0428eb51c7a0874729402580c20034033842d0076103c2048607080e132c20b83a9086200dc6a68d2113e23f0c036804f004901b622592551d3624e403682290246017c48a83c5257637ac045405f80ae0164702403b87520184033842d086200dc016800d0022353469089f11f86112c01d922716ba03fc09a802f010a010c02f807988960f146fd8ea71c7e39547578eb51bc601e444b8ebb20ca1ae475c404388960f147598043267a1ae41ec889f112e226c48788bb122a16246ed8eb100aa14e2042c1b10109010e0468ea680770ea40308067085a10c401b802d001a353469089f11f86112c01e803b005e010c027805fa67a49b2027c26d0752107c20384090c3a023c496865304ed010e1d485871d6606640ca93331ae2056c13b86c121cd00ee22592551d3604f402382291d0a038406e923f005500de00684db0b5604fc998840d0af606640a280e902ee19c413b402f88d6017a015ceab1c32363c6ff40218752112c1e280ab081e105c2418485005616c49248195266603a409e8d191b7e00840788dbd1b821b046e2802f26c244ec027861d1f7610242758abc805f36946d48521006d00ae05584850906105c22583d1078a00ac0178dbf01b236ec6de8dc11b4a015401d8da709421adc6e18665015a118a01dc3d10156105c2418485005600bc06c8dc11b7636f428d8dbf08960f1407281811b8a00ec0d78e26807736946d48037823201543328f81239500be1e880ab082e120c242802b081e0ea47da85ab121243cc0218da7005e36ec0858dc51b8236fc6d487710c36043c0b18dc2805f0f146dd8da51b7e36a4250810f01ee015401b851d0106235c46d8dad005e0732015c40f075201749129227009a3a6c49c813d0076482c3238241024603a426580c701ae08043a4861706020684020802a81af03cc7528df911da384a055c3a90896035c05590f50b6202249248195266634646e080f11b7a03d435c8dc50ff222e439b86b723d236fa07ac0d7015616c492483a9032a4ccc074813d1a3203c46de8da508d601546e090f51b4e370c07a8da926c2013c16a8daf043a36b40fd934d03be04043e18dc50d861ea42c7841f19b904068de81610a02102207ac66508960f1429092af0f66225c2c791d923a23712078c0e90272136c0a2933505aa140411d91bd16124272076cdbd1b52148407740ab81ae112c1e28dbb015636f423385890a3603b46e08da500aa0402077cdc1078a369402a846708960402076c3a9244e03b2055c3a91f6a02aa06bc0d708ba1e6c96285b1213a49242ab85011cf610e494f84051d79035e007844b01ae370c7da86bf1b8a036475992b311721cdc85f8dad035e369c91f8dba81af0ea422580d70136003c6e1844b01ca1afc06c8eb3256622e439b90bf031636b2076c03b0135038675180b91d5503766fb80b91bfd035e1d4844b015716ac879809b9b7636a46c78da6811f055c949408b9c2e34ec6fe406d9c2a3a9c0958eaf00da048c09789391bbd0216136841f03f2102420382770c3a4d7c93d405f88ce376a023ce171d522d546fe403d9c2a3a9c5aa8dfa807704f41d490f3015605240dd402587a23a946ee80f31c26041c6fc401380320034854400381ce023c009800301aa01ec01a802508be452c01d8dcf0436373201dc035004a117c01d91bb13cd00ee01a802508be452c01d8e41000a38d201dc179000a086c7254025988a36dc0028dc3001e390a001c0e7011e004c0038025000500d67188db2804b27c4294805f08963114035847b009a495474d92a51b8608a46de817b08ba037435e8dbf0ade105c12380b922ae3712001c0a3000e039c047801313e236cc62292551b8611a4951844b078a36ac6d480031b5e0424182866d013600946de4013811602140458013011e039c00380a3006a00ec0078184807700d4007844b078a38c44f3894502b201d406a8019001a052c2328411022e00ec1128d4d078a054c83b8e2c8077052c1e88d4903b23abc54880471a9a127471f8033214d00d61e2803b045600d40788d21037e035c014803d00f637446ed8dcf00b2046a06bc22b00ca03b47128de51c36146c1298564806b08ac71880350cf21de406b81bf007a03d4234800501c212843f980ef081e235c458821f1c96) (ReplayFast.packedGroup 6 0x18c18d843323c61ae482083a504ee0bbc17d82fd06a205943ce86e30c52037c35640238036039c005801924aa00866ef8d4d02d9006e00589f11a42004c0008de1003637f4754889502ea02ec70b401b9d263784064804d112a433469089f11c2e048c6fe89f71d51002e05180130006039c000801908960f441e2802101aa370c005814d188a36f403a8481049216446e08d191b6e43e403b8daf00b2199c0cf911d1b5a14846d493531521002e00980e70002370c0518003003211f462289e700ea01241248dc11a32003400d8077029e41046d7821d014236b2000c00b00fa006400582590102008c0008027844635346e640238016006412c808103b5002e005802900023534009816e801700a433280230002039c030801100ce10c407f8123085a00346a689f11a42004c234868f08960f14002889521a2002c11480270056035474580bf1d1a392c28d90b10d5100ae20784692416191c26586072562245c473817d216a2452013c0130002039c4f88023112a002c002802900c20044033843101fe048c6a684690896121c48a817d005622fc013891b024100a6000802313e23484009801908960f1471480291bf63a9c72a88951d5e41940614023800227c4690801308d21a3c00c83c5005a01ac03d8029018203e40118de50cca043c28e801f11ae1214052402d8002039c4f88d21002611a4347844b078a00b43328041000a00fc005804301aa382c05f92d71d19010e234893908f6013410380cb012a482c48d840f24f100fe020803f00590106016800113e2348400983c5018203e46e58dc70b2a034a01fc00101ce27c469080130d1e0f14002803f081e12148e78e8b1c16034c05f403f81ce004c0028665000227c469084690d1e010c332800101ce000c4f88d21014611a402084db007e02545a290c280873a2c705801f017d010674d8939254602a41209040807f38e4701801f1bcd00b600080e713e23484009868f003238a46ef81291bf63a9c70a859501d5002e08f822b1d45000600c800b01b6000412c802080170064005802584b2036a00cc00f00323f0c6e140199f8600b401f8529004a000400582591986476c09b90fb257e006403883790b62129451c403f807e27c4016403f805a003c012844b07a20004005825923b636dc02590f91b5236f42d8803f26da1704044849d07ae225c05a846c807f00b401280010016003c95c825923b6012c6de8da90a42112c1e28db3007e369c086808312d636ba01fd30f185a1e3c053402d9f86003c012844b07a20004005802d04b2476c6db90f91b7600dc6de851b1f1622e479c8dae806f04dc01f400181aa073c62280011b6d00b601680250cf20a6422583d1078a002c12c91db1a3243e46dd8da900ae00dc0988dbc806f11fc0a18049006e0c2c0c4402d801e009495c86790532112c1e883c50006096403f81cf1b6643e468b8d131b7636a404b810500ae147408880e5005a36f42c4815f14a6047405e8dc50cd219ac3bb849f0b6a024a016c259039e039468c91db0b5611fc0a1912b252e01240cb830b245a00640068d4720b6371405985930875009e0de8f8a804b3f0c0108259039e003c6e1802104b2003c01291db08f60134013879b1332191c125840c804f00846d982171b5d0096010825923b63a6c49c8dbb244a08a409b8dbd25761624013840f082e482c3238dbf0996181c35d8024804f008412c91db244a36f46dd8939026e36a402b83c50261009648c87a91b89008600980e7000e00840128c45001e370c6de844b1d361afc1148dc501fa02e2012cc4500d649540bd40218026000c073800701460082011ce2b1c024b9c71440218042096c6d5807b02f50086010800f09b611dc1e88c4500ba4a8c02691cf15c2008c20681551d36012455a91a701521bcc02082508047003c26d84772546013457080cd081a3a6c55a91a7074a0a54376927d069d00869758c448027000c073800708960f14051802100163f0c4f880611a4235340338013029a0094208801d00463a2c6f88e350a3612841ed88972192392a012cfc313e201846908d4d00ce004c0a6802d004a009c48a802b02fa1adc28d844b078a4cf41ec8897050643246f4403d843a3942013c061005a353469089f11f861adc03c4025829a01840168d4d1a4227c47e1844b004a27240138915005600f40218dfd05063ac2021c44b078a121c0cf88b7015e38ea01eceb30d82010a015ce35043a392a013c3c51bbe3a9c7578dfb1d72395402a851b1f1e378a012c14d1a9a34844f88fc3075200f4012802b004e2452015c44b078a121c0cf88b7028e38ea013c44b0b12164c6fb81731c21004e00883a90b5604fc7ce8199032a261407481230026104400e8e8b1be2382c6468e348027017c1d4844b07a200f448a8013008e090c35c82770d6e00ac50d8423267a164c66a4013804a00f41e28013033e4d143d94013807a1994012846508960f442c9802b0d82108c1e0933d179e14ec1ea400b8042000c07383a9000e028c00985b1004e36dc2088199266603a40058dbd00b634646e080451b861ae41218dc50b1e067c0768dad26c24d9a022cda5008a0ea42d88195024610442258daf00a208d4360804f0355016e1d48195078a04dc68c8dc11b52360c77080570a4205846e187b3009f163c6e2400b8026))) (q (ReplayFast.packedGroup 5 0x7e0108fb500da11441e2800f0056009c23a801f00ba049200fc01f1a4200ba00fc913001e00ac118847500423ed4013806d003e103c5b086071c8a3f0c024402180da003c010804d005e01bc0158071004e0194027804880e320e441188d900621284228851d0106043c07b8b1d1e720672037c06d001e16ac026802f004200ac1188475103a244c238812300e2018c013806f019e0642038c461074201243d38a9a80df00c425084510a3a020c087809d105205a4012404d801e16ac0368021005608c42288a4b004e1474026881d08e2048c51e404d9e72009200fcde3113a43144138897216e00c42508451105e2ce400f866d009901b602d81b280d30ed4891406580d23e72031d1c91f39017e007802a80bb19b4012400580560014010405ba1aa001a02cc3c508a22d32007c00f0092001c02bc0570049004e6a6801280af353410e801280a34cf42e8404f84320092026c10f0325012e229804a802b115400a404b878a11d402a866511260f6a000c0010b3d01260008e9c808f000481f404580024162021c001212d01060008fe8807f0004814403980023a6201bc001204900be0008df2805b00047e0402b80023a7a014c0012025009e0008e0c804b000472640238002406a010c0011d11006e0008e96803300047504017800240f2009c0011c6d00360009016801700047e640098002375a003c0011b71000e250816a800300040048003000e086472440098002001c86a931d0007000c0008e8321aa3702001cfc3000236d40068003156236ea001c001000e00240068003001e370c03f80d5078e4ae4226800b002636fc3068daf00b208b2009c001030636d2006c00103d2001a005c001000e09648ed800f0a3614746de80371b5100260048065000638d40008007000608f2004cdb70007002486a80030002001c12c8dd28013000c0008209000d000e000800900063a0c54c80030002001c966800300163abc0008e8300123a9c22d89c91bf6005c70a400b8002001c00192252599000e00482990016003c01c858d0005002e00480650002001c10a8e3280133704004800f0002001c12c8166801300046da40038836482c26c8ffb08b2013423d805d00120f9a000c00100f60354000807d0025000600082590032020400180271bbd000e00c80250003002c4f880010006002c00980e70032112c1e280b71bbe372c6ec802f1bb6146c6908dc701621aa2000c0030016004c000801908960f147588e2b1d72119c69089f11cae37f475480590cce4b4a001c00301ce002c05180190036008c010847d13e2348400c83d1112a09244f389450d6e01d4006814f0132) (q (ReplayFast.packedGroup 4 0x2e00a805f00aa1154332800f1a9a00841e88d21003e008c00b800b136e128444b88d7034a05c49a780508047007c011851b0079008e0108d2100be012c25089d08043353454f400f9a9a0f1454f400da1aa003c01b8023001a00fc0628000801b017c22883c51a4200b48328897034a35347e181330019003e690801f001e0094017805f08a20f1408a84a1007241946b9401f80ae000200ac06b01ce00547e181e6803b215c02c401581ce088c009400fa1aa06ca000c0491f86302c003801f01ce16ac0078021004e3484017851d00be11d403680a30b5601542508031021e00ac01a882f081e00041d7839f076a005423b8405266900562508451078a457c74a87750a96235c43a86650d7a0072000c06d0b561284018802b006a20bc08780830122147402f8451078a05742ae804d032e033c04e8821104a20a485b88db002a2c746a280f70a9604b4192832b0eea000447888cf009e00ec00e404f8aba0fb426d933121ba10c45bb8c8e809b01b42d584a1006200ac01a882f021e020c28e805f08ea11441e883c502ba157402a81231a76351468e883b107a42dc41f88250856235c00a809f0cd2152c38382890eea000447888870bb218bc02986bf009100ae0878083075206540cc8123019e1662010c13b00d2201c031908f0741) (ReplayFast.packedGroup 3 0x89f1000d0006000800b0092002402d81b30102006c012800d005e1284003800f034a2274862801101aa045400186a92146009c01c801925d61ae40024011800200c425080091392009c10f80f7006a161c015400f80b606cc005800700921754009400d9a42001a005cfc3000d0006003800113e2006a000c0071f86348400780170066002c0068015008200042508043003e0044014802b0b0e0e72008c06708620184008800b0002010c00b800f00be11d402a8103008a0c0c11a866d03360074109401f8016003c07d8034802f3f0c0058752801f35340058fc3008d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38984 : (runProg 6 (evenMask 217) (s38984,get4 s38984 0) p38984).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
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
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [4] 0 0 (by decide))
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
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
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
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h4 h6 h8 h22 h68 h78 h85 h104 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u86 := (R u22 Z1095 22)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38984 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u120 Z3307 120),(R Z7321 u85 85),(R u1 Z3 1)⟩,⟨Z1033,Z4260,Z1033,Z1033⟩,⟨Z1801,(R Z5186 u78 78),Z1801,Z1801⟩,⟨Z2591,(R (R Z6764 u4 4) u68 68),Z2591,Z2591⟩⟩,⟨⟨Z406,Z3594,Z7737,Z406⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4458,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2000 101),Z5566,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u120 Z2780 120),(R (R Z6844 u4 4) u68 68),(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨(R Z668 u78 78),Z3786,(R Z668 u78 78),(R Z668 u78 78)⟩,⟨Z1446,Z4602,Z1446,Z1446⟩,⟨(R u108 Z2264 108),Z5845,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 Z2950 57),(R (R Z6933 u6 6) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u8 Z795 8),Z4110,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u91 Z1597 91),(R Z5076 u78 78),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2432,Z6301,Z2432,Z2432⟩,⟨Z3187,Z7047,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3412,(R Z7421 u85 85),(R u65 Z29 65)⟩,⟨(R u22 Z1106 22),Z4292,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R u108 Z1858 108),Z5296,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2633,(R (R Z6782 u4 4) u68 68),Z2633,Z2633⟩⟩,⟨⟨Z485,Z3642,Z485,Z485⟩,⟨Z1353,Z4492,Z1353,Z1353⟩,⟨Z2135,Z5673,Z2135,Z2135⟩,⟨(R u120 Z2838 120),(R (R (R Z6862 u4 4) u68 68) u104 104),(R u120 Z2838 120),(R u120 Z2838 120)⟩⟩,⟨⟨(R Z696 u6 6),Z3835,(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R u22 Z1502 22),Z4642,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u37 Z2291 37),(R (R Z5969 u4 4) u68 68),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2982 121),(R Z6953 u6 6),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z878 u85 85),(R Z4146 u78 78),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1641,(R Z5112 u78 78),Z1641,Z1641⟩,⟨(R Z2461 u44 44),Z6656,(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3207,Z7133,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3456,Z7553,(R Z87 u68 68)⟩,⟨Z1180,Z4386,Z1180,Z1180⟩,⟨(R u101 Z1899 101),Z5370,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2663,(R (R Z6804 u4 4) u68 68),Z2663,Z2663⟩⟩,⟨⟨(R u91 Z541 91),Z3696,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1380 91),Z4530,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2159 108),Z5737,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u120 Z2903 120),(R Z6886 u6 6),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z758,Z3879,Z758,Z758⟩,⟨(R u22 Z1518 22),Z4682,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2345,(R (R Z6008 u4 4) u68 68),Z2345,Z2345⟩,⟨(R Z3077 u44 44),(R Z6977 u6 6),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨(R Z932 u86 86),(R Z4180 u78 78),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1658,(R Z5137 u78 78),Z1658,Z1658⟩,⟨(R u121 Z2525 121),(R (R (R Z6728 u4 4) u6 6) u68 68),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3260,(R Z7194 u104 104),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),Z3540,(R Z7644 u104 104),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨Z1206,Z4422,Z1206,Z1206⟩,⟨(R u101 Z1941 101),Z5400,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u120 Z2692 120),(R (R Z6823 u4 4) u68 68),(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨(R u108 Z598 108),Z3749,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1399 27),Z4566,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2207,Z5776,Z2207,Z2207⟩,⟨(R u121 Z2931 121),(R Z6913 u6 6),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u8 Z779 8),Z4070,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u27 Z1559 27),Z4730,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2389,(R Z6060 u6 6),Z2389,Z2389⟩,⟨(R u121 Z3144 121),(R Z7005 u6 6),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u91 Z982 91),Z4216,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1752,(R Z5163 u78 78),Z1752,Z1752⟩,⟨Z2570,(R (R Z6746 u4 4) u68 68),Z2570,Z2570⟩,⟨(R Z3289 u56 56),Z7251,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3313,Z7343,(R u1 Z16 1)⟩,⟨(R Z1039 u68 68),Z4268,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1814,Z5194,Z1814,Z1814⟩,⟨Z2597,(R (R Z6768 u4 4) u68 68),Z2597,Z2597⟩⟩,⟨⟨(R u65 Z441 65),Z3614,Z7755,(R u65 Z441 65)⟩,⟨Z1324,Z4466,Z1324,Z1324⟩,⟨Z2064,Z5587,Z2064,Z2064⟩,⟨(R u120 Z2791 120),(R (R (R Z6848 u4 4) u68 68) u104 104),(R u120 Z2791 120),(R u120 Z2791 120)⟩⟩,⟨⟨Z674,Z3799,Z674,Z674⟩,⟨Z1469,Z4614,Z1469,Z1469⟩,⟨(R u108 Z2268 108),Z5854,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 Z2954 57),(R Z6937 u6 6),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z810,Z4118,Z810,Z810⟩,⟨Z1622,(R Z5081 u78 78),Z1622,Z1622⟩,⟨Z2437,(R (R Z6418 u85 85) u104 104),Z2437,Z2437⟩,⟨Z3194,Z7066,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3420,(R Z7463 u104 104),(R u65 Z33 65)⟩,⟨Z1148,Z4304,Z1148,Z1148⟩,⟨(R u37 Z1885 37),Z5328,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2644,(R (R Z6790 u4 4) u68 68),Z2644,Z2644⟩⟩,⟨⟨Z501,Z3656,Z501,Z501⟩,⟨Z1357,Z4506,Z1357,Z1357⟩,⟨(R Z2141 u44 44),Z5693,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2845,(R (R Z6872 u4 4) u68 68),Z2845,Z2845⟩⟩,⟨⟨Z729,Z3858,Z729,Z729⟩,⟨Z1506,Z4650,Z1506,Z1506⟩,⟨(R u101 Z2311 101),(R (R Z5975 u4 4) u68 68),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z6960 u6 6) u85 85),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u22 Z896 22),(R Z4154 u78 78),(R u22 Z896 22),(R u22 Z896 22)⟩,⟨Z1646,(R Z5116 u78 78),Z1646,Z1646⟩,⟨(R u108 Z2467 108),(R (R (R Z6715 u4 4) u6 6) u68 68),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3219,Z7163,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3465,(R Z7574 u85 85),(R u65 Z125 65)⟩,⟨Z1184,Z4396,Z1184,Z1184⟩,⟨(R u101 Z1904 101),Z5376,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R Z2672 u56 56),(R (R (R Z6808 u4 4) u68 68) u85 85),(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨(R u91 Z555 91),Z3715,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1387 91),Z4542,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2168,Z5752,Z2168,Z2168⟩,⟨(R u120 (R Z2909 u104 104) 120),(R Z6892 u6 6),(R u120 (R Z2909 u104 104) 120),(R u120 (R Z2909 u104 104) 120)⟩⟩,⟨⟨Z764,Z3883,Z764,Z764⟩,⟨Z1530,Z4690,Z1530,Z1530⟩,⟨Z2353,(R (R Z6020 u4 4) u68 68),Z2353,Z2353⟩,⟨(R u108 Z3098 108),(R Z6983 u6 6),(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩,⟨⟨Z936,(R Z4186 u78 78),Z936,Z936⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5148 u78 78),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2544,(R (R Z6732 u4 4) u68 68),Z2544,Z2544⟩,⟨Z3265,Z7204,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R (R Z298 u78 78) u86 86),Z3568,(R Z7661 u104 104),(R (R Z298 u78 78) u86 86)⟩,⟨(R u22 (R u8 Z1213 8) 22),Z4430,(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨(R u37 Z1961 37),Z5405,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u37 Z2712 37),(R (R Z6827 u4 4) u68 68),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u108 Z610 108),Z3755,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1403 27),Z4578,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2252 108),Z5782,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2935 121),(R (R Z6919 u6 6) u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z783,Z4080,Z783,Z783⟩,⟨(R u27 Z1566 27),(R Z5057 u78 78),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2403,(R Z6084 u6 6),Z2403,Z2403⟩,⟨Z3158,(R Z7023 u6 6),Z3158,Z3158⟩⟩,⟨⟨(R Z1010 u4 4),Z4226,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1762,(R Z5171 u78 78),Z1762,Z1762⟩,⟨Z2577,(R (R (R Z6751 u4 4) u68 68) u85 85),Z2577,Z2577⟩,⟨Z3294,(R Z7269 u104 104),Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3333,(R Z7371 u104 104),(R u65 Z21 65)⟩,⟨(R u22 Z1044 22),Z4276,(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1819,Z5206,Z1819,Z1819⟩,⟨Z2618,(R (R Z6774 u4 4) u68 68),Z2618,Z2618⟩⟩,⟨⟨Z459,Z3618,Z7764,Z459⟩,⟨Z1331,Z4474,Z1331,Z1331⟩,⟨(R u121 Z2096 121),Z5606,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2824,(R (R Z6853 u4 4) u68 68),Z2824,Z2824⟩⟩,⟨⟨Z681,Z3818,Z681,Z681⟩,⟨Z1483,Z4622,Z1483,Z1483⟩,⟨(R u108 Z2272 108),Z5861,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z2974 121),(R Z6942 u6 6),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R Z4126 u78 78),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1629,(R Z5086 u78 78),Z1629,Z1629⟩,⟨Z2444,Z6536,Z2444,Z2444⟩,⟨Z3199,(R Z7074 u104 104),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3436,Z7502,(R u1 Z44 1)⟩,⟨Z1158,Z4312,Z1158,Z1158⟩,⟨(R u101 Z1891 101),Z5337,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2649,(R (R Z6795 u4 4) u68 68),Z2649,Z2649⟩⟩,⟨⟨(R Z508 u78 78),Z3666,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u27 Z1365 27),Z4514,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2147 108),Z5699,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u120 Z2887 120),(R (R Z6876 u4 4) u68 68),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z747,Z3862,Z747,Z747⟩,⟨Z1510,Z4662,Z1510,Z1510⟩,⟨(R u101 Z2320 101),(R (R Z5984 u4 4) u68 68),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6965 u6 6) u85 85),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z913,(R Z4162 u78 78),Z913,Z913⟩,⟨Z1650,(R Z5127 u78 78),Z1650,Z1650⟩,⟨(R u108 Z2474 108),(R (R (R Z6719 u4 4) u6 6) u68 68),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3233,Z7177,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3512,(R Z7591 u85 85),(R u65 Z130 65)⟩,⟨(R Z1196 u85 85),Z4404,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1910 37),Z5381,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R u120 Z2679 120),(R (R (R Z6813 u4 4) u68 68) u85 85),(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨(R Z586 u4 4),Z3721,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u91 Z1391 91),Z4550,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2193 u44 44),Z5760,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2916 57),(R Z6902 u6 6),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z771,Z3891,Z771,Z771⟩,⟨(R Z1548 u86 86),Z4702,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2376,(R Z6036 u6 6),Z2376,Z2376⟩,⟨(R u57 Z3112 57),(R (R Z6993 u6 6) u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u91 Z964 91),Z4198,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1712,(R Z5152 u78 78),Z1712,Z1712⟩,⟨Z2554,(R (R Z6737 u4 4) u68 68),Z2554,Z2554⟩,⟨Z3271,Z7211,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R Z347 u72 72),Z3574,Z7673,(R Z347 u72 72)⟩,⟨(R u120 Z1234 120),Z4438,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u37 Z1971 37),Z5410,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u101 Z2732 101),(R (R Z6833 u4 4) u68 68),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z628,Z3760,Z628,Z628⟩,⟨(R u91 Z1423 91),Z4586,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2256 108),Z5796,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2941 121),(R Z6923 u6 6),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z787,Z4088,Z787,Z787⟩,⟨(R u91 Z1580 91),(R Z5065 u78 78),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2412,Z6109,Z2412,Z2412⟩,⟨Z3172,(R Z7027 u6 6),Z3172,Z3172⟩⟩,⟨⟨(R Z1014 u4 4),Z4234,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1782,(R Z5176 u78 78),Z1782,Z1782⟩,⟨Z2583,(R (R Z6755 u4 4) u68 68),Z2583,Z2583⟩,⟨(R u120 Z3298 120),Z7287,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3341,Z7406,(R u65 Z25 65)⟩,⟨(R u22 Z1099 22),Z4284,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R (R Z1842 u4 4) u44 44),Z5255,(R (R Z1842 u4 4) u44 44),(R (R Z1842 u4 4) u44 44)⟩,⟨Z2624,(R (R Z6778 u4 4) u68 68),Z2624,Z2624⟩⟩,⟨⟨Z478,Z3633,(R Z7812 u104 104),Z478⟩,⟨Z1349,Z4482,Z1349,Z1349⟩,⟨(R u121 Z2109 121),Z5667,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2831 u56 56),(R (R (R Z6858 u4 4) u68 68) u104 104),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z690,Z3823,Z690,Z690⟩,⟨(R Z1498 u85 85),Z4630,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2276,(R (R (R Z5956 u4 4) u6 6) u68 68),Z2276,Z2276⟩,⟨(R u121 Z2978 121),(R (R Z6946 u6 6) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R Z4138 u78 78),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1634,(R Z5106 u78 78),Z1634,Z1634⟩,⟨Z2455,Z6564,Z2455,Z2455⟩,⟨Z3203,Z7118,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3443,Z7525,(R u65 Z68 65)⟩,⟨Z1169,Z4378,Z1169,Z1169⟩,⟨(R u101 Z1895 101),Z5357,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2656,(R (R Z6800 u4 4) u68 68),Z2656,Z2656⟩⟩,⟨⟨Z512,Z3690,Z512,Z512⟩,⟨(R u27 Z1376 27),Z4522,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u108 Z2155 108),Z5715,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u120 Z2894 120),(R (R Z6881 u4 4) u68 68),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z753,Z3868,Z753,Z753⟩,⟨(R u22 Z1514 22),Z4670,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2332,(R (R Z5993 u4 4) u68 68),Z2332,Z2332⟩,⟨(R Z3073 u44 44),(R Z6971 u6 6),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z925,(R Z4168 u78 78),Z925,Z925⟩,⟨Z1654,(R Z5132 u78 78),Z1654,Z1654⟩,⟨Z2488,(R (R (R (R Z6723 u4 4) u6 6) u68 68) u104 104),Z2488,Z2488⟩,⟨Z3251,Z7188,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3531,(R (R Z7609 u85 85) u104 104),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1201,Z4416,Z1201,Z1201⟩,⟨(R u101 Z1937 101),Z5390,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u120 Z2686 120),(R (R Z6818 u4 4) u68 68),(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3743,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u27 Z1395 27),Z4558,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2198 108),Z5771,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z2926 57),(R Z6906 u6 6),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z775,Z4054,Z775,Z775⟩,⟨(R (R Z1552 u78 78) u86 86),Z4722,(R (R Z1552 u78 78) u86 86),(R (R Z1552 u78 78) u86 86)⟩,⟨(R Z2380 u78 78),(R Z6048 u6 6),(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨(R u121 Z3136 121),(R Z6998 u6 6),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u91 Z973 91),Z4206,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1735,(R Z5158 u78 78),Z1735,Z1735⟩,⟨Z2563,(R (R Z6742 u4 4) u68 68),Z2563,Z2563⟩,⟨Z3280,Z7238,Z3280,Z3280⟩⟩⟩,⟨⟨⟨Z352,Z3579,Z7693,Z352⟩,⟨Z1254,Z4446,Z1254,Z1254⟩,⟨(R u101 Z1996 101),Z5548,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2753,(R (R Z6839 u4 4) u68 68),Z2753,Z2753⟩⟩,⟨⟨Z644,Z3776,Z644,Z644⟩,⟨(R u91 Z1427 91),Z4594,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2260 108),Z5814,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z2946,(R Z6928 u6 6),Z2946,Z2946⟩⟩,⟨⟨(R u8 Z791 8),Z4098,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u91 Z1590 91),(R Z5070 u78 78),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2427,Z6196,Z2427,Z2427⟩,⟨Z3178,(R Z7032 u6 6),Z3178,Z3178⟩⟩,⟨⟨Z1022,Z4248,Z1022,Z1022⟩,⟨Z1791,(R Z5181 u78 78),Z1791,Z1791⟩,⟨Z2587,(R (R Z6760 u4 4) u68 68),Z2587,Z2587⟩,⟨Z3303,Z7297,Z3303,Z3303⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u120 Z3308 120),(R Z7330 u85 85),(R u1 Z4 1)⟩,⟨(R Z1036 u68 68),Z4262,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1811,(R Z5190 u78 78),Z1811,Z1811⟩,⟨Z2592,(R (R Z6765 u4 4) u68 68),Z2592,Z2592⟩⟩,⟨⟨(R u1 Z411 1),Z3595,Z7738,(R u1 Z411 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4460,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u8 Z2018 8),Z5570,(R u8 Z2018 8),(R u8 Z2018 8)⟩,⟨(R u120 Z2781 120),(R (R Z6845 u4 4) u68 68),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R Z669 u78 78),Z3787,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1447,Z4604,Z1447,Z1447⟩,⟨(R u108 Z2265 108),Z5850,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 Z2951 57),(R Z6934 u6 6),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z796,Z4112,Z796,Z796⟩,⟨(R u91 Z1598 91),(R Z5078 u78 78),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2433,Z6341,Z2433,Z2433⟩,⟨Z3188,Z7053,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3413,Z7428,(R u65 Z30 65)⟩,⟨(R u22 Z1108 22),Z4294,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R (R Z1867 u68 68) u104 104),Z5304,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2639,(R (R Z6787 u4 4) u68 68),Z2639,Z2639⟩⟩,⟨⟨Z488,Z3644,Z488,Z488⟩,⟨Z1354,Z4494,Z1354,Z1354⟩,⟨Z2137,Z5677,Z2137,Z2137⟩,⟨(R u120 Z2839 120),(R (R Z6869 u4 4) u68 68),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z724,Z3840,Z724,Z724⟩,⟨Z1503,Z4644,Z1503,Z1503⟩,⟨(R u101 Z2304 101),(R (R Z5970 u4 4) u68 68),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6955 u6 6),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z883,(R Z4148 u78 78),Z883,Z883⟩,⟨Z1642,(R Z5113 u78 78),Z1642,Z1642⟩,⟨(R u108 Z2462 108),Z6672,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3208,Z7135,Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z88,Z3460,Z7554,Z88⟩,⟨Z1181,Z4388,Z1181,Z1181⟩,⟨(R u101 Z1901 101),Z5372,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2667,(R (R Z6805 u4 4) u68 68),Z2667,Z2667⟩⟩,⟨⟨(R u91 Z544 91),Z3707,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1381 91),Z4532,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2160,Z5741,Z2160,Z2160⟩,⟨(R u120 (R Z2906 u104 104) 120),(R (R Z6888 u6 6) u85 85),(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩⟩,⟨⟨Z759,Z3880,Z759,Z759⟩,⟨Z1519,Z4684,Z1519,Z1519⟩,⟨Z2348,(R (R Z6012 u4 4) u68 68),Z2348,Z2348⟩,⟨(R u108 Z3094 108),(R Z6979 u6 6),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z933,(R Z4181 u78 78),Z933,Z933⟩,⟨Z1659,(R Z5138 u78 78),Z1659,Z1659⟩,⟨(R u121 Z2529 121),(R (R (R Z6729 u4 4) u6 6) u68 68),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3262,Z7197,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u78 78),Z3563,Z7646,(R (R Z295 u72 72) u78 78)⟩,⟨(R u8 Z1207 8),Z4424,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R Z1957 u104 104),Z5401,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2697,(R (R Z6824 u4 4) u68 68),Z2697,Z2697⟩⟩,⟨⟨Z603,Z3750,Z603,Z603⟩,⟨(R u27 Z1400 27),Z4568,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2222,Z5778,Z2222,Z2222⟩,⟨(R u121 Z2932 121),(R Z6914 u6 6),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z780,Z4072,Z780,Z780⟩,⟨(R u27 Z1560 27),Z4732,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2392,(R Z6064 u6 6),Z2392,Z2392⟩,⟨(R u121 Z3149 121),(R (R Z7012 u6 6) u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z985,Z4218,Z985,Z985⟩,⟨Z1759,(R Z5164 u78 78),Z1759,Z1759⟩,⟨Z2571,(R (R Z6748 u4 4) u68 68),Z2571,Z2571⟩,⟨Z3291,Z7261,Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3317,Z7348,(R u1 Z18 1)⟩,⟨(R Z1040 u68 68),Z4270,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1815,Z5198,Z1815,Z1815⟩,⟨Z2598,(R (R Z6770 u4 4) u68 68),Z2598,Z2598⟩⟩,⟨⟨(R u65 Z443 65),Z3615,Z7756,(R u65 Z443 65)⟩,⟨Z1328,Z4468,Z1328,Z1328⟩,⟨(R u57 Z2067 57),Z5588,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u120 Z2793 120),(R (R Z6850 u4 4) u68 68),(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨Z675,Z3810,Z675,Z675⟩,⟨Z1470,Z4616,Z1470,Z1470⟩,⟨(R u108 Z2269 108),Z5855,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z2955 57),(R (R Z6938 u6 6) u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z813,Z4120,Z813,Z813⟩,⟨Z1626,(R Z5082 u78 78),Z1626,Z1626⟩,⟨Z2438,(R Z6432 u85 85),Z2438,Z2438⟩,⟨Z3196,(R Z7069 u85 85),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3432,Z7477,(R u65 Z34 65)⟩,⟨Z1151,Z4306,Z1151,Z1151⟩,⟨(R u37 Z1888 37),Z5330,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2645,(R (R Z6791 u4 4) u68 68),Z2645,Z2645⟩⟩,⟨⟨Z505,Z3661,Z505,Z505⟩,⟨Z1358,Z4508,Z1358,Z1358⟩,⟨(R Z2143 u44 44),Z5695,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨Z2850,(R (R Z6873 u4 4) u68 68),Z2850,Z2850⟩⟩,⟨⟨Z733,Z3859,Z733,Z733⟩,⟨Z1507,Z4652,Z1507,Z1507⟩,⟨(R u101 Z2313 101),(R (R (R Z5978 u4 4) u68 68) u85 85),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6961 u6 6) u85 85),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z898,(R Z4156 u78 78),Z898,Z898⟩,⟨Z1647,(R Z5117 u78 78),Z1647,Z1647⟩,⟨(R u108 Z2468 108),(R (R (R Z6716 u4 4) u6 6) u68 68),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3220,Z7165,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3508,(R Z7578 u85 85),(R u65 Z126 65)⟩,⟨Z1193,Z4398,Z1193,Z1193⟩,⟨(R u37 Z1906 37),Z5377,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨(R u120 Z2674 120),(R (R (R Z6809 u4 4) u68 68) u85 85),(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨(R u91 Z557 91),Z3716,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1388 91),Z4544,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2170,Z5754,Z2170,Z2170⟩,⟨(R u120 (R Z2910 u104 104) 120),(R Z6897 u6 6),(R u120 (R Z2910 u104 104) 120),(R u120 (R Z2910 u104 104) 120)⟩⟩,⟨⟨Z765,Z3884,Z765,Z765⟩,⟨Z1533,Z4692,Z1533,Z1533⟩,⟨Z2354,(R Z6032 u6 6),Z2354,Z2354⟩,⟨Z3100,(R Z6986 u6 6),Z3100,Z3100⟩⟩,⟨⟨(R u27 Z941 27),(R Z4188 u78 78),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5149 u78 78),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2547,(R (R Z6733 u4 4) u68 68),Z2547,Z2547⟩,⟨Z3267,Z7205,Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z300,Z3569,(R Z7662 u104 104),Z300⟩,⟨(R u22 (R u8 Z1215 8) 22),Z4432,(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨(R u37 Z1962 37),Z5406,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u37 Z2714 37),(R (R Z6828 u4 4) u68 68),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z612 u68 68),Z3756,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u27 Z1404 27),Z4580,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2253 108),Z5786,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2936 121),(R Z6920 u6 6),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z784,Z4082,Z784,Z784⟩,⟨(R u27 Z1570 27),(R Z5061 u78 78),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2404,(R Z6088 u6 6),Z2404,Z2404⟩,⟨Z3160,(R Z7024 u6 6),Z3160,Z3160⟩⟩,⟨⟨Z1011,Z4228,Z1011,Z1011⟩,⟨Z1763,(R Z5172 u78 78),Z1763,Z1763⟩,⟨Z2578,(R (R Z6752 u4 4) u68 68),Z2578,Z2578⟩,⟨(R u120 Z3295 120),Z7278,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3335,(R Z7374 u104 104),(R u65 Z22 65)⟩,⟨Z1068,Z4278,Z1068,Z1068⟩,⟨Z1821,Z5228,Z1821,Z1821⟩,⟨Z2619,(R (R Z6775 u4 4) u68 68),Z2619,Z2619⟩⟩,⟨⟨Z471,Z3619,(R Z7773 u104 104),Z471⟩,⟨Z1344,Z4476,Z1344,Z1344⟩,⟨(R u121 Z2100 121),Z5615,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z2827 u56 56),(R (R Z6854 u4 4) u68 68),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z683,Z3820,Z683,Z683⟩,⟨(R Z1494 u85 85),Z4624,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u108 Z2273 108),(R (R (R Z5953 u4 4) u6 6) u68 68),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z2975 121),(R Z6943 u6 6),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z826 u78 78),(R Z4128 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1630,(R Z5087 u78 78),Z1630,Z1630⟩,⟨Z2449,(R Z6538 u104 104),Z2449,Z2449⟩,⟨Z3200,Z7076,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3437,Z7512,(R u1 Z45 1)⟩,⟨Z1160,Z4370,Z1160,Z1160⟩,⟨(R u101 Z1892 101),Z5338,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2650,(R (R Z6796 u4 4) u68 68),Z2650,Z2650⟩⟩,⟨⟨Z509,Z3668,Z509,Z509⟩,⟨(R u27 Z1369 27),Z4516,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2148,Z5700,Z2148,Z2148⟩,⟨(R u120 Z2889 120),(R (R Z6877 u4 4) u68 68),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z749,Z3863,Z749,Z749⟩,⟨(R u22 Z1511 22),Z4664,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u101 Z2322 101),(R (R Z5986 u4 4) u68 68),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3052,(R (R Z6966 u6 6) u85 85),Z3052,Z3052⟩⟩,⟨⟨Z918,(R Z4163 u78 78),Z918,Z918⟩,⟨Z1651,(R Z5128 u78 78),Z1651,Z1651⟩,⟨Z2477,(R (R (R Z6720 u4 4) u6 6) u68 68),Z2477,Z2477⟩,⟨Z3234,(R Z7180 u104 104),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3514,(R Z7593 u85 85),(R Z139 u68 68)⟩,⟨(R Z1197 u85 85),Z4410,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1911 37),Z5383,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u120 Z2680 120),(R (R (R Z6814 u4 4) u68 68) u85 85),(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z3722,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u91 Z1392 91),Z4552,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2194 u44 44),Z5767,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2917 57),(R Z6903 u6 6),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z772,Z3930,Z772,Z772⟩,⟨(R Z1549 u78 78),Z4704,(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨(R Z2377 u78 78),(R Z6038 u6 6),(R Z2377 u78 78),(R Z2377 u78 78)⟩,⟨(R u57 Z3117 57),(R Z6995 u6 6),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u91 Z967 91),Z4200,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1726,(R Z5154 u78 78),Z1726,Z1726⟩,⟨Z2557,(R (R Z6738 u4 4) u68 68),Z2557,Z2557⟩,⟨Z3274,(R Z7216 u85 85),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R Z348 u72 72),Z3575,Z7675,(R Z348 u72 72)⟩,⟨(R u120 Z1236 120),Z4440,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u37 Z1972 37),Z5411,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u101 Z2734 101),(R (R Z6834 u4 4) u68 68),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z640,Z3762,Z640,Z640⟩,⟨(R u91 Z1424 91),Z4588,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2257 108),Z5800,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2942 121),(R (R Z6924 u6 6) u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u8 Z788 8),Z4090,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u91 Z1584 91),(R Z5066 u78 78),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2414,(R Z6182 u85 85),Z2414,Z2414⟩,⟨Z3173,(R Z7028 u6 6),Z3173,Z3173⟩⟩,⟨⟨(R Z1015 u4 4),Z4242,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1786,(R Z5177 u78 78),Z1786,Z1786⟩,⟨Z2584,(R (R (R Z6756 u4 4) u68 68) u104 104),Z2584,Z2584⟩,⟨(R u120 Z3299 120),(R Z7294 u85 85),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3382,(R (R Z7415 u85 85) u104 104),(R u65 Z26 65)⟩,⟨(R u22 Z1100 22),Z4286,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u108 Z1846 108),Z5272,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2626,(R (R Z6779 u4 4) u68 68),Z2626,Z2626⟩⟩,⟨⟨Z480,Z3635,Z7836,Z480⟩,⟨Z1350,Z4486,Z1350,Z1350⟩,⟨Z2112,Z5669,Z2112,Z2112⟩,⟨(R u120 Z2833 120),(R (R (R Z6859 u4 4) u68 68) u104 104),(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨(R Z692 u6 6),Z3824,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R Z1499 u85 85),Z4632,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u37 Z2278 37),(R (R Z5958 u4 4) u68 68),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2979 121),(R Z6947 u6 6),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u1 Z836 1),(R Z4140 u78 78),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1635,(R Z5108 u78 78),Z1635,Z1635⟩,⟨(R Z2457 u44 44),Z6584,(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨Z3204,Z7122,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3445,Z7527,(R u65 Z69 65)⟩,⟨Z1170,Z4380,Z1170,Z1170⟩,⟨(R u101 Z1896 101),Z5360,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2657,(R (R Z6801 u4 4) u68 68),Z2657,Z2657⟩⟩,⟨⟨(R u27 Z518 27),Z3691,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1377 27),Z4524,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2156 108),Z5716,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u120 Z2896 120),(R (R Z6882 u4 4) u68 68),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z754,Z3873,Z754,Z754⟩,⟨(R u22 Z1515 22),Z4672,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2333,(R (R Z5994 u4 4) u68 68),Z2333,Z2333⟩,⟨Z3074,(R Z6972 u6 6),Z3074,Z3074⟩⟩,⟨⟨Z929,(R Z4170 u78 78),Z929,Z929⟩,⟨Z1655,(R Z5133 u78 78),Z1655,Z1655⟩,⟨(R u57 Z2490 57),(R (R (R Z6725 u4 4) u6 6) u68 68),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3257,Z7190,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3536,(R Z7620 u85 85),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u22 Z1202 22),Z4418,(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨(R u101 Z1938 101),Z5394,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2688,(R (R Z6819 u4 4) u68 68),Z2688,Z2688⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z3745,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u27 Z1396 27),Z4560,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2201 108),Z5772,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2927 57),(R Z6907 u6 6),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z776,Z4058,Z776,Z776⟩,⟨Z1553,Z4724,Z1553,Z1553⟩,⟨(R Z2381 u78 78),(R (R Z6050 u6 6) u85 85),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u121 Z3137 121),(R Z6999 u6 6),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u91 Z977 91),Z4210,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1737,(R Z5159 u78 78),Z1737,Z1737⟩,⟨Z2565,(R (R Z6743 u4 4) u68 68),Z2565,Z2565⟩,⟨Z3283,Z7239,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u8 Z362 8),Z3589,Z7695,(R u8 Z362 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4448,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z1997 101),Z5550,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2758,(R (R (R Z6840 u4 4) u68 68) u104 104),Z2758,Z2758⟩⟩,⟨⟨Z656,Z3778,Z656,Z656⟩,⟨(R u91 Z1428 91),Z4596,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2261 108),Z5829,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z2947 57),(R Z6929 u6 6),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u8 Z792 8),Z4100,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u91 Z1591 91),(R Z5071 u78 78),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2429,Z6254,Z2429,Z2429⟩,⟨Z3180,Z7037,Z3180,Z3180⟩⟩,⟨⟨Z1026,Z4250,Z1026,Z1026⟩,⟨Z1798,(R Z5182 u78 78),Z1798,Z1798⟩,⟨Z2588,(R (R Z6761 u4 4) u68 68),Z2588,Z2588⟩,⟨(R u120 Z3304 120),(R Z7299 u104 104),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3309,Z7337,(R u1 Z8 1)⟩,⟨Z1037,Z4264,Z1037,Z1037⟩,⟨Z1812,(R Z5191 u78 78),Z1812,Z1812⟩,⟨Z2593,(R (R (R Z6766 u4 4) u68 68) u85 85),Z2593,Z2593⟩⟩,⟨⟨(R u65 Z434 65),Z3596,Z7739,(R u65 Z434 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4462,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u8 Z2029 8),Z5574,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2784,(R (R Z6846 u4 4) u68 68),Z2784,Z2784⟩⟩,⟨⟨Z670,Z3789,Z670,Z670⟩,⟨Z1455,Z4610,Z1455,Z1455⟩,⟨(R u108 Z2266 108),Z5851,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 Z2952 57),(R Z6935 u6 6),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u8 Z797 8),Z4114,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1606,(R Z5079 u78 78),Z1606,Z1606⟩,⟨Z2434,Z6364,Z2434,Z2434⟩,⟨Z3192,Z7057,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3415,(R Z7445 u104 104),(R u65 Z31 65)⟩,⟨(R u22 Z1113 22),Z4296,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u37 Z1875 37),Z5310,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2641,(R (R Z6788 u4 4) u68 68),Z2641,Z2641⟩⟩,⟨⟨Z495,Z3645,Z495,Z495⟩,⟨Z1355,Z4502,Z1355,Z1355⟩,⟨(R Z2138 u44 44),Z5687,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u120 Z2840 120),(R (R Z6870 u4 4) u68 68),(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨Z726,Z3841,Z726,Z726⟩,⟨Z1504,Z4646,Z1504,Z1504⟩,⟨(R u101 Z2307 101),(R (R Z5973 u4 4) u68 68),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6956 u6 6),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z892,(R Z4150 u78 78),Z892,Z892⟩,⟨Z1643,(R Z5114 u78 78),Z1643,Z1643⟩,⟨Z2464,(R (R (R Z6713 u4 4) u6 6) u68 68),Z2464,Z2464⟩,⟨Z3210,Z7158,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3462,(R Z7572 u85 85),(R u1 Z101 1)⟩,⟨Z1182,Z4390,Z1182,Z1182⟩,⟨(R u101 Z1902 101),Z5373,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2668 u56 56),(R (R (R Z6806 u4 4) u68 68) u85 85),(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨(R u91 Z550 91),Z3708,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1382 91),Z4534,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2161,Z5750,Z2161,Z2161⟩,⟨(R u120 Z2907 120),(R Z6890 u6 6),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z760,Z3881,Z760,Z760⟩,⟨(R u22 Z1520 22),Z4686,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2350,(R (R Z6014 u4 4) u68 68),Z2350,Z2350⟩,⟨(R u108 Z3095 108),(R Z6981 u6 6),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨(R Z934 u86 86),(R Z4182 u78 78),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5141 u78 78),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2537,(R (R (R Z6730 u4 4) u6 6) u68 68),Z2537,Z2537⟩,⟨Z3263,Z7198,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u86 86),Z3564,Z7648,(R (R Z296 u72 72) u86 86)⟩,⟨(R u8 Z1209 8),Z4426,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u37 Z1959 37),Z5402,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u37 Z2703 37),(R (R Z6825 u4 4) u68 68),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u108 Z604 108),Z3752,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u27 Z1401 27),Z4570,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2250 108),Z5780,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2933 121),(R Z6917 u6 6),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z781,Z4074,Z781,Z781⟩,⟨(R u27 Z1564 27),Z5014,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2394,(R (R Z6072 u6 6) u104 104),Z2394,Z2394⟩,⟨(R u121 Z3150 121),(R (R Z7015 u6 6) u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z989,Z4220,Z989,Z989⟩,⟨Z1760,(R Z5165 u78 78),Z1760,Z1760⟩,⟨Z2573,(R (R Z6749 u4 4) u68 68),Z2573,Z2573⟩,⟨(R u120 Z3292 120),Z7263,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3326,Z7356,(R u65 Z19 65)⟩,⟨(R Z1041 u68 68),Z4272,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1817,Z5201,Z1817,Z1817⟩,⟨Z2600,(R (R (R Z6771 u4 4) u68 68) u104 104),Z2600,Z2600⟩⟩,⟨⟨(R u65 Z450 65),Z3616,Z7759,(R u65 Z450 65)⟩,⟨Z1329,Z4470,Z1329,Z1329⟩,⟨(R u57 Z2070 57),Z5596,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R Z2804 u86 86),(R (R Z6851 u4 4) u68 68),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨Z677,Z3811,Z677,Z677⟩,⟨Z1476,Z4618,Z1476,Z1476⟩,⟨(R u108 Z2270 108),Z5856,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u57 Z2956 57),(R Z6940 u6 6),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z822,(R Z4122 u78 78),Z822,Z822⟩,⟨Z1627,(R Z5083 u78 78),Z1627,Z1627⟩,⟨Z2439,Z6456,Z2439,Z2439⟩,⟨Z3197,Z7071,Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z35,Z3433,(R Z7490 u85 85),Z35⟩,⟨Z1152,Z4308,Z1152,Z1152⟩,⟨(R u101 Z1889 101),Z5333,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2646,(R (R (R Z6793 u4 4) u68 68) u85 85),Z2646,Z2646⟩⟩,⟨⟨(R Z506 u78 78),Z3663,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u27 Z1363 27),Z4510,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2144 108),Z5696,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2858,(R (R Z6874 u4 4) u68 68),Z2858,Z2858⟩⟩,⟨⟨Z735,Z3860,Z735,Z735⟩,⟨(R u22 Z1508 22),Z4654,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u101 Z2316 101),(R (R (R Z5980 u4 4) u68 68) u85 85),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z6962 u6 6) u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u22 Z901 22),(R Z4158 u78 78),(R u22 Z901 22),(R u22 Z901 22)⟩,⟨Z1648,(R Z5124 u78 78),Z1648,Z1648⟩,⟨Z2471,(R (R (R Z6717 u4 4) u6 6) u68 68),Z2471,Z2471⟩,⟨Z3221,Z7173,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3509,(R Z7588 u85 85),(R u65 Z127 65)⟩,⟨Z1194,Z4400,Z1194,Z1194⟩,⟨(R u37 Z1907 37),Z5379,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2675,(R (R (R (R Z6810 u4 4) u68 68) u85 85) u104 104),Z2675,Z2675⟩⟩,⟨⟨Z560,Z3718,Z560,Z560⟩,⟨(R u91 Z1389 91),Z4546,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2181,Z5758,Z2181,Z2181⟩,⟨(R u120 (R Z2911 u104 104) 120),(R Z6900 u6 6),(R u120 (R Z2911 u104 104) 120),(R u120 (R Z2911 u104 104) 120)⟩⟩,⟨⟨Z768,Z3885,Z768,Z768⟩,⟨Z1539,Z4698,Z1539,Z1539⟩,⟨Z2355,(R Z6033 u6 6),Z2355,Z2355⟩,⟨Z3105,(R Z6988 u6 6),Z3105,Z3105⟩⟩,⟨⟨(R u27 Z945 27),Z4190,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5150 u78 78),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2551,(R (R Z6734 u4 4) u68 68),Z2551,Z2551⟩,⟨Z3268,(R Z7207 u104 104),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3570,(R Z7663 u104 104),(R u8 Z308 8)⟩,⟨(R u8 Z1218 8),Z4434,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u37 Z1969 37),Z5407,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u37 Z2716 37),(R (R Z6829 u4 4) u68 68),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨Z618,Z3757,Z618,Z618⟩,⟨(R u91 Z1421 91),Z4582,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2254 108),Z5787,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2939 121),(R Z6921 u6 6),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u8 Z785 8),Z4084,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u27 Z1571 27),(R Z5063 u78 78),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2406,(R Z6092 u6 6),Z2406,Z2406⟩,⟨Z3161,(R Z7025 u6 6),Z3161,Z3161⟩⟩,⟨⟨(R Z1012 u4 4),Z4230,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨Z1765,(R Z5173 u78 78),Z1765,Z1765⟩,⟨Z2579,(R (R Z6753 u4 4) u68 68),Z2579,Z2579⟩,⟨Z3296,Z7279,Z3296,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3337,(R Z7398 u85 85),(R u65 Z23 65)⟩,⟨(R u22 Z1096 22),Z4280,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1824,Z5232,Z1824,Z1824⟩,⟨Z2621,(R (R Z6776 u4 4) u68 68),Z2621,Z2621⟩⟩,⟨⟨Z472,Z3620,Z7791,Z472⟩,⟨Z1345,Z4478,Z1345,Z1345⟩,⟨(R u121 Z2102 121),Z5616,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2829 u56 56),(R (R Z6855 u4 4) u68 68),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z684,Z3821,Z684,Z684⟩,⟨(R Z1495 u85 85),Z4626,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u108 Z2274 108),(R (R (R Z5954 u4 4) u6 6) u68 68),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z2976 121),(R Z6944 u6 6),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R Z4134 u78 78),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1631,(R Z5103 u78 78),Z1631,Z1631⟩,⟨Z2450,Z6552,Z2450,Z2450⟩,⟨Z3201,Z7077,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3439,(R Z7514 u104 104),(R u65 Z66 65)⟩,⟨Z1164,Z4372,Z1164,Z1164⟩,⟨(R u101 Z1893 101),Z5353,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2651,(R (R Z6797 u4 4) u68 68),Z2651,Z2651⟩⟩,⟨⟨(R Z510 u78 78),Z3670,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u27 Z1372 27),Z4518,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2150,Z5705,Z2150,Z2150⟩,⟨(R u120 Z2890 120),(R (R Z6878 u4 4) u68 68),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z751,Z3864,Z751,Z751⟩,⟨Z1512,Z4666,Z1512,Z1512⟩,⟨Z2325,(R (R Z5988 u4 4) u68 68),Z2325,Z2325⟩,⟨Z3063,(R (R Z6967 u6 6) u85 85),Z3063,Z3063⟩⟩,⟨⟨Z923,(R Z4164 u78 78),Z923,Z923⟩,⟨Z1652,(R Z5129 u78 78),Z1652,Z1652⟩,⟨(R u108 Z2480 108),(R (R (R Z6721 u4 4) u6 6) u68 68),(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3236,Z7182,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3515,(R Z7595 u85 85),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1198 u85 85),Z4412,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1913 37),Z5387,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u120 Z2684 120),(R (R (R Z6815 u4 4) u68 68) u85 85),(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R Z588 u44 44),Z3724,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1393 91),Z4554,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2195 u44 44),Z5768,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2918 57),(R (R Z6904 u6 6) u85 85),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z773,(R Z4050 u78 78),Z773,Z773⟩,⟨(R (R Z1550 u78 78) u86 86),Z4706,(R (R Z1550 u78 78) u86 86),(R (R Z1550 u78 78) u86 86)⟩,⟨(R Z2378 u78 78),(R Z6040 u6 6),(R Z2378 u78 78),(R Z2378 u78 78)⟩,⟨(R u57 Z3118 57),(R Z6996 u6 6),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u91 Z970 91),Z4202,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1733,(R Z5155 u78 78),Z1733,Z1733⟩,⟨Z2560,(R (R Z6739 u4 4) u68 68),Z2560,Z2560⟩,⟨Z3276,Z7228,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R Z349 u72 72),Z3577,Z7688,(R Z349 u72 72)⟩,⟨(R u120 Z1245 120),Z4442,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u37 Z1974 37),Z5415,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u101 Z2738 101),(R (R Z6836 u4 4) u68 68),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z642,Z3763,Z642,Z642⟩,⟨(R u91 Z1425 91),Z4590,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2258 108),Z5805,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2943 121),(R Z6926 u6 6),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z789,Z4094,Z789,Z789⟩,⟨(R u91 Z1585 91),(R Z5067 u78 78),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2415,Z6191,Z2415,Z2415⟩,⟨Z3174,(R Z7030 u6 6),Z3174,Z3174⟩⟩,⟨⟨Z1016,Z4244,Z1016,Z1016⟩,⟨Z1787,(R Z5178 u78 78),Z1787,Z1787⟩,⟨Z2585,(R (R Z6758 u4 4) u68 68),Z2585,Z2585⟩,⟨Z3300,Z7295,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3384,(R Z7417 u85 85),(R u65 Z27 65)⟩,⟨(R u22 Z1102 22),Z4288,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1847,Z5274,Z1847,Z1847⟩,⟨Z2630,(R (R (R Z6780 u4 4) u68 68) u85 85),Z2630,Z2630⟩⟩,⟨⟨Z481,Z3637,Z7846,Z481⟩,⟨Z1351,Z4488,Z1351,Z1351⟩,⟨Z2117,Z5670,Z2117,Z2117⟩,⟨(R u120 Z2834 120),(R (R (R Z6860 u4 4) u68 68) u104 104),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z694,Z3830,Z694,Z694⟩,⟨Z1500,Z4638,Z1500,Z1500⟩,⟨(R u37 Z2285 37),(R (R Z5963 u4 4) u68 68),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2980 121),(R Z6948 u6 6),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u65 Z859 65),(R Z4142 u78 78),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1636,(R Z5109 u78 78),Z1636,Z1636⟩,⟨(R Z2458 u44 44),Z6588,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3205,Z7128,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3446,(R Z7541 u104 104),(R u65 Z70 65)⟩,⟨Z1173,Z4382,Z1173,Z1173⟩,⟨(R u101 Z1897 101),Z5361,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2661,(R (R Z6802 u4 4) u68 68),Z2661,Z2661⟩⟩,⟨⟨(R u27 Z522 27),Z3692,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1378 91),Z4526,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2157 108),Z5735,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u120 Z2898 120),(R Z6884 u6 6),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z755,Z3874,Z755,Z755⟩,⟨Z1516,Z4674,Z1516,Z1516⟩,⟨Z2341,(R (R Z5996 u4 4) u68 68),Z2341,Z2341⟩,⟨(R Z3075 u44 44),(R Z6973 u6 6),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R Z930 u86 86),(R Z4172 u78 78),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1656,(R Z5135 u78 78),Z1656,Z1656⟩,⟨(R u121 Z2516 121),(R (R (R Z6726 u4 4) u6 6) u68 68),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3258,Z7191,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3538,(R Z7629 u85 85),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u22 Z1203 22),Z4419,(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R u101 Z1939 101),Z5395,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u120 Z2690 120),(R (R Z6820 u4 4) u68 68),(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨Z592,Z3746,Z592,Z592⟩,⟨(R u27 Z1397 27),Z4562,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2203 108),Z5773,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2929 57),(R (R Z6909 u6 6) u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z777,Z4060,Z777,Z777⟩,⟨(R u27 Z1554 27),Z4726,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2382,(R (R Z6052 u6 6) u85 85),Z2382,Z2382⟩,⟨(R u121 Z3138 121),(R (R Z7001 u6 6) u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u91 Z979 91),Z4212,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1750,(R Z5160 u78 78),Z1750,Z1750⟩,⟨Z2567,(R (R Z6744 u4 4) u68 68),Z2567,Z2567⟩,⟨(R Z3285 u56 56),Z7242,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨(R u8 Z363 8),Z3591,Z7696,(R u8 Z363 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4450,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z1998 101),Z5552,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u22 Z2771 22),(R (R Z6842 u4 4) u68 68),(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨(R Z665 u78 78),Z3780,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u91 Z1429 91),Z4598,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2262 108),Z5841,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z2948 57),(R Z6931 u6 6),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z793,Z4102,Z793,Z793⟩,⟨(R u91 Z1592 91),(R Z5072 u78 78),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2430,Z6276,Z2430,Z2430⟩,⟨Z3181,Z7038,Z3181,Z3181⟩⟩,⟨⟨Z1028,Z4252,Z1028,Z1028⟩,⟨Z1799,(R Z5184 u78 78),Z1799,Z1799⟩,⟨Z2589,(R (R Z6762 u4 4) u68 68),Z2589,Z2589⟩,⟨(R u120 Z3305 120),Z7302,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u120 Z3310 120),Z7341,(R u1 Z9 1)⟩,⟨(R Z1038 u68 68),Z4266,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1813,(R Z5192 u78 78),Z1813,Z1813⟩,⟨Z2594,(R (R Z6767 u4 4) u68 68),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z437 65),Z3613,(R Z7745 u104 104),(R u65 Z437 65)⟩,⟨Z1307,Z4464,Z1307,Z1307⟩,⟨(R Z2032 u56 56),Z5576,(R Z2032 u56 56),(R Z2032 u56 56)⟩,⟨(R u120 Z2790 120),(R (R Z6847 u4 4) u68 68),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z672,Z3792,Z672,Z672⟩,⟨Z1461,Z4612,Z1461,Z1461⟩,⟨(R u108 Z2267 108),Z5852,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 Z2953 57),(R Z6936 u6 6),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z809,Z4116,Z809,Z809⟩,⟨Z1621,(R Z5080 u78 78),Z1621,Z1621⟩,⟨Z2435,(R Z6370 u104 104),Z2435,Z2435⟩,⟨Z3193,Z7062,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3417,(R Z7462 u104 104),(R u65 Z32 65)⟩,⟨(R u22 (R Z1121 u6 6) 22),Z4302,(R u22 (R Z1121 u6 6) 22),(R u22 (R Z1121 u6 6) 22)⟩,⟨(R u37 Z1876 37),Z5311,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2642,(R (R Z6789 u4 4) u68 68),Z2642,Z2642⟩⟩,⟨⟨Z499,Z3649,Z499,Z499⟩,⟨Z1356,Z4504,Z1356,Z1356⟩,⟨(R Z2140 u44 44),Z5690,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u120 Z2841 120),(R (R Z6871 u4 4) u68 68),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z728,Z3854,Z728,Z728⟩,⟨(R u22 Z1505 22),Z4648,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u101 Z2310 101),(R (R Z5974 u4 4) u68 68),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z6959 u6 6) u85 85),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u22 Z894 22),(R Z4152 u78 78),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1644,(R Z5115 u78 78),Z1644,Z1644⟩,⟨Z2465,(R (R (R Z6714 u4 4) u6 6) u68 68),Z2465,Z2465⟩,⟨Z3211,Z7162,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3463,(R Z7573 u85 85),(R u1 Z103 1)⟩,⟨Z1183,Z4394,Z1183,Z1183⟩,⟨(R u101 Z1903 101),Z5375,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2670 u56 56),(R (R (R Z6807 u4 4) u68 68) u85 85),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R u91 Z554 91),Z3713,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1383 91),Z4536,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2163,Z5751,Z2163,Z2163⟩,⟨(R u120 (R Z2908 u104 104) 120),(R Z6891 u6 6),(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨Z761,Z3882,Z761,Z761⟩,⟨Z1527,Z4688,Z1527,Z1527⟩,⟨Z2351,(R (R Z6018 u4 4) u68 68),Z2351,Z2351⟩,⟨(R u108 Z3097 108),(R Z6982 u6 6),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R Z935 u86 86),(R Z4184 u78 78),(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5146 u78 78),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2541,(R (R Z6731 u4 4) u68 68),Z2541,Z2541⟩,⟨Z3264,(R Z7202 u85 85),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),Z3566,Z7656,(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨(R u22 Z1212 22),Z4428,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u37 Z1960 37),Z5403,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u37 Z2710 37),(R (R Z6826 u4 4) u68 68),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R u108 Z607 108),Z3754,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u27 Z1402 27),Z4572,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2251 108),Z5781,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2934 121),(R Z6918 u6 6),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u8 Z782 8),Z4078,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u27 Z1565 27),Z5020,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2401,(R Z6080 u6 6),Z2401,Z2401⟩,⟨Z3155,(R Z7022 u6 6),Z3155,Z3155⟩⟩,⟨⟨Z993,Z4222,Z993,Z993⟩,⟨Z1761,(R Z5169 u78 78),Z1761,Z1761⟩,⟨Z2574,(R (R Z6750 u4 4) u68 68),Z2574,Z2574⟩,⟨Z3293,(R Z7266 u104 104),Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3331,Z7358,(R u65 Z20 65)⟩,⟨(R u22 Z1043 22),Z4274,(R u22 Z1043 22),(R u22 Z1043 22)⟩,⟨Z1818,Z5205,Z1818,Z1818⟩,⟨Z2616,(R (R Z6773 u4 4) u68 68),Z2616,Z2616⟩⟩,⟨⟨Z455,Z3617,Z7763,Z455⟩,⟨Z1330,Z4472,Z1330,Z1330⟩,⟨(R u121 Z2093 121),Z5600,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2806,(R (R Z6852 u4 4) u68 68),Z2806,Z2806⟩⟩,⟨⟨Z678,Z3816,Z678,Z678⟩,⟨Z1477,Z4620,Z1477,Z1477⟩,⟨(R u108 Z2271 108),Z5860,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z2973 121),(R Z6941 u6 6),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R Z4124 u78 78),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1628,(R Z5085 u78 78),Z1628,Z1628⟩,⟨Z2443,Z6516,Z2443,Z2443⟩,⟨Z3198,Z7072,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3434,(R Z7491 u85 85),(R u1 Z43 1)⟩,⟨Z1154,Z4310,Z1154,Z1154⟩,⟨(R u101 Z1890 101),Z5334,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2647,(R (R Z6794 u4 4) u68 68),Z2647,Z2647⟩⟩,⟨⟨(R Z507 u78 78),Z3665,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u27 Z1364 27),Z4512,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2145 108),Z5697,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u120 Z2886 120),(R (R Z6875 u4 4) u68 68),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z739,Z3861,Z739,Z739⟩,⟨(R u22 Z1509 22),Z4656,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u101 Z2317 101),(R (R Z5982 u4 4) u68 68),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z6963 u6 6) u85 85) u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z911,(R Z4160 u78 78),Z911,Z911⟩,⟨Z1649,(R Z5125 u78 78),Z1649,Z1649⟩,⟨(R u108 Z2473 108),(R (R (R (R Z6718 u4 4) u6 6) u68 68) u85 85),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3232,Z7176,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3510,(R (R Z7589 u85 85) u104 104),(R u65 Z129 65)⟩,⟨(R Z1195 u85 85),Z4402,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1908 37),Z5380,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R u120 Z2678 120),(R (R (R Z6812 u4 4) u68 68) u85 85),(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨Z565,Z3719,Z565,Z565⟩,⟨(R u91 Z1390 91),Z4548,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2191 u44 44),Z5759,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u57 Z2915 57),(R Z6901 u6 6),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z770,Z3886,Z770,Z770⟩,⟨(R (R Z1547 u78 78) u86 86),Z4700,(R (R Z1547 u78 78) u86 86),(R (R Z1547 u78 78) u86 86)⟩,⟨Z2367,(R Z6034 u6 6),Z2367,Z2367⟩,⟨(R u57 Z3106 57),(R Z6992 u6 6),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u27 Z954 27),Z4192,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5151 u78 78),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2553,(R (R (R Z6735 u4 4) u68 68) u85 85),Z2553,Z2553⟩,⟨Z3270,Z7209,Z3270,Z3270⟩⟩⟩,⟨⟨⟨Z326,Z3572,(R Z7664 u104 104),Z326⟩,⟨Z1232,Z4436,Z1232,Z1232⟩,⟨(R u37 Z1970 37),Z5409,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u101 Z2729 101),(R (R (R Z6831 u4 4) u68 68) u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z621,Z3758,Z621,Z621⟩,⟨(R u91 Z1422 91),Z4584,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2255 108),Z5788,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2940 121),(R Z6922 u6 6),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u8 Z786 8),Z4086,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u27 Z1572 27),(R Z5064 u78 78),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2407,(R Z6096 u6 6),Z2407,Z2407⟩,⟨Z3170,(R Z7026 u6 6),Z3170,Z3170⟩⟩,⟨⟨(R Z1013 u4 4),Z4232,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨Z1773,(R Z5175 u78 78),Z1773,Z1773⟩,⟨Z2580,(R (R Z6754 u4 4) u68 68),Z2580,Z2580⟩,⟨Z3297,Z7280,Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3339,(R Z7403 u104 104),(R u65 Z24 65)⟩,⟨(R u22 Z1097 22),Z4282,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1830,Z5251,Z1830,Z1830⟩,⟨Z2623,(R (R Z6777 u4 4) u68 68),Z2623,Z2623⟩⟩,⟨⟨Z475,Z3632,(R Z7809 u104 104),Z475⟩,⟨Z1347,Z4480,Z1347,Z1347⟩,⟨(R u121 Z2106 121),Z5661,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2830 u56 56),(R (R (R Z6857 u4 4) u68 68) u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z687,Z3822,Z687,Z687⟩,⟨Z1496,Z4628,Z1496,Z1496⟩,⟨(R u108 Z2275 108),(R (R (R Z5955 u4 4) u6 6) u68 68),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z2977 121),(R Z6945 u6 6),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z828 u72 72),(R Z4136 u78 78),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1632,(R Z5105 u78 78),Z1632,Z1632⟩,⟨Z2451,Z6556,Z2451,Z2451⟩,⟨Z3202,Z7112,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3441,Z7518,(R u65 Z67 65)⟩,⟨Z1167,Z4374,Z1167,Z1167⟩,⟨(R u101 Z1894 101),Z5356,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2655,(R (R (R Z6798 u4 4) u68 68) u104 104),Z2655,Z2655⟩⟩,⟨⟨(R Z511 u78 78),Z3689,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u27 Z1374 27),Z4520,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2154 108),Z5714,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u120 Z2892 120),(R (R Z6880 u4 4) u68 68),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z752,Z3866,Z752,Z752⟩,⟨Z1513,Z4668,Z1513,Z1513⟩,⟨Z2329,(R (R Z5990 u4 4) u68 68),Z2329,Z2329⟩,⟨Z3070,(R (R Z6968 u6 6) u85 85),Z3070,Z3070⟩⟩,⟨⟨Z924,(R Z4166 u78 78),Z924,Z924⟩,⟨Z1653,(R Z5131 u78 78),Z1653,Z1653⟩,⟨(R Z2485 u104 104),(R (R (R Z6722 u4 4) u6 6) u68 68),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3245,Z7184,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3525,(R Z7601 u85 85),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1200 u85 85),Z4414,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1936 101),Z5388,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u120 Z2685 120),(R (R (R Z6816 u4 4) u68 68) u85 85),(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3742,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1394,Z4556,Z1394,Z1394⟩,⟨(R u108 Z2197 108),Z5769,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2924 57),(R Z6905 u6 6),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z774,(R Z4052 u78 78),Z774,Z774⟩,⟨(R (R Z1551 u78 78) u86 86),Z4708,(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R Z2379 u78 78),(R Z6044 u6 6),(R Z2379 u78 78),(R Z2379 u78 78)⟩,⟨(R u121 Z3132 121),(R Z6997 u6 6),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u91 Z971 91),Z4204,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1734,(R Z5156 u78 78),Z1734,Z1734⟩,⟨Z2562,(R (R (R Z6740 u4 4) u68 68) u104 104),Z2562,Z2562⟩,⟨Z3277,Z7232,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R Z350 u72 72),Z3578,Z7691,(R Z350 u72 72)⟩,⟨(R (R Z1248 u72 72) u86 86),Z4444,(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨(R u101 Z1995 101),Z5417,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u101 Z2740 101),(R (R Z6838 u4 4) u68 68),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z643,Z3775,Z643,Z643⟩,⟨(R u91 Z1426 91),Z4592,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2259 108),Z5809,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2945 121),(R Z6927 u6 6),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z790,Z4096,Z790,Z790⟩,⟨(R u91 Z1586 91),(R Z5068 u78 78),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2418,Z6194,Z2418,Z2418⟩,⟨Z3177,(R Z7031 u6 6),Z3177,Z3177⟩⟩,⟨⟨Z1019,Z4246,Z1019,Z1019⟩,⟨Z1788,(R Z5180 u78 78),Z1788,Z1788⟩,⟨Z2586,(R (R Z6759 u4 4) u68 68),Z2586,Z2586⟩,⟨(R u120 Z3301 120),Z7296,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3390,(R Z7418 u85 85),(R u65 Z28 65)⟩,⟨(R u22 Z1104 22),Z4290,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R u108 Z1852 108),Z5278,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2632,(R (R Z6781 u4 4) u68 68),Z2632,Z2632⟩⟩,⟨⟨Z484,Z3639,Z484,Z484⟩,⟨Z1352,Z4490,Z1352,Z1352⟩,⟨Z2122,Z5671,Z2122,Z2122⟩,⟨(R u120 Z2837 120),(R (R (R Z6861 u4 4) u68 68) u104 104),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R Z695 u6 6),Z3833,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1501,Z4640,Z1501,Z1501⟩,⟨(R u37 Z2290 37),(R (R Z5964 u4 4) u68 68),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2981 121),(R Z6949 u6 6),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z866 65),(R Z4144 u78 78),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1640,(R Z5110 u78 78),Z1640,Z1640⟩,⟨(R Z2460 u44 44),(R Z6608 u104 104),(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3206,Z7131,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3449,(R Z7543 u104 104),(R u65 Z71 65)⟩,⟨Z1174,Z4384,Z1174,Z1174⟩,⟨(R u101 Z1898 101),Z5366,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2662,(R (R Z6803 u4 4) u68 68),Z2662,Z2662⟩⟩,⟨⟨(R u27 Z531 27),Z3694,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1379 91),Z4528,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2158 108),Z5736,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u120 Z2900 120),(R Z6885 u6 6),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z757,Z3875,Z757,Z757⟩,⟨(R u22 Z1517 22),Z4676,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2342,(R (R (R Z5998 u4 4) u68 68) u104 104),Z2342,Z2342⟩,⟨(R Z3076 u44 44),(R Z6976 u6 6),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R Z931 u86 86),(R Z4178 u78 78),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1657,(R Z5136 u78 78),Z1657,Z1657⟩,⟨(R u121 Z2523 121),(R (R (R Z6727 u4 4) u6 6) u68 68),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3259,Z7192,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3539,Z7643,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u22 (R u8 Z1204 8) 22),Z4420,(R u22 (R u8 Z1204 8) 22),(R u22 (R u8 Z1204 8) 22)⟩,⟨(R u101 Z1940 101),Z5398,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u120 Z2691 120),(R (R (R Z6821 u4 4) u68 68) u104 104),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R u108 Z595 108),Z3747,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1398 27),Z4564,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2205 108),Z5774,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2930 121),(R Z6911 u6 6),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z778,Z4066,Z778,Z778⟩,⟨(R u27 Z1558 27),Z4728,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2388,(R Z6056 u6 6),Z2388,Z2388⟩,⟨(R u121 Z3143 121),(R Z7003 u6 6),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u91 Z980 91),Z4214,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1751,(R Z5162 u78 78),Z1751,Z1751⟩,⟨Z2568,(R (R Z6745 u4 4) u68 68),Z2568,Z2568⟩,⟨(R Z3288 u56 56),Z7244,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u8 Z373 8),Z3593,Z7735,(R u8 Z373 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4452,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z1999 101),Z5557,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2774 u56 56),(R (R Z6843 u4 4) u68 68),(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨(R Z666 u78 78),Z3784,(R Z666 u78 78),(R Z666 u78 78)⟩,⟨(R u91 Z1430 91),Z4600,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2263 108),Z5844,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z2949 57),(R Z6932 u6 6),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u8 Z794 8),Z4104,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u91 Z1596 91),(R Z5074 u78 78),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2431,(R Z6297 u85 85),Z2431,Z2431⟩,⟨Z3183,Z7042,Z3183,Z3183⟩⟩,⟨⟨Z1030,Z4258,Z1030,Z1030⟩,⟨Z1800,(R Z5185 u78 78),Z1800,Z1800⟩,⟨Z2590,(R (R Z6763 u4 4) u68 68),Z2590,Z2590⟩,⟨Z3306,Z7303,Z3306,Z3306⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38984 ok38984)
