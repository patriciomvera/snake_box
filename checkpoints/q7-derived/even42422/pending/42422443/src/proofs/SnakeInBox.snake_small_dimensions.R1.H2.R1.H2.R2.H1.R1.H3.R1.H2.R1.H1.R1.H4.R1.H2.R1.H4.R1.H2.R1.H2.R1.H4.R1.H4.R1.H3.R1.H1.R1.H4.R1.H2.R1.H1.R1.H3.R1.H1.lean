import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s37430 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139104664527069) (lf 8781442890692871716878) (lf 155653)) (node (lf 1333096279248805926) (lf 1008913529116033048) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 141300197728433) (lf 1117019164512288870) (lf 141300197728433) (lf 141300197728433)) (node (lf 70925010329681) (lf 963875880890449984) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 3154370575) (lf 9482770506747171569856) (lf 990888681219162154) (lf 3154370575)) (node (lf 855780697969049742) (lf 1135014319085289502) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 745549) (lf 8486285986010308657180) (lf 745549) (lf 745549)) (node (lf 128108608643271) (lf 14765416540) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1253525) (lf 3506485) (lf 1253525) (lf 1253525)) (node (lf 93696104730989123072213014) (lf 864790093830291508) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1008921229322191048) (lf 7084360459103108497438) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 110620845065368920025317422) (lf 108861181181966) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 4362330137) (lf 3375461) (lf 4362330137) (lf 4362330137)) (node (lf 68723839311925) (lf 1008916280780783688) (lf 68723839311925) (lf 68723839311925)) (node (lf 1117015867253129368) (lf 9150422824656682041388) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16443547829) (lf 15570698288) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1204363) (lf 141304358985951) (lf 7231817312605183361044) (lf 1204363)) (node (lf 15637881001) (lf 878296495806578716) (lf 15637881001) (lf 15637881001)) (node (lf 1613893) (lf 8412426949922274918424) (lf 1613893) (lf 1613893)) (node (lf 17248821457) (lf 8412724220483030745172) (lf 17248821457) (lf 17248821457))) (node (node (lf 5570256915) (lf 3211535) (lf 8191291214212866113584) (lf 5570256915)) (node (lf 35737416605737) (lf 1026927928699289640) (lf 35737416605737) (lf 35737416605737)) (node (lf 1925315) (lf 9371783744745506291740) (lf 1925315) (lf 1925315)) (node (lf 128108608430249) (lf 1153019920428040206) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 8043618171440365453450) (lf 3350935) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1515577) (lf 1116991672963498036) (lf 1515577) (lf 1515577)) (node (lf 12544308438262509879364) (lf 9371954882630858309662) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 62129856716849) (lf 120956211920916) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1335331) (lf 3211631) (lf 1335331) (lf 1335331)) (node (lf 139100906021037) (lf 1026937272601968724) (lf 139100906021037) (lf 139100906021037)) (node (lf 16846151899) (lf 8265105209906579554348) (lf 16846151899) (lf 16846151899)) (node (lf 141303956283625) (lf 15570862148) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 13221798021) (lf 70927023841393) (lf 8191237155624174780436) (lf 13221798021)) (node (lf 33538393350181) (lf 1035935127148740636) (lf 33538393350181) (lf 33538393350181)) (node (lf 98531217821735768226848834) (lf 9297870667660967264284) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13134604257418382426180) (lf 9298276029010826690656) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 83418980840614172431630340) (lf 3244315) (lf 8191246189211708604484) (lf 83418980840614172431630340)) (node (lf 97318457409704) (lf 954870334929666092) (lf 97318457409704) (lf 97318457409704)) (node (lf 15906480325) (lf 9371909845535072895004) (lf 15906480325) (lf 15906480325)) (node (lf 7449960491) (lf 1112510066051481648) (lf 7449960491) (lf 7449960491))) (node (node (lf 121508719730837) (lf 3195211) (lf 121508719730837) (lf 121508719730837)) (node (lf 12953526425) (lf 102263910432826) (lf 12953526425) (lf 12953526425)) (node (lf 1761367) (lf 7895990182247599030312) (lf 1761367) (lf 1761367)) (node (lf 2007267) (lf 129752707727386) (lf 2007267) (lf 2007267))) (node (node (lf 99517145063587) (lf 3424633) (lf 99517145063587) (lf 99517145063587)) (node (lf 9298010295745849426076) (lf 117660831318102) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 123709890928797) (lf 9297996778346138517550) (lf 123709890928797) (lf 123709890928797)) (node (lf 17114816747) (lf 140751448047696) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 13490135173) (lf 70926621089857) (lf 7231916400593078714404) (lf 13490135173)) (node (lf 34637904994347) (lf 864777999202385950) (lf 34637904994347) (lf 34637904994347)) (node (lf 128107132035271) (lf 6862963500321660567580) (lf 128107132035271) (lf 128107132035271)) (node (lf 134706081079493) (lf 1466410) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 5838675991) (lf 3522857) (lf 8781650087062056714310) (lf 5838675991)) (node (lf 93091568025198314593337380) (lf 954870335063883822) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16040730831) (lf 9372062967922403770396) (lf 16040730831) (lf 16040730831)) (node (lf 110016824881924623227781164) (lf 990906279244038224) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 105014032031887) (lf 3539291) (lf 105014032031887) (lf 105014032031887)) (node (lf 9224227824150620029082) (lf 1026926277485690944) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711868617) (lf 9298275998224501112872) (lf 16711868617) (lf 16711868617)) (node (lf 8121131093) (lf 12616957994) (lf 8121131093) (lf 8121131093))) (node (node (lf 6912598055) (lf 3441023) (lf 6912598055) (lf 6912598055)) (node (lf 12819325103) (lf 1135030264486920288) (lf 12819325103) (lf 12819325103)) (node (lf 105785658228184424664121374) (lf 864793390553235514) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 114852675792889672658288700) (lf 7231790287708884205582) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 548883) (lf 9445872513900345131228) (lf 1044942875219492878) (lf 548883)) (node (lf 11879653543) (lf 83572212760600) (lf 11879653543) (lf 11879653543)) (node (lf 1153027620231151800) (lf 136348770959472) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6510321745) (lf 9371954901322555981888) (lf 6510321745) (lf 6510321745))) (node (node (lf 927828394254614662) (lf 3162371) (lf 127556502716458) (lf 927828394254614662)) (node (lf 8781505959783715618958) (lf 878296496611885096) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 876635) (lf 9371729701549977747484) (lf 876635) (lf 876635)) (node (lf 128108608413863) (lf 1900723) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 85231410240267290920763402) (lf 3424567) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1515671) (lf 954862086377865268) (lf 1515671) (lf 1515671)) (node (lf 123159329734856) (lf 8265006123018195828766) (lf 123159329734856) (lf 123159329734856)) (node (lf 140203773452463) (lf 15570419726) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 6510092319) (lf 3539301) (lf 6510092319) (lf 6510092319)) (node (lf 68723570810909) (lf 109960491827272) (lf 68723570810909) (lf 68723570810909)) (node (lf 6241869907) (lf 9150449846254446313516) (lf 6241869907) (lf 6241869907)) (node (lf 1040503) (lf 107764756545596) (lf 1040503) (lf 1040503)))) (node (node (node (lf 1597587) (lf 141304358756543) (lf 7231862348601457147924) (lf 1597587)) (node (lf 90067113590792198824411146) (lf 878300893853155356) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 97926681079912863791333380) (lf 1008889886931681304) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106993846205060452603936802) (lf 1117009263874408532) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 10403111059) (lf 3326223) (lf 8191345257408394657840) (lf 10403111059)) (node (lf 62126769446957) (lf 1116985075893731368) (lf 62126769446957) (lf 62126769446957)) (node (lf 8634058124478226382986) (lf 900805694897848348) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 136904835670185) (lf 999897533499818004) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 4093878299) (lf 3522881) (lf 4093878299) (lf 4093878299)) (node (lf 8120639541) (lf 1144013270727770164) (lf 8120639541) (lf 8120639541)) (node (lf 14832804051) (lf 1116979577060458526) (lf 14832804051) (lf 14832804051)) (node (lf 70926083956785) (lf 130851816718356) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 15235063971) (lf 3342703) (lf 15235063971) (lf 15235063971)) (node (lf 139101174472885) (lf 116561319690324) (lf 139101174472885) (lf 139101174472885)) (node (lf 1810525) (lf 9298167914032467279916) (lf 1810525) (lf 1810525)) (node (lf 16712016057) (lf 114362497499206) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 4764852231) (lf 70927023808609) (lf 8781541973183208931348) (lf 4764852231)) (node (lf 11068532865974057410596) (lf 1116999920441557020) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 7896134315035445444742) (lf 6862945485923151052828) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 130307766132963) (lf 1135043453861691504) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 99516339658901) (lf 3211553) (lf 8117504248913009967172) (lf 99516339658901)) (node (lf 434227) (lf 1026927928967725100) (lf 434227) (lf 434227)) (node (lf 5436465223) (lf 9371954881531346681884) (lf 5436465223) (lf 5436465223)) (node (lf 16040943843) (lf 1112519962461585468) (lf 16040943843) (lf 16040943843))) (node (node (lf 990895282651873428) (lf 3178833) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 16711622809) (lf 1135009370007896122) (lf 16711622809) (lf 16711622809)) (node (lf 14430134471) (lf 837761897184313384) (lf 14430134471) (lf 14430134471)) (node (lf 2023651) (lf 96768029491236) (lf 2023651) (lf 2023651))) (node (node (lf 125906229469349) (lf 3539321) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592303) (lf 1135024766928781398) (lf 4362592303) (lf 4362592303)) (node (lf 8265136760400524181660) (lf 8265096203806836424750) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16846119099) (lf 130856648556636) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 109961364422788) (lf 141304359002361) (lf 8707709969688055742500) (lf 109961364422788)) (node (lf 61026049810447) (lf 954870333990141982) (lf 61026049810447) (lf 61026049810447)) (node (lf 15638012103) (lf 8412490002516081475612) (lf 15638012103) (lf 15638012103)) (node (lf 9003074085041039229124) (lf 11812134960) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 10268893319) (lf 3260715) (lf 1062977069367787600) (lf 10268893319)) (node (lf 101716973625493) (lf 1026916381881040942) (lf 101716973625493) (lf 101716973625493)) (node (lf 13893165199) (lf 9150341752166807830558) (lf 13893165199) (lf 13893165199)) (node (lf 1135037413930598604) (lf 999920075568562268) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 122608365592719) (lf 3277149) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738222026805) (lf 105562445316160) (lf 35738222026805) (lf 35738222026805)) (node (lf 16711950549) (lf 7822203208151649861676) (lf 16711950549) (lf 16711950549)) (node (lf 8389566517) (lf 14764703786) (lf 8389566517) (lf 8389566517))) (node (node (lf 15503532199) (lf 125353654517827) (lf 15503532199) (lf 15503532199)) (node (lf 17114325167) (lf 1035953267949748324) (lf 17114325167) (lf 17114325167)) (node (lf 140202699612319) (lf 9371900854828492554298) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304224768237) (lf 7674539167076483022862) (lf 141304224768237) (lf 141304224768237))))) (node (node (node (node (lf 1138821) (lf 9335178535360133824700) (lf 1044943974731137038) (lf 1138821)) (node (lf 11879653541) (lf 1134990678310223896) (lf 11879653541) (lf 11879653541)) (node (lf 565315) (lf 139651063988336) (lf 565315) (lf 565315)) (node (lf 123710025212113) (lf 1144019866925006912) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 401423) (lf 3318163) (lf 7674692308155511570480) (lf 401423)) (node (lf 35737416622125) (lf 878304193193394216) (lf 35737416622125) (lf 35737416622125)) (node (lf 1794253) (lf 8264952078723155656732) (lf 1794253) (lf 1794253)) (node (lf 9076870068535266394278) (lf 15973376110) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 87421711769747) (lf 3359035) (lf 87421711769747) (lf 87421711769747)) (node (lf 1466519) (lf 1008905281906409524) (lf 1466519) (lf 1466519)) (node (lf 14430150867) (lf 9298023791147809767454) (lf 14430150867) (lf 14430150867)) (node (lf 1144045712696787118) (lf 84672327663636) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 532509) (lf 3539303) (lf 532509) (lf 532509)) (node (lf 106115557187765) (lf 1135017066589290568) (lf 106115557187765) (lf 106115557187765)) (node (lf 8255168603) (lf 900814490990870572) (lf 8255168603) (lf 8255168603)) (node (lf 2089207) (lf 15570796604) (lf 2089207) (lf 2089207)))) (node (node (node (lf 2483200005) (lf 140203773386943) (lf 846758097832984596) (lf 2483200005)) (node (lf 90068884532267569981440010) (lf 878307490923020316) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 125908377247941) (lf 6420178592157042720796) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772475619) (lf 9372062998708729348180) (lf 15772475619) (lf 15772475619))) (node (node (lf 29138736029715) (lf 3227925) (lf 7305793462074738245692) (lf 29138736029715)) (node (lf 7583703081) (lf 1144021519011135528) (lf 7583703081) (lf 7583703081)) (node (lf 7315529805) (lf 8412670146501176623132) (lf 7315529805) (lf 7315529805)) (node (lf 9150634525732254580904) (lf 1112496871106445348) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 51131384569883) (lf 3227973) (lf 51131384569883) (lf 51131384569883)) (node (lf 3825541145) (lf 900827140340645946) (lf 3825541145) (lf 3825541145)) (node (lf 14832804037) (lf 9372080983420424912926) (lf 14832804037) (lf 14832804037)) (node (lf 13577380161132323012656) (lf 96767358402586) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 29140078370853) (lf 3539313) (lf 29140078370853) (lf 29140078370853)) (node (lf 103915996946589) (lf 1135023667417153620) (lf 103915996946589) (lf 103915996946589)) (node (lf 68725718556701) (lf 9298194935630231552044) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389615707) (lf 129755660517446) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1630343) (lf 70927023611969) (lf 8781650059574266019860) (lf 1630343)) (node (lf 130304812884133) (lf 1144021518205829148) (lf 130304812884133) (lf 130304812884133)) (node (lf 1646665) (lf 8264898035527627112476) (lf 1646665) (lf 1646665)) (node (lf 130307497681061) (lf 12013649934) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 117110136348821) (lf 3195173) (lf 1044956072983101508) (lf 117110136348821)) (node (lf 1532083) (lf 1116987274916986924) (lf 1532083) (lf 1532083)) (node (lf 6375989319) (lf 9371972895929856196636) (lf 6375989319) (lf 6375989319)) (node (lf 62129722662957) (lf 999906881429028932) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 6375596059) (lf 3391829) (lf 6375596059) (lf 6375596059)) (node (lf 67623924883483) (lf 900825487919087680) (lf 67623924883483) (lf 67623924883483)) (node (lf 9076798001593970114710) (lf 8265096200508301541416) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056403) (lf 114360215797796) (lf 2056403) (lf 2056403))) (node (node (lf 8412526040113757855906) (lf 3391869) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228341791) (lf 1035951068926492768) (lf 4228341791) (lf 4228341791)) (node (lf 9298167940976408625308) (lf 9372080992216517935150) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 68727732019261) (lf 130856782774366) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 109962438312068) (lf 141304358969537) (lf 8117504231320823922724) (lf 109962438312068)) (node (lf 91277957943850287122137102) (lf 1026907585788018718) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15638012101) (lf 9297933718055750565916) (lf 15638012101) (lf 15638012101)) (node (lf 9003074083391570215076) (lf 13154803780) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 14429708439) (lf 3359023) (lf 1071986469256413292) (lf 14429708439)) (node (lf 134702322458773) (lf 95666840666158) (lf 134702322458773) (lf 134702322458773)) (node (lf 8781650092566125265038) (lf 7895981169550786134046) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9298226494919463764140) (lf 135805659840622) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 999903581552459918) (lf 3211615) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 33539064504365) (lf 1135012668542779456) (lf 33539064504365) (lf 33539064504365)) (node (lf 16711852185) (lf 9150368781461153497132) (lf 16711852185) (lf 16711852185)) (node (lf 16980582645) (lf 15972810794) (lf 16980582645) (lf 16980582645))) (node (node (lf 15503581351) (lf 878300893584719896) (lf 15503581351) (lf 15503581351)) (node (lf 70922862567473) (lf 1117018061242564708) (lf 70922862567473) (lf 70922862567473)) (node (lf 8265145767599913156766) (lf 1135009369001164858) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 139105067180221) (lf 7674584203072756809742) (lf 139105067180221) (lf 139105067180221))))) (node (node (node (node (lf 1138823) (lf 69827243663455) (lf 1044956069359222798) (lf 1138823)) (node (lf 15637749925) (lf 711654512359882780) (lf 15637749925) (lf 15637749925)) (node (lf 1614019) (lf 1144050654123114616) (lf 1614019) (lf 1614019)) (node (lf 141302345490641) (lf 1008916275210747976) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 149538950479886) (lf 3514795) (lf 1044942877501194288) (lf 149538950479886)) (node (lf 62125695688745) (lf 1008898684836642856) (lf 62125695688745) (lf 62125695688745)) (node (lf 1794255) (lf 8412553052910864777244) (lf 1794255) (lf 1794255)) (node (lf 128108608659657) (lf 17181892736) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 120409073901723) (lf 3522875) (lf 120409073901723) (lf 120409073901723)) (node (lf 1368215) (lf 1035926879670681652) (lf 1368215) (lf 1368215)) (node (lf 1744981) (lf 9298113863140357341214) (lf 1744981) (lf 1744981)) (node (lf 62129856946257) (lf 103364025614356) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 794649) (lf 3260781) (lf 794649) (lf 794649)) (node (lf 103916399665325) (lf 963886877818667092) (lf 103916399665325) (lf 103916399665325)) (node (lf 14832853203) (lf 8486457131592242069548) (lf 14832853203) (lf 14832853203)) (node (lf 1693423836756623476) (lf 108864805060676) (lf 1693423836756623476) (lf 1693423836756623476)))) (node (node (node (lf 1351813) (lf 9445881518900173848766) (lf 8191201126827155750932) (lf 1351813)) (node (lf 59926672416811) (lf 1008892087766876188) (lf 59926672416811) (lf 59926672416811)) (node (lf 8412670170696942895236) (lf 8264852999531353325596) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 59930162520133) (lf 1035951067114553440) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 46732801187861) (lf 3408153) (lf 8781532987974186729532) (lf 46732801187861)) (node (lf 106114751783081) (lf 878300894926897196) (lf 106114751783081) (lf 106114751783081)) (node (lf 14027432133) (lf 9371900838335818137628) (lf 14027432133) (lf 14027432133)) (node (lf 7449976939) (lf 135805658841130) (lf 7449976939) (lf 7449976939))) (node (node (lf 51131384569877) (lf 3375433) (lf 51131384569877) (lf 51131384569877)) (node (lf 12416622761) (lf 1008913531397734458) (lf 12416622761) (lf 12416622761)) (node (lf 14295802005) (lf 9150359772062875484200) (lf 14295802005) (lf 14295802005)) (node (lf 1007715) (lf 114359544709146) (lf 1007715) (lf 1007715))) (node (node (lf 88253503491431971867082756) (lf 3506547) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7084401006900703232156) (lf 1008923977362178134) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 105181121531399715726917660) (lf 9298276000423524368428) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 17114833147) (lf 122059750096976) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 13355901063) (lf 70926889525345) (lf 7231970438291049119770) (lf 13355901063)) (node (lf 129754989985965) (lf 878297595452440606) (lf 129754989985965) (lf 129754989985965)) (node (lf 180325276262468) (lf 9297915703657241051164) (lf 180325276262468) (lf 180325276262468)) (node (lf 130307766132901) (lf 12013748250) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 7822230218758660702340) (lf 3375401) (lf 1153049061110054980) (lf 7822230218758660702340)) (node (lf 33538930286613) (lf 1144008872681259052) (lf 33538930286613) (lf 33538930286613)) (node (lf 6375989263) (lf 1116978477548830748) (lf 6375989263) (lf 6375989263)) (node (lf 110016824881924623630630956) (lf 1071964475467087940) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 52228882915351) (lf 3359063) (lf 52228882915351) (lf 52228882915351)) (node (lf 105016045559963) (lf 963875882702389312) (lf 105016045559963) (lf 105016045559963)) (node (lf 14430150809) (lf 9298113868637915480104) (lf 14430150809) (lf 14430150809)) (node (lf 9224480056518695862450) (lf 129753378816036) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8412526040113757855876) (lf 3539325) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12953575611) (lf 123158389456992) (lf 12953575611) (lf 12953575611)) (node (lf 69825498701855) (lf 900818889037381684) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889361469) (lf 17181769856) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 352267) (lf 141304224555201) (lf 1044956070835617828) (lf 352267)) (node (lf 131404458762415) (lf 107212987826206) (lf 131404458762415) (lf 131404458762415)) (node (lf 1712329) (lf 7822203199355556839452) (lf 1712329) (lf 1712329)) (node (lf 61029808136231) (lf 13959299123) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10268893333) (lf 3375413) (lf 10268893333) (lf 10268893333)) (node (lf 9002839869819446395028) (lf 1135014320159031342) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7583965257) (lf 9150359766565317345310) (lf 7583965257) (lf 7583965257)) (node (lf 62129856897071) (lf 9529802766) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 253981) (lf 3342687) (lf 253981) (lf 253981)) (node (lf 68723570860077) (lf 954873081494143048) (lf 68723570860077) (lf 68723570860077)) (node (lf 16711753881) (lf 8264952087519248678956) (lf 16711753881) (lf 16711753881)) (node (lf 16980549861) (lf 108863462883376) (lf 16980549861) (lf 16980549861))) (node (node (lf 10920724719606218145828) (lf 900803497686532120) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 106115691421873) (lf 1144039659006836836) (lf 106115691421873) (lf 106115691421873)) (node (lf 9371950412022486253726) (lf 9372080998813587701818) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224719037) (lf 7231916388498450808846) (lf 141304224719037) (lf 141304224719037)))))) (node (node (node (node (node (lf 90119) (lf 139104664527037) (lf 8191201123528620867598) (lf 90119)) (node (lf 1333096279248805924) (lf 1026904287253135384) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 141300197695665) (lf 1135033563021803622) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510338129) (lf 1008911877164236864) (lf 6510338129) (lf 6510338129))) (node (node (lf 81605370723245044522893318) (lf 1157564759124213952) (lf 1062946276330831914) (lf 81605370723245044522893318)) (node (lf 1071961176731410598) (lf 1144001176099864606) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 876621) (lf 783712104586002460) (lf 876621) (lf 876621)) (node (lf 128108608643239) (lf 16577691740) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1515673) (lf 3522869) (lf 1515673) (lf 1515673)) (node (lf 1515699) (lf 878307492533633076) (lf 1515699) (lf 1515699)) (node (lf 114912791199944) (lf 810734801861902366) (lf 114912791199944) (lf 114912791199944)) (node (lf 110621361578709332567638062) (lf 114358739402766) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 6509813785) (lf 3391845) (lf 6509813785) (lf 6509813785)) (node (lf 68723839311901) (lf 1026930675532202056) (lf 68723839311901) (lf 68723839311901)) (node (lf 1117015867118911640) (lf 9297996777246626889772) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 16443416757) (lf 129754184122416) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1335435) (lf 141304358985919) (lf 8117261028144852451348) (lf 1335435)) (node (lf 8560118009301034123428) (lf 783712106397941788) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 55531042054213) (lf 6420241640352802766872) (lf 55531042054213) (lf 55531042054213)) (node (lf 1153045214564942032) (lf 1026937270790029396) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 10134659219) (lf 3244303) (lf 1044949474571059248) (lf 10134659219)) (node (lf 3288703017) (lf 1035935127954047016) (lf 3288703017) (lf 3288703017)) (node (lf 1925339) (lf 864776897878818844) (lf 1925339) (lf 1925339)) (node (lf 136904835899593) (lf 1112485874916261908) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 8043618172539877081226) (lf 3375425) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362543157) (lf 1116999922052169780) (lf 4362543157) (lf 4362543157)) (node (lf 12544308438262509879316) (lf 1026907583976079390) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 70926084186193) (lf 122055723565076) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 2885984291) (lf 3260783) (lf 2885984291) (lf 2885984291)) (node (lf 139100906021021) (lf 1035944471856726100) (lf 139100906021021) (lf 139100906021021)) (node (lf 14967070875) (lf 9150548925446248644652) (lf 14967070875) (lf 14967070875)) (node (lf 17249018101) (lf 129755526299716) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 1105927) (lf 70927023841377) (lf 1044942875622146068) (lf 1105927)) (node (lf 59926672416805) (lf 85771236016156) (lf 59926672416805) (lf 59926672416805)) (node (lf 98531217785703672605851654) (lf 9371657643955939688476) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13134604257418382426148) (lf 1135032458745348196) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 83418980840616371454885892) (lf 3277083) (lf 1044943978355015748) (lf 83418980840616371454885892)) (node (lf 105564995961004) (lf 1008900883859898412) (lf 105564995961004) (lf 105564995961004)) (node (lf 15906611405) (lf 8412724189696705167388) (lf 15906611405) (lf 15906611405)) (node (lf 16040960235) (lf 1112518862144634928) (lf 16040960235) (lf 16040960235))) (node (node (lf 103364630364308) (lf 3260747) (lf 103364630364308) (lf 103364630364308)) (node (lf 16711688377) (lf 107214866874426) (lf 16711688377) (lf 16711688377)) (node (lf 12618104422856248672278) (lf 8264925063722461151272) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007251) (lf 130852219371546) (lf 2007251) (lf 2007251))) (node (node (lf 125906229436579) (lf 3449251) (lf 125906229436579) (lf 125906229436579)) (node (lf 9298023808193998979228) (lf 1117010364661170262) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 139103322218653) (lf 8265006131814288850990) (lf 139103322218653) (lf 139103322218653)) (node (lf 17114816731) (lf 122060555403356) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 13490266245) (lf 70926620958785) (lf 7674638258362913259556) (lf 13490266245)) (node (lf 26941189349391) (lf 878307491057238046) (lf 26941189349391) (lf 26941189349391)) (node (lf 14027399367) (lf 7084324429206577840156) (lf 14027399367) (lf 14027399367)) (node (lf 134706081079461) (lf 2023466) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 5838725143) (lf 3162411) (lf 1062977068696698950) (lf 5838725143)) (node (lf 93091568025198314593337364) (lf 963877534318641198) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027448463) (lf 9372080982320913285148) (lf 14027448463) (lf 14027448463)) (node (lf 139104127639781) (lf 1062963873282097232) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 122606218076303) (lf 3178845) (lf 122606218076303) (lf 122606218076303)) (node (lf 1126003273486450842) (lf 1026927930309902400) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14430052505) (lf 9372062974519473537064) (lf 14430052505) (lf 14430052505)) (node (lf 8121131061) (lf 13153894442) (lf 8121131061) (lf 8121131061))) (node (node (lf 11342766243) (lf 3473791) (lf 11342766243) (lf 11342766243)) (node (lf 12819325087) (lf 1144037459983581280) (lf 12819325087) (lf 12819325087)) (node (lf 105785658228184424395685918) (lf 954865383100809274) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 114852675792889672121417788) (lf 1044916486940033038) (lf 114852675792889672121417788) (lf 114852675792889672121417788))))) (node (node (node (node (lf 548899) (lf 9445872513900345131196) (lf 8781532962685419290638) (lf 548899)) (node (lf 128104984289447) (lf 107212585173016) (lf 128104984289447) (lf 128104984289447)) (node (lf 1153027620231151792) (lf 136352529055856) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 8657838173) (lf 1035933474928508992) (lf 8657838173) (lf 8657838173))) (node (node (lf 927837190347636870) (lf 3195139) (lf 1071964470836232234) (lf 927837190347636870)) (node (lf 1071961176664227982) (lf 783718703467708456) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 99740291233317385855844362) (lf 7379508363183486566428) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 131407143526599) (lf 2023656) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 85232590831888008332066826) (lf 3473719) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 2023609) (lf 954870335466537012) (lf 2023609) (lf 2023609)) (node (lf 1728595) (lf 8412580075608140677150) (lf 1728595) (lf 1728595)) (node (lf 1144045712696983758) (lf 129751902421006) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 237593) (lf 3359079) (lf 237593) (lf 237593)) (node (lf 68723570745373) (lf 109964249923656) (lf 68723570745373) (lf 68723570745373)) (node (lf 8255152219) (lf 9298023798844391161900) (lf 8255152219) (lf 8255152219)) (node (lf 974951) (lf 114361826410556) (lf 974951) (lf 974951)))) (node (node (node (lf 1597603) (lf 140204578824415) (lf 8117306064141126238228) (lf 1597603)) (node (lf 90068884478223274941366282) (lf 837755301926486044) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 97926681115941660810297348) (lf 9371954879332323426328) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15504023779) (lf 1135023662652325972) (lf 15504023779) (lf 15504023779))) (node (node (lf 14161240211) (lf 3522833) (lf 1062977067220303920) (lf 14161240211)) (node (lf 7583703085) (lf 1116999921246863400) (lf 7583703085) (lf 7583703085)) (node (lf 1679437) (lf 9150485866255372320796) (lf 1679437) (lf 1679437)) (node (lf 1117020816129425608) (lf 1112485875318915098) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 6241361947) (lf 3547567) (lf 6241361947) (lf 6241361947)) (node (lf 4362543145) (lf 1144021519816441908) (lf 4362543145) (lf 4362543145)) (node (lf 14295916741) (lf 1134993975838375966) (lf 14295916741) (lf 14295916741)) (node (lf 13577380161132323242064) (lf 140747421515796) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1017911383462019235) (lf 3441009) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 106115557073053) (lf 1117009265149542484) (lf 106115557073053) (lf 106115557073053)) (node (lf 68725987057749) (lf 9371954890327439704108) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445854497302812360888) (lf 120959567364166) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1171591) (lf 70927023808577) (lf 8117504222524730900500) (lf 1171591)) (node (lf 103915728511141) (lf 1134992877333479452) (lf 103915728511141) (lf 103915728511141)) (node (lf 8486430125394151096454) (lf 7084306414808068325404) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108474425541) (lf 1144050653250650224) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 117108525703317) (lf 3244321) (lf 1044949475913236548) (lf 117108525703317)) (node (lf 483379) (lf 1035935128222482476) (lf 483379) (lf 483379)) (node (lf 6376005711) (lf 1026906484464451612) (lf 6376005711) (lf 6376005711)) (node (lf 16846282987) (lf 891820490371940420) (lf 16846282987) (lf 16846282987))) (node (node (lf 120958896808084) (lf 3211601) (lf 120958896808084) (lf 120958896808084)) (node (lf 1531963) (lf 1135014320964337722) (lf 1531963) (lf 1531963)) (node (lf 14967038151) (lf 9150422822457658785832) (lf 14967038151) (lf 14967038151)) (node (lf 2023635) (lf 103365099356196) (lf 2023635) (lf 2023635))) (node (node (lf 125906229502117) (lf 3187075) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592287) (lf 1144031962425442390) (lf 4362592287) (lf 4362592287)) (node (lf 9298167940976811344028) (lf 9150539919346505515054) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 9372081034554964132026) (lf 140752253354076) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 109962438164612) (lf 141304359002337) (lf 8117450188125295378468) (lf 109962438164612)) (node (lf 61026049777679) (lf 1008893187278503966) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027399365) (lf 8486276978811053899804) (lf 14027399365) (lf 14027399365)) (node (lf 9003074085041039229092) (lf 16577331248) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 10671546515) (lf 3309867) (lf 1071984268622544976) (lf 10671546515)) (node (lf 103915996881045) (lf 1026927929101942830) (lf 103915996881045) (lf 103915996881045)) (node (lf 16040845519) (lf 9297915704756752678942) (lf 16040845519) (lf 16040845519)) (node (lf 1135037413930598572) (lf 135805257105502) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 855771350710796430) (lf 3293533) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 35738222026797) (lf 107215269527616) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101239449) (lf 8264925065921484406828) (lf 15101239449) (lf 15101239449)) (node (lf 7852564565) (lf 14898937898) (lf 7852564565) (lf 7852564565))) (node (node (lf 11745419427) (lf 878287699444989976) (lf 11745419427) (lf 11745419427)) (node (lf 17114325151) (lf 1035953271707844708) (lf 17114325151) (lf 17114325151)) (node (lf 140202699579551) (lf 9150620990736868098106) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224768221) (lf 1044919785474965518) (lf 141304224768221) (lf 141304224768221))))) (node (node (node (node (lf 1204357) (lf 9445872510601273245884) (lf 1044949472289357838) (lf 1204357)) (node (lf 128104984289445) (lf 1135014318682636312) (lf 128104984289445) (lf 128104984289445)) (node (lf 581699) (lf 1135043453861691403) (lf 581699) (lf 581699)) (node (lf 141302345490653) (lf 9298276011418640646208) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 663567) (lf 3326211) (lf 7305793455477668479024) (lf 663567)) (node (lf 3288719405) (lf 864783496760524840) (lf 3288719405) (lf 3288719405)) (node (lf 1925325) (lf 8486313007608072929308) (lf 1925325) (lf 1925325)) (node (lf 9076843046387410583718) (lf 16577839214) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 102815008792731) (lf 3391803) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564839) (lf 1008913530995081268) (lf 1564839) (lf 1564839)) (node (lf 14295916691) (lf 9371810767442782191646) (lf 14295916691) (lf 14295916691)) (node (lf 1144045712428351662) (lf 90169885884436) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 794653) (lf 3178861) (lf 794653) (lf 794653)) (node (lf 106115557187757) (lf 1135017070347386952) (lf 106115557187757) (lf 106115557187757)) (node (lf 6376087579) (lf 9298059827641410191404) (lf 6376087579) (lf 6376087579)) (node (lf 2023655) (lf 129754989428796) (lf 2023655) (lf 2023655)))) (node (node (node (lf 4630683653) (lf 9445881521099734106334) (lf 7231916391796985692180) (lf 4630683653)) (node (lf 1417261) (lf 900805696709787676) (lf 1417261) (lf 1417261)) (node (lf 8412670172896167502018) (lf 6641539521041959993372) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504007331) (lf 9372081013107238862932) (lf 15504007331) (lf 15504007331))) (node (node (lf 29139004497941) (lf 3277077) (lf 8117450201319434911804) (lf 29139004497941)) (node (lf 7583834161) (lf 783720902490964012) (lf 7583834161) (lf 7583834161)) (node (lf 6241755205) (lf 954848890426392604) (lf 6241755205) (lf 6241755205)) (node (lf 1117020816129196200) (lf 107764152565802) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 4093878293) (lf 3260741) (lf 4093878293) (lf 4093878293)) (node (lf 8120639529) (lf 954870335869190202) (lf 8120639529) (lf 8120639529)) (node (lf 16443482325) (lf 6862963506918730334248) (lf 16443482325) (lf 16443482325)) (node (lf 13577380161132188794928) (lf 103364428267546) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 55528357437477) (lf 3359091) (lf 55528357437477) (lf 55528357437477)) (node (lf 139100905971885) (lf 1144030862913814612) (lf 139100905971885) (lf 139100905971885)) (node (lf 105181121531399715726983244) (lf 1116987273641852972) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 8389615675) (lf 130855172161606) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 10134610055) (lf 70926889590897) (lf 846761396367867930) (lf 10134610055)) (node (lf 103365905588388) (lf 774706006654812190) (lf 103365905588388) (lf 103365905588388)) (node (lf 44535120453701) (lf 8486258964412544385052) (lf 44535120453701) (lf 44535120453701)) (node (lf 125909316706469) (lf 16577052686) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 6641530511650192507012) (lf 3227941) (lf 8707854102468317904964) (lf 6641530511650192507012)) (node (lf 1466531) (lf 1116999921515298860) (lf 1466531) (lf 1466531)) (node (lf 7449731143) (lf 1035913683719208988) (lf 7449731143) (lf 7449731143)) (node (lf 68727060930605) (lf 127556503625796) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 2080563215) (lf 3424597) (lf 2080563215) (lf 2080563215)) (node (lf 94902964506261946789871642) (lf 900827140743299136) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 15101255893) (lf 8486457129393218813992) (lf 15101255893) (lf 15101255893)) (node (lf 2056371) (lf 120957285662756) (lf 2056371) (lf 2056371))) (node (node (lf 8412490009117514285188) (lf 3416479) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523341883) (lf 1035951066443415619) (lf 8523341883) (lf 8523341883)) (node (lf 1826911) (lf 864790092018352180) (lf 1826911) (lf 1826911)) (node (lf 70926889558125) (lf 140752387571806) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1138699) (lf 141304358772929) (lf 1044949473765752868) (lf 1138699)) (node (lf 97318524477583) (lf 1026927928028200990) (lf 97318524477583) (lf 97318524477583)) (node (lf 1646789) (lf 9371720694350722990108) (lf 1646789) (lf 1646789)) (node (lf 9003074085041038983332) (lf 16577495108) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7895918115861830975622) (lf 3408175) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 6936804533563976614036) (lf 107214061568046) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1712209) (lf 8264916051025648255006) (lf 1712209) (lf 1712209)) (node (lf 1135037413527748780) (lf 81373390077966) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 999903581552427150) (lf 3277151) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 33539064504349) (lf 1135014321366990912) (lf 33539064504349) (lf 33539064504349)) (node (lf 16711950537) (lf 9297942734051098345516) (lf 16711950537) (lf 16711950537)) (node (lf 16712114405) (lf 17180917802) (lf 16712114405) (lf 16712114405))) (node (node (lf 15503515783) (lf 878304192119652376) (lf 15503515783) (lf 15503515783)) (node (lf 8657575997) (lf 1117018065000661092) (lf 8657575997) (lf 8657575997)) (node (lf 9371954918371161194654) (lf 1144016568390123578) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 139105067049149) (lf 882783596853936142) (lf 139105067049149) (lf 139105067049149))))) (node (node (node (node (lf 1204359) (lf 115457138711704186634747966) (lf 1062977064938602510) (lf 1204359)) (node (lf 12416589993) (lf 878288799225069596) (lf 12416589993) (lf 12416589993)) (node (lf 1630403) (lf 1144050657881211000) (lf 1630403) (lf 1630403)) (node (lf 15101305041) (lf 9150593976835685220424) (lf 15101305041) (lf 15101305041))) (node (node (lf 1204243) (lf 3547567) (lf 8707746005082144538672) (lf 1204243)) (node (lf 4362477615) (lf 1008898681950724136) (lf 4362477615) (lf 4362477615)) (node (lf 1925327) (lf 837755300114546716) (lf 1925327) (lf 1925327)) (node (lf 128108608659625) (lf 882803942785318926) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 6862900449933387776138) (lf 3178813) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 2023591) (lf 1035935128759353396) (lf 2023591) (lf 2023591)) (node (lf 46734814781461) (lf 1008893185466564638) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129856946225) (lf 107762072190996) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 6510092313) (lf 3309933) (lf 6510092313) (lf 6510092313)) (node (lf 103916399665309) (lf 963886881576763476) (lf 103916399665309) (lf 103916399665309)) (node (lf 16846135515) (lf 9150539918246993887276) (lf 16846135515) (lf 16846135515)) (node (lf 13872528070710259515448) (lf 114362363281476) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 1613957) (lf 9408965512754617893054) (lf 1044938477575569428) (lf 1613957)) (node (lf 33538124898341) (lf 1008913529384468508) (lf 33538124898341) (lf 33538124898341)) (node (lf 8412670172895966150788) (lf 8412426952121298173980) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 64328745918533) (lf 1117015860944175200) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 83417800140907063963435012) (lf 3490073) (lf 9445615774628938547260) (lf 83417800140907063963435012)) (node (lf 106114751766697) (lf 878304193461829676) (lf 106114751766697) (lf 106114751766697)) (node (lf 14832771277) (lf 8265105201110486532124) (lf 14832771277) (lf 14832771277)) (node (lf 7315742763) (lf 882803945067020336) (lf 7315742763) (lf 7315742763))) (node (node (lf 103914386186389) (lf 3408201) (lf 103914386186389) (lf 103914386186389)) (node (lf 12416622745) (lf 1026922978950807610) (lf 12416622745) (lf 12416622745)) (node (lf 121510330671253) (lf 9297933724652820332584) (lf 121510330671253) (lf 121510330671253)) (node (lf 111830139851395718072385586) (lf 120956614574106) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 88255274378863047984037892) (lf 3252619) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9298023808194401697964) (lf 1026938372113596502) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 105181121517887267174711324) (lf 9372062976718496792620) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 16980599019) (lf 15570960464) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13356032135) (lf 70926889525313) (lf 1044942876024799258) (lf 13356032135)) (node (lf 129754989961380) (lf 878300893987373086) (lf 129754989961380) (lf 129754989961380)) (node (lf 13490512069) (lf 9371702679952213475356) (lf 13490512069) (lf 13490512069)) (node (lf 134705812644037) (lf 16577151002) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 7822230220957683957892) (lf 3408169) (lf 8781713136357328388164) (lf 7822230220957683957892)) (node (lf 33538661720085) (lf 1144021519279570988) (lf 33538661720085) (lf 33538661720085)) (node (lf 7449731087) (lf 1134992876326748188) (lf 7449731087) (lf 7449731087)) (node (lf 110016382146554406048989228) (lf 1112519962998456388) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 52228882915343) (lf 3473751) (lf 52228882915343) (lf 52228882915343)) (node (lf 138001394393243) (lf 963877535526600768) (lf 138001394393243) (lf 138001394393243)) (node (lf 15101255881) (lf 9371900844932887904296) (lf 15101255881) (lf 15101255881)) (node (lf 2007157) (lf 130852890460196) (lf 2007157) (lf 2007157))) (node (node (lf 1368103) (lf 3359103) (lf 1368103) (lf 1368103)) (node (lf 12953575599) (lf 1117015862219309152) (lf 12953575599) (lf 12953575599)) (node (lf 69825364451415) (lf 1008905280094470196) (lf 69825364451415) (lf 69825364451415)) (node (lf 68727329366109) (lf 130857722298476) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1171595) (lf 141303956119745) (lf 1044957170347261988) (lf 1171595)) (node (lf 131403519221903) (lf 1116979578335592478) (lf 131403519221903) (lf 131403519221903)) (node (lf 15638077641) (lf 7895990175650529263644) (lf 15638077641) (lf 15638077641)) (node (lf 13208400242012121219110) (lf 13960110160) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 10268893333) (lf 3391797) (lf 10268893333) (lf 10268893333)) (node (lf 9002857884217955877012) (lf 1144009972192886830) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7584096337) (lf 9371720695450234617886) (lf 7584096337) (lf 7584096337)) (node (lf 69826572574767) (lf 96766553096206) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 4362330141) (lf 3514795) (lf 4362330141) (lf 4362330141)) (node (lf 68723570860061) (lf 954873085252239432) (lf 68723570860061) (lf 68723570860061)) (node (lf 1117015867253227720) (lf 7822257251347178405932) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16980549845) (lf 114361021104176) (lf 16980549845) (lf 16980549845))) (node (node (lf 10920724719606218145828) (lf 954870333587488792) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 141300197744829) (lf 1144039662764933220) (lf 141300197744829) (lf 141300197744829)) (node (lf 1843297) (lf 900825486107148352) (lf 1843297) (lf 1843297)) (node (lf 141304224653533) (lf 7674638246268285353998) (lf 141304224653533) (lf 141304224653533)))))) (node (node (node (node (node (lf 548871) (lf 139104664395965) (lf 1044938477172916238) (lf 548871)) (node (lf 97318121824421) (lf 1035911486507892760) (lf 97318121824421) (lf 97318121824421)) (node (lf 869299194305118384) (lf 1144040758518464614) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8657838175) (lf 9150593972437638709312) (lf 8657838175) (lf 8657838175))) (node (node (lf 113811198828687) (lf 1157564758855778496) (lf 1071953475719790634) (lf 113811198828687)) (node (lf 1071953480082833550) (lf 1144021518340046878) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 745539) (lf 9150368772665060474908) (lf 745539) (lf 745539)) (node (lf 131407277777095) (lf 14899634270) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1269787) (lf 3359031) (lf 1269787) (lf 1269787)) (node (lf 1564857) (lf 900818890849321012) (lf 1564857) (lf 1564857)) (node (lf 123159329751244) (lf 9371756724247253647390) (lf 123159329751244) (lf 123159329751244)) (node (lf 110621361574202983892762670) (lf 120955809267726) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 532511) (lf 3457381) (lf 532511) (lf 532511)) (node (lf 33538661785629) (lf 1026930679290298440) (lf 33538661785629) (lf 33538661785629)) (node (lf 1794139) (lf 9371783753541599313964) (lf 1794139) (lf 1794139)) (node (lf 9298276040562678857908) (lf 130853695766576) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 1597579) (lf 141304358887647) (lf 1044919785877618708) (lf 1597579)) (node (lf 32438747504683) (lf 878297595318222876) (lf 32438747504683) (lf 32438747504683)) (node (lf 97926681115943860034904130) (lf 6641602569237720039448) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1859683) (lf 9298185950421209350228) (lf 1859683) (lf 1859683))) (node (node (lf 10403094675) (lf 3260687) (lf 8707800048277673082928) (lf 10403094675)) (node (lf 62125695672361) (lf 92368305782824) (lf 62125695672361) (lf 62125695672361)) (node (lf 1794187) (lf 7822320292945868685340) (lf 1794187) (lf 1794187)) (node (lf 136904835899561) (lf 882803943187972116) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1286173) (lf 3408193) (lf 1286173) (lf 1286173)) (node (lf 3825639465) (lf 1135006071473012788) (lf 3825639465) (lf 3825639465)) (node (lf 12544308434414017740820) (lf 9298185920734395400222) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 70926084186161) (lf 15570468884) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 6644129827) (lf 3285391) (lf 6644129827) (lf 6644129827)) (node (lf 106115557138605) (lf 1035944475614822484) (lf 106115557138605) (lf 106115557138605)) (node (lf 14698569883) (lf 9371909854331165917228) (lf 14698569883) (lf 14698569883)) (node (lf 16712114409) (lf 130855037943876) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 1543626759) (lf 70927023841345) (lf 8707745989688981749780) (lf 1543626759)) (node (lf 59927477755949) (lf 107212853608476) (lf 59927477755949) (lf 59927477755949)) (node (lf 127008023044231) (lf 6346436651858344083484) (lf 127008023044231) (lf 127008023044231)) (node (lf 13134568224772871192612) (lf 9298276032309361573990) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 83418980840616371656237060) (lf 3293467) (lf 8707755023276515573828) (lf 83418980840616371656237060)) (node (lf 105564995961000) (lf 1008913530458210348) (lf 105564995961000) (lf 105564995961000)) (node (lf 1062970472298815684) (lf 1008892085954936860) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 15906726115) (lf 1112519961656279088) (lf 15906726115) (lf 15906726115))) (node (node (lf 120956816408724) (lf 3293515) (lf 120956816408724) (lf 120956816408724)) (node (lf 12416524441) (lf 1116994971498381370) (lf 12416524441) (lf 12416524441)) (node (lf 12618104419007622332438) (lf 9297942731852075089960) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2007219) (lf 140747824168986) (lf 2007219) (lf 2007219))) (node (node (lf 99517413531813) (lf 3473785) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564735) (lf 1117010368419266646) (lf 1564735) (lf 1564735)) (node (lf 139103053717661) (lf 8412580084404233699374) (lf 139103053717661) (lf 139103053717661)) (node (lf 17114816699) (lf 15571058780) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 13490266265) (lf 70926084087873) (lf 8781442902787499622436) (lf 13490266265)) (node (lf 61026184060971) (lf 900827138461597726) (lf 61026184060971) (lf 61026184060971)) (node (lf 15638012103) (lf 7822194192156302082076) (lf 15638012103) (lf 15638012103)) (node (lf 130307497435301) (lf 11811577904) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 10268893331) (lf 3195179) (lf 8781641085360360095824) (lf 10268893331)) (node (lf 93091568007182266614972436) (lf 1008901983371526190) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14966972615) (lf 6346436652957855711262) (lf 14966972615) (lf 14966972615)) (node (lf 139104127590605) (lf 1071971072536854608) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 122608365592731) (lf 3195229) (lf 122608365592731) (lf 122608365592731)) (node (lf 1126004372998078618) (lf 1035933476740448320) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16711868569) (lf 9372080988917983051816) (lf 16711868569) (lf 16711868569)) (node (lf 8389566565) (lf 13288128554) (lf 8389566565) (lf 8389566565))) (node (node (lf 11745435815) (lf 3539327) (lf 11745435815) (lf 11745435815)) (node (lf 17114325179) (lf 1144037459110920259) (lf 17114325179) (lf 17114325179)) (node (lf 140202833862871) (lf 9150539925943575281722) (lf 140202833862871) (lf 140202833862871)) (node (lf 114852565098911132447113276) (lf 8781316789903305113614) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9445872513900345000124) (lf 7674737325460087685134) (lf 77978150488493595035746308)) (node (lf 15637749927) (lf 1116976279800709144) (lf 15637749927) (lf 15637749927)) (node (lf 1153027620231119024) (lf 138551552344176) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8657838161) (lf 1116998268758130752) (lf 8657838161) (lf 8657838161))) (node (node (lf 927837191354310794) (lf 3227907) (lf 1071986461069115434) (lf 927837191354310794)) (node (lf 1450033) (lf 878297596123529256) (lf 1450033) (lf 1450033)) (node (lf 1695949) (lf 7822230220953321111580) (lf 1695949) (lf 1695949)) (node (lf 131407143297191) (lf 15839158380) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 85232590957989897477251082) (lf 3506487) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1564851) (lf 963869285632622644) (lf 1564851) (lf 1564851)) (node (lf 5839167571) (lf 864777997390446622) (lf 5839167571) (lf 5839167571)) (node (lf 1144045712696983726) (lf 130851414065166) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 4362313753) (lf 3424615) (lf 4362313753) (lf 4362313753)) (node (lf 95509714830349899919622172) (lf 1117002668079775816) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 6241869851) (lf 9371810775139363586092) (lf 6241869851) (lf 6241869851)) (node (lf 974935) (lf 120958896275516) (lf 974935) (lf 974935)))) (node (node (node (lf 7158066364012550996100) (lf 140204578824383) (lf 1044925283435839508) (lf 7158066364012550996100)) (node (lf 90068884532267570048622602) (lf 878304192388087836) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 97926681115943859833552900) (lf 1143997876692451352) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15772459235) (lf 1144030862041284692) (lf 15772459235) (lf 15772459235))) (node (node (lf 7748434236364146507923) (lf 3178773) (lf 1071984266475061296) (lf 7748434236364146507923)) (node (lf 4362477609) (lf 1134999474403246120) (lf 4362477609) (lf 4362477609)) (node (lf 5436448837) (lf 9371846795140289593372) (lf 5436448837) (lf 5436448837)) (node (lf 1117020816129425576) (lf 882803943590625306) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 33537051025429) (lf 3178821) (lf 33537051025429) (lf 33537051025429)) (node (lf 4362543129) (lf 864793392365174842) (lf 4362543129) (lf 4362543129)) (node (lf 14295916693) (lf 1144001175227334686) (lf 14295916693) (lf 14295916693)) (node (lf 13577380161132323242032) (lf 90170288537626) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 1351717) (lf 3457393) (lf 1351717) (lf 1351717)) (node (lf 139101174472877) (lf 1117009268907638868) (lf 139101174472877) (lf 139101174472877)) (node (lf 53332555767837) (lf 9298185928430976794668) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056315) (lf 122059079008326) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1237127) (lf 70927023743073) (lf 1044956069761875988) (lf 1237127)) (node (lf 130304007577765) (lf 1135014318951071772) (lf 130304007577765) (lf 130304007577765)) (node (lf 8486466154191170060422) (lf 7379454319987958022172) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108474425509) (lf 1144052852273938544) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 99516071190661) (lf 3277089) (lf 8707800059272789360708) (lf 99516071190661)) (node (lf 417811) (lf 94567329038380) (lf 417811) (lf 417811)) (node (lf 7449747535) (lf 9150611967044938924060) (lf 7449747535) (lf 7449747535)) (node (lf 1941613) (lf 936856486645727300) (lf 1941613) (lf 1941613))) (node (node (lf 1302559) (lf 3244369) (lf 1302559) (lf 1302559)) (node (lf 33539064422427) (lf 1144016569262653498) (lf 33539064422427) (lf 33539064422427)) (node (lf 14967038103) (lf 9297996775047603634216) (lf 14967038103) (lf 14967038103)) (node (lf 2023603) (lf 107763145932836) (lf 2023603) (lf 2023603))) (node (node (lf 125906229436549) (lf 3219847) (lf 125906229436549) (lf 125906229436549)) (node (lf 8523358271) (lf 1026943869671735392) (lf 8523358271) (lf 8523358271)) (node (lf 9298167940976811278492) (lf 9298194936729743179822) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2072701) (lf 15571075166) (lf 2072701) (lf 2072701)))) (node (node (node (lf 900812294652477572) (lf 141304359002305) (lf 1044942876695887908) (lf 900812294652477572)) (node (lf 91276186993368266130636814) (lf 1008893184392585246) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128107132035269) (lf 774704905331245084) (lf 128107132035269) (lf 128107132035269)) (node (lf 8707908163813707907236) (lf 12617932860) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 14429642899) (lf 3326251) (lf 8781713142954398154832) (lf 14429642899)) (node (lf 134702859460773) (lf 1035923581135798318) (lf 134702859460773) (lf 134702859460773)) (node (lf 14966972559) (lf 6641602572536254922782) (lf 14966972559) (lf 14966972559)) (node (lf 1067481769849749676) (lf 1071978769118249054) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 999886538786652302) (lf 3342685) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 35738222026781) (lf 1116998270033264704) (lf 35738222026781) (lf 35738222026781)) (node (lf 16711852233) (lf 8412499018511429255212) (lf 16711852233) (lf 16711852233)) (node (lf 7852564533) (lf 1900586) (lf 7852564533) (lf 7852564533))) (node (node (lf 15503515811) (lf 878294296514854936) (lf 15503515811) (lf 15503515811)) (node (lf 1581121) (lf 125353654616164) (lf 1581121) (lf 1581121)) (node (lf 140202699514015) (lf 9298194943326812946490) (lf 140202699514015) (lf 140202699514015)) (node (lf 141304224768189) (lf 9445426598155821203470) (lf 141304224768189) (lf 141304224768189))))) (node (node (node (node (lf 1335429) (lf 2089087) (lf 8707800029585975410702) (lf 1335429)) (node (lf 12416524453) (lf 1143997877564981272) (lf 12416524453) (lf 12416524453)) (node (lf 680003) (lf 1135043454868357240) (lf 680003) (lf 680003)) (node (lf 15101321425) (lf 9372062987713613070400) (lf 15101321425) (lf 15101321425))) (node (node (lf 5436219407) (lf 3416479) (lf 7674728336952530599984) (lf 5436219407)) (node (lf 62125695688749) (lf 878307491728326696) (lf 62125695688749) (lf 62125695688749)) (node (lf 1679499) (lf 7822257242551085383708) (lf 1679499) (lf 1679499)) (node (lf 9076870067985174806694) (lf 17181335680) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 120407194837147) (lf 3440955) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564823) (lf 1026919680415924276) (lf 1564823) (lf 1564823)) (node (lf 14430134419) (lf 954849989938020382) (lf 14430134419) (lf 14430134419)) (node (lf 9372022478413690945710) (lf 9932455956) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 6510092317) (lf 3195245) (lf 6510092317) (lf 6510092317)) (node (lf 106115557187741) (lf 1144024265844047944) (lf 106115557187741) (lf 106115557187741)) (node (lf 104576584825608357357961242) (lf 7896161321232462676012) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023639) (lf 130854501072956) (lf 2023639) (lf 2023639)))) (node (node (node (lf 4630814725) (lf 9445881521099734106302) (lf 7231970434992514236436) (lf 4630814725)) (node (lf 26941055131685) (lf 954870333855924252) (lf 26941055131685) (lf 26941055131685)) (node (lf 7822338331541218279556) (lf 6862900449926877265948) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8634112179769926238370) (lf 1008923971792142422) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 46731190542357) (lf 3326229) (lf 1044942878306500668) (lf 46731190542357)) (node (lf 97318524526761) (lf 878297596391964716) (lf 97318524526761) (lf 97318524526761)) (node (lf 7315497029) (lf 9150539909450900865052) (lf 7315497029) (lf 7315497029)) (node (lf 1117020815994978472) (lf 135802839924778) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 6241361941) (lf 3293509) (lf 6241361941) (lf 6241361941)) (node (lf 8120639513) (lf 963877535123947578) (lf 8120639513) (lf 8120639513)) (node (lf 14832803989) (lf 7822194198753371848744) (lf 14832803989) (lf 14832803989)) (node (lf 1007733) (lf 107762474844186) (lf 1007733) (lf 1007733))) (node (node (lf 55528894308389) (lf 3424627) (lf 55528894308389) (lf 55528894308389)) (node (lf 139100905971869) (lf 1144030866671910996) (lf 139100905971869) (lf 139100905971869)) (node (lf 105180088500219139439820828) (lf 1135001672419770412) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 8523833435) (lf 140750776959046) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 11208351879) (lf 70926889590881) (lf 7674638252865355120666) (lf 11208351879)) (node (lf 1062952877965025444) (lf 878296495940796446) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1477224663142154308) (lf 756690506821730332) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 134706081112293) (lf 12013699092) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 7822122132367603810436) (lf 3260709) (lf 1062977068562481220) (lf 7822122132367603810436)) (node (lf 1466515) (lf 1135001673426501676) (lf 1466515) (lf 1466515)) (node (lf 5302181903) (lf 9150620974244193681436) (lf 5302181903) (lf 5302181903)) (node (lf 68726792429613) (lf 135805256892484) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 6375596055) (lf 3490133) (lf 6375596055) (lf 6375596055)) (node (lf 94905178124558541550665770) (lf 954868683447631936) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14430150857) (lf 954855487496159272) (lf 14430150857) (lf 14430150857)) (node (lf 1859763) (lf 122056797306916) (lf 1859763) (lf 1859763))) (node (node (lf 8412526037914533249156) (lf 3441021) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523341871) (lf 1035951072684589152) (lf 8523341871) (lf 8523341871)) (node (lf 69825498701911) (lf 9371810779537410097204) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926889492573) (lf 15839592556) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 122891) (lf 141304224751841) (lf 8707800041680603316260) (lf 122891)) (node (lf 131403519221927) (lf 1035935127282958366) (lf 131403519221927) (lf 131403519221927)) (node (lf 15638012101) (lf 6862972507520915324956) (lf 15638012101) (lf 15638012101)) (node (lf 1892455) (lf 13289021510) (lf 1892455) (lf 1892455))) (node (node (lf 1253401) (lf 3457327) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424759972) (lf 1116999921649516590) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62128917192777) (lf 8412490003615593103390) (lf 62128917192777) (lf 62128917192777)) (node (lf 1957999) (lf 84671925010446) (lf 1957999) (lf 1957999))) (node (node (lf 8191210140077751713934) (lf 3293535) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723570860085) (lf 1144019867797536832) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101141145) (lf 7084360466799689891884) (lf 15101141145) (lf 15101141145)) (node (lf 16712114389) (lf 103365904662576) (lf 16712114389) (lf 16712114389))) (node (node (lf 8486285992611741450374) (lf 864774700667502616) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8657575985) (lf 1135032459752079460) (lf 8657575985) (lf 8657575985)) (node (lf 9371954918371161129118) (lf 9298276008120105762874) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304224719085) (lf 936826793187688462) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1335431) (lf 115457138711704186634616894) (lf 1071984264193359886) (lf 1335431)) (node (lf 128105521225897) (lf 878294296783290396) (lf 128105521225897) (lf 128105521225897)) (node (lf 1728707) (lf 1144052853146370172) (lf 1728707) (lf 1728707)) (node (lf 17248821469) (lf 1117002666804641864) (lf 17248821469) (lf 17248821469))) (node (node (lf 1812111379) (lf 3383707) (lf 8781532981377116962864) (lf 1812111379)) (node (lf 62126769446959) (lf 1008913530189774888) (lf 62126769446959) (lf 62126769446959)) (node (lf 1695883) (lf 9150422815860589019164) (lf 1695883) (lf 1695883)) (node (lf 136904835915977) (lf 936847138313863182) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 8043492070650799079562) (lf 3277117) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 2023575) (lf 98965375549492) (lf 2023575) (lf 2023575)) (node (lf 51132995510293) (lf 9150593953745941037086) (lf 51132995510293) (lf 51132995510293)) (node (lf 70926084202577) (lf 108861583835156) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 794689) (lf 3342701) (lf 794689) (lf 794689)) (node (lf 139100906021045) (lf 1008922874092453972) (lf 139100906021045) (lf 139100906021045)) (node (lf 14832853147) (lf 9298113870836938735660) (lf 14832853147) (lf 14832853147)) (node (lf 1693419988264583224) (lf 120959433146436) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 11074183301) (lf 2105473) (lf 7305793440084505690132) (lf 11074183301)) (node (lf 59926403964965) (lf 1026906486276390940) (lf 59926403964965) (lf 59926403964965)) (node (lf 1630279) (lf 711654510547943452) (lf 1630279) (lf 1630279)) (node (lf 59930162274341) (lf 1135030259722092640) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 83418980732527781374738436) (lf 3162395) (lf 8781641074365243818044) (lf 83418980732527781374738436)) (node (lf 864788446912544936) (lf 878307491996762156) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 15906513101) (lf 963856089681149980) (lf 15906513101) (lf 15906513101)) (node (lf 7449960547) (lf 1112496871911751728) (lf 7449960547) (lf 7449960547))) (node (node (lf 121506572230805) (lf 3490121) (lf 121506572230805) (lf 121506572230805)) (node (lf 16711622837) (lf 1026927929907249210) (lf 16711622837) (lf 16711622837)) (node (lf 134705007206549) (lf 9371720700947792756776) (lf 134705007206549) (lf 134705007206549)) (node (lf 2023669) (lf 122056126218266) (lf 2023669) (lf 2023669))) (node (node (lf 88255274414894044026257412) (lf 3375481) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9298023808194401697948) (lf 1026938375871692886) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 105181121531399715324264476) (lf 9372080991117006307372) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 16980599003) (lf 129756331606096) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 11342651527) (lf 70926889394241) (lf 1044943975536443418) (lf 11342651527)) (node (lf 1062952877965025444) (lf 837756401438113822) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 13490512069) (lf 6420241642551826022428) (lf 13490512069) (lf 13490512069)) (node (lf 134705812644005) (lf 12013830180) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 7822230220957885309060) (lf 3424553) (lf 8191291226307494019142) (lf 7822230220957885309060)) (node (lf 64325524299797) (lf 878300895061114926) (lf 64325524299797) (lf 64325524299797)) (node (lf 14027448519) (lf 1144000075715706908) (lf 14027448519) (lf 14027448519)) (node (lf 110016824881924623630434348) (lf 999907980940656710) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 87421577519247) (lf 3490135) (lf 87421577519247) (lf 87421577519247)) (node (lf 855787295844221082) (lf 1008911878976176192) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16711950551) (lf 9298167911833444024360) (lf 16711950551) (lf 16711950551)) (node (lf 8389599349) (lf 140748495257636) (lf 8389599349) (lf 8389599349))) (node (node (lf 3154452519) (lf 3383707) (lf 3154452519) (lf 3154452519)) (node (lf 12953575583) (lf 1117015865977405536) (lf 12953575583) (lf 12953575583)) (node (lf 69825364418591) (lf 1135006070466281524) (lf 69825364418591) (lf 69825364418591)) (node (lf 68726792364093) (lf 140753327095916) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1269899) (lf 1157564759124410592) (lf 882802288551657514) (lf 1269899)) (node (lf 131403384938639) (lf 1116999920575774750) (lf 131403384938639) (lf 131403384938639)) (node (lf 1908937) (lf 8264925057125391384604) (lf 1908937) (lf 1908937)) (node (lf 13208400242012120989734) (lf 13959618640) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1253527) (lf 3424565) (lf 1253527) (lf 1253527)) (node (lf 466983) (lf 1144021519413788718) (lf 466983) (lf 466983)) (node (lf 101553901350691461298487368) (lf 7084333437505344225310) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 69826438291503) (lf 103363622961166) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 6509813789) (lf 3228003) (lf 6509813789) (lf 6509813789)) (node (lf 35738221977645) (lf 1008916277022687304) (lf 35738221977645) (lf 35738221977645)) (node (lf 1008923978503880856) (lf 7896044227642150830124) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16980549813) (lf 120958090969136) (lf 16980549813) (lf 16980549813))) (node (node (lf 1333091880732508196) (lf 963853892469833752) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 141300197744817) (lf 126456924340326) (lf 141300197744817) (lf 141300197744817)) (node (lf 70925010329693) (lf 8265096213702441074752) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224653501) (lf 8191147080333092323342) (lf 141304224653501) (lf 141304224653501)))))) (node (node (node (node (node (lf 286739) (lf 139104127525053) (lf 7674728318260832927758) (lf 286739)) (node (lf 11342766245) (lf 1035935126880305176) (lf 11342766245) (lf 11342766245)) (node (lf 9445602264933595545776) (lf 1144040762276560998) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 70925010313297) (lf 9298167925027583557696) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 783713206178758790) (lf 1157563659344150720) (lf 882808885621522474) (lf 783713206178758790)) (node (lf 1071961176731410574) (lf 774711504212951080) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 876611) (lf 9297942725255005323292) (lf 876611) (lf 876611)) (node (lf 131407277777063) (lf 16577708126) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 32437673631771) (lf 3408183) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515687) (lf 900827139937992756) (lf 1515687) (lf 1515687)) (node (lf 123159329751240) (lf 9371783745845017919518) (lf 123159329751240) (lf 123159329751240)) (node (lf 131407411994799) (lf 122055320911886) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 794655) (lf 3506533) (lf 794655) (lf 794655)) (node (lf 68723570810925) (lf 1035937878545055816) (lf 68723570810925) (lf 68723570810925)) (node (lf 6376104027) (lf 864785693971841068) (lf 6376104027) (lf 6376104027)) (node (lf 991351) (lf 140749300564016) (lf 991351) (lf 991351)))) (node (node (node (lf 1335443) (lf 141304358887615) (lf 8781343814799604269076) (lf 1335443)) (node (lf 32438613270563) (lf 810733704162213916) (lf 32438613270563) (lf 32438613270563)) (node (lf 97926090784102505085681668) (lf 900803495874592792) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6913040483) (lf 9150621005030519259220) (lf 6913040483) (lf 6913040483))) (node (node (lf 14161191059) (lf 3293455) (lf 8781587024572645507120) (lf 14161191059)) (node (lf 4362477613) (lf 107213658914856) (lf 4362477613) (lf 4362477613)) (node (lf 1925259) (lf 8265042150715703230492) (lf 1925259) (lf 1925259)) (node (lf 128108474212521) (lf 1112496870032703508) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1946378261) (lf 3440961) (lf 1946378261) (lf 1946378261)) (node (lf 3825639449) (lf 1135014320561684532) (lf 3825639449) (lf 3825639449)) (node (lf 102762974726246480931749908) (lf 9298194927933650157598) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129722499121) (lf 129752305074196) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11208532131) (lf 3309935) (lf 11208532131) (lf 11208532131)) (node (lf 106115557138589) (lf 116557561593940) (lf 106115557138589) (lf 106115557138589)) (node (lf 16846119067) (lf 1008900882047959084) (lf 16846119067) (lf 16846119067)) (node (lf 17249018089) (lf 140750642741316) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 2617368583) (lf 70927023808625) (lf 8781532965983954173972) (lf 2617368583)) (node (lf 59927477723173) (lf 1116978478823964700) (lf 59927477723173) (lf 59927477723173)) (node (lf 8486466157489772093634) (lf 6420223628153316507676) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13134604257418382180388) (lf 9372081023002843512934) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 99516071190675) (lf 3326235) (lf 8781541999571487998020) (lf 99516071190675)) (node (lf 105564995944616) (lf 1026915282369413164) (lf 105564995944616) (lf 105564995944616)) (node (lf 1695823) (lf 9298167905236374257692) (lf 1695823) (lf 1695823)) (node (lf 16846266603) (lf 882808893070671932) (lf 16846266603) (lf 16846266603))) (node (node (lf 120958896808090) (lf 3342667) (lf 120958896808090) (lf 120958896808090)) (node (lf 16711622825) (lf 1116999922454822970) (lf 16711622825) (lf 16711622825)) (node (lf 14967038163) (lf 7822257249148155150376) (lf 14967038163) (lf 14967038163)) (node (lf 2056439) (lf 11006197796) (lf 2056439) (lf 2056439))) (node (node (lf 125905692598437) (lf 3506553) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592315) (lf 1135024763170685014) (lf 4362592315) (lf 4362592315)) (node (lf 9298167940976811344076) (lf 864786793483468846) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16846250171) (lf 129757136912476) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 92369178378372) (lf 116061638510497148659695712) (lf 7231970443788607258660) (lf 92369178378372)) (node (lf 61026184060943) (lf 954849991749959710) (lf 61026184060943) (lf 61026184060943)) (node (lf 1646791) (lf 8264916049926136627228) (lf 1646791) (lf 1646791)) (node (lf 134705543946405) (lf 12013928496) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 10671562903) (lf 3244331) (lf 8781650092559614853200) (lf 10671562903)) (node (lf 103916265447589) (lf 1008913530592428078) (lf 103916265447589) (lf 103916265447589)) (node (lf 16040714439) (lf 6420223629252828135454) (lf 16040714439) (lf 16040714439)) (node (lf 139104127590573) (lf 1112519963803762768) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 122606218043535) (lf 3244381) (lf 122606218043535) (lf 122606218043535)) (node (lf 1548349) (lf 1035935129564659776) (lf 1548349) (lf 1548349)) (node (lf 15101239497) (lf 7379481350381815316524) (lf 15101239497) (lf 15101239497)) (node (lf 8389566549) (lf 13959299114) (lf 8389566549) (lf 8389566549))) (node (node (lf 11342766215) (lf 3309953) (lf 11342766215) (lf 11342766215)) (node (lf 12819226783) (lf 1144037463741677664) (lf 12819226783) (lf 12819226783)) (node (lf 140202833862815) (lf 9298113878533520130106) (lf 140202833862815) (lf 140202833862815)) (node (lf 114852675792886373586534460) (lf 6493947546356924235790) (lf 114852675792886373586534460) (lf 114852675792886373586534460))))) (node (node (node (node (lf 1106053) (lf 9445872513899808129212) (lf 8191246159524894654478) (lf 1106053)) (node (lf 101716705222821) (lf 1116999920173121560) (lf 101716705222821) (lf 101716705222821)) (node (lf 1153027620096901296) (lf 139647305891952) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15101321437) (lf 1135012667536048192) (lf 15101321437) (lf 15101321437))) (node (node (lf 7600842271574514024582) (lf 3293443) (lf 7231970450385677025328) (lf 7600842271574514024582)) (node (lf 26941189365801) (lf 878300894658461736) (lf 26941189365801) (lf 26941189365801)) (node (lf 1679555) (lf 7896017197248293535772) (lf 1679555) (lf 1679555)) (node (lf 9076870068535266394310) (lf 16577822828) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 85232590957988797898440714) (lf 3522871) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1466535) (lf 963877534721294388) (lf 1466535) (lf 1466535)) (node (lf 6107603027) (lf 9150449838557864919070) (lf 6107603027) (lf 6107603027)) (node (lf 1076488969238724782) (lf 140747018862606) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 6509797401) (lf 3457383) (lf 6509797401) (lf 6509797401)) (node (lf 95509714830349899516968988) (lf 1117002671837872200) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 6376087635) (lf 8265042159511796252716) (lf 6376087635) (lf 6376087635)) (node (lf 2040055) (lf 122058407919676) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1089541) (lf 140204578693311) (lf 8707601874500905631764) (lf 1089541)) (node (lf 90068884532266470469812234) (lf 864776899690758172) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 117111747322053) (lf 6198817663272125448220) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369789603) (lf 9298276022413756923988) (lf 15369789603) (lf 15369789603))) (node (node (lf 1220629) (lf 3195157) (lf 8781713125362212110384) (lf 1220629)) (node (lf 62126769446953) (lf 1135014319756378152) (lf 62126769446953) (lf 62126769446953)) (node (lf 6241787981) (lf 8265096193911231774748) (lf 6241787981) (lf 6241787981)) (node (lf 1049465172316979368) (lf 882803944261713956) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 51129237069845) (lf 3195205) (lf 51129237069845) (lf 51129237069845)) (node (lf 8120705081) (lf 878307492936286266) (lf 8120705081) (lf 8120705081)) (node (lf 121510330785941) (lf 9372062969021915398174) (lf 121510330785941) (lf 121510330785941)) (node (lf 13577312605488510795824) (lf 10335109146) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 55528894275619) (lf 3482023) (lf 55528894275619) (lf 55528894275619)) (node (lf 139101174472861) (lf 1135023663659057236) (lf 139101174472861) (lf 139101174472861)) (node (lf 68725987057693) (lf 9150620983040286703660) (lf 68725987057693) (lf 68725987057693)) (node (lf 8523849851) (lf 15570878534) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1368199) (lf 70927023743041) (lf 8707854076080038838292) (lf 1368199)) (node (lf 130304812916909) (lf 1144000076588236828) (lf 130304812916909) (lf 130304812916909)) (node (lf 8486466157489704943750) (lf 7822176177757792567324) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 130307497681093) (lf 9372081032898448162936) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 117110136316053) (lf 3178789) (lf 8781587035567761784900) (lf 117110136316053)) (node (lf 1482931) (lf 107213927350316) (lf 1482931) (lf 1482931)) (node (lf 5436465167) (lf 9298185919634883772444) (lf 5436465167) (lf 5436465167)) (node (lf 68727060930661) (lf 1112503470323793988) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 2080595983) (lf 3293521) (lf 2080595983) (lf 2080595983)) (node (lf 67624059232299) (lf 1144021520219095098) (lf 67624059232299) (lf 67624059232299)) (node (lf 14430036119) (lf 8265042157312772997160) (lf 14430036119) (lf 14430036119)) (node (lf 2056419) (lf 108862657576996) (lf 2056419) (lf 2056419))) (node (node (lf 6641602578041397330052) (lf 3375485) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228341807) (lf 1026943873429831776) (lf 4228341807) (lf 4228341807)) (node (lf 9298154428528259072156) (lf 9298276001523035996206) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70926889607277) (lf 129757271130206) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 109962438312070) (lf 141304358969569) (lf 8707745998485074772004) (lf 109962438312070)) (node (lf 91277957943850287122169894) (lf 1008913529518686238) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027399365) (lf 9150359765465805717532) (lf 14027399365) (lf 14027399365)) (node (lf 9003056068993060733092) (lf 16577429564) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 10671546503) (lf 3457325) (lf 9445732885811436437596) (lf 10671546503)) (node (lf 134702859460757) (lf 1035935128356700206) (lf 134702859460757) (lf 134702859460757)) (node (lf 16040714383) (lf 7822194193255813709854) (lf 16040714383) (lf 16040714383)) (node (lf 1135037413930401964) (lf 1153043562411065438) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 999903581552459926) (lf 3162463) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 68723839311931) (lf 1116999922857476160) (lf 68723839311931) (lf 68723839311931)) (node (lf 14295834777) (lf 783720900679024684) (lf 14295834777) (lf 14295834777)) (node (lf 7852433461) (lf 15838576682) (lf 7852433461) (lf 7852433461))) (node (node (lf 11745419399) (lf 878297595049787416) (lf 11745419399) (lf 11745419399)) (node (lf 4362575921) (lf 125357412712548) (lf 4362575921) (lf 4362575921)) (node (lf 9371954918371161194702) (lf 1116994970223247418) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 139105067180253) (lf 7231862345302922264590) (lf 139105067180253) (lf 139105067180253))))) (node (node (node (node (lf 1597573) (lf 70927023726687) (lf 8781587005880947834894) (lf 1597573)) (node (lf 128105521160357) (lf 1144021517937393688) (lf 128105521160357) (lf 128105521160357)) (node (lf 811075) (lf 1135043458626453624) (lf 811075) (lf 811075)) (node (lf 17248821471) (lf 9372081002112122585152) (lf 17248821471) (lf 17248821471))) (node (node (lf 663601) (lf 3449251) (lf 8117450194722365145136) (lf 663601)) (node (lf 3288719401) (lf 954870334661230632) (lf 3288719401) (lf 3288719401)) (node (lf 1695939) (lf 8264979100320919928860) (lf 1695939) (lf 1695939)) (node (lf 136904835916005) (lf 17180917879) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 102815008776339) (lf 3473723) (lf 102815008776339) (lf 102815008776339)) (node (lf 2023615) (lf 1026927929504596020) (lf 2023615) (lf 2023615)) (node (lf 8043744303020015894674) (lf 9150539910550412492830) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 70926084202605) (lf 96766955749396) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 532505) (lf 3244397) (lf 532505) (lf 532505)) (node (lf 139101174472891) (lf 1144024269602144328) (lf 139101174472891) (lf 139101174472891)) (node (lf 14967087323) (lf 8265096202707324796972) (lf 14967087323) (lf 14967087323)) (node (lf 2039929) (lf 140750105870396) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1220741) (lf 9445881521099733975230) (lf 7305757411287486660628) (lf 1220741)) (node (lf 33538393350187) (lf 963856091493089308) (lf 33538393350187) (lf 33538393350187)) (node (lf 8412634141899923931268) (lf 7895918118056491204636) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 9298185957018279116896) (lf 1876069) (lf 1876069))) (node (node (lf 46732801155093) (lf 3375385) (lf 8707746011679214305340) (lf 46732801155093)) (node (lf 106114751783085) (lf 810742500255236140) (lf 106114751783085) (lf 106114751783085)) (node (lf 7315628109) (lf 9298113862040845713436) (lf 7315628109) (lf 7315628109)) (node (lf 1925227) (lf 114361222430762) (lf 1925227) (lf 1925227))) (node (node (lf 6241624093) (lf 3162439) (lf 6241624093) (lf 6241624093)) (node (lf 12953526453) (lf 1008908580441292858) (lf 12953526453) (lf 12953526453)) (node (lf 16443416773) (lf 8264916056523206393896) (lf 16443416773) (lf 16443416773)) (node (lf 958563) (lf 108861986488346) (lf 958563) (lf 958563))) (node (node (lf 55528894341157) (lf 3473779) (lf 55528894341157) (lf 55528894341157)) (node (lf 139100905906333) (lf 1008923973604081750) (lf 139100905906333) (lf 139100905906333)) (node (lf 105181121531399715726983196) (lf 1144008871808729132) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 8523833403) (lf 120960238452816) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 13355835527) (lf 70926889590849) (lf 8191147086930162090010) (lf 13355835527)) (node (lf 129754184655012) (lf 783713205909569566) (lf 129754184655012) (lf 129754184655012)) (node (lf 180325276262470) (lf 9150341751067296202780) (lf 180325276262470) (lf 180325276262470)) (node (lf 130307766132933) (lf 16577101844) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 7822230220957885309074) (lf 3309861) (lf 1071984267817238596) (lf 7822230220957885309074)) (node (lf 1482805) (lf 1135014320024813612) (lf 1482805) (lf 1482805)) (node (lf 7449862223) (lf 9298194926834138529820) (lf 7449862223) (lf 7449862223)) (node (lf 110016824881924623630630988) (lf 1062957276212330564) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 6375596047) (lf 3539285) (lf 6375596047) (lf 6375596047)) (node (lf 94905178124558541550665754) (lf 954870336271843392) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711868629) (lf 9150539916047970631720) (lf 16711868629) (lf 16711868629)) (node (lf 1728691) (lf 15570599972) (lf 1728691) (lf 1728691))) (node (node (lf 8412526040113556504708) (lf 3473789) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523341855) (lf 123154631360608) (lf 8523341855) (lf 8523341855)) (node (lf 53332690001951) (lf 8265042163909842763828) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889492541) (lf 15973810286) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 221195) (lf 141304224751809) (lf 8781587017975575740452) (lf 221195)) (node (lf 105015240155279) (lf 86870747643934) (lf 105015240155279) (lf 105015240155279)) (node (lf 15638077641) (lf 7379481341585722294300) (lf 15638077641) (lf 15638077641)) (node (lf 61029808365639) (lf 16577511494) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1261038683667218452) (lf 3522863) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 9002857885867424759956) (lf 1135002772938129454) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510223433) (lf 774706004842872862) (lf 6510223433) (lf 6510223433)) (node (lf 69826572574823) (lf 90169483231246) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2080612377) (lf 3318163) (lf 2080612377) (lf 2080612377)) (node (lf 33539064438813) (lf 1144021520621748288) (lf 33539064438813) (lf 33539064438813)) (node (lf 16711950489) (lf 7379508371979579588652) (lf 16711950489) (lf 16711950489)) (node (lf 16712114357) (lf 107763951239216) (lf 16712114357) (lf 16712114357))) (node (node (lf 1384489) (lf 878307490654584856) (lf 1384489) (lf 1384489)) (node (lf 96718788228421268288241712) (lf 1135032463510175844) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9371954918370892693662) (lf 9372062984415078187066) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304224719069) (lf 127552878624782) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 1597575) (lf 141304358985967) (lf 8781713106670514438158) (lf 1597575)) (node (lf 15637815465) (lf 774704907143184412) (lf 15637815465) (lf 15637815465)) (node (lf 1859779) (lf 1144052856904466556) (lf 1859779) (lf 1859779)) (node (lf 141302345474257) (lf 1144024264971518024) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 5570207763) (lf 3162383) (lf 1044943977012838448) (lf 5570207763)) (node (lf 7583703087) (lf 1026913083346157608) (lf 7583703087) (lf 7583703087)) (node (lf 1794243) (lf 9297996768450533867548) (lf 1794243) (lf 1794243)) (node (lf 136904835915945) (lf 1071955127135223822) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 8043618172539944263818) (lf 3326269) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9076653869361316282518) (lf 107214464221236) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 64327135043605) (lf 9298167906335885885470) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926084202545) (lf 114359142055956) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 10625756967207314882584) (lf 3162479) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 103916399599773) (lf 1008922877850550356) (lf 103916399599773) (lf 103916399599773)) (node (lf 14967070931) (lf 9371900847131911159852) (lf 14967070931) (lf 14967070931)) (node (lf 1693423836756623416) (lf 122058944790596) (lf 1693423836756623416) (lf 1693423836756623416)))) (node (node (node (lf 13221666949) (lf 70927023841401) (lf 8117450179329202356244) (lf 13221666949)) (node (lf 59927477723179) (lf 1026927927893983260) (lf 59927477723179) (lf 59927477723179)) (node (lf 56630687899719) (lf 9150296715071022415900) (lf 56630687899719) (lf 56630687899719)) (node (lf 64328208785445) (lf 1144037459111051360) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 83418980840616371656237074) (lf 3195163) (lf 8117459212916736180292) (lf 83418980840616371656237074)) (node (lf 864788446912544936) (lf 900827139401121836) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14832738501) (lf 9298122869240100470812) (lf 14832738501) (lf 14832738501)) (node (lf 8255299691) (lf 1112497971423395888) (lf 8255299691) (lf 8255299691))) (node (node (lf 121508719730843) (lf 3162443) (lf 121508719730843) (lf 121508719730843)) (node (lf 12953526441) (lf 1035935129162006586) (lf 12953526441) (lf 12953526441)) (node (lf 9003002017000365523092) (lf 7822203205952626606120) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056437) (lf 15570518042) (lf 2056437) (lf 2056437))) (node (node (lf 88255274414894044227608580) (lf 3408249) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 9298023808194401632412) (lf 117657073221718) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 139103322218709) (lf 837765195719196718) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980598971) (lf 130855843250256) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 11342651525) (lf 70926621089889) (lf 1153049058291482650) (lf 11342651525)) (node (lf 1433647) (lf 878304192522305566) (lf 1433647) (lf 1433647)) (node (lf 14027399367) (lf 6641602571436743295004) (lf 14027399367) (lf 14027399367)) (node (lf 128108474179749) (lf 16577232932) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1237015) (lf 3457321) (lf 8781587036667273412678) (lf 1237015)) (node (lf 64324987297813) (lf 878307492130979886) (lf 64324987297813) (lf 64324987297813)) (node (lf 14966989007) (lf 9298275991627431346204) (lf 14966989007) (lf 14966989007)) (node (lf 110016824868412175078228012) (lf 1112519963132674118) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 122606218076311) (lf 3490139) (lf 122606218076311) (lf 122606218076311)) (node (lf 1126004373065261234) (lf 1008913531800387648) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 15101255833) (lf 9298194933431208296488) (lf 15101255833) (lf 15101255833)) (node (lf 8121131109) (lf 11811553322) (lf 8121131109) (lf 8121131109))) (node (node (lf 6912548903) (lf 3408255) (lf 6912548903) (lf 6912548903)) (node (lf 17114341567) (lf 1135030260728823904) (lf 17114341567) (lf 17114341567)) (node (lf 105784551419033653416149022) (lf 1144013269855240244) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 114852675792889672658419772) (lf 140753461313646) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1171471) (lf 1157564759124410560) (lf 936845484885409834) (lf 1171471)) (node (lf 131404458745999) (lf 1134993976845107230) (lf 131404458745999) (lf 131404458745999)) (node (lf 647245) (lf 8412499009715336232988) (lf 647245) (lf 647245)) (node (lf 131407277777123) (lf 16577593424) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 12416393365) (lf 3473717) (lf 12416393365) (lf 12416393365)) (node (lf 319511) (lf 878304193998700596) (lf 319511) (lf 319511)) (node (lf 1008921229322191048) (lf 9297942726354516951070) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 110621361578709332567834702) (lf 107761669537806) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 253977) (lf 3309923) (lf 253977) (lf 253977)) (node (lf 35738221977629) (lf 1008916274136809539) (lf 35738221977629) (lf 35738221977629)) (node (lf 1117015867253227672) (lf 837764096207568940) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16443547861) (lf 122057602613296) (lf 16443547861) (lf 16443547861))) (node (node (lf 1333096278779019300) (lf 1008889888743620632) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 106115557171377) (lf 1117019160754192486) (lf 106115557171377) (lf 106115557171377)) (node (lf 6510338141) (lf 954868681635692608) (lf 6510338141) (lf 6510338141)) (node (lf 141304224522429) (lf 1044931880103051278) (lf 141304224522429) (lf 141304224522429)))))))
set_option maxRecDepth 524288 in
private def p37430 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x60453d51ad80fa01ec1f581709173225445c80f6976f2f6c19b840907ba2eda8d4ca1122ea46a452351ab8efa20328d4c0c922c124a644d8928a2eb2e440108011024a45d48d3c10101a945d60928a1122ae2e345c88bab094a125403d91750b92186c2ba8a0d016a468e78f80931de546760938f3aa04701f4811518d80fa46328baca1122ae2e345c88bab00fa45d48c6c5ad17b615d450680b52317460c788517580fa064c5ed8575141a02d4811d183204541e6228806aa0db129424a807d028a050c1da85c6972300640088b91205b15ac2b3806ca0570f641ae4bc783362db25dbc18314f52e465088c0917b61e0c1678859109a461460a8c19066e0ea43dc82f70a6a2032508c2871422468c5338b110f1e2e443d583431602219458e4b918ee22c9442c8b1c931f26bc4c74aa98f1e1dcc8c483070f55299e3c78777067a1eaa508c0190022462c01182d700220a1c3c78a670f561dcc0ea87750ee22a4c8168a11175e21645d34a11850e2a4c554878f14ce1eac3ad87730ee21dd401182d7002207548168bb7092a009421d873f14222fd442c8bec9423125425285c70a821e3c0da906d142215e45c88843172a0f7c8ce4a11836a0c9416b8021002203645e3907914212f1e164878d01c202dc172902b11f217f444e8bc6a05b1254012801108760b5c0108b9d179a06d48368b7d0af203644ff80b720592ede0128495002210ec19282c9231a2edc5ce8bcd17be06d41c082e111f6225445c906d16fa15e48ba80e1016e03da5dbd18d004a1254008843b10ba2edc5fa81b5033645d42bc8b9120db108c83651a593a622e28c6c495094a171c012801108760b5c0108b5516ba2d845b881b50b5641ac2118b510af203648ba80b7205526ce44e89b30e752f1e4ac8542916f456c45b4a67955215042528bc70ada15cc1a4834306120c1454983250f1e127403e807b234a299c8ba89ff10a228543dc918d106d299e182832514ce0384164878d00fa14343b780b701ee22dc45c889d112a256447d89510a860b8c291836706d217f48a78b36a34b1e345aa8b5d13ea14343b780b701c203dc45b88b9113a22544ac89510a8617f429151898c561a4a8bdc9d311f52c363e2883694cf0c24182807d00f606040b58a66920b2274482830095531e3c143801900222c343d5834923120a1c3c78b0d0f560d241a1917b0ac22aa28bdc2870f1e2c343d58bc7869245ea46ec9c311b9262e4ee898a976f2ebc42e8b54961b00640088777176e2f1c5864bb7802200645db8bc78ac215940364bb780461ddc008877303aa1dd43b88a93050e129424a8b9917762f1c0da91a3176e171c83cc5ab20f12aa65ac89fd03362eda549c28715522a945498a99234715dc8b04a938f1e219442c8a93155a0d0c8d0c7710f5526b64d789aca33f0f7c3dc919d81ca20da8cdc019002246662ba806aa32f21944268b74a0a701f45278a8315f62b648298b4ca32b0ebc0a35053820e0ddc1129052a3271d4c18f4bd1976e2f4421f8b7c81cb129424e807d00f600940118019002217c4072816aa3231e0417c5163803200448b1518f8f220fa441b88390ea609d418f518d82d617c28c5c577231315cc03651878f722024127880ca30b2db44328bdaa30704ac7905049887e41228c0c4770a0522ee44c88baa2ff30548a88b44a2fb0b443c887c50eb145ee00c801100d945e61868758956f2adc0d981b116292ade56381b5156d45de16782f485f30b3c17c517593fe284442e89f4a12f426c3ea9096a2e72eec2118b98a2e30064008916f820201b28b6cf4922d73d7c8b4c23d1f05459e1e782250f660d561658354a2cb11f4035428788fa0a1a8b1c47d00d9458600c801100cd457e4288b68a2bb15dc036515b93ba25628acc7b910690a1e00c8286a2af00642288287802201aa142c28506260a1a8aac0bd126622ce4d288b2a2a7167408e481385a20d7c3a3831e85e70b3c179480f90261cfc407515185a21efc1b1514f85a20d72339c77b102119b63c981ed0c661a42207c66d0e8219ca205c40f060a102a706ce0d1c922114725514d8efe19a28a5c87307be20da8a4c40307fa0c7a8a3c54b089145164cb8931937624c28a1c313080d112e20d844aa28330645ed885116d923d64d788f481cb039c07285f1094a00b289fc07b011544f603d8089011601ac03480f107ce0d14880422b80f208aa89dc9cb11c544e619b8408a26f26944b45135882218f42145133882212d431e8035085123ae3bc87589123224447551318d8612a2897c035082210a40de912d926a235e4bb88d6a2570f9c18f48e5939a2392883d10711c944a62718502a24f168c25451258d8209941155123803a0054890c21f00d5447e1a0840c926f272c49b511d803a0054035511b8e361b6a88cc6bb0db5445e4ee8904a22b0f6c1455113842201aa888c21900d5443e25e910d89c2140a882c3eb0f72441244fc9cb113d442e4e588bca21322fc883c9cd1141234e4dd88d28a13138c04545078a0e123428445438a1a150a882c7910bce21ac41b510389d61c4a880c79303d20c7a87fc3e50f8a0d82321c76b0da2190a87ec4ef011d43ee3c8870921f307c434a50f783d21a42321c6270c85087619182c9036e0df4170420b843a082c18f50f586460da41fb50f38c4e19ea3ccc7870f31) (ReplayFast.packedGroup 6 0x2f5c6048863138e2da481cc33f1fdf0f7c2044b9d892a129c3768b3716222f5c5e68ac3036e0dc4368906896fb21844318bd695cb004401181d7004a125421d807b162229ac5e68ac315ca2e745be8423036e02047f750378202036254cc07d153217140a34c1597a22d7460a8be297a3465c8af8c0e95331dec03e915101ca129c24e849500f600940118a9917a21ee4406880b0a5240c45a28b21148e0dcc5ed849d092a302428284fb1f1540c63c883470f561a7c35286350dda1d64186830f106a1c3c15a828097a30394252849d004200445e891410f1e0d1c2b685710aae1eac06985ef0d3e45fc81c8b5d182b213c5eb4bd181ca129424e802500320cfc8188c150f1e15b42b885570f5611242f7869f22fe40e459b8b11147227fc5e88373016640da8bfc49d003200942248b4d1652293c5e58b95142a30141b980b3087e40da81cc84d14122efc58e8a43168202cc2ea8373207140c6010801101a615c460acbdb183221346044a998042004454c8c1501a615648bf89c6982b1dec60a9031101930562948c1520631ee44e34c158ef62a6403e91511016271c072833f094e127424a802500321e441ef8837106a101c15c82bb0e1e1bb40f4869b0c5646243ac91470ade467c60a885f166e28e41b98e6c982b2bc45048b4114862b3411280b306e640c254ccc15235105f606785c881cb03940be8c151531466e146907a82fb039454c884910be05f48cd916106822a9460783df08120d9c1d683a9159a2a4c8cf51c98f0e1d842a1879d233b47044ac4a9982fa466c8b080e5153247248ce834107be10241b383ad07522b0c5498b10a39303948cd91a996ba21845eb51178602445c46c517581c6150a5c8cb2901722eca592c5630a01271e4e3919c955b04e479d417da2c22e44072919b02fa2ab40808286955b28e442a8a4a850f47248ba417d972203948cd8287155a01f40a38367074e0eac5928a9302f92e46072919b050e46a41ef916106822e4420451b787ca46da8eac2c900fa23ec4a882e30a460d9c2d4814692070b243b1879d112e0b8a44dc89b1205474e16482e2a3a31e443dc8832a39f274c4a8519ba33645828e6c1dd20f5472603e91c8a39701f41d38142917722ec07b51958b8646528e4c127026a3cea8e3c2cf07520cdc3be82f6a32b01f48ca51c3972a211c5c4414980fa02d48e18149145d470e05a80b72385471603e80210022035406c83b5028d46ee03e807b02da28bc4fa817714c12c2603e814502ee28ba513cb092376289a8e1ca2f076a2c028e0c9dd137941ee199878720f546fe839820091bf26bc46f51bd881a0c1c14051bb816a45d28dcc07d00f6179c0b651b780fa46d616887c506c946ce19b8406a363249c4e0c9c3138146b61f585470be146a68d48be3107e2f7a8d4c855109230728cfcb1110be2c728cecbd7108e2f8a4e3c85f1092303a45dc8bb138d0bee16782faa05701f4168902aa2e31ee4405507b84021e74839c8df135e2712816c2530dce0752812c2cf066e0bda60ac85f178f218c5b44b9186ce129424a85cd050e0eac0be8aad074e2e42556ca9910aa2ab25c8ca93164b2c4442a8b2495270ccc3c382c90ec606c4508c79d05c2225e8bd89be850f0a1c5ef885716b90a1e42a886316e105f6561885515a9039603e802300220a1c5498a1117222c841648325204a16a40be80e5205a2f6c5e385350b8a14c40a18c1506ce1da442e8b6d07560e5456881cf168a06c43d982e111fa225c4ea87e50d9a1b542078bf0978f2f6c50684a5092a01f4010801101b2171c0a183af178d40b6506807d00f6183c0b6817f14f503960be807d205a40948b88a1117222c8460a876915260c941648287094a1254011801106ce467456881cf03620b8447c8901113a22644ac895520e62f6c2e3884310ba156460c8b6d07be0394302907aa0e716a403e807b0c36183c2b585750abe05b45d58b8d178629ec3c6850d01c61514290845320e546760be83ab142245c460a8b6d10b630228b8ca11204a05f403e807b0b862f6c8b883af16da45040c48a7b231b039c1f5816aa2e301f40be902d8202050a0c7c53501b505f65088a47204a01f403d9171205a2f6c0c7817d032a283453d8b6d2317039c8c1c3dd02d540b600c8011205945c652384a5092a01f403d85c90c1e05c60b6817914f505b60b6831502e140965088b91164201f48129171028a291c8ba80b3141a15ac5ed807d0c1646728bac07d231545c68ba9170a2ff1e448cf5175815e40945498a1117222c8419282c900fa0084008856f0aaa28340698bc3028e03841b39175075e30543b482e3117322e447d51758ade28342b38bc717b540965498a1117222c84192807d004200445d5902522ea305481180d901b615d40a383af230a3022811c07d028a291c05c918d204545d65908bab0ede0b2403e8021002245d40a28147015e03641b385750ac60b8c5ed8bc3120216ac286889912aa148a8bacbab164200840088a4701b602e42d89022a04b0a1c5088b9117562c848b8807d028a291c05c91832049455e3a78808a0db291c590807d20da0e241b9917ea0db291c59080210022283406980b31e312e46508807d22ea291c8d48145235228448ba8a4722ae2e345c8807d028641b41da83a70aea183c60a8b6d141a211460c91ad235f)) (q (ReplayFast.packedGroup 6 0x1a7c2b4855d0d4a2d44224843516ca2d545ac8b1116c210fc5ba85f9084617748604149913a06344e380e5108e2dd43c887b90292154c5ac849d003200942b3844916a215ac4fa85bf0ef6202440684a7092a00840088b090a5a142c5ce86ed0766034a285c69b0c922d943ac843f1ce905263dc8791094e129424a802500422d540a48b590a2e038c28585d30c1e47241948b010efa203440483b30dda0b3c44cc6490eb1142e5aa814916b214340128021094a145c3b0878700fa226459b869b0d421df45b08b511602108c194879d137e22544a885210a4a16a405780b9028a28ba0a4c7610f721e443c3855b0abe17945a889f5106e474444c8335062a1a1434d879d0aa22d844df850b084622544a885210a4a16a40578148913b06344e380e5092a0094010801115322db43c3884716ea1e443dc910514c2240c3a0875b0ef61df43bc8b55160210ec5b083290f3a26f444e8959165a20dc44c83130d2610f45a28b590ab6157c5a889f501b2108c5bec0b720852d16071850d0a892cb62e985e522ea2d62481d10514c246dc59687b90f222a645b68b45060a240c41b4b45a36e2cb43dc879115322db4253849500fa00940088b4516a2240c41b8899061a0c4c5e3843717122d842e185bf145e2d54083842320b5240e3c3807d0c1e20341b38b7d145e05141da80af16020ca44814bcb912e474a5bec07d020e3cfa5a2c5670aea27d45a2860f238a2c225a2c567004a0084252855b0a2e15d43dc8791094e125441b8899061a0c4c3ac862b1712170c8dd4a998f1e2d120c6c9c701ca218454c87910f7206345a28b7d0ace15d45068a27106e0fac8d74a2780fa183c8e28a2697131ee44068bcb10112df63c8818d168a2df40f48b8897971bb4128918704452f1e24e8025003218ac8c487590a9211225c4cb7d0f721e4424e8025003246e453d8bc7171211225e3c69323121d045ce817b148d2e76253849500fa170c0a38809172b0edc3764b7d913217942f38b20968b0d1c8d04b2180321274225807d00f62e345ff8bc314f610fc82e814f202106363dc8791094a127403e8025004200640c687790d4a1a6c3538b8d17fe112c44c860f0bca20245e18649087e39d43ac85170a5a289e1438b9c831b1ee403e818d0ae6159c2ba86a11756283444c860f16fa47140a2877d2046289a44cc7b90f22129c24e9068831b129c252849d092a01ec012802300420064588869f171a06348a3868523a106368db8b4505962fc43dc818d0e861d6c3bd877d17562c842118369172a22642e191b9148e05ec53d4b958f22179441b83150aa122665d5807d178614345ca8901113225542908525026a02bc5cec145148d2e56191807d043a0b8c56880b9148e0edc0a3418d8f72129c24a8b950ad616fc506880d10121bb41db818d148d2e563dc8791094a00940108b7d106e2cdc1f5851714f62e262af818114192df6253849500420044307880d10121bb41d983b701b60a1c5234b378f721e4441b91d1061a19fc3ac4b118f721e4431a86ab0ee215a42ae851720621d64404830d0c1e20da54cc84f10c2271c07284a7093a12540128019002230643c783470ee21eac354869f0aee15a42ae8ac3086e2e54225870b180a28545d98bcb17f21e2c313876b0a1a10fc07084230a8a431c4ac8717113a260432049c7938e305424e80e5138e2df41a3878f0ee21eac34f8025094e008c561863500f62e7438783e903ca087c14049c781ca0cfc54c877915862cdc6048b11138d2cde072833f15321de45618b11138e4502588c4a7093a01ec01280190f221ee41ef883722b22b9438781e90d364624233914695cb079415c828095871e3c35287aa95332a641d483ad06ce0394011801103ae457c8bc8ac317ae2c745f68acd05921db40db8a1118121aa45c484f71ea12b0e0728a9922be45e424a84a7075a1bb400883a90046075c1cb836715ca2b0c5888bdb16422fc40db86d109f641d2588c85f166e2c445e682cb0ec62f1a8bcc49d092a11dc27f4ac395a2217c5614ae581ca2a648af83ad07520ebc354917915c9461639487250e3e43b2572c01101ca0cfc2528495003210341ef83dd07b601a42b881010b922b94143884d149d45e610f915f892a129c1d686ed075e0cfc8bc915f22ff1e3c8d0517997ae064c521515fa2be217c5618bcd0da23f528afcbdb0326291a8a0cc19109a2f6a85bc49d092a3fbe23c850097c708442074bd18a521d625e3c1b714231e1c1948a10976f0f7c2064b9d8f7220d48bc87b9094a12748e891ad10692a660728a99059e0ce43be82f50392071417b84a7094a1254376880f101614d43dc85c9138e03245ce8b7d176e28325cec21914cd2a6603e915101ca129c252849d092a01ec01280230042004454c8fef0f1e0d1c3b887ab0d521a9421a90b704322e745eb8b1d16822e9c5c48bed17a2108c5e38acd06e206dc8334b9d973a2f1c5e88b5d109e2f8a85bc3470ee21e3c3d5869f0f72202c81885170a8e41a641b91d120730fa43874bc7857608641294b9d80221254012843500fa454425380230dda075c4058b9d0f72213456c8bf9172a2d345948bb306e21b4421190b696fb2df45eb8bc718112df68c28b7d10be2d727f7c0e520d240e45ed9185109a0cfc7f78c18a07303944e38b7d10be40e45ae506981ca) (q (ReplayFast.packedGroup 6 0x2b941d683971446287c1128a2a9223283403e807b02da2bea2b1d1c113b505264e384a500fa01ec488816d0292127452185ef092a2d7451381990a02158c4fa49c780fa01ec488816d094a052424e8a430bde12545138b25138d26564e689949487289c527891093fb01f403d89fc922328344888f8714f629aa488c149094a127452185f5142a24445304149944e29dc8dc8a0d029221ac30c8afb942a29fa0a4c14914ee46e453dca0d14f6061453f4a7b82e23e1a0a4ca77141a2dc45b4886b02923e1a53bd0b7144d29ae0b88b70941b289c50690b6946701f403d83dd01e205aa50cc4a500fa127403d85f50bde15348c14a0d941a29ec50a4a0d94d629dc5068a6115ca295c2058a271ebe2bec20683d914ba089452983ab1432186c5194afb802200641a08aed867e019a572c07b07b646f253bca6b141a1f34253849500fa289c30c861f142a28cc5308a19028e0eac53b8a530dde2b663698f82946701f45198f3086af0b2c083835695a30b2c1ab4a838c32289a53dc615144d27fe03e807b13fd28365068a6b944e293e03e807b0c2a05b2506ca43030a2832521c621144d28de0e38256946704ac7be4a2f93ba276a513c07b1df6024c7bd4a1580fa01ec50a9057029e3ff250ac07d00f605440ab8fe6941b3e1c42d8a7694131e3c1a387aa940b164c0ad810a925f273449749ff87ba1034184816a93fb0f9c140831902d527e63c590f2938f065c0ce89fe922306140ce8a6a9207040403448fd938623f247dc0b723a522764ee8910912b071412942f581c64722171d0a3213e114c84c418d83d21a4a0b8c9c701ca05240b88b69031a15a42b58c091412212c6079105030229da0c6c14901ca271c0b88b6900fa01ec171860f0b8605b40c68a4285c701f4171814505c6052407289c702e22da40578ba700fa051c8e283b50aee157c58e8c09177e0c8c3b787870a1a475444a89bf0f390b8e0a480e5138e05c45b480210022290c14380d50aee30244258c0f220a06360bd8a7682e34654521817105c60634407833f094e1254010801108120a1c18680db0efa0bd20c6c07d00f60632171d195148601f403d802100220ea406d8287031b183c0b6817914ed05c68ca8a43004200442b585bf05c6159c012856b141216fc3bd91951486129c24a807d004200448a8880d101e2d043a8875305ea034c58e853f01660dcc21b8657207505264e380e5094e127424a807b004a008400c8011029246540b885690ef615ac2df85670aa611240c6889d101a203c3a982f501a623ea285c3db15c90bd619f850b05ea071437648fba32a240c2df8286913b4654481802100220b8e1d480d3050d06363c887b907be20344048ae522b20eb4376870f0d3607a48c4417181ca052419f89c7232a01ec010801102e21e443dc83df236e44148a58ae50c1e10241d683a901b60a1c5118a2b143e286404082251df105c60728149067e271c8ca84a7093a125403e802500420064008818d153205c4167877d0752471c285915105ea03540e285750abe1bb4224840b0812202c15c8205062e0f743a7869320a6211c5904171a32a240c03e807b05c6183c0b68171108e05e4541417180fa01ec0b842e3804200448ca80db050e240a0c6c9c70292465407284a7093a0084008818d0d4a1a6c353870b0a16036c44e88fb20da211c17148fba32a240c1d688fb050e186c4039185043e08648b64903948e211c527489d81ca05244e3855f113a0eb447d821f120525662fc86229207227419f84a5093a125420683dd0bf208642818623100e46148b648fb95a2211c56c489d843e102a285c779067e0b3c1d481c905e906360728149067e271c8ca8495004a0084008843b031a211c5278bb317f20b8c2ba91c30846142c06d82cf0efa0ea417a82130815142e8e38b911e350b8e5d98761149e1e1c03e80210022035450a91c7066a02d4594879d059226fc44a88fb05c60d9c1b99151169906368ca84a7093a01ec28589030e1625640c689f90d5215740bc849d094e1c2c8ca8a3d1466293c44e8a3693f3008400880d500fa01ec60c8bab148e283451389f9016a409c7f2815b20a1240e0128495002210ec8ca807d00f6008434f86a117562fc45238b8d0846240c06a8a0d144e02d4820902102b63f82481cc19029a129424e855f178617e42ee8f9e8a1701f403d850b0d3e29ec1ee816d02d6039c513450b804a1254008843b232a129c24e807b00421c2c0c6895901aa471c4fe8afb142a2ca45d98bf9180a1be405b850b120527f68ca80210022256406a91c7093a00644fc890308a2112c355855d13fa227458a8be91742280c05b904893fb008400880d5004a125421d89fd146e2e648b980b5208d27e637d86f715d925662bb85750d55240e8ca807d00f6008400880d5238e240c2b98a7b144e05b2481c021002203545828b7913f202dc794489d893a009400c8541089e1254008843b232a008422886ab0aee03548e3889d087e1bdc7d9489d95da2c645d18a050df602dc285c423208d063615c8284829306344e380e5094e127424a80250032004444e814914c244145ba884716da1aa434f85690aba1a945a88449086a2d943858b5516b22d8421f86f70846431a0a4c89d031a271c07284a7094a127424a807b004a008c0108019002205340a48b6d0d52) (ReplayFast.packedGroup 6 0x10b234bc7730d2e18ac33550b7a2161634085800912152d662c68b55813a043a5a4c0390422019a5a2c0a502392cde13d913e94a7193433f86349423029406a4a058d72099c38149e78d0a112a4eec20904360c7a4e9c4e900ae02224e8c213058d273625f909e939725fc3f049c3809644f24ddc763142126e62758b44936f13ac5a449b580ee28124d7c78b14a5267e11a9168930b13948a3422980f208a2117c079045d19f63c5867c8cf71e2c33d44278822109a118c079046108b603c822c903b01e4892442b882210aa216c41108591096208842488531044214435385960d4a2a1c78d0a851e7e3c3879e8f371e1c3cd479d8f0e1e722a2c78d0a891e263c4881c90371e2440d410980ee0422087c077021d043603b810c8883104c22044438826110a085c07702150b8616482e085cb0b24172408380ea020a4bdc3c721e9257e1688b3692572d642648b54923324ac48c48f7925623da470c92b11c122ae49588aa92a7270c4af49079386241a490c9c312a5224e4908892923f248448f48ed924223b2463c921118d22d649088b491532484454493f939a24fa006c9cd001923464e688d0928325ec4a0495d92f625724aac97b12a924f64bd893c930726bc4c248ef935e23ba4bfc9d313a125de4e989829227274c48948f193ba23c2314c9770c5125f64bb89e6928726ec4a1488d93762232485c9cb121522264e5888892df272c4cf4961939625ba39dc9b90e75257e4da873a928b26dc39d462992fe18a24a1c97d0c5116564b085949283257c2ca448b9286122a49fc941091524364a2848a921724fc2454301921a0c02484c90b0601241e48483009117241c180400d91160032449c8930019223e447800c911b2234006488991120032859c07d00f605b284fc03b086d28e620c8a38944f0f54513418d8f26063283ac79122b12b0e1a38ac28bef10642fb4aa98d2e2aa2836c793231141a63c8914aa0bb01f48a9411f80fa047a08dc07d0235048603e8120824701f4091444f8836113a223c41b088d021e03d8086a0af01ec87e408f80f6023a419c79110650d96168836486c70b441b1483b8f2220ea41ac7911069047603e811c8a2f107428b47ab8f1e1eaa21ac419086920e63c88838815b0b5405642f7859e0bda349c7930d25414e3c990f88d2b1e4c34a468f8f261a3a10ec76d043941463c990f68d231e4c348444d88361132224c41b089118d620f863488671064219443b883210ea21cc419087110de20c843683570b4c0d5408980f60222284c07b0a1115463ca8550811713bc0454af78e9a2bda29dc4190a752c062718b0082e320f40b840e5907a03924d2c9a312e726944b94c198b363062824c48d09321722823c273063d269e4bb89a68cb7192c32d8758a08312fc20c8531087540ee40b8702973300ec25f84190a622e6281bc03d03a5409e0269026a06319d43575027809e0c7a811c6b90e0501c68a286da80df01bc00780708c3f12ec30f850483b31f742dc41d183b200540e8408b80f6015413e808a9fcb0cdc1a080d29fc3057418f4c198b321d625accb5909a2134c8734c1588fa01a2110c221063d303e44888c4921f0c04495890e9683220c5a0888498131e9c2c148bf939a22fa602c6b50d6618ac34a4bff807208640ec4be9883212e421a4bdf9e6604ac7c64bdb883a12a25ebc3f50faa383a5e3c419008210da5e1d0b30faa42ea5dfc2391ec12ece16890fe96db2d7c5bb884916dd25a64b489a512651f0e3e1883691c72db44714bab809600dc033436185a20f8c1b04ba7825204dc79d4ba38c1616e25cec2d106c10d7e168835e931b270c4c64b9988e610d25c8c0e707ce05aa5c6c519206d2e2600e81d296f304a479c4b75883211d429d48af939a22ba5b8c47b0a0d22c64dd88b0917b22f45b6c9cb12592da63d3887c96cb012c89f4b5d8d961b243ac408d80f602325accb5521be135c86e4b55899a132c8704951a34a25425a8c4790a0d2d3601484a8969320c42fa4b45904a1c425a0c77110212cde3df835e965b12a4594c41f0eb12c961a6838c964311e40354b1d8682101248dc38d11c6272c48d4b198bfa16e20dfc2d7037d2c4689d8992961b00e40e746198c32141248ec9a5123923364d288cc92cb27344b24b098b2e17d2582c07d014a454a580c07b0096022257dc7950f2217ba57bc30f0eaa1a4256ac493091a1a143874a8385ae0752461c9a5118529fe01d806c94f71fb43fc875894ef014422e844a94d714e406a4a618dba2976527896a94af0b54169802c933725dc4cd86dc8a7700fc25f853b0869294e0ef90f2949f25dc4cd45f7808210e22f9c5f7093217ca525c49b094617c2521c79107ca2c3241bc791106d28e601d84730871289e3d7878910821bec40d4a23859e032419d82f6942b01f41aec2d106b9251e4a3848a941b24bc4a5435d87c60d724ffc3df080d27d603d850a93b701f47af834d1e61271e14081f10e1524462bb8068829329dc4e38149141a276c4888a7f144e18644ff49db938e052443c89ff08162b941d6839714ae3d7c529822514b9271e4ed8179138d276e50a8149141a27d44ed8a8315c927d650c89f5075e21b420549f5830e2f7a4edc149141a465457b8a271ebe186420583ab072a2b541128b48938f05245068a4b030e3d7c51c88790816)))) (q (q (ReplayFast.packedGroup 6 0x4c663c182f8a62f3bcc04a8f1ea62b3e0c78580951f794c4e075802ca6233d5c31e8fd4a61f3eec2568fa0a61b1ebc95f87e112fe277a985c04909aa020a984cc6d18d21b3c63853078ec64962982c9c113554c0e44e89cea6031e9c23e8580a5ff1e4c3c8870aa5fb00f406952fb89c213fa97cc6b9099a242a934c587099624fa2e8c07924d1172e2e584910ba103be07780e700d14bde034806b03ca48ca97ad1370b793fbe2718feea5e70484950811ca5e3138c28052ef902e1782976c03b08ba270a975c4d70d8240ea8c2c58d23094ba623c910ea5cf25a42dd52e588c614024b6c91f12d94b8e463896ca5c311e403752df8d7608ba96ec4bb0c36140296dc06900d6039c4ee52d989de2d9296bc04b166d4b56233806d0aca112245cc8b905c91bce3af87988dd71bac24986f2a0d31ee42f29068a5a7168c08f512b805a295c0f5831e8f7b1d4c3a381f122551eee3dd87bd09514b461ea881aa59f099411652cd8b0e12bc48652cb88d201444f352c98f7221ac40452c78ec61e72962c7b715a12e761ec8b9ca5871d9c2d887e0a5830e9c20451dd80ae477295fc7af10354af63b3832d070223ea95dc0510892157c03452b98972427a95bc3b514454ad63be8a2286c3044c1b052b38d861bba958c7b9106d4abe25e84fe9633161c58c52ad8b2e13ac254504180824102881c82522054aae40b8e3e8c0f181c38e84fca3e3145c8f8528b8c3a4a2a954c51723e54a9e4c986dca54b292c2f783eb10694a8e46f88fea49b49345a252a187c6257a94fc4a30dd9184e3099186a53b14a494dc53323e54a6604d80d8a52f1674090518789d6461a94ac48b0b6744dc2d952938f1e1ab28f8c6f30dda1eec8f8529184260934163528f83460032946c5970bdd4a2e3fd85c6a083199482051ad8cca093421d91ad0dd906ee0d181baa35f02748d75135806a238c89a5289803601b2943c33900dd4a162d18172950718dc5415135896a44d2325c64b09514a0e3618710a4d71e04935422b834610a4471822aa50346e4087527fa3d6177a60ac101182949f63df8b9ca4f704045d5512da25a06ea93cd04724ef059c04452758d7608e436d8a4f121949ce2768088a4e300d431e842ca4df1aec485526d88fa01ba935c1cb22ed49a635d893ea3ef11d48fb526780d2499607e8220a4c708640ea525d8966497421349c389d201444e1526180a2106c2338984a4bf12cc28e91d524bb25a48d4525b8faa182c2de525986521e6a92bc5df24ab25844b1525388ca279a928c41b08ca2612927c09d02151f163e283e5106949361f18120a3ab00cc8ea524b92fe1f7a924c269220d198645a89468c9f193c3308758a48f44dc2455245934e229a921c34b0241490622d8434a47f18f488d52358096411c4ee9234a47b183c2e3523b83ee06e291cd10b021548de18f923581fe2eaa88dc6b92235487601d84190982427c21a864f235a487429b4221841a0882919c10301fa0c7a918c5970986183c2e485cd0a6614a4596c7ef23e62cb2917c58d021617fc88590fea45b135c48549c38892270c225522b84ee021a823c089208e44fa914c8b512d914be29791f2a44f040c17b522580962d22911c5970c1e1722910c16702d20c7a823c3e7208d487e01c804b222546a62ff91a8a43b169c254521b84be44fa90cc13d014a0482325c1210f8e0d7a21bc435086e192c29b5217838600b2085c1510b26042a90ac61d0b8d484e13f808ca4231b04115520f89de02227f0c1611fc148361f287c506bd482e07f9026a41300740ea5207920a2364100516f806e45ba508c13d1421481602d831ea407027405e51a7814a00dc29a91a6a403151c28b51ff8d721be436d453d8986200429e85cea24f1b0c03e9126a3fb079414149e789ce279a8fdc5fd0b6547e645888c0a3ef130432b909ea32f00e48cb51f5838200b259bc4ef166d47ce36391f18d8a1d628f7c0d301aa1e0c8bb50e78d82068c87341bf8a32108c0df80d6a3db30643ac86c7095147ae49f897094d700fc53551d78982475a81bc02703a5037681b82f681af037400980d6a3d316943ac51e789861ba48f2c80117b71fbc60c8bdb0eb1478e26186550c9230642e685c90fde2f428f0c3e112bd477e361824d0dd9475625991d4a3bb13a489f5189807646228edc47300d1476626187fb0dd1475e332909ea3ab147421351c58f9a1ba28e1c887110a1ee441d51c187ca1f1441d48998caa22628dec48d09361bb28ddc277063d46e6461848aa35f164c4a388c7021546b636386c50a6f14ac29b8758a353161c2da51a58cb21bb28a3c03b0a72451a8d0c77b1019467e26080410cca11cc21b515fa2be46128cbc21900cd465631e81a30dbe2c4411550f9806643e28c4c45d00a201a28c3c8250bdd461604e812f0215460e0de80b9085945e63e48360a2eb027408551078106441c11551738efe14fa8b4c4b70faa1c94370515f917a42ea8acc01b00d1454e0d1822aa2971a14223512789d6449a8a3c473086945062ac84488a97152c22348938d76068c4498946a27b03d405e51258b0e43de87b822aa1ff258c2da50fda04e019a87cc6db228a42ea87bc8ed128d43d634284690d5d294e0d48a52a1e71e9c44350e784d208aa870c587128d437e0d3802ca18324644f246538ca6199c3ac50bb8a3a) (ReplayFast.packedGroup 6 0x8c0108bf8804700440728023067e0f7c206807b00220394011850b15d246dc59d817117ea129c24a82bb158e1bc45f686d3044a3dba011c01102e22fd45b0885b17d900864208bec802301f403d8f7300423e1c022836700222ba41318fed069a472c59d4011a79a2b1c010804506ce094c7c38023002201ec0bd8b610a160f6c8d981d482f70d9c5dd8b15273e2a7c1578bec808b01ec787804500423e1c7b9826315d22b944fe8b6100e705ec53840459f2e00847c38f73279a2b1c2538495147a0ec41db938f162a2fd45b083230ed206041318ae9008a0b840d686e904ad01161cf8b3b078e23e444e80730089060603d8f0e80e7053c9ec4021a79a2b1c010824b1f2e4f345638021049601f49ed807316764edc9cc914f06c628545fa8b61060a1cfc538838305ee28f40648181140501ce7b9834d00e500867b993cd158e01f4010836706a22d845dd8b15273e224c59d836f069a0db45fa8a3d256a458c82f489380fa4e721a8d3cd158e00847b9807d06a22cec1a68f4480434f34563802116c23e5c1278ab686a30e4c815402180420f1c1e6939480434f345638021162a064451e83b11f2d01ce03e8f44804301f40108f44808b0e7c1db8b3b27862fd2010c28d06460fdc492897f124e270447e82c91ee64f3456389e900e601ec7cb8f0f1d2e3d7412780451fba008451e839f076e2cec5fa83510ed21f848e99259096e163404e803117e2224c26793dd1f810086092802123a6496405c80b317e22e842b88a0280430b5c00880210ec61dbc16f8bf117423cac9efc57101a54f7624a849d0a0615cc28253db8046004458a81d517760aec5b053cda79a3dca9dcc3f70ec64ee29e6d3cd092a129c11986eca79b4f6c7ae8fdd046608e49e68f86a7b708f47ee53d993fa29c25ddc36917754f5e3ae879aa7ab07740fd53d38ed2474a9e8c3b70b864ef603e8147147a0db45ef5395967646dc5fc51cba0564e545b0829b15d142464918a2f278e206c57486f50509276e5f693bb092a12745e6850509f6276c848518b8ec60b828b0c337222f1df48bb4bbb87022cec9db8bf49467008c0088ac703ae4ef48b641f98192050a06fca9f00fa008c008807b156e06b40ea83a52732096459d828d056e0b2c57481dd079e45845388a3307ba05ac5dd80df01ce1e345018331222e07e28b0c17f02f2472c5014ab784ae096c1fc83ab147a2adc0bc8a70956f01f403d816b01ce062c50142bd953e01f4011801100f6074c8b082bd156e462c5384ab780fa01ec55b8ef7029e3cb255bcab702f2472e51e80c923950af656393bd0022008c0e9916d22c22d8415e8b91279f06145384b9180fa01ec5c853cd804600449e5c21103a54f2651792bea78f1bec42787b725a14e5603e9394a78b3dcc7ee823d1eb94f0e3d98ad0a7830fa441c53bf8f5e1e229ddc29f05660ac49dd53bd85260a9c15193bb95d22d844fa8a9ea77346c492c53b780fa0e848a853b5924628bc40d53b38fc24ec64bf89bea75f0fa495853ad80fa01ec0b684a5093a28cc43c886d0bdd4eae3ff85cc85170c6414553a9894a125403e8143028e03442e353a78f6e1e224f3c3390f02072417c49078f6e17643c4404788c2279a022c045008e241a9d2c3dd08114e8e19e82f6a7430cf43bb9176a73f129c24a8339038a096c8bb87810efa1ba29ced14f06c60c1439f9176a7371e0c0689024a7330e4481553978ffa1bba8cac23d0d8209a48ca539587c2453a9c9c8070ddd27fe1a1887113fd4bde1f392f6a21301ac0778220920700dc48149b582b626d4884930aa6db16341a6936d181e4b3a9c8c345063d4e3e1d5840aa71b068c40e538b900a1d6210bc2e7042e073a38ac4a10e294b3e36092cea7130cec179538780de040c823454b89ca152a9c2c01302414e0e028806aa4d312bc934538189d2411a9bfc4a100594df6080806ea6f71ddc5114b89801e2e229bcc01d0cda112a9bbc8ed13514dd626e846326e7014422553718c561a3a243c04b0a1112162428009090e4db41a688c526df2244117536d869a04c4087536b86720bca9b4c2eb039d4d9e02b89e6a6cb028c07c80d8a6c7198c3288758a53f124494f5361807610e2303c4cd095a4754506860683f30cc40fc490f85960f444874b4d80fa169c1ad8b4ca6bf12f42814bc789722f1a9aec0770d7608fc1a6848b121a230c448810f000e4b7a99bc615266d076609b85ff0b0e12dc0ec49cd88e227329adc475213d4d6626e861b25c94d5e40381428a0318442805355926a293c36b53538c2a2d429a8c6210a0d4d3e32c86eaa69b1244280534b8156145a9a4c7fd0dd54d1e2cb928b89864a2a9a2c0e30a85481602c9204a1c743a422990e2a68707ec9a0d0730f39148e2868522a67f0f7c99d533d80ae13a4224514b89ce452a99dc34108112d365a68120a673003c904533789be140299ac89705c904260a78108a66712fc01d843aa663201c402866881af050406b532f8ec21e6a996c5bf0ef62022995c5e726530fac41c53198ca6010421d4da7896a12b47de418f859e0b540c74d91847e3d7a6c7cd911b4e13e46c74d9189ee13ec6c8527580f249d2370c0cf26311b6636c84830dc14c9e3ff85caa64b4c8473353238f46221a990ce7b012a394298fcf9b012a3bfa98ec64918314c6e3ca878f0afd)) (q (ReplayFast.packedGroup 6 0x23644788270a78713b49dec16301114eee10a8066a76f029409d803d05d6036a8f4c5a723d14eb600b802b039d4ea6276808e85cf0b9c0e853a7814a048a9cfc78122ed4e7639f874f0cdd4e6e29485cea7331e54078831e87870eec08983c2a5271e4c949503b89ae40ea9cad33b058d4c4e025807b13ba018c98953938ef219ba9b6c47926bd4da61ff82c6a6cb04049125359843e49b2572c4e315c94be607c8baaa5ab0bac0e849db806a276a45cc327117110de2388436a2bf00cc8af50f9896e43e285bc077216d465625a9194a59b08dc9b652c789624be295dc46725754b1626592cca45f04ac9174a058e3628128efc24d23bd4b0623d912091270ca4449448590a64f5a005c00b09094ae619b92c0a34b09348d24e97896a3a5a314c4170c51250e20b8942a17700cc85d49bb859226ea95bc3dd26754ad601b9364a3170ca48c5528187a64e9a938c4b524e1497e19492c6a4b30f4c96252018b3e48025acc12f16b101c625a8071085149461d3939aa2c30ea48b046e186761b82529c77d256d1b263648a5295871dcc561524f89361bba920c6c1045d48fe261939281bb03740e8523b80a2118c5e651df8986087c01c91a50cb2477c0e981a70352126c23e801d24071abc35a92d50d29478623d910ea34f04f48d351cb81ce05ca8dbc61b0a0d2b1e26f8ac6a36713742318502a31b235c91d428987b60a228bcc80717e1458e10c806e8bbf161c2ef515189ba118c9af512d8df61782889c5fd25dd305601b8c14a1bf1e0433449858836261281cd0390e1542ce01c93caa0a318ac34d9050a123119c8b7508d807a4da282fc4c1228d2c1609e8b04a007117484f4fed88de4ae27a2c4bb0c364bc274bc243247d2fe6261880717e205bc5fac59724792fc62ce813f0b9d283650684fc97db04d492f4bdf89764d625e6c03922252f1e01b804b18292eee1f38282974f00e48884ba18cb2074a5c8d23300d92e0e01d847522412d8626e84489677270448a4b2988a644ca58ac49901112ba646988e695cb11dc9af4ac7897a141255bc0c700592a7e2c385b88fc326cc4e787e094e3015c9284a3d883a2ca2519c127249d28660939202942b11b432f8bc69407104c2c384d1121510ce31b843293fb195c4e649f58dce171a4f4c03b2481046608c917893b744b421449c78b0e48b2492c46f09724432483c04b16024bdc243489787424782389c3d30f6e0d54860881a8e1b1c4c24d870c9127462c44b93068fdb01dc1a686c1250113fe052811a89eb106c02d90de893b15342f842918f661f82145c7650f661b3c3ef40458eca01120cacba717bd06263c180cf244d05d60f086f913f105c63af807386661e6a022c6d50f660de43ef401180fa004441e804517ea01cc1b39151167605c4563836b06e20ddc5b08b15147a21dc0ba939b256a2fc44f08ba11406270419a932e82e301cc1b3804517ea004441e817116c221dc5f8817513c227040c08a9f273e4c1c58a418186661e7a0bac07d008a2fd4039836722a2062459d417180fa01145fa807306ce454459d836d06d228f458a92b5140605c40cd8bcc82e301f40228bf500e60d9c8a88b3b06da4f4451e4073808a2fd4008883d032a2d840c0807317f246dc4348b3b17e205c4197892713821e7a039c011008a2fd40c087ed032a2d8403e817516760e8c1b28a3d07c601ca0bac19516c20f340088181107a01f403d81710f6e248c44e8a2f258a4e9c40d85d30dea0a44574815114e20f9c145817485231edc008883d032a2d841e6818102e2248c517881b0df62fb20c0c04517ea004403e915116760a440c08bf910d6276a0c0c291032a2d8403e804517ea454459d83c7002220f403d87b717da12748488180893b4eec5f643838dea206a148c19516c20a340c08923145e249c4e0807d008a2fd48a88b3b078e004441e93bd0c3a2f341488bf910d22fc4197879e86a314d417b4291802220f49d385d30bb242cc5384195808a2fd4008807b10f221b45e68bf9032a2cec1e9829103124eb450c89df14e2244c2ec92c5029e400a148c011008a2fd420083ad0ffa0ea4519419580fa0e5c8a8417182e22f341c1804517ea06541a88a3d15d20edc1488ac6870701145fa8011107a25ec0b88b15179a0ed40ca8a3c830301f40228bf522a22cec008883d078e0fdc0b8832f065a2fc40c08a02831301145fa8011107a21e443693ad179a2fe453883d3120d0116008883d008a06245b0887117e21d7424e8383004300844ea449d8f9a0114008818916c221cc8db8b3b06ce0dd41bd8b15275228f21c1c045002206245b0887117e21d745f68873179a46dc59d87b3107a01f43f087df0b5216bc3698a3d158e0eac0a3418982e22f340c4819b140506260b88bcd008a01f403d8189231a29c21a8c19b0312280c5c88a70857b27043cd418197da2f3424a849d0af22e0c27f817b89ea3e2a022c0450f9a0044441804516c205c6008861721664f3a022c171008a2ba20b8c7cd07b627d425384950dd2037c15b82bc81bf129c24e807b138e0a12022cbf90f9a129c24a849d04be0f545f687110dd21bec51389e311ea011406f93bb0291037e00882bb08022b1c81586d316760894846404580222a7c14c81dd029209bc200902b1676089406f8ac680472784010c9c10f310046008817117ea) (q (ReplayFast.packedGroup 6 0x2e8e3ea8ba2a8e3167409f85cc98131884604546f806e241a97ec2eb25f951b64148884834b06943145411827a504254fc5ff153d51ae0a085caa85f04048cb40a3814650baa34c3d9072e257a9f0c4d127c1519e0258ba6a8cb0b3c06c46bf8d7e164448554638b3a048aa30c7790ce1035e08080d6a733040c9cc4583820214d42c1409f813e0274a1b53678f4e4d9aa2fc337063d457e2c6915e9777015c274844b23ba07c45dd545d89ae4f82a2dc04b010d1c2638486aca5c751549719184a8b3297436c541b8e32506aa2bd1d512d251562c6851d025e16d2a29c25f226951463ca87910be5513e13286c1034643daa26c93f134149be03c926ea89721b483a544983120bdc3be85caa88f1ffc443544587b6101aa21c3db0505510625a8429228a1b7aa1fc0a3005950f635c84d3121550ee35c84d3127d50e630e85cc8a5b0f7c41c40a78a5a029a06bc53501ad50de4a0873aa5eb475428e813525ea24caa1ac7c706c550ce0a885930bc150c6094834d021950be052816e814f029c90054278f4e1ab231ac1a90c6948b603c922ca47b01dca13516b8a3245aa36ec6b90db945ae2cb87cd247905a68b581691ef550a6919806682230c6418981a702214b6638d90eaa233446449a5135a26a49d2888c21525b105a68b591111ea250a40b49133126a12d431e803522323d9a888c03922d6012c7dd847d222150b623e8fbaa8570ec40ea5429a2d63ef2a13c58d258d509649a8a4f0db146be03b91aea8470f741d58404a8432834899541f8b261fb2a0ec3811125506e31e921aa83302a40165417a0e61e6aa0ac2cf05a607529f9c5750ade171a854c60921514d9e412861711094b66033923324270b3c16987450eaa19a40ea516ba2d6484a10ac215040e0c7a8b5c169012e4fcc7a480350c7a4b647c287190d7245ac03852d9a26624d4448936725b145be23e916ea81f04ec090540d843200e48b253f3a7e64fd610c8039009645929dec0e7063d2e4623e8b90a6cf097c7af92758d7608f48a9521b8d7201c2878c71921591c8639090f0884b14642124ebf8996180c27e488187c20a0a2f5c5eb1101035e17580d6889f13a4227416982d239fc3ca879308a2012c2268453012e3afa88cc243149e1aec93a8239223145d6093917482d3503c7dd8f7b1f7a369c0b48935149e50547a880350c7a090c90d93ff1ece49d644888d703760a648a9521b9f7a1aec7b342618b1a0982909c0971f0505a60b48e7b012e399a4cec96b149e45a248fc91f13390f0690685f484c304ac2da416988a24fd4a07804b1f7a3dec13094151ea249c428c83c10e4a1c6c7e08fbf0f4e185c1068583246609fc0b4905687833ef47bd8da71ece13b4025921b0781233e276804b27790f0612186bb2819098622893f526ce503c7d48f7b1f7a369c02584111f7213441308f39174e3d4401a863d07823d9c121859300ee1aec0d193e1119d0f066d38fbd1e72012c5d38f510c7a3ee42c98f7b082249d47b34261a81e3ee422893f526ce3ea47de94151ea249c428c8f511ef63ef46d38f6704ae01e435d94011f7e13bc1308f8b07821c947e087a7041a484c2c1861d1f6e280c993c96303b1083610686870d650f060d186bb048618f401a93ff14c2264c4cb8fb72276234c11781bd06960b6c90c8f1e84c3068c35d80790a32090c31e803509a2104413087251f820f047db8a030b0e233e46790f7053206ea1e0c13f0c3a4c9a130c36703461aec121863d006a041473c8e7d082249d49ff85850b1e16442c38993132e3edc89d88d3027e454c11781bd04c20d2c56882d70ede04841e0891501561fcc40289530c4a1d62a0ac04b08a22e9a87fca030b0e17fc09a851d21fd504e0548122a81b50349ff54118b3a173aa07c45326ce025c7bc5213820648cc7f09212a803099411c9400a81b2c448a952cf846e04a41a692cf181e0432a05ca4f0dbd502603b8593237228ca530c1d90fba29829aec12926b9222e489888aa80b04d4a025407902e384297ec0a502764bf2a02c51d2351500e2ce811ea4ff161c2ff927ea7c301dc9f05401a4222c4474b53a78b464e9a9b3d36727e94ffe31e82430db54d9e274845100ae112c34493671777274c5dd91dca7fb0884037411182de044401653fb87ba10129fccfbb27ef114c7d753f59f764fce04b8f80a433167490c53f180f6012c01c8a56a7df126424685cf0ace17329f6c3dd0585485e0e69216a7d707448e382c6a06f004c81b42e9841e0ba40e853e982964e9c0a3527780a649da9f3c49109461bba227c7930f2a015c227531380c601ba2bfd1d5117a46120b3c24f100e1baa07dc5e70bd615fa079c05302ce153405180fb01e52eae03191dd04ee09cc4e984e90836012c03d803725f22eac52b80ff246a4e644e1c793089d018e8ee827713a613a496b804b043e086c4e180630896112457b80f12201270e10d821f23ba09dc13989d309d2106c96b804b00f6295c4e19399089e1e4c3369312a7cb093c91f5211834648428f6c4c323d94f8e26186e90946171a927c48d249d4f862c9890aa45b161c360922c85cf083c17353dda44a040c93c53db843649e6276804b24f104362c9815102194486025803722414f6616782d107814f5e16a82d102414f462668f28a79f180c30690eea79b02240ae9046a797) (ReplayFast.packedGroup 6 0x108402586b71f7645d41398277010a004c16a80a913b6019c8c3ce8b246545d6276804b25ae021c0b0815d1e4a303c4ed849b0b3a130c9f282c51f9a3f5ca809175230e18dc03594d92709461e7e686030936130ca8093ef230e4aaaa80c4c30c0645d431b86e90b864aae3fd88391fb21c749555175a25e0b6c7c84085810a09dc261905d2a0a04fc1af939d29b1303e0d18f6c93b73a2474589dc8d6f13b424d848325ae087c9f286b71ee23d9c78a8f6b1ec2180c16d847d00de4e246eb8dd90c3a1c747b946b789364f9410f950f0986012c96b86b704be09cca84863725265364a82801305aa2e4235bc1a309364f9410f950f09d21b3496b828d058a11f403794c3267620f430e94bf0f4e18dc60289db225e076c192820111c227244d893071c3a386c27d87328907104496b807b2a022d94139827709063cb47ad8f131ea2397c72e8f47099a1b04256923328123d5493b923113ba547a241c04b011205345b2825f0d6e120424184ad1e723c7c7b39175181e454a35bcb6504ee09cc025808900f6545493b86b71cc639844ee92332462547e037855502851ade5b2825f00960224a8a86b700f608ac2cb860f15f6050c74492308d6f2d9413b8273043e1adc7318e6129c51ade5b2825f045611f493094ea845700d49f281670d6e18dc115551584ee097c96b816f01ce4d6479f951d125654547b6551d88ce4c4aa8dc4cd09963f42a8ac1a308224ad603b8fcd256a3f5aa80d50108424c3c96b84ed2a023cfc24d93e52a29546627e8ebf0c1a3f4aa8bcfcd14663c92a8ac4c7283f10447e68f251eda3f5c7c8809d024e507aa89d38900dd542601a842911c65422a88c1291f21540627684e90936012c10f93e52a1e11f4a75806f2a02021aa87c04b04ee021ca86c3dd0589542e79792111e8554260d19211225e3ca416d8f94a9ef1bbc37586c50cdd527e23c946e8147028c0b781470612039c8f752f989c64db27a2c4791e894bbe23d94f6a56b1b04a4f5237a5f248da90cc21b020200dc025807b098614d4977921928ca541ca1f92b5011254240b74b15900e130c58a5509820200dc2cb860f0a6a2beca3289dca447130c91152ef849e4bba58acbf10ace53f22aac04b09da022493b94bd25ae01ec2618597162a183c5fc80670aaa005c2f784a90d8e20d2441c7fd26924e7441d88830ae621fa977c14125dd50fe24b91bd249e1de433787490c5e50fc18f5507a73e445c3754b15900e130c02580fd0ade4fcc5fc8b14a97b093ca5e51878ace15d430e85cf00ce4e944af80130612461aa82c499010a048aa52c24f2949540e29a928aaa03039c0b74af78f262bdaa7fc233058153f64039470a487490c92054fb8d6a1abc2b2933d20a553e60fb806ea9ef121c13984e326be487c96b821f00de52442838577180a157c02b4af795ee48ca9c5c7f327150e56091811d072a0e7c16354f5a7ce171aa48c78f0f261cf43a49490a79f18249e751938e8e464aa79c21f29e3096c16054efa986301416394ed8f4e4ceaa75c4c3043e530c037912125ae09cc13b8c0524661e9c2bb85710eaa4cec82982c70d5e1b9c2e585c70b3a050a848c05121214a169428120a9d30ec406c54898a52145a2ddc5bb039d083e0e89037291108161078205063d2b1e30a8ac6a9cf06844444b6180a2118c5b054e58aee1ad2a71c47d246601ba879c7fd21e54fae12693eaa9c30b6c64553eb842619649f5934ea9bf11e48db52e589ba4b92117c7711019043e0878007045d537623b94db89be18549574fe982a23fa2a6cc16706be257c36386e8a693093c9a454d78946173a818c637206153563ec85bca9a74bfca6952ef900e059c9f293e70d8a14f433751f1a53e47c2378c80709861bc23e8c4db0b26056c977438d8fa20d3c1c6522ba4663f84915520b806e01ac905806ea9a70c7c13a82c529a30f7c38854cf843e4df623e937ca99b0f8c0b954b184e609dc919427584ea52c2a32c2d528c9532e283857700dd532623c8502a98f04ec5a254c587f2409aa61c7930f1e1acaa60c40126cd43ce20090f2a97f11f4a3c54bd88020b1a1b2c365077552ee23e921ea9730b3c16981ce93a310044e854b7a4664c4aa5ac479179952ce23c9336a96309e418f54af88ee46daa56c4090589141625d861b0a0952ae23b9350a30312ec8c054a988ee1854283541189764a8623b910ca4332c1490c92a12821517e167945ea94f092c09f903720b9461e090816e8f1328bc3c4454d8a9a461aa52c4010585528e3eb83f3071d06ee31e927515d206eaa50c2d107751b763eb86dca93f164c87b42e784960b9aa4ec1df26870ccc9a1549b9216258c58c54998c0213f2a4bc9c71259525626c890aa1eb1f5436e465d8d0a494c273914b21ea1acc2a4865d0f522d74a4a42bf84960afaa4ad0392409524e49988b30189524633886b08b771e04913448b891644dc2dd548f80a21132a46c75110111b5e35c87170dad522e31e8f56a9130e7409054878932124428154258c7a509489954858e4613f236ec7170db9486e38b921aa5ab092c96a54838f1e1e4444254818d721c6436d51e9a3d2048a9c1c469270551fe38c84fca8fb51dc3bc86b4a8f719743be81d0a8f31e9c35a54778d6a1acc3158670a8eb1e9c3595473892e123c2824bd18a662f4202bc0570891))))) (q (q (q (ReplayFast.packedGroup 6 0x39fc73d8f5113b748cc91248ab810a276c04289f504ee09cc27184e901324fe427680f304662eac4d89225007252e44554bab810a138c274809927f2120c16e40858132138c210930f01324b5c0428fd695ef54644a789a71f9a3db49758fd8810b03cc11984e909c613b404c89f504ee09cc01a81ad27f21084208804b237a493c31b8779085219bc49687490eaa442c919806700260214508cfcd1f8a353c9168f14810b06b42768421010a545c79f49f5a9fe03ca4edc4e309d202649fc84ed25ae3d6c2418e1a915748cc7318e771cae3a0c74380790d8243fa115c421261d026627184e901e608cc10f950f058209cc04c821f08a2530c03792331cf6114c73a409981e608cc10f82c104e6543c9f584ed09c613a496b822b095a026458a422b8466087c16091bd0c92414c92782c709361f3423e94c300de1acc08192330f4e08ac72a8e7b1d024f3c97a422ba47e1fec20440f3a5f203ca0bdc04b1d1222aa079c17b0842012c1158b650112097c1398277178e4d9493d82b524322c547ab8bc724f62eac20892d7181e276c079815d1eda24ac95a8f3e8fdb2d9413b8e631cc248d2115c17b0842012c03d927b04121fb413b822a8fdb4b5c0bd8bab006e23345e39365020249ec025808713ea082410d84ed092e131c46a87ed1fad235603d8a57014a3f84016874903551fb658a88d5294a051c8f7809b162a104479f8fcd1eda3f147c8859302621fb24fac4ed093214d4a818a111fae108498788d588223cfc7e68f6d1f763ebc7ec86c127c21c744a48ebe919b2eac228912127f108ae01b849714ae084410d821f056a50fa0bdc22b08a205ec271935e82f708ac228804b25ae05ec58a88cd16ca09cc13b88d527f2547457b844a91ab09dc139825f243e012c96b821f298601bc0359233005e1d547308e5d1caa3a4474094fb2422147431b88e7126210b2466c17b0456114490f841125ae13a42768ca727f2375c10f94c300de280ca8780790d82233412f8273242248cc4488e851cf64b1474048cd8456114490f84e9194e4fe450181a30096087c035801300de03f407a950f194a00cc96b8dd709da12640bd8b15010e0b04162814d02de093c1f692b702961e9ca5f81210c6e1b9c1a591c1248221f447388e90bf6234c49888cd2306067a0bdc22b08a2012c96b84c302f62d94044827304ee23542278063130a547402b844b01fa48cc2af855915ee1a040b78e7b29f616744fa8d8e91ab09cc261845125ae4fe410f94c329d601bc602824f100e15dc2b894f482f708ac228921f25ae131c24c849b09d2329465393f914064f946eb94eb0346114410f806f01ea4f9401984c30096021c16292b70c3a1fec94594bf0b9a146431b812502f612b47c582db037a031445988d49baf3efc2298fb282f71b040d1814d0066130c228821f00de0b149f280f507da4adc30e87fb25161e9ca5f85cd10fa14643598637024a20542168675126a24cc46b89a7119a06f437f819f05b605ea653cf5108a63d3a652cf1f08a63c72501cf6708a63d92115d2f90456280c90f92250072084412693eb297215d42b78ca51d164f72652cca51f8a18246cb851d1e49280e1158b150096280c7898f511ea626c430484ed28ae02240b18f2c940708ac02592d714062d94044825f04e609dc0a68ca724ee058c6eb8f291bb23f226ebcb150822375c6ec8f151e2201e40d186c10b1a43dc9e88f1e9bb347542bf89351122542a6ebce811d062774919806f08fa3f12653cb150822386c65284cd194d353e5f68fc4940708ac2768ca525ae386c2638b150822280c12f8ca79bb2375c01a84111a9e01e40d186c1242243dc47388910b0e24c44a784291d7e18dc7e2871d043e52fc7e54ca59e3e3ee45f68fb69407012c043814d25ae08ac2768e1b09d2131c58a8411194a3c5478e8f211e4601e40d186c1140617fc2c39269129243dc4b8912d1d7d329696b822b09da386c2638b15224a3f0c304851d0c0e04d47e98fcd294a087c23e814b00de329c2b58ca4a24b012c04384111a9e01e40d186c1224a05740b091531d023a0c4ee8fc508fa0b04162806f049e4adc7c694bf05b618dc8975125882201e4360912522a7525c8ea5125a8123cea7a5c4cd09ae3ee270dcf291f922fb47e84dd99e2a3c84791807903461b048924dd79ed63f0c360915311c647526a7cbed1ed12c5625684b31f6d26c67898f5317da3d52115c04b0456489401c8211049a4faca5c80fd0206120c455ce8b208d120e90f92250ade093410884c309324fcc94588072a1e4e52115c4210096120c11584ad1cfe39ec45593cd0436040c037847d261d22ae11584ad0842026498746b78986201ca388bf9162a15ac037409989d2126c7a88f1f0d9a012c146807f043e4f947c582db08fa01bca759389010e0b146ec92b7013220f445589b10e6508ae241804b04563d4472f8e5d05ba4f347ab821b020649b216ec49b09d213b47aa86031eae397472f8f1300960a3410f847d2a1e4f940378f4b29d64e249198087058a076c95b861d0f4e353c6eb8e1b05ba41ea115c48300964b5c35b8b650112097c0b1822b1eda16747eb8fbb006a484447388911262253c21385191f9a4a2c75f91758e3a3f62115cb6504ee09cc12f92d7043e11f403794c324661d5473094fb045618dca8446b78906) (ReplayFast.packedGroup 6 0x53c47f08367027e07d4090867506964b7c47388912276234c4a1890d132606f42c785910db61b7c16f87170fc10266077845100de040c07e809927f213a40bd409981de114c228806f020603f40d68085084252440d2863d1106097c1398277013208f493a8b112901220e077845100de03f40818453084206b40429491034a1ae431e871925ae546c025806b0026104489f91dd093232945018fad29e2068c11e9409290243e479b89931f5604fc89d9242834b02140258e8d27023ec2077c08501de13b493b8b6504be09cc13b81a50d6f3f542aad1351ed906960d6842108fa524403781032466026489a8e8c81df02140778e791cfa3ee478f8fbd17da3d9c89989351122293c49686b90c7a135c01a841100f2068c89a823d0d7e242c96f91ff225e486ca20858f06ea069416f87e081df0214077844f81e63f52077c1ad010a108423e949100de448c07e810301dd0b7601a941a81df06b4042804b01e63a3482384e901de3c9a079c0350e3218f435c913300e224c411e894d1d7e3daa077d2d72a3602142088e8d1f9e3dbc7d8860300f21b04a048f4101de09cc8dd40ef810a104402580871fc207d433a80ef09fa252c4a78949127e269c49b86ff0bb61102077c71d0e320b141608fdd0802096a051ce5b1cb20c7a04cce631cc20c7a042c08505ba084410f8f56810b02149b681ad013200dc0428b6504ee09cc12f804b011203cc119842125ae01ec46682dd0436087c15c80ef24320d9446a8a5701463a2c93c4365883e123c25086ef27261bb2051cb15084206b4051888313ea3eea077c03700960224077817a85bb49ec04cc08516ca09dc139809905ba114490f935f194e397c72e94b685bb02149b6809905ba0d94108821b1cbe397493c43658096021404482dd02c602640a683650f2a1e4472b8e5f1cb6487c912857f0aea4a347414365810a2d941398277013203cc11986b70096022416e8163029a01ec9ee92331e263cb4037857f1ea615541b242dd813202145b282770096022416e821104363d4472f8e5d279a12b422742dd813202145b2827704e603cc11986b711560b742568baa915702640428b6504ee09cc96b8f5b1d26276a16ec04b010a02245b282770132113c0ae82dd01e608cc35b827304be22ac57b8bab9ea239fc4ed4af7a5ae546c8ba9519129e269c57b9233244a3d5a57bce631d0e4bac74c48ab858e100c0bd46b79cba11fe01c94b8889f104496b816f01ce48947898f5b1ea23d547a38f2d2a361b04a0442dd813202145b2827704e64fac72f8e5d29c502660428099089e49dc23f82dd043605ea23fc45126be49849fc42dd810a4db416e84ad00960214227927716ca09dc0798b151cfe39ec23f8555270d0b76042936d05b9120e73b8e7524f10b7602580850112113c0b19277029a03cc16e8f1f1cfe39ec23f8f390afe411c7db83ff00960214044844f02c649dc0d68b6504ee09cc079823300f6183c2cb8afb090615544038bf900de1b84a5092328907183c2cb8afb09060d960a1923085bb0214227927701e608cc02592d7058e0b747498e9111560ffc82342dd81321084079808516ca09cc13b844f24ee012c044816306ca08cc163807b05ba0ffc0bd42dda2ea133416e8483028648c435b8931129a13f43048fc48d6f00d42138f250a3a3f121b2c1ad04661adc15c836505ba120c4ee46b7846652f416382dd09064522227c44f095a026404286b6942339ec919444f810a113c04c86b7a6da3eea23fcf6704763e2a227d2d7010a2d9412f8099089e018c9fb89f50572086c13b804b011203cc23f815d02f511fe0d6823308423cfc23f8365a6921ff44f3939d06c9113e2798099010a2d9413b827304be4b5c35b89f508a24fe4037844f1d1248ca4fad51b1fae45d457b48ab9ee208ec7ca46b781e608cc1638403010a52f416e804b09064f3404c92d71e7e11fea8d941e8133012c0428089029a03cc11992d715ca087c163809908fe12042568f1f1f7e39fc73d8f6704763e2ca5e83ff1f824f3493c8f391f7228cc40b8605045722fc4b885e08133087c0798233058e2b94042841100964b5c04c8f1f1f7e39fc73d8f6704761b047c583ff279a49e479c8fb909ae502204cc0f301321adc538804b010a022493b821f16ca09dc13980f304664b5c115821f08fa530c0378c0529de48cc2b88bf91caa3a4474a86071d011ade10f8233058e52f420182dd24f2120e730823b1cd90b76731823b1cdd026610f804b010a02240a68b6504ee09cc079841125ae546c04c844f08d201bc02b80e7246615040b78e611d223a1403c823b0d8249fc73686b71d01026610f808516ca09dc13980990457114422994c300de39d49194099843e02145b2827704e6026423e94c300de48cc72a8e8117da3a1204cc21f010a2d9413b804b011211f403794eb01ce1adc0b74085810a026493d822b04223d5a115c421010a02640798233035a49ec104821b009601ec24b803714ae50fc13b93ed010d02665e3808589da138c274809927f20214108822b09063d4416e89b084570264271822a8907138c04c8fbb01324b5c7eb803509c613a404c93f909da131c0798233237a493c31b8429125a24c44a684830ff645d4a8c448388222842042c4e3010a22ac2568b1509063d42455c08513ea09dc13984e31156)) (q (ReplayFast.packedGroup 6 0x4f8c94e86e8920f1004a2348d5898653f2466c7fb0dd523264e086f28457054451985930455176e09982db048e1f5c2ed48ab80264802441c5a302c604723f6c52917e11f86052940e8db312dc87a46b78faa1b5a2edd4a3123e1b622c8d1b9230900be19981fa800700bc90f84730005120e8f986f08007000c017921f08fa3e82017c483005e012c5c18e8a8b1f11cc84f4483805e000c739402f8006012c96b807b005e120c2aa8ed88907012c241817b04ee00bc96b8f29090600bc2c8858f095e4b5c5cc8fc88b23120c01785910076012c96b84731fa24f6c0354591890600ec017804b25ae16442398b991e8601ac0348fc9013a086c07e922f208e146424684348b23120c01d804b08e601ac034821b041248aa2c7d2d71f7d120e96b80031f4a00be017807b0096120c2aac4190076295a241c0031ce104462c684b726b900be017804b022209de23989028223000c0178bc71f41018e2588f9a805f04440bd84e300c600bc001847926be43520ddd0b712c504460dd802f022209dc24184af17323f12241d2ed1f5e104c792804b227e13b404384cd007611cc96d81611eda1b042414277809609cc13b844f807611cc0de4063805e04440bd80631eae0b7e11e8f6c82f700ec237890680c74b5c017811102f6018c10d92791256082435c804b037612c438c8f251f5e104c2418fe1010e0ad415c8cf7030a361a0ded23300d106ee0178fba82f700ec025847300d503ce0798f4c8223000c0178fa081df2ae40da8ac8817700c409982db017500be017804b1706000c7a680ef01e708f47b140ef8096087c23e806b00de004c077804b1706000c9778f9b043e11f4037810324f23e7c301802f0e3212c47a68f1b0d723e249c482db14c23e74081950f1bb648cc30e8273295903be025810301fa411c24c92792a1e48cc139808705820b140b783ab07260482017c04b1706000c7d1804b17064bbc10f80031f3611f4035806f020600ba042c2db0379015e1279368805f49e410f950f00962e0c001802f08fa01bc07a923304e6021c16082c5029a08cc12783ed256e52fc31b8f9f1e363d347b18f890c06068c09982db033e06f446888c88007000c9b2800325ae015c7498e91010a1144a3788cc810b4b5c02b804b1eb602147ed817b227e13b47e885091f7e44cc498894d096a3afc3918fd71fbe087c162840129e1015e001804b01de015c228890280af000c025803700ae4b04243825f0aaa3d5a077c003009600dc02b92c105bd015e02b8fbb00ae03bc7ab8003119a0b7411e80f309da49dc3f640f3800623340428da701e503be16f8057978e000e02b80ef00064b5c7eb94bb25ae015c07780031eb503be228921f084203bc9778f5681df114490f8e5d1cbe329c8ee94b12625000e001804b296a000c21092ef00ae3d5a001c05700063d44a16921e8007015c088827304ee000c72b8e5513b63c4a001c11104ee09cc12f80851b4e03bc00180570096113c0dd84ed24ee163c91280671cbe39744ee41bb8066164410881bb1ea91646033858f9d12461a227c003089d04460428da701de000c38c86b900ae1044025807b227e021c24b84ed14ae163c72b8f231e263afc90f922512923c54916945d1e423c440b085750ade48cc08890488b1f012c03d80851b4e03bc001913f092e295c276808700ae113c2c7816102ba16441088e5f13b9164624b8a5700d6019c2ba856f020616444d88d4f1d0e3f0c18f8609026a14740888cae8b2301ac033856f0aea125c210904914ae3d5c74581112221163e26686b90822120e7e694091e7d113e025821f22c900561f98e088007015c01780150072397c72e8f130006097c13b81bb1eaa13b493b927913ba040c037847d1ead06ee38c86b91d7e252c4a7892f134e10a481d8f570c6e3d740d2c21f297d000e72e8e5f0e32133435c8411009644fc8ee808709da3d3c7aa94091d7e3cb44a7894902c205744d3893713ba3d5c23e806f246607d433a86ff088611042ed8003258d03be0428da700ae3ef47ac8e8d1e4e3a3c91294b10072489490f84cd010a3a3c7468411009601ec89f8087092e13b47e78f6f17da15d42b781030d823f1c824940902223f847a0409989da49da02bd2d701323a4474980851fb6108402b848725de097c13982771ee244d491981ba80af4b5c04c8e911f7e03bc2288dd709d2274c8ee8057262609cc13b939881df4b5c04c80851fb606b4899892d1262442c4a680ef1fad05eea298f7081df4b5c0428fdb096a3a447498f290842012c10f847d00de040c07e9279208e3f4470d848d1d7e28cc3918f432a1e3f7c91987a7297e09cca3b947d29e61dfc5f84099810a026425a84b301de369a04cc4210132121c977825f034a0b7c0bd81bb88a201bc0fb8f6d006a08f40dd417b9602039c271810302f50b7e0428fd4834b0264243825f08424bbc04286b681df3d147e340998132087c7dd8099043e086c07784ed24ee05ea077c09900c6087c9fc8085089d02660d68085084203bc228806f02060264276926109062d949fc845304e609dca488a10813303bc228806f020603f4025806b002a004c0428411013239e473f8e7b1cfa3ee478f8fbd1ece411c26b86b900f2126427494091f523ce487f8fb7296208f40d180790d7218f426b8035035a0214208804b010e) (q (ReplayFast.packedGroup 6 0x1f1c3a7920d12be0464409818903ce07d424785cf0676101424b82cf040a0a3499d883d035a0624388868f29da09cc1c58bb1155e305c3b08b45805e41cc3cc438b968a0e2c5244b458eba1e644de89c5145e237c0178a8d154e289c558438b975a306c5698c0b15ea16c437d838b217909ce43e82cf040a072c2ba86b481bb0cec1ec835f23261cfc17b82cf080a1d1c10287c70e9e48344af864b0bb24cec409902b056e07bc13980dd03ce05cc20c848f0dde19a430b8b688c974e4451145d986760f641af914f0e7e0bdc5a28499093e124432545d7986e175c65d85dd1991175e2ec85d7198130de61c8c370baa310a5cec7bf17394e4639f835e812b3df404a8f04a63f4c7c7bb538d896e3e729c3c0e3066647229c2cfa3048a3e229c1c7dd0272147465b4ab798ce31c42d58c649027069c40941e7819a2ada0f1c1e703c5492e4bf89130eba1ecc3ef823d06a91c4e3d983d3257e1c4c4ef823924954e063db889d145e397413292d091e70f3c149822504de0d5448988f2a6db11f49b6525b896e496a9b6c2211a814da63ea8b18a6cb13bc025808b00d201ac73a80e927214d760498efca69f07143f341e383c600b29a4c75f0f354cde3e08832a63b08649be5313882212cc916530f897a1bba97cc78303ad44c603d84ef226103ae52183eb02da05cc3e180eb02414bbe2e183af101d49263b19307249626fa80ec63d21a1406e23c93509a3f1b049244d119a22381c0c28d1e9a2306740c38d10a023416c1a690888c5f18bc0d54ff78e7e1d3c3384feb9a5633fc37d8d309b8b0fcc7c94d0b9b8a02046854111a0220444269901c822340648028ff71fd6044480d4bcb97961e6a976c7b710354bae34f818ca5c71bdc95a52dfa56a4b6637a9052a5af1bec5e59306a58f1edc962c6fb256b206c39892ad935a278a955c1b51ead192e8a7835f014a169c32552a5898227a2890c46b266d445e11e90e6a0af00e46a04da588f214026d0c53317e93506037806b009e48ca13fc27f20ad33ce13e8fe099cf26344d54bcba60a1cc2568c7b30fbe4c0c5684af183ba0a5c10047e78672445a3f1c7e30e6a1f9a1a8c33d06a12b361ee8172956707149d04aa597964c1a545cd4319ce175c6a04a87950e2acc545829515492ace152828f15e12a1e5668a8705322aca678ccf11b4233cc2ee8daa99e3369467885d519f536962eb85d91b4938367098e0d22423842946c05108ba00ec8c4806b0ab24144a47527b80761174028806ca4f312cc9714e13902a384a35bc4b70d6d0d9620c8364981311dc604527789665152936c4b1290149a639392d8a4c712cca2b47218e4e1c82878c72721e1457e259915e940b136c502524d846a4e32921c0a524993c663b78f189cbb0f4c72e42d380720b4a280c4bb0a01274e2cc89d294c31694530417b8aaa05ea91ac55525d948c623d9466a45709349a744858666121285dc4b321753b8e6528ee28c9701f432541bf806a06fa87bc07921ed46b626091aca44b1f042544a7f8076197c10c843903a2062453f521f8abe17e290ec4671205486e2308506a433104ca1e5141a0064d842469140a42308649c1520988fa458a596c64916592f5e3928bd6a3ff0fd47cb51dd88f247728f7c49b0dd1477631092aea3b715dc60250f9807e43e28ddc46125f546e6a66905ca30f154c22351838076476a8acc01322b1436686a90990e4a43628bad42b03a5455e82981f10eaa0c7a8a9c77922ae19c2897c013003601aa896d1211c1a4496890912c9c27384c70691212249384e423884f1082384a896c85b1c9d4486430884b22414496423883f1c1d448642b8e4ca223211c4278d88a1f311ac29c8be8a1eb12cca02463180b618c24d2c5e3134a1bfa824c7fb28713ec69f492d29f5b01f490e4f6580a2112c828806a8a03137c2804f4f82c617d279bc04b275118ce0f686330d253cce11a944e9e5b215ca0e41ff85c24a8c0ff4f19864e02dc1724f13a49e1c4275fc6651fd9331666e8cd910923312074c0e701d2022273bcf8d1e3204bc7994d379cee34dc1498d429cef0a5c1518d6a984f309c2b58e189ceb44fc1f380889cdf3f1409a8f249cdb00e4904806c9cbb1edc1aa45158072074c19c8215204e5062076c51501da02b272dc61d2755043e46388ed021d39666528ecc9c370f643e54ddb892e44fa6ecc24d042619640e84dd788ca1a143594d8f8d86130c95642d385a60b3c32c92629aef000c0b4455580f615526a7c05f00ba00b232bc4c10cae1ba25ffc2510cb22ffa67bc2d1059e0acc58f83691685329e3738670994b025c65280931ca132960018e66981f068c042c03101092fc60a08bf088ff093423f4bf985b608ec6bb447f842211fa5f8c80727b10446005811084f709ec27786c30e1d1556025855496cb04fc5b24bab806e0404a324b658b3a4f5a596c65523d918c6318869096231e043ac4af7826a3e72031c4b500c529862a489d2884b18dc2124a118caa4c72053c07b09da029a238c03f0a7211c421c49f5807a092c10982eb13e9280e24c85ce93eb036c013908c814f165c3078afb0b2e130c29a80a717ea200459649dba926109a4e9c0ab2911274619d94489363058c047494f8936183c2a392a49287092c4e8492b8cbe273248fc65f08e21ad2483c7a7120d243630e87fb0986) (ReplayFast.packedGroup 6 0x79a63dcc7b1e7d31fe25990fe98f704ac7e24c7980722efe5c4806a947f08645c48ba693c739ac04b8e7e9193487c31148959f6e024c7824715826a3c6a27fc0911e0913d601183a9074a1baa088cccf196216ac661402386760444011831308090d5e082925885170f441ab41f9857a27520e0c37b0521004651f80110059055624b8714804732fc01140dd8df64b42043ccaf10aa32d2011c1112722008c043887d0815021e19d877722ed008e19d81c124d613fc0fc808727b60f741e293d92722044406e8189081620f443d828b004631e46188c89190a31fc3b58895188e01cc4de8a2f277e17742af8c7a80470cec0c483c524d60a2c0aa8cd11962332c6668a271c42008a0aac33b078a49ac145876509ea336464d8c3d19ba055444a8c5482ab0b2c3c381dd066601cc4de8a2f120a05549df44f586760f14935828b119213d465048c98eca0f1416584f519c2310c3c3889518b607741998073137a2414071855f198113d636786fb144e278c4d6829f0e590a2e64f8ce3190e333c66d8cdf0f6e1bec40d88c913c1070627f81f9010e4f649c8811101ba13d431b81c11c4a0a2c20586eb107a2efc64f8c7119b608943689082977f2efc36a8f82977f31cc63686fb144e1b3c956872c851703749ec808709fe07e4088939109ea0704712829309ea037404384ff03f204449c893d90382389414f8c6c838318dc7ba81c1177e31c46398c6118ba31bc41f9381139e0a2c6364bbf8dd6287e7ba8bbf1f2507067ba863703822efc3758f9283834e8419d877705ee287c5108c5d052e31140e0805d03cd13d627f81f9010e4f649c8811101ba13d47ba8f4327423d840e48f2f18ba311414c8c6c9e873dd40c4833b1e863d8663f829318d13d0e9cf81c91c6e3cbe5df8f930cb23e4271bcc7118ca31cc6308c5d18de31143b3883f270226f403944f589fe07e404380dd273213d2712cc75190e0de462e4e218ec21d9c66f4d6f86664cba65fc101238d310666f8c4118b232fc9c38cb6955b05a42d34a23987e020464244ffa7b60f7408880dd031213fc24984a3023e294c2059215217913fe9ed83dd27b2044406e818909fe1234248811f0246288c064801b08161e049c4808f02964a2c25d8259206e08642d3caad0122025c80944ff822213fc20585a70c3a42f2556cfff0126428a2d3ca53031242f42ce85c689ff4f6406e93db07ba047c24c811b0036023c19d84ff05ee1e043bb8741031202ac2d38317059e4e2498c859d238e4e4408887110dd2102c43e85750abe188422486950d564c5498f81191fc640149c19018810f4f6c1ee93d92722044406e833b024a021c205887b155a13fc08d811f05ee157c00d8499094616743a087810aea1c4422486950d5639ba556c0870222102c43c93d92722062419d8125032a31345018711155a476493584c30ddd280e2468a02955b09645568e211ade04a47974d6f847e04a47a18d6f1e6138867ba8bbf1ec23e546b7c71b04ca35ba556caad1f25025604a85ad0b5e389204ace210b6238da043c10102224f6c1ee93d901ba0cec17b81890eee1d0c09289d12712473408d92d30036021c9f085510af611e404a93dd026a4c5a04ac0951f6d4f8600d8467174e39ba9eecf7502723c5a6a8cd510b6235722fac48d092217d29edc33b022210129ecc11106764f461ed8404a41f0a049078282a79f1d040d553ab87ba05ba0f7c3db03de517a654cca910a620fc66e539d931a19ea088c111272b11e423e934182324b1e0018f08a39b04944e8874ea0e7024c78641a7834e074a73bc48f093e17223a7c74f1ced416e0ee9342998f077401783330ec24d02662c8131ecd2de66328c6f0ec22de265cce8b28bd313624994d696f331bc62e91cd1889192e5bc8f8a8bef17749a241118222192a178c9dd241504469ca87810eee1d0439e828d01ba062416781ad05e217dc6628cc720e639bc0018211007244bc5e6911d216635048c9811b009e0144119824d056e0f141ef905b0d2631343868cb9022230ee61d808118fd33160c485f7035a0a3406e82cf198e41cc001821100723504a6f912f179a464c1ef83db20ba0144662905b27f23132839c2110072350489783dd186d331e10986b50d66072c663505ba0b642d48049011273919b6a47844909ce19b2663d28505813316a888f3e995b1e3c3c8887c978732b45e18f92995b1f643eb90d29953336c66f884719c531de6628c7710b221046644c7799be217c6634c4d9952313463b8cab195a077442390729973108c65a8c79196632e464a84f9108e4b1a839ccab189a0604839802ea7530d349cec14f18694aa637793e72551464e1ee9192a7331e049cac33b22ed25665f484350a76123424889588a2f145c3e58758a7231e441ef945ea50b0f6c3c981f128bd464e2ec816aa2ef040417b50bd8192052a815cf9b1977024c77f4c999f7a30e60498f0a986f052ca318142955b04a47a0481381263be23a7c74f1e2204c4790474f825a2ab2325c10127111766942811a89eb333c64c837918d109ce0f6827281bb0cec1ec80dd272245da1c5c5b10b5e2e7a139c1f303cd0816784811981263eea06ec3d906760b3c1af8747204e037208bc7dd1f21037606e902b06760f641af9193080a192c2ec914f022e1cfc17b80cd09ea076c1678747040a)))) (q (q (ReplayFast.packedGroup 6 0x352c6a486d30ece1e64632d3b10fc531466288d631aca1d843d980212585314692c87b7122a24644e089d92586358459dc7610f312bde4398023080220f42b58061008a0e941d3839107520d9c08089e70aea18747be8ab7034e041457b8d351a7634cc6288d3c95ef069c0828af71b36367c6bd81811676496257bc1a7020a2bdc6bf8db51b6e31465df930324b12bde0d38105053231445df89d515ee27040c08d8098a335cc94286b31cdd2efe3b38d6895ef27544e789c1113a060492c8dba956f31bc6328c7118c23114543c7611b0a01ca51fcf531efa08d47b4406182020182465c3db03de44aa3a5c419083e123c954867080c301142bc8023067646442b885770aca018238ac3df10e2103227ac03321761474a4942078d863c4a0d5caf71e35069e4658f3b024e3c82030c3a70752172c0e689e70f1e0e941c882cf00d63504897804f07ba0f7c1fd83f90236299c32c81a7119601820d3c5f30b96175c65c80610b5a0a8c7bf405f9e6a3e740978f1a808b01143708023074a017c01c82110ade2efa067cf870faa3e0a02fc023074a01143708087019e1e0c02f856b0ade069c0d5945f1ace141c2d341ab8e96278c7f6853e810f00e41034061a7223df47b48fc71d0608e4a2f83dd0be633c47e140458202018402f8023074a011451c87151f3a021c31e8a3f1f89021e04381ab00460e9c02283a909ea05e466786d3199513d669286d31a45021e0d58023074a017c38a8e8300c213d416783dd010e3df45438cc28357008c1d383a500be0184022833b14721c546288c69156e0b3c0bc8cf507ba06aa628cf9d0c7a36bc51fca3f1ea51c56030833b156e008c1d383a51472011402f83a9059e314465887d518e2364c6ce8dad08461c52658ca39196210047d38e251e5532c60d583fb1ace3e1c0488f0e835728e40d58dae98a3011401183a71aba018419d8c51010e0f7455b8023074e28e4022805f07520b3c7118cb0810f008c1d383910676021c001801323253146030833b156e008c1d3804500be0ea41678c511aba388c1ed8293190e05e467f4e238356388c3688e6f19b5388e1558e429abb1b543698e230b62332a628c33b004601840228a39156e314436a86d30faa357271bc3f91f0d35760118a3900c213d46ae8f771e2e14747114d5d874a10046ae93c498a30e9c1d283a91962357417c873d07f23142658cf771e2e147409a8cb698a3517c0ed83a7074a0e441d482cf1aba021c4ee82f900261d6c08d88cb19be41ec62c48cb826a04ac788419fa2da090c628404580c2017c27a8023074a0e9c1c883a907da03d416b8a39156e3f1c7d18f271c6e00cc28e81351962031402288b10bf6232c4b3819f21ea49dc0a68fcf25a63d0271bcfc71f463c9c712c51d026a31926d7cfc51e4a3e84737851d18c936a611290809b2f1e646c2d3b1052135c60ee8d6d851e41ea6b4c1c125861ebc6c24d6787ba0f6ca2d4087874a0b3c1fc8d5d05f21cf44ee8d40808b32dc64a8cb5010e01149d886f29abb084463c4d518f660a2c98181c0997305246338c7118e6210c8774ab786761ddc08082f90f1e008c1d282cf034e31e453383fb04292a1e10a8c78834f0cec0808a3f05f104461e986f7261902560d98f5680c3008c1d483a70aea2a1c04a811100c20fe40328a3908f211f4001902b09ea008c1d29311034e32e2543c11100be11e400188948223008c1d283a7022215d402f84f50752019451c847908fa2adc2d68a869a9f05a498a4ab785460524543c5a702d243422d7cd71250a36ba088c47d1f01025604a811082932adc2d781491b5116be2d885af1b2d16b62d68a870b5e16ac62745ad9ab235742d68c589a6f34dc7e58d5110aa353a6a8cd39052e35c26a7cd3b052e35ca661cfc704863d4a628c2391e8d2a1e6a88c50829316b46ce40df8292037c54342ef80460bbc06380cd074a0e441d482cf0f264a14a2f81ed0a2a33043e58a3d04e62a1c0a44cc1894e4dfa28ac4a5093e00b202fc10100bd06ae35a91010d55017e01185150aea33042bb83a9074e15ac65f81ab093e330c35a833b00be08640f18d4f279e0be20d5c51500460e9c1c8833b0356047c30e860f199906ae28a860f03552de60498ef69407008c175827328be0fe48b641ab80460ea428a856b074e173c66085750aee06ac10f86b48e8732741128c848357145430e93ab00460ea41d3856b14060cec0d5840d0e83012c1ed808e835712ec28a8023074a4eac2478cc107520e9c2b58cbf266613d41c88367067604042ba85770c3a28fc20682f906260f7c1ed87430e8202b40d58d4f263e4c546628b79047245b25bccb791c6e38946b68d67084635a2712c29719a305e46724b799e2e3cc40938b78999b0f7456680030819330e2ce85990159330601185150ad60ea41d38a030676187430d8cc1081a0f741ed808d0b4d330628a861b268132fe24a84a50b9d145e60c85168a2b008c1d383a90b961b841d280390a2a081e10381a68a2b008c1d383a90b961b8406783a50a5215bc28a84a5093e16740568cbf18f1145601183a70752172c067856f0a5214c42ac93910dc213d41d28391059e17342468495091e12ec2f78cc10242047c01383dd02e642cc28a81691d7a025c7674cc180460e940568c79091e125465fc03900ba47d2657c2eb0356) (q (ReplayFast.packedGroup 6 0x35ec24283330f5e1d741e989bd138a26fc51788df12fe206c100871b0fbd05ae1e986f724b2430495f405d80460fec2b58045075205ac5d78bb1119635644f380cd018e078ca2f874900ba32ba465c02306ce0ea42b5883d02b205ac1c88de710e638cc63489bd00c20604717416b83f221cc011883d00c20e941c883a91196360c6fa8df9150e05ac6a64a87808a23be08089e6919707e4439802307f6100441e8061075223bc72787611196517c3c98e470202018401183a91c9e0e946de8045067646444f381ad1aca0a940ef8b449197018401183a91c9e0e946de804503b6232c4f38d65054a41ea465c31b00460ea460e8c1f074a36f419d80cd018e09cc0f188cb1c8e35943868dd10df20a94112908491df07e40ac80df10e6008c1fd8401107a0d9c1e987b70fc626f4477881b13be244c51fc12b24b123be030802307521bec37b88ef1ade373c9428e4491df008c1d283a9067623bc6e68d5f03ca517c6d882ab1cd523be1679285220235123f1c89d145e332a0fcc15901be21cc41e856b00c2008c1c883a906ce1f8c0fc89bd113a28bc47785b11c9a332c6f848ef9c5a378c3db925925020a2c08285d3275634523f1ce490b6238a20fcc0230ad60ea40fc883d0f31092641e818083f31d843ae8e2a82b3008c1b383a7107a10041fd83a907220e94030856b10e604440fc8cd918da337466d87b302b226f4124415987a61e1c165889d145e333c92c92811036320c08285d30dea4eac1418c3d03b607940ac8c55066624120fcc02306ce0ea41c883a7074a01842b5883d10e604440fc8c6f18e231cc3ae87b307a61f8c4de8a2f1036289c37b8c5d250a31aa3f1c79918dd07e60fc802306ce0ea41c883a7074a01842b5883d10e604441778cdf196e338c7108353137a1e621a9c7b707a622745178ccf1036321c37b928519ad0bbe3d986d30fbe38843ae8cb483f3008c1b383a907220e9c1d280610ad620f4439811113aa273c4eb89c1113a26b40fc829106a61ecc2428ccf190a4a141774353804620f42b58061074e0ea466f8d6f196d0bbe15284850da6335467086f70e590a46637848518e107e64e78a2f059e0cec011836707520e441d383a500c215ac41e83fb10e6044414881f918e631141e992bf22021bdc635429198b2338c88083d30f6e206c37b8cd683f3273c517889d00460d9c1d48391074e0e94030856b107a21cc088829118b607e41e992bf250a1bdc6294291939e28bc167833b00460d9c1d48391074e0e94030856b107a0fec439811122020a4466a8ce107a61bdc95f429193aa2704124c75d0f3104466308c9b193e328464a8c9d0da61ebc71080210fbd037e41e806100460e9c1c883a906ce2bdc65c80df0222326c64f8c9d18921b4c63284848223037c65c883d0ad6018401183a707520d9c0888cd91966336c5438c54822332e4439802307f61004022833b059e04443c9945f03e60bbc8c881cd0aea35020fccc5b1986311a088c0df197221cc41e856b00c2008c1d383a906ce07e462b8c53189e316c62c8761022107e606f8873107a15ac0308023074e0ea41b382491c4232d40fc8cb68493092403989bd137e28bc4bf829119ae338c37b83d325d9092666a8cdf0222338206fcaf70046100441e836718a21f8c06f876706a61ecc14889d5139e275c4e0889d145e23bc1458ce9054a1b4c12482eb147d33a6439883d00c2008c1b38ce91a5232c47254ce9907a01ca667c225079e0d52661c2251cb9092657b8023008a0d9c19d9191035a09221a9c7e301be314457b88730046100441e806107220d9c1a992850c3a3df4152828f1b7d0d4e3b383531bee37cc03986d318c90d4e3b387af258627544eb89c1135a01cc6f58def0dee0a94369872c81bf1f8c6288af710e6008c41e806107220ea406f8df11bea37e40b5c2a5066635bc4de89c511e2237c4d6816b1b824a146f6826f83be08020b5c2a50df607741ea826f0e5a08f401740df8fc6314457b887300460fec41e806107520d9c661889d145e23c46658e4f1c9a35bc15289c511be037c6e8822503ba0f3c136835300fe0414083816b1a61037e0308023075221cc7278e4d15ee0a9460f83a507f6100465c80df008a0cec9428e4703be00bc0d69191019a031c30e8ec11195332e01183a906ce0f4c3db828b24b24a0440d81050ba64eac7f58d2b250a1bdc6934cc38fc6314457b802307f6100441e8061008a0ea419d88d9137a35bc72482a5198646440d6861d1d82517c0ed81fc9987018401183a9182e0e9443983fb080232e406f8af706760334063861d1d82232c6d48dce8fc731444398023107a15ac030839107520d9c3f18de71c6638bc63489bd030131a63db889d145e0a2c92c928118d234623f1cc5110e620f42b5806100460e441b387e31bca378c6f4875d090a1ebc9d947e398a22bdc439883d0ad6018401183670f6607e47148e310da61f8c4e7889d145e0a2c92c928118d2345a0fcc023107a0d9c199875d03f20a42628ccb910e620f42b5806100460e441d4836718a2355c6ad8d551a8e35641e9875d261a1bdc37d8d53250a34fa65ccaf70046100402281c9147f187451f4c5195ee008c030839107520d9c6284cb1a4b24a04634c1050ba64eaa628c873107a185c6348c51020a041c9d58ce919d61d846cb4c699a9a) (ReplayFast.packedGroup 6 0x4642063c74318dd01763e58a3c8043011447780210ad601143c08023074a0e9c1c883a906760b3c06391910abe09b42ba81c100ba31345cc80cd0cd2530c60c85cf091e44bc06f405d8676017401080c7034e079c2d18ccd02d5079e01183a7018e00840d383910aea09ba0e0c659022239ba0b5c57500460e9c1c881e681bf1e0416792170a2e0f7c81340cd808a15d431581c0818f15d401182eb019a008402e856b008a1e041d283a707220ea419d816b01be10341ee83df038218ac06386710abe2562063c0450676017401183a907220e9c1d287810ad60084175816b01be10341ed81c10c560f7c1ee8313018e03341678295040e18bc37792a90d2a1114660416b8e92530c0b5866a81bf008c1c883a7018e0a3416783a9074a01143c0856b05d60fe42af80df232601eca2f874b04e5037e06680df00ba15ac1488419086a256424a879103821304501429180460bac063856b00c201143c083a507520b3c14882952552530ca7b429580460e941d493e7249e0e9c022878100c215ac175829500ba125424784bd11924e44139c27303810a56626853b247e0a46a3b840e850f028c0938e5684df44bc090426d997e0a1a0fcc419091e1bbc33841e7a25e046a0e0c02101be01742b5806100460e941d3839107520cec35981c11e4a39bc093860f1e7e3334a0141c185d63d5c0b582df1fa905ae9f387e118f60446626923e815b1edc479402181be0174030804500460e9c1c883a906760b3c0b583db081a008466f8a49148e3364088884119c21e449c881f9231e07bc13a81eb25a620d40f38751232202b490b411180460ea41d3806119be0cec02e8cd90da60e4464e83db081a0a342b5836705de275c4d6873309f215d4655402180c2008c1d380df0ad60e441d4836702b2044462c8c4918aa214c01082ee8223008c1d483a700c215ac0ac833b00ba05ac06f839106ce044464f8cdb038232a4671807306a626f20e0c3db081a157c0fc918f0ba63102088c33300460ea41d380610ad6056419d805d07b610341469285074a0e441b382cf02221e449c8855f03f2463c13a81db0ba620d43d681c110a632cc65e82f518790706199828d06ce01cc4e289bf11be25fc0fd87df047a3dca088c33302b232a40398111138a26fc46f897f05de337466983d303be492c0fd416b81be008c1d3816b188e008c1d483a7190e0e4463a87b300c232143ae805d06ce0cec0e089bd137e22744bf826d051a10341e283df06aa322411c883f0fbd09b601183a700c232141d48c870eba017483d81e387520e9c64381db03be4e446408c890f2620fc71b945e82d7037c0308023074e0e441d48367052605ac66f8c9d18ae0f3c112916703ba245c47a826d00fe288c8c98013003646620b5c0df00460ea41d380610ad605ac0ac8d7082d705ac01183a9074e037c1d2805d0526316462d883f05823e1a0b5c02307520e9c030856b02b2037c19d839100ba0a4c1b3939103f2076c6b68c59189230bc1e7822522ce020448b88f504d90566710875d196d037e0308023074a0e9c06f8c6f188a0ccc1d48c7100ba31b4429829105623e1c4e282c111be4a141378c6a81bf008c1d283a901be36d406f806100460e946d980df00460e941c88d7f02d61d9c2d880df00ba008c1d2839106ce0cec3d9815903c634f441f82a52586273c44e8a2f1961078e0fc8cd083830ccc3ce41598ece008c1d2836702b236dc3d9883f03c64b0a0b5c56b00c2008c1d2839106ce34d46cd8d7b06661ecc14a8d9f107e070451f816b12290a562b5802307220e946bd82cb00c2366c3c3805d06ce0cec9c8855f03f2076c6ca8cef07a20a2c071888a838315ac0118391074a35ec0308d9b0eba07040f1c9d502d727040c040df80ba15ac0308023074a0e441b3833b02d6037c0f18d351b3635ec242875d10a64ec40e041e38676008c1b38391074a01842b5805d02d6037c022876703c60f7c9c8855f081a076c14681f9052a214c1528485066627144df88df239e25fc0fd81c1035a35f48c880af0a450a966998d5119c90a560f1939103b61d9c030804500460e941c88367067634e46c08da305961ecc3c6850d19f20a2c48a891911ba24844a989d90c4a1f943668295232206b40fe42958f0202bc1758527084219c20fcc5e71999078e3b3806100460e941c8836703c636046dd884107a64c3437d86f70b5d078e4298bbf13aa273c4e0889d145e121469e8d330f5e32c41458ce482d715ac0308023074a0e441d48d3b1b7236746c183330ec205ac6de88470fc626f43cd416b80460ea42b583a51b3a01846dc876102b3017419d83df272210340ed919a81bf16c469a8d9b1af6121442987b3137a2274517828b19de0f742068cb11b3e179c8c782c080bb15ac0308023074a0e4441e840110e6037c0ac81f900ba16c4543816b0f26078c69a8d9f1b3635ec6cc848507a61bdc9e489bc83c716c41d2839107520d9c36982951d8604ac09a93e71d561f84751416b950e037c0ac805d0b6207e4439802307f620f42b58061074a0e441b3945f03b6078c3698295025605ac6a38de5090a0ccc8df416b854a1d74718816b24b2389c489928513be289c6e542a58f661f7c56889d507a6270471884851ab50a5615282951aae356c6a38d3f0eba4a1438986f71aa5078e69a8d9f1b36))) (q (ReplayFast.packedGroup 6 0x1ba348c313104e1a424dcc279137131a601d84731a81120e1a2848298cf1ee43b88869101531961ea829f258931762e291a098b70ca49a44c59816e30721e4c32f269246c41e44c578f7e204262acf17026a3df2629caf910ae2bd2628d417040525462d184ed1e9d1d0634c93708a4b0f743a040f78a1a03dc4a8852486ab0f6c1aa4c318ed206c417092a31861313e3688f92989b0e9c8124c4ba3d617821aac2b90819044e08983e306a931261d9934e86bb0e7c1ae4c47838a4daa622c33f057610121e4c3c907ed310619b83a5080930f61ed83ad056e101261ac6f902ea339c3984c31851e4f52552c76310922a92617cc93087e323a60ec32727a52fa678d81271e692efe19b83a5080d2ebe38581f10e212d6604b8b4580063e0257bc4c1086918ce3198693083e00b22a6c82526ce185c4dc870d07fa100c25186870a9a0c7a55bc6c30e152a2e30594d4950f039c9d54737a1a6407483546458c8a1cdc3234a47a132098c8444a3f84c6099c845499f833e3dbc4cf8f58943f287c1228d90923300ec5f449179232245a24cc499269914ee25291308907079429d4111900e0442225c2510905044691f844b0221289e40b8e4c944738ec71e88571c051a2e233868b26e5280e3ca8793088d279e26e8461255d275e32d89cc93ab0c241828172939f02e48e9495981ce0fac88049218dc61b9425449199232362c41f8d889233212c4228db8922f36f46c688571b75244ea7480d4894b16642528499165923d62478497299123ce45e86ee91df1aec11e86da9197005c00f806a8fd31fa43fa8a3c919315cc5a948bd8fe2200c51e48b78b0e1f548fd488b8efa0bda3e8c6050fa11f8e3af907a819303249c446258b0e18923c6c5a302391d3625b87d528b24da23a5c165024510ce28c84328d1b0eac204453d96b222f485d452f9cea0a0a225c4a30a7a14ba02dc05b0d1a112a3a1c03924211c4e23e93648bfb4bec34291868b67161c25b91690faa17f42d989988cd7014490e462f80a2119c5e6462ba5ee0222312c075292917de2fb82b1055a328a2fbcc550566312a2f9c3d910f20e5c20445df87d21ee49589075101a363c40545d990d24ac22ebc7610bee46743cd45af86861eaa2d6c409274a0f6408f457ba6ba3e2a29dc3e72779149e3b4838105c1145e28680b70a4914562d085ee892b1ddc9d1435d82260d72242c777067a0be2222c2bb271d03de07080f687a3038428680b70a8a22dc07b4355874649f21a9d33723a21bba177c4cf099a3c3216fc0790d82134c4a342a58d72136c4a341d184260742051c26d1d120a9473380a30dea0c3c3a6847b043e0b7c283935f00de13748ed42a59cce028c37a830f0e9a48ec10882a508f6532c60242df850e1d14733847b043e532ca3b40a381464d4c13640a39d0a329473d83111cce000c1868173050e39c4728841100ea136405142a5850e399c23f82110072484a051c2d105aa537c23c9351290e048c748830f061a0c0c188910d221e39847468e811d2a028c25586bb0b0e1f54095949a852b12e42359128850f329473d846b194a39ec8db8ca51cf612e4187830d06060c448868503290e141c74884c709be17ec742828727ae028c31090f91d2a3954148c81704550a1e6528e7b0972140c26f84e3290e0c3418882d105aa43e40b98123028909ce366825684df384c8968e1684db329473d42078bfe177a0f3c8170c0a34820f1c76903fd07360ef81fe838723844e480728383024474e416b835a09520a4c0612641037e74e82631d6d030699280619aee155473840458e1e20d2011c04f00d5008601183a70752008406682eb008a037c0b580c106ce0e441d28061080250340e4856f0b9639bc2e5883d029216b46228f7d055631520a4c5cb02923df41518ab6829305241518f8082d7011406680df039a0724035411b9eee08e47b140df8676008c06682eb008a07340e480c107f600841d3839107520b3c00d804f0096409c9c891930bb21e54a28816b0bae2da477540c781263bea060c0c70676008c06682eb150e008402283a5074e0e441d480df03820c5c1ee83df07b60fe4060801b0236069c2e585590be6070c67881e31e62049c78b41e385260a8c54541c39e0e05660488f7e8183073431b80f505ae01ac228856f08e611e42e5826d0356056404d80c083830cec06f8023074e033406382eb008a073454380210c6e0e441d480f505ae0b3c206816b0bb2006c04d912f296a11442b784730b9606ac060cb15234600cc21489331166030428e889482d7069c2e5856f00d635040278286818f0cec01180cd008a07345438021074a0e9c1c882cf018e15642b780df00d644bc8c9804f272217cc2eb816b07f23a1c6a0416b881a0f6c7bf816b188a0a4c623416b852e0a8c62e4159839a070c3c082cf242e330428a805c818f0cec0668045039a2a1c0108061059e031c1ed840d272a15ec3ca8d40818f0cec06f8023019a06b4543802100c22d4406340df8006359c20640c7874a0e9c1c883a9198a031c0ac81e703820f74206828d01be081c622816b18e1037e1d383a9190e311c0f180de840f089464f816b1891079e6338c97044a31f20e0c0c702b2172c0e081e7044a05246228c711a6e05aa0f3c187186107060c38c3482d7077406fc85516890336022833b0202) (q (ReplayFast.packedGroup 6 0x2f72665c9bf24bd05565238ccb02a933ae11b908899971fb4658841921323b4c76a88bd216a0fc48bf8ccb16d62dbc394871f1496217c86590d70f722d7c63e8cea9997106485a8cb121321fb4250849f092e00a4a2284070e1e0f741ec90d702461c7c8088b4282ab291c658841921321fb4250848f19961bbc3748a2b1a2a0c4c67881549a2b32c42064cff803e376a640c3e923f905565518419003e125c1ed83df07ba2a345588155011e1bf46404cf990a62aaa523c41f0836063434981f1151a1064658801f092e291c89f900899eb0c1c8a14c7d8942107c24b841b18f933c60e3822299df0d1c6654ceb8c2a20da674c79119cf1ee451e45278646149a672c0b72051338e7c48f7719c309047a64c5398a62b7a66fc7730cdd336e2bc806699b300ac00b8a6719af2b0c0e74cd59802211c6034cd3a1ae4224134900899a32bcc57a885315f132c66588ccf88323e82666c4a1091e1bbc15b8a2a99971284247917f0f561dcc3744cc386061d143d54cc1887e430a65fc69900d532f63f691ab274232e63dc8a4a996f1284247841d0dda2f6c3dc88989967182c30690c89957127c2478571195532c610f8caf802e007c8b24cab8aee171a515ca2b181a302c42b8b6a9953007c24b82b7227d327664e8bdd17c2214c5ec4ca3949a29144298a48993b3274606885f182d327642c88551815325e5c08b9310b22e2a644c7b9190b292c608884b18153066589885116552f6e56d8acf108e2b4a590c60b16bd292e525884f10c2306a580c84715f92a2e545884f10b6307a545cc11108a3032525cb77108e2dba515ca2b16e6214c5b74a2b90c2216c60b49d390c22f72490d32b01110d5619f835491eb02447c348f3a4ee22ee50c81832309225600b801f00d120be20f8017003e106c0c6869300ce0c4c0f8933b058920ae2ba8a0a8fdb23d433246e5802e007c83c46e383d21a52332c6511f81198e3be81d48ca3024c7878003012e3e1a19acb2f14620cd41b9934f160518663c182fa8be32c0c1ba8b2e8bdb007c00b8b208a7b14f455e8371160514f61b5836915710e8e23e8b5286f71284247824f11e50d8e1998c50866b28c4597837b16e50916122823f20fd0b56070833511761e6a118cfb7112a025c0018f7c825f3ce478f812f1f6d02ae32c80ab1f9a19947d0863705aa3c941188fc5217624cc89b90f484631964332865106c60944261933104624acc7eb42318cca0d8c328865926623a2c3318e891832130c0558fcd0c6e0b5429e8f2509ae08c479f8bd10b8e4a2c2fd82911fb108c633283630ca2196499884c31d163a2431b866305aa14f43f69362815719647458e890c6e1994331865105aa0d8c29e93630be23cfc0558231190a3f12118c6590be23cfc1b18e8b0c6e1994331865105aa14f40558e89147a4d8c30c82311eda3c947d090bb125a227c1d185ed1e110e8e0b186e484633db41a582511e4a3e840a6878d024a04fc1d18fc50a3a42ec49991370dc612241188f090dcb2c0464e42319f4242ec49988b3126a224428e8033010208c400384c68dc712cc2da85fb0c12151c7dd8a4b261d186632c86191e7e17c632c8e8b1d1218dc33286630ca20b541b1853d26c6167c7928fa10dc605340a78f0909da151c2f885fb0c1e3f1485d896924ed1b8e32c8e8b1d1218dc33286630ca20b541b1853d26c63c947d0915f1f8a130c998852917e9186632c8f6d1d163a2431b86650cc6194416a83630a7a4d8c2cf8a3d1e4a3e84055812123d204fc0a681631f8a3c2485d892d113e17b62f68fd70dca449a2f6cf0904d24c2c7d78091023248ec7c0453d84a23e8479280331d163a243a886c70fe214f430c8fc50a7e147485d8933116644dc87a8fcd0b421f2c410882b105e3f643718f3f1cde182c2f691e92826004c013809b01860b5c10a81ce8bdb01f40b185ed26563c245cf84a90dcb12f408c46e38c1649da30cc6c704a248fa29ec6c704a23c947d0834b06b63cfc29e923f1f89131e0bf80bc86c7196464b8f090232196464b8f090c321b8c37286e71f220b547928e8b1d12194433189211f8a1fec3f78fd926c60fcc1b184c709be13847e683531fae055c30288170456186c79f8d211c12274c0788acc86c71fbc7c88f2502663a2c7448bdb00fa3db479f814306c60d3451549218f9a196416a8f2502663a2c3328fa11d1218dc259851d2176322449985850b0e163489b8fcd1e7e2a2c26f807d1fb21fa44904c978c321b8c37287cd0cb23e4416a8f2502663a2c3328fa11d121944331863700f632742718bdb1f8a052c28e8c890b0a16344908f3f00524bca30cc6590c323eec5ac8c968c3319647c882d51e4a04cc3328fa10c6e12f46518fc50966147485d8933226e43d454586191f99328e30d86591d1619443318e89183212f42e3852923e6328c7c080911e8a3c22651c4bd049a1bba650c5c701a2173230cc4df0c323f6264fc0931e110b5632c82d51d163a24a4f8c9d96b23eea16ac65902023c2464b847905a9326e0488f80992f19641024c959f762d6410242d581223e04108806e81570b5405593629927132ca4c4c8f89664bd2644c4b325ce42ea643c8770b5d32165e8920099074274640ca3f201531f61898693207131d610f86b29227036448993a098bb0edc62e4c6f8cde09343344c6b8576) (ReplayFast.packedGroup 6 0x22f43738adf0e123b6228ac78f08b2072c559826302aa32c420c8b6b05322b7c28a88bd061a0c3c629451584c62dac22c815503ee1fb4250848f002e007c5b986e910b21a8c8ae8b5e88b3072c3f684191daa3b4c45e8515145507c6559826302aa0a8c55e41cb9566098c0aa81f7196210640e58abd03e20bf46708d2285fb00ac00b8ba083e3098c55981cb157a106467590b4839732c41298c85039612840f8848f0dd107c66428ab304c6055436687ed083e106c3738b6316d60a6438f872905fa2b7c0d686451302261c4c5893d135e2d9c0f890fb0d261f9c34e845916a532160aa81f7196200ac00b902d04c62acc0aa81f70fda10645b98c85045e42d45b587d90e52216486890cb0c362d7a642ccb104a5320e351806c85fb1fb4250841f004a125c16793a11456292c3738cbd0f22479a101c10720b107f610182fd03f903be07781b103662c5a5d2cb730fda106c5158b6b155221645b38b7d96be10fc2ae8b5a956732c420c8f7693db2d4c3518a2a8c8328ac3518b8a84c7098c250848f0dd232c420c86412132098c1f6815503ee1fb400b801f14561a8c03687ed04c60fb45158419092e15dc65592af19662f6442d8be0908b0f948da4641855a055228ac4a1091e107c20c86ef0dd2094466f426399621fb420c82630a2a22f41fa8eba8a2b0fd475e426382aa32c420c826307e61fb214ed42f0929098e156908e845f00ac00b865903a9055665887ed0832125c0aa8263053a2df4320878f0ee22acc42285690aae15b49578e59117a28f411787b9183214544f68b3599062a724f6c419092e1a7c55b8b352172423c7c7871f102e3042422cab30f1e21144f68a970d521a7c5d48b7b174a219421f8b9f0aba2e6a559c7710f1e0b3c45e8a3d0f722acc558884f154d2ace5598d1893db1e3c42287710832125c4f686a90d3e32146738a3d0f722adc1f990b9211e1c7c6088b8b17fa214421f8bd90aba2f02673cebb07e23b1a642c1e5083222f41868c539cb22b9414048458832106c76588bd10892cd61b38369108a2cc459f843f166927b63c78419002e00a45478c83153a15dc4f680d9016e314c1f89032990721945534c53883240d475288bc90ab0da405b90348c832df414e826302aa1b343f684a1091e107c20d885518a643ec1f486ed0d5a1aac9588c490ba61904197886310c22f6488285e514f22f0407191c9178b159c5d446418ba62fcc6058c0116462194313876d17ba190488285e5130229f45e2915b0ace4d145d64c5396fa33bc64287ec90ab2df467787ed190a0a740aa8263083210743c883e90f724ac442a889896fb0a74677815519621fb4250848f0832107454a8b7d1a322af43f387910f721bb432c88991d5e3aec11a8eb296fb33bc54a81550fda106424b841b16d62df45258b770d521a7c4268b53156e2d9c5af86f70aba431c21f8b5a96fb33bc14e8a9518922c0c3738b630eda098c0aa86cd083e106420d879121f60fa43dc8b672562189c3208977137e497c5b78771147a2156a6e8e58853b33bc0aa87ed053a320c51548458832106c84983f121610a766778b7d0fd9098e67787ed04c62a5414e8aaf10b62a9a14ec7ed196233bc1318a95108a1e3c54684190ee22a9c427829d15623aec6734845952a2aac4308aa6845f1e3c250848f083e009424b87bf23ca08ba3f3ca4b16d5098e67781550fda1f9c1318adf108a320c62948458fda211457e87910942125c45e830d20ea2bcc38788610d3e2bd2422c84f15e5098e3f38cef02aa32c43f684a10832125c422826319e21e3c45e87111d763acc1328ed884c732c420c801f092e1e4442a88bd011e3aec75982631d3533c65258c8516d521562508419092e1e4442a88bd0e1e0c3c6928e5890ab0fac83a484599de055465887ed0832007c24b8d15190628fc0478855108a305c431884b17c24cac60f48458fda33c442b88452656306a42ac7ed16e62dbc41f885516ee4cac5af4c838942123c35286e8947f320c6938a3f04d241f2693cff304ca3fe23f3cd270fda32c40aa8cef0fcd34ae56f82b315e5348e8479087046a419a3f3c41904a6338c68c8d23157a2b4c3f3884b15b6483455d853d1f11349e10c81549a4b107c24b841b0d2a1a849419105255d33be6588cef08153456250848f092e1c3c34d86e899df34940aa8cef1a2a348c1c9833f1962128424f848f083a103418683df0f9622643744d25883239ca691c4a1091e1bba68accef067e055465887ed1a2a101c1d68d190942123c20c84970dda19643538d23117a140c72c4d2388321e4475e8eb11d6a08d45ed4d198942123c35286ec9a2b0c3418b88bd1962102a677ccef156234646588419003e125c5538d1507b60f749418a8d011e1bec6414cef9a3233bc6588419002e1e441ef8407117a0eb475d8eb329723abc11a8a889a3333bc658830b060622f42054cef99621fb45578aa710a621045558ab1148f0d0c38a41558fda05545238cef07da0d0c19f8cf99a2e33e45574cef8fda28ac6778b7d954e2a5442d8aae948f05545238cb1083242647698ed50fda1284247841f002e009424b802923ca22f485a83f11a2e1c7c86b870b0f7246ac8d08d19152a2c0c5ab834516fa27da68cc419002e00a419f8341151e2a5c4f68b7d81b22df268bcaa7067e2daa678c85710ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x85c660880f076a0edc66781d70ef232244044ccf82aa203c1db87ed083203cc569886310962b1456d9105030a2952660c217197b023c504ca2b0fd9244e0798ad69173107c20c81b103662c9c5fb85178f0219c2150c0e70bce05ca064c3b10192065c50942178772085c15080f70a2e21561d893a08a2f03dc3f68419002e00a420d8b270a2e1594504869f0d5230346018b9310ca2f842bb85690aba284c4898bb1179202dc21f903c8acb106400b80290eea2ec42b28a13122602dc3d290428acb107c20c841b0f4a15e42b2818d17262f246608c028a2f2c9c0aa82a917ee1db420c8aaf036a41ac28b87ed0aee182c5f045178832107450985170aae1dd429f8bc9015e038445c45179426106400b80291762244c67242a9883e106465e40f782aa1fb420f8419002e007c07b8ac30ee619a43518c0d10ca45745f040f7835a2fdc07b8b270eda0aa45f08569176215dc5098f19120225542ae851717910aa63f6819b90ca303207bc3b1038a12549bd8aaf015e0344509832b17621dac07b819b17c103de509855d01ee2f22150c21702aa1064015801715ae21541508bf703ae074c5338213181a0aa4368909a854306b456b87ed083e107420d8ac315521dcc5578c031516303419582a103be1e2c8be886503f62d2c5f088d905960f1c2bb855d120a284c0708bc8997b1dcc3384855842e2b5c0aa85b8842f0ee40aa87ed101e085c42783b5076e00ac00b877110aa075c4cdcacf0b73106407942178772055440783b5076e00ac00b877110aa075c40487b908322b6c59585b917f61b4410b4855883e106433486710d4a4eb22dcc77102aa20243dc8c108773023c0aa87ed1462215465e8a49077221744288a4d14a21dc43dc88088773023c51887ed0772338452643b9877228a465e8a4914761ddc42a808f146205543f692c914a2213c52243b9947632f45248855011e28c40aa87ed0942123c20c8017083a125c01482d70646333c4f580d319c62934407877106ce14fc40492c9146a2d343df8a510ede02dc47d83b9145a213c822903f204223e411984b70b1a22742dc8e5d12d61aec4cd4ce3811e28c43f68ce190b62912667ccbd0aee292265ec08f146232f43f64855811e28c43f68855149232f64308a4490ab023c51887ed10aa28ec4328a4490ab023c5188cbd0ee21e3c20f8419002e107401485bf0aee035451a89eb0c3639649c58a3d092a1efc5148855145932f63f6849f091e173452685cf10ae15a45244cb79816304441f8c0c996721246054cb190b228ea642cea52715046e08d8fa298a715a406a46638056005c3bc8662977f0ea489c40f381e63e8a5dbc21327592e8600b801f00cd195615d86549567128424b8a3f87b653424c4c9890e461c5c8674989a19a1c7486d4217836e41ba0f8c6cf159104f609d813d08124e941ec93e8811f32c43f6849f0832005c014840b042e4e3c1d28393075a0484047840d06860d040f8408f8942106400f849707b60f7c1ee8711011e28fc5798afd10822be210bc1550fda128420f8419003e125c20d8217081a0c4c1ed83df07ba1c440478a3f0d2a2bcc57e8aef0dee427439290da842f102c66781550fda00ac00b830b06060d0c1a08337042e2acc4cf89889567267c4ffcad7135f2b4c4298ace9313107c20c8017083a00a41d7938b1442034c0d549818bce290a4bbc41917d124f600b802901a615ac06d47e7891e125ca3985730a051b562bb857300d1195699d8066845f128420f8497083631f4387822f0811191686a87232195101e5578bf725562c9a17ecbef0daa3032147c41f083200ac00b840f0cd20bb40e74155883205547d0422f860e1a4a0e5c34100d905560e58cb1045e0d0c32284a1091e05543748655045e072c1a1878f0dde32c424f8a3d051e0e4c38a87ca851f0d0c250849f13fe386c203422f8942123c0aa86e90caa072c5598cb10fda107411787e7051e0bf444c428f851e102a3f3c1cb19621916186840c85fb128420c8497062e0c6c75a92ff1db60a0c1328cd0851f128424786ef0726127c5db87ca845f128424786ef039632c43f68419002e125c014830b06060d0419b8a3d08160eac5a681f181a62fa4651415582aa07dc65887ed083207c417e8645045e0c2c18188bd19c632da117c1cb22c22acc0aa8cb108320ac45678b1f051e06c45798eaf1d6208ba322c1f102aa07dc17e8ab30562072c1a1878f22c22acc0aa8cb108322b3c58f828f03622bcc757822f917a51120f8c1cb02aa07dc65887ed0942107c20c849708361b9c1d68cf503e20d0c4ff944519fe1c4434a8a3f0d5e2bcc57e8573109a2b9a0f8ccb103960eb467a815503ee1b9c94986cd0fda1284247841f004a125c20d86ad03e21a5494183db288a2efc18183210682479422c822f17f62fbc172c84717e508be20c841d036a1db4322898912ee226c4df82e5015e08bc13185158ef614fa22ccb1f1646211c5954263975a2ea44238bb4845f02dc3ce8a0e83e305540fb86e72526072c1d68ab319621284247841f0832005c01284970052106c1ef87b921f62efc203822f06060d048f291a101b2098c14c8bef163e282c0f88ba884c7005c01480d908322bac56e89ef15c207c60da8ce483972acc131815503ee1fb420c81cb03e2116428a87e70f222dac51582990e3e) (ReplayFast.packedGroup 6 0x296c05c8a6883c7127c24781250b92107c20c841d005220140f182170f2244148be938b023a3ab453c81071685085e5da80b91655078e20f8419083a3a9c64240b58192049404787ed083e106400b841d00522dbc0f182170b7e2eb405a8b2301b60dfc05c8ea71d4a0ee205ac7ed0192023c5b781e30b7e2eb40aa841f0832107416782ed168e0db414e83b5141e02d475383b9a71640d21dac77d059e107c20c841d244e39cc9c542ed8efa1efc1ce880a853b10645a3836d1f12106414e42178fda03240478b6f03c604940aa8419083a203c10b877b0a7e24f414ec3b305d6225210bc1550fda03240478b6f03c6049424f8419002e00a46058a4b259244143be811d01b6017a08dc0b9207d032604787ed0772085c08d80c91456170c0f187ed011e0ee410b811b019228ac43088630b862f620f1c83f17b9073620f841921bd03260e6811b042e0ee40aa87ed0192170c63380f78fca21944278be681930a7406481ad02360ee43f6802b002e106c176889b03aa03dc554885b17fa2c7c55381df06460e040f1429d839a032400f83b5053a299a1dac7ed023607dc34f8ac3019206b410b85a90772226c07b885b10ba14820e6c52702361fb41dc876501920ed444d80f710b60d9c0d682170056005c20d9175155232ac5058b1f154e2ff419687690399149e561811b0fda0ee43b280c9076a226c07b885d10b606b410b85a90a432c7c5ec8bef0eda149c2e0855d12022ea45e089550a1a148244dc02b002e335c0eb43b58eca0bb610b80c9003e299c65591968193085c1dc82ed01924e840a0848481930bb408d8217077205543f684191136215c1da80c912250ed63f685c3076a232a44dc2ed0236085c1dc81550fda226c65e85c311971df48b88406913710641d8889581e62b4a176c08f0fda0bb451582ed0236085c1dc87ed0b86215641f884593a62f6241fc86510c6302a203c40717ce212c5ee440790c6214460d42ed880e0bb434fc1550eca319c1dc82170b86046c3f684a10832125c59a87e515321a7c8c0870b13111f96608885117b11d963c78217083e106420e84970acb4e2c72c918119850bb620387710772085c2e182ed0c6e046c0aa87ed083215943a98eaf10160edc07745658ee21e3c20f8419083a4e2c51e8c670f7e30640da906706d22ce44288b4e880f0bb431b811b011e1fb43b28b270fca1594203841908362abc0da8637083e2a2c60686af055e43ec16290608acb1db408d8323042e16a41dc87ed083e107441f85c117622a2c2ae8bc90a1a14844ab889b043a2b5c2b28cab22fa284c5a5836911f520fe3f6819b83362f823f2c217093e123c2b685730b8d1ece0fb88ca8ecb0bb43b2811b0fda217442d82170b520ee458f8bd90aba17045e08ba90a1a14844ab889b257a15dc50547378ae6191e2bb889485db046c10b83b9011e05543f682ed14560aa45fb885b17dd0bb620f84190b860bb4a308bcf10c62fca176c2a9179e21945f7411b811e05543f6841f0832046c176867105521de451542ed811e0bb45b1464590922dda176c11b042e0ee404781550fda106420d8b6b05da2dcc51586cf218a41bc3228a95036a06cc58188551579191604787ed16d621645af81550832125c5be857325ba1912176c41f083210742e18b5f109a217c5bb8b6f0f22319c738938a82370ee4015801702360bb432383b5076e075a176c2ed0c8f023c08d8b6316e61d940d682170b520ee43f68b6b145621643678b5f0aba17045ad8b570a1a191c4c389550a410bb610b83b9011e05543f685c316be2dac426885f16ee319c5b7411b842e0ee404781550fda046c17685c30ef2202c5af87b90b732ddc4268b6a85db023c0aa87ed083e106400b801f14562b0c3b98cab190619a208dc1ad042e16a41dc808f06ce046c1db83b1073e092c0e38b7316062cbc54a87690f660c94170889b13b21f9404781550fda106420d8b6b21b21c944f68ba52125046e1dc8217027e023c0aa87ed083e106420d8abd02362dcc2dc82ed0cd227b45b58ba50da643122dccb730fda00ac00b83bb039e2b0c5b7883f108a2dda08dc41f08324cc41da8bb70235085e1dc808f02aa1fb40158017042e1cdc5b9880f076a0edc2dc81cf03ae1de4561880919722daa2dcc08f0e6e2dcc0aa880f076e16e455e4737811e05543f68419133633042078b630e6e1f5486a4cc188321fb40aa899b19d633845e1808f19820aa45b18b7d152a06d40d98cce96fb1a7c3548b6b16ce2d4c42c8b7c999f2af41d88b0293371fb43e6808f14561fb40aa8ce108322f0c3e6808f003e2dac42c8b5f0aba2d6c4cd8ce314cd266e0478b6b02aa10640158017133643641258cd903ad266e3f6802b002e266c4f68b530d5207524cdc02b002e2e9421f81d50d3e2d9a10bc3b902aa1fb420c82171786266c1d88cc119ca092c6674ce588321fb40aa8ceb19c2217442d841f08360aa45ec8bef163e15745e081b5154e15cc6738b8b031a3392675d06f0faa41aa673c5730d3e2e2c672c43f17f9338620c841b218a1f5485f499b8fda216c0aa899b08321fb40aa8bc310b61f34047802b002e007c6709175051e41e43204ce38aee465a670c4190fda0554015801719822b0c0eb8a670426333e1fa909699831fb43e68c89811e28aa10bc3b9011e05543f6802b002e)) (q (ReplayFast.packedGroup 6 0x63c3f68017003e0bb41ef839f081a0cfc0e54299819203443f6818f05da0f7c206833716460d04507811b067e33e4190840b06ce302c14c81dd186208044ff88db271e45ec1988a48873f03241cf8c0b171e034402f87ed0942123c24b841b0f662aac15d8503135e1bbc369821f21c50e7e00b801f00d61fb44298b8b0716017c24784970836140c10f93f887171fb442980d1031e032417683df0236102c206836706820cdc68b8a0b163e2a4c92f89ff137e0eac8bd8ca3066302cc60e42ed9836214c60840f38ae60bb2064c0c90ae603ca154c0ef15422a3c0db8a8881e7191c064c0d10686063c3f6839f0e2a03243ba85af043e0cc40648571002e007c03640c98fda0cc464b80d10686063c1cf87150f1e0f7c204828d01460dec24f848f0056171c06482a904962b0c846889b0ee6127c20f841d005245f46268121034e32c452240c980be1fb4064885901e62e7a198c57901a20d0c2b687ed031e0e7c1ef84090056005c01483310716299c1d383a50d521a8c06a81d309090e2e5898859163d0cc616b80d106861fb40c7839f0e2a1e3c1ef8409051a028c1bd8367093e123c00b80290b8e03641988b9f14022f6405b83ed07161f5451d868d0772226c154902f036e2f3a1f6d04f0d9e2f3c351904c86631da442c8ba9141616ac62c80b7120225542b08523178103860ee81df15dd03460708a08816b106420e80d10b8202d2070c11b00be1fb420d8b6b10b22d7c2b4855d0aee15cc5ab8b5b13ee2d4c211850d01c22d8c5618aa9174a2a545b385450662077c4ad898f11be19f438f820087a3108c5ab43b9958a2164567439f982221645f3419b820e020477a418f8fda20540c7819b196d0176250849f062e0f6402e43518ace005c00f83018ad601a2157c8df15e1066e4238841182d063e40a87ed031e0c042b4835103360e7c593805f083615742b9857717922e4c5098423064e2fdc55482af1805066e2b482cf03350e7e3f68841060215a41a8805f08362c7c2ae85730aee2f045c58a0b01920c9c55482af17f90d465d8884117510c06180884110862f62180cc0d109a2f82157c43f07a1066e3c784a1093e005c01485770eee28f43e583d907224ae406a8494831f046c0c787ec82371fb408d88151515046e1f68a090236307c3f6841f083a106c1808ac30ee62aa4557917d1806066c606832b055e077c5a5878b0aba15dc16583c71792284c07092068603046c02f87ed17ee066c2b98b93084615a45d8411b8fda066c08d856906021fb442d805f0407032410143018fda216c1f6841f083a106c5618773155215dc5458ba9154e282c5fe855d22fa1d9c195878b03be2f045a1850d01c20b2c1e3836f120a0c0447c895d11f6151458f843f0c82299a176cb9717f6108c5da42038ae62e2a0f1c39f241905560c28a7c82371fb41f68a2a81e7108c5e740c997de108c5d440b58f0614fa02fc7ed0236017c101408f81ee16e202fc05f016a1e3c20f8419083a125c2b280b50ee2023c064812502aa127c20c802910161efc0908f1b1f1204b479a405f816a1dc404780c9024a0554250848f0832125c4078809169a017a047c08f016a032409280170052101a047c0b50192049404781550fda127c20c802907720bb40908351101e0ecc02f81e305d603cc2908abd10a22b12290c017005215dc6294351877202d43bb82cf0f1e0324092849f091e107c00b841d00524e2c24a835101aa15dc2e443b98fda046c101ca8b0236023c3f68b77031f2dcc4208b6a823702d40648125011e1fb424f841f083a00a40c7820316e6046c3bb917d02420ee45af885916d5046e05a80c9024a005c014811b080f4f7c06d411b811e063c1018b0316e602d4064812502aa1fb420f8419083a14845e183bd22fa1dd45ab85b10235063e05a80c9024a05543f6849f091e106400b87710f7233a440482cf061a3b5c2ec818f0c1e028c75285c90e4a15c42934203816a0324092849f091e005c01484070c8a15c42e780db040519160648125016a101c00b802901a614841014527963e02cc5054521893e123c2e685690b9d101e05a80c9024a1fb424f841f083a00a43bb917d02420ee40cdc19b10b621745ec43b9816a03240928017005215dc2b480d512ed0ed659b816c842f101c5b640b58fda02d464440b9893e00a40908981023902d6064812502aa127c20c8029016a02e4176812117d2055417680c9011e1fb40148125093e048420c8217076a0ecc17580f315790ed620c83b502523cd21dac4191f11085e167877d19d210644258b4f06da3e240f1c2cf0efa33a420c83b305d603cc56d40b98192049400b80290172036c29a80c9024a005c01480db0ef6023c0aa87ed101224f43dc84070c8a2d7a05cc0c9011e055420c841d03c62c0c19487630172203c1b3925f137e45ec4e7851516ad02e63f68155011e03241da8419042e2ddc4248b5f0b7e2d5c05c8f1a876b106476b8b6b053b1c9405142178f721e44092849f091e107c20c841d00524e2c51e877b16ae172405c9105206a04741b98bb3165d078e3f68419083a218c425886103c61dec29f85bf17b1078e0f18203883206ac06441e3819204943f6849f091e10642e481e304060fcc81a4203824a127c20c8029042e441408e8bb3053a080c57f80b91665080e1b68202853b) (q (ReplayFast.packedGroup 6 0xaec15c83df0dde01140c686690e1e1cfc41a40458942106424b82130d363fdc02243cf8fda00bc10f802f0942123c20c83cf0dde2f8a1e7c28b005e007c24b82b5076b44fc1024377802e007c66d806a867b005c165c01f23322e82157c2b715cd07360738acc83671be46034117816620f45e08c0b182229e43ae80730f5e0f5c2ee8789137903be0d686cd0ce103361c0836f15fd00be00b801f22ca00ba064c6cf21d900be064802f0166127c2478017003e2a9c001806b00ce17b407e85790aea15bc08093f3110e2a7454b8401004213ec2d58a8f1f16412c1c382db1512045c83840c9805e02cc0648497258e477408c40c9836606b401780b3051a107c20c802b002e107400f841b081e03bc051806b00ce03f42bc85750ade221c43e82b707fa03343c8878501921d640fa881f0d1d03be20c81b3035a103c0d980ef035a00bc05982c70802100c1798017003e019c07c80cc83671284247802b002e3d5c0d981d3039e1bbc0e641b3805e02cc0d9828b8c4251ca0d9cf570006045e126824b005e02cc0d98231022e32620d9c49f091e107c20c802b002e18740d985cd229a07546509251092a221a0d9c49f091e485204ac41f0832337a017c28b195e3d5c657828b012a2fdc0178c170f1e2abc250849f091e107c20e8497036606d456b8b27059e1ddc9d08a670eb20ec472d8b4d18f62932145c095005e305c015801703aa074ca0a833d0eee092c14587a702362dcc02e8408851700bc60b802b012a005c0ea833d0eee074c12582f714ce30343f382af05162dca157c87b19522f8408c84fb20250a2e0cb81011425092637c8fd6812b00bc60b84a1091e107c20c8773012a31bc117c6ef0cd1025604a802f182e007c3518ba6812b00bc60b8773083e106400b801f0cde1a8c035402f955e0a341998095045e20f40178af903ba0b141608401080649ac59391bf260d00be1178aaf06661e5c146841f083600bc15b887f21f6300c0ef91bf04922aba017caaf045e20f404a8333051a1284247841f15ae1bbc157802f03f21d6c628402f845e0b1c2008aaf091e12843778ad7055e20f404a83330f2e0a349d68781005e21f41458bb10ec23142145c01f0ad62d22017cc0d107a0ccc20f841d083621cc87d917d28e62f846018b4b09f6077c7c5802f06ee238452689c924a24cbc5d8422f812a2abc1998797051a107c20e801f08361fb408d818f01462dcc60f879107be08bc15b90fb193a333456b8c0303be0abc01788d911c222744e482cb275a1e0495c875922fa293405c87ad16960ddc1458a810bce0ed499542cb8942107c0fc875b0f390abe0d688b8845f2be40c78c1f045e1f145a583cf0596046c5b983df10722abc0ee87ed06661e1c3cb8c9d265617945408bc901c60abc4844095955e0a345fb809515f207743f14095955e2fdc3cb828d083e106c04a883d02e227144d6847f03b6077c601869521f61bd4606887f0e5a0adc3688ad688ff2fdc5578797012a20f40b889c511be0ccc1468200812b2fdc557841f0056005c20d811b031e2dcc60f82b721f61ab456b81d301290fb62cc83ec873f11fc1cf405d87be0172047c5fb011d19161a289588c8312dc45b45d9849e4e5a16fc41305bd05260a480a28b9f014433645c9896e4da22dcc4bd25c916c642791248b5f139c3454565896a4e322b0c87925dd151625c91208a4f1dc4643452388de246202dc4e700b514861ef944a81671f3405942cda986197204fc2cd013d14362cc939a880f01e479943ed8ea2253a1dcc03313b50e7e02091ac871b11cc7d6438ba98630121bdc47514fd0cc63c99156864308fc1c6431989ae1afa183c4b717450bb625a93fe8533104ca1d422f81660a3424b848f0532140c55784a115f21c3c0ee822f0d3a1a6460b87e317ed08be059811b16e6063c60f82c10942125c387801f166e0f7c20f802908361a4c18c8307045e1a341c98a4d232605e4540429981662abc08d8b73031e307c14680a3181a1bd43c884a1091e125c20d82990d9a1bbc374837b056e2be43878aa9182e0ccc17684f917261a6441742ed851a1cbc4d588dd15e10a6605982990dca50b45c942998166007c59b8c0d0fda1c8c64c41ff883e106c97540c9802e007ca1440b38fda03240598c9c8397267c56241778242069a075c169050103460da8bfa8167072c06480d1031e1fb400f82ed07be02cc429838b03fe2c7c95c8ca30aea282c0bb8a792656179c59b80ea83ff02cc0e587ed10a620ac05981cb0fda063c06482ed10a603441ef829908120d9c0ff917b19950a6605981cb0fda063c06482ed10a60e2c0688341066e0ffc5058b1f24be26fc8bd81ff06ea48345a141ff98b22f12059c7ed019202cc6688299051a028c3f680c901a2063c17683df0f2212842478017003e07fc377837b0ca907fe0e5801f0166125c89f80c918161fb40c782ed01a2128420c81ff0faa1f5c38b86cf0da61c8c5f989ff06421c3c34c840f04963e42190c52d1f7e18447e440b38192302c3f6818f05da034400f849701660adc66689af0da607fc59b892083ff005c00f8fd525823262059c0c901a21fb40c782ed07be103419b8b230ed2106c20f90fb1802046c19f8cf903be0d04507832108160d9c60581ff036227fc9c78a490166307447f88df056208020e5c0c901a2) (ReplayFast.packedGroup 6 0x46a064c02f00ba107c20d90531806303406486f71902307a064cc0d005e123c24b80c904e642b43538503172613e485342738192303402e81e5005e127c2478017003e125c01482ab05662b5c5b98881038e0cfc144822301121a9ca118503172601a409084f9150e3b9c77292208193303402e81e5005e0324159944316e5037e0e28b2681932fdc250848f0dd200bc20c909d215e42b431e821920c9017601784a1092e037c388866d031e20f402e80950192303457c8c0317ee307c14f86fb186a42b427c86a917250326250848f00ba0254374849701be1c44336802f01920a6c1398c11180e2bf423f8bfa84e7037c24b84a10e2219b402e809501920a6c24786e9031e20f401787af04e60a845fe8bef03c21bf42f28627273a2782150c02f092e128406f87110cda017404a848f0dd2032414d8273031e1bec85786cf05420a2c85342a189f243c43548b8484e72bcc5778aeb0dee0f92064c4a1091e1ba40c784970e22007c89f802f10f651cc13982a115e62b9c5778aeb0dee13ec06442a1a8e6125c00f913f005e1a745fe86fd0d3d09ce24b84a10e2230445f3867d15f9017606f818f092e1284388866d003e44fc017848f10fe01743748273054230446038afd17f60a7c23fc6f907c90a8641e8497003e44fc1508af315de2bac37b86cf203e024485742a18f5e0a845fe8beb053e1bec1f2c6cf215d0a860f086fd0bca27844c682a113f22fba150c6fd053e40040498c6484e7063c41e849709421c446068af918062fdc60f829f0dee1a3461a405d892e128406f87110cda007c89f802f00ba303457c82a11805017606f883d092e1284388866d003e44fc0178273061a0f1402e83dd0f020f9423f8c110542301a23fc66d08fe2ff453a829f0df60204800447f8f5e17944f089c10542302c9838b1e87cb2bcc57e8af515de2b7437b92bf0793158c9834273907a0cfc24b84a10e2219b41e48af315fa2bd457786f70f5e10141b38f8505562ad462081c715ba09cc92443c9892e1284388866d003e44fc1e48bfd181630443ae87af0dfa17944ef897f067e10141b387df0d9a3e141498a37159d0f2633682a1053e301c37d8f8485430a7c24784970df242b480086a70a06024c85340958d4a025206fc0df07be046c150886f1052209c1f28029093e0fac0918497003e44fc017829b0b020f2423f8ade879300a424f8123079202047fe81511fcd0f26336811b107a2a045318a7914be29d453e84f906de1be453283c9215a1a9c53945818536125c00f913f051641548538ffb2142056c3458a5885431e4406f830d083e10741ef811b10464c8c3ac40df8f2200bc250841f092e106c15080b3107a1974439887128e61a8c37a870f103e20940f486930d421a6c68a84f701be160414f8af515d61b3c37993050e551606059883d083e10740518731214a1d644d586cf0eb627043cc8bf281bf07a420f841b0d261a8427b869b28e6125c00f913f15e62fbc371808114f203c40408a7903d2107c20d86930d4213dca3980df0c8a1602371c419200e405431e82191fe1037e06f80a289ef1b8c5ec84f717151b8e27c84fb17011a8e15080b30cba21cc35186e315e613ec57346e38cda51cc24b801f227e00bc34e8bd909ee2e2c04b809308fa3ffa351d4730d46125c00f913f0d7f024478146a3805e3dea345c68b1ff609947fa468b84ce1a2a34fc69f214e024480b469f8126025c800469d892e007c89f802f053e19f45ea86f9214e1a3604990008cfb0a7c27d90a70d163fea336c41f08361b8a32ec2a1092e007c89f829b0cba00bc0598791051619f45a9847d0b4d197632e829b054202cc017818505161e4424b801f227e19b433ec4510146005c00f806924ca169a336c19701461e4424b801f227e128433e8ffb0cda1c3c853868b84d241fa33ec0a3092e007c89f84a1012619b438790010cfa01945c586f9170d19f650586f9140d19b620f8017003e106c0f486930d42442453246698d421a4a32ecadf0cba06140ce8a590bce2b9a32ec497003e44fc0cb818513de472c52c429b9a560a6c14f8b6a808b01145fe42a1892e007c89f865d16e606145408197033a284c1508be08cbb2be4606829f005e1974439947317c213ec7bd465d867e00bc206465583322f82323cb5f030a29ba16ac0b705a90fee1fd82588aa30ca499a930681e3107420d80f10aa118ae3b4875d164517b6315913e8bd7066450745e58dfa4b422eec5dd032e06645af45dd93ee067450045ab8332285a0cfc419003e4c7c98a8ba7033e2afc5648acb15b62ad4562863d0dfa13dc83b452f8a5e0a122bcd13f1cea47f223fc18514b10f5e84a863d21490f3e08d841d083603c42a886170bd50bf6297913e845f2fdc5b18bf31e5a2c5a08dc11b01662dca0c7c0b3031e307a04ac4a1091e107c20c80950ee6071c117404589f62f52017c02f043e0112124c4f917950116250848f008a1ba47ea802f05fa01141248bef056a2bcc20d841f031a125c250870f003e44fc20c8cd30422522a124c4970942106c20f802f031a0bf415a870f008a0f3c5f5824915d50f3e20d841f005e06343678c0304922be217ec0450942123c3748fd503e30bf456b81f1159d0bf617e86d30da22fda022c02f0942123c20f8419092e106c1e7883d023602cc0c78b73183e)))) (q (q (ReplayFast.packedGroup 6 0x65c5ab402f80ba00bc19b804528e602cc1ef8873081902ce022828b031d0116250805d019a0e941c8849f01c200bc02287cb091e1284377841901d2278c1a281f0808b0f7c02e80cd072212841d2848f0dde00a424f83a702420cdc017840d10e617340228a4d15ae069c175899e808b017406683a7093e123c19b83df005e103443985cd107a291c00883a5072200a409084a101661e4437780e10832005c00f8ad915122b4c51080e90eba31ec02281f08167123c25086ef093e00ac6068a45159e02cc4cf8873211a17340d340cd80ba0cdc0178405062a008406641c597ba416c57340e99a9e426a070c05d002200bc03280e1154e0aac0fc8a8907b63102070c05d0022019419b802f05460ac414b8acf15e60e949e8405d80ba0044657404580ce01cc4e288df066600bc0518011002e007c24b83410402076c18f80e9197e077c0ed833301c201145fe8bcb0dea0a2208bc1691eed03ae38c8f8480bb004401784a1091e00ac00b805d0dd207547ab825705510176075811700ba02ca08bc011155e0ac4606405d81d601740f1801100ca005c00f8067068200bc0e2840527f60f6c1ef887d0abe07e45538117181907e6158829f151907161d581c483c7004400b801f01d6019c035849f091e4fcc0808e6f143a0ac452241c58942123c377828e81d700bc7c040df8aea221a066c011174103261ec835e812b128400b8025003e125c014841b175e18cc385406580ca2a9c1568b6a80cb0ac41598a9480bb0ddc008c02f0942125c02e81e500ca02cc06680df01d606b406483db012a071c00881c503fe21c438582828023007c00886cf163e0e241ba8a4503c62d0a008c01f162e0e241ba8011167a078e1ae920e838b02cc41e81e30d9e2fcc4498b16812b017406483db067e03ac0d680df019a0194059883d005e07c404a81c506ce10120e2c1c50da6078e58f88931815071655c889315a5032607581ad01be033403280b3107a03240f88095038a1b4c5b58b1f283a302a0e2c0b3107a2ae456983811125032607580cd00ca01740f2802f0942125c0e380c903fe06f4385805d00ca02cc0f2802f037a207c03280cd01d6032405982730d9a0d5420f841d0f4605243ac41bd803e125c29740eb819a1b341aa814901d601740f2802f067e088c1ed80cd0d9a107c20c8017003e071433886a70e7a06f20e2c0cd0d9a00bc12b81f081d70194059805d03ca00bc07583470f4e088a075c0cd0d9a0194059805d03ca00bc20f8419083621fc87d80eb06061d14111867103f103ae075830900ba0194059887f07d209cc06686cd005e106412b81f10442103a075c05d03ca00bc140822281bf033402e81e5005e007c19c80eb038a088c06f8c1505f1037e03280cd01d6037c36681c503c600bc05983a500ba079419c8223083e106c3d0887f21f607e623e86aa802300ac00b801f005200443678a4483c7107c20c851681d7128420f81f103921e040fc40df867201740f2802f003e07146238c1504450336250848f05421ba437781e3019a0ce493540cd891e1284150806501660e4c374809510fe078c90680cd06aa078c0178f7500ca128424782a10dd20254315839305c60174059887f07d209cc41e81e5083e107400f920f23fa03ac1e7881f0eb21dfc06f82b305a90b8e16782d1194a03347c541e380ba019405983930942123c15086e9012a21fc1f4841f110e1bbc13982e306aa20f40f2802f083a007c90791fd079e207c0f183450c560ef4168917d113203ac3bf80df05aa0acc7c04345883e10741678b1083c7179c20e81e3068a088c1368898868b0ec43158367016620f420f841d06120c0c1a2816f0eb204143bf82d507ae065c4f943d7878e2b4216ac9f716062dbc5ad82d516ad0a0603280b304e601740f2802f002e21fc1f482810e2647f21c0cabd07022ae2066c0cd0be10e4e1718355005e08bc02e81e5005e0cfc11183db00ca02cc250848f002e007c37486ef0d361a9c034840507b6079424f801f092e00a41c983ab241e47f40908ab7104a2a1a171c48f09420b8c0e386ef05410b8e250848f0dd20a861aa802f045d09ce3c7879110fd08be98a841902d2426c04b90cc81d70794250801f092e483c8fe92ff090503260d681f1038a0324367822e81bf302c5e08a0b163e0b545d440c996d6302c7968b1e80cb303402e80eb01be0acc5b980c900ca284c13988730ca9032602e8c0d01be0acc5b983db092e128406492ff03ca123c2818b9309f239ec00b801f037903ae02e8c0d01be0acc5b983db092e128406492ff03ca00bc247841f0832106c385869305421a6c2818b930dd213e40758ecd0832005c9b2931e81d7079407540df8192303402e81e5005e1284247841f0832007c24b841b06aa037c385869305421a6c5c986e917ee13e41eb8ba720c5037e1aa802f0832028c24b84a101924bfc02e8017003e106c1f480df1726499c17140df80ba0d5401784190146125c25080c925fe1bd4606848f07ca1a9c35486e917ee305c3af8273107a11fc5b9887317c213ec85283d7179607c4831832901bd11fe0cb81851426120c54043e580ba0d5401784970942032497f8c0d04e6106405186f5083e107441e881f0eb21d6c3d18c170f3242644e289ad0e5a1b34556435580ba0a2c13942a1883e106c334427386aa) (q (ReplayFast.packedGroup 6 0x7dc1bb80ad0562004401788790146146424f841f002e107401480cd00e603bc591832501f606345078341267602042f983af0f22441409181da831b06cc78c4081815a004401788790562028c066807301de2c8c0c68c1b01022bd419280fb03ee146424f841f0056005c20e80290682447c99d8c3d072a0ebc0e78e5f03b7292406d81c3a716069a0c6c325056206340d9c8ff11be07f20c6c76f05c23c641b392b7141d02063b78325056207741ea86fb03f6236446d88f122f609c41708f1901020d9c50792b714f903ee20f841b06260f141ed8ab307ba0f7c57a869514fa07740d98081279607ea077c0ad002200bc0fb8017003e034418a802100cd034643c8bbe80e70044056802f056221e405180cd0fda0ccc423807301a21df46748cc703c60f6c5df40d190f22cac1ef92b1220a41a42e980d080e7004401788790fda211c05682b1014601cc06681f70942123c20f841b01de1de433186ad01f608cc3768561031a43ec52883851375063611982c1133d03ee43c81f701f60f7c29092b120d21c242e9876124be331c9a189bd15c60bfc8ad854281f71fb456d925f198e26fc07d81e281df21e43f688470ec2028c0668ce924be331c07789bf03c62b6c07dd17b07b60adc78c911f142d03be6748847083e10749a189bb03be0dc466a8b4f0f261efc3ac40cd90f21fb420f8419035a458407780cd0ef219c467486e708b206c45ed40ef835a107c20c8b23036a06c45f98ad3012b1de46534073815a0ac4008802f10f2028c3f6852700e606b48b080950ef2033459181b517e503360d6916110f21fb41998847019a0f7c958910520d2174c06881b514e60bd45de40d194b60bd458740cd81a2116204ac1ad083e1064674866f08b206d41728bfa80e7004405681f7056200bc43c80a30a4e1fb4039801110f2149c05187ed1eae198c6748c1b012a080466a86f71fad01ce15881f70ec23d5c3318ce90402527466a402f815a0ac400880a3019a03ec1998761031a070c6288011015a0ac420c80a3019a03ec0c680730402070c3b0841f035a45849c982b1005e2fac0da8b1a80e702b407d876100220ac420c80a3019a06340e18073138a26b420f80ef09f61ccc3668223035a51840668011015a03ec15880a3031a070c3b080ef09f607dc1998bcb0dea107c20d86ad0d2a076c83d422385621d841b140ef815a03ec3b080110562106405180cd031a070c03989c5135a237c4de8a2f066607dc20f8be70446089412a827317aa077c37b81fb01de1cb2139c41f083a106c3c9874120a61d6427b8ae70f5a319212ac4a1092e1bd438587310d3213da112c41f083a106c94986ad0eb21eb43df80dd16722b9c1e9838320a5088e05680fb0ec2004415880a3019a06340e183330ef21df45e78b13038b06d462841c3908e217c5f3418d8ec207dc436852119d21fb43bc877d0cc6217c5e78b13036a3d5c38481c481f7033405682b128e6028c0fb85190022007c5ee84fb031a21b41ef8521256233a43bc877d0cc62fcc59181b51eae418c3848b3715ea0b047f883ad010229f495b80fa831b03345ee84fb015a0ac4a3980a303ee004420f841d183621340c687930402070c0cf88eb0d69080620f841b012a1a3a0e1c0ad056251cc05180cd17ba306c426801103ee13ec0c68793083e107434c8bf3033e1d643be8663164606d47a8419f883e106c3d687bf18ca2d1c57a83d325bd063660d84a1092e1c2c60086f71f7d033605681f706ed02b6250841f092e106c066883d038602b40cf82b90e1e087c0c6419f95660cfc20640ad907a146400885210cda067c056820103c606cc28c883d033e02b43cb80110a4220f41118bdb075a102a111c2931f0902b63cb866d0022148414682bb0572028c5ed946903c606cc74980ad1f2a084412a41e396022bca0cfc66d0022148428c819f05760ae40f1946904461e3c6008c1b15ea2d1c37e82251d71088e15d82b9051a028c3368521015a088c5798af515fa2bbc54c86f7042609547ca42238cda148411181b384e606cc60842738df61bf45fe41e380be2b4c54c86a90d4a078a12acf5b04763dc2111c21f0a4e2d1c1128f70815b127c20f8017083a00a41b383a9075e4e2c06d8121034e28945228a2d148229440568a20833f067c100c3db23f9067e008840b075a0e5c1b3866d0a42067c6058c0118362bd45a38ad3015b1bdc0f080ac833f125c00f913f0cda0044290801715321aa43528d190fce24440cf41ff862e10320f1cac908462afa0e1c0cd067a2a74553885f06ee2aaa066c0cd195e00443f6887928e6107c20e833f043e070c3c9866d156610143fe814914f5070e00887ed10da125c250870b043e0cfc0e1821903c60eb46228317061a07c63f4825483c7004443c9473083e10744f193250fd229ec4cf8405158a0f740c38a548387007c24b8578831f2f3c5ee8b130ebe1542066c0110fda21e4a39886d003e125c066818f05720ed20c7c41b083e02543478aa715622a7455186f709f643aa066c0cd0fd9046e08d90a324d243a208dc72121e242aa066c01110f251cc20c801f092e169c73a80cd02d21ff4070c405163a037e19f8ba0819b426404b90ca81672f740ce8b6e805f0ccc0ef81c304010046017811b0022005c00f806b00ce0ddc06f405d96ae064451a404593f6) (ReplayFast.packedGroup 6 0x29ea056c0cd016602b43f680df005e0044a39948304da1fa4078819d01d1041e15382b3159d03a6017841916d62af427d82ab1f16091407440f1805e1fb4a4180110fd20962077c6f50dee03868298b6681bf00bc008841f002e107400f8b5f17ba1e3c5ec82b301463dd43ac87bf16720da41b58b13158a294c6248066815b034405687ec81a31e5c01780df01a102b600880cd005e17740568a53107a03840ce8b571606061c3b08329260e298c4df811322f62cbc077814b015e15448e981ad04a614f2077c02f00220d9c1db87fd23162af40d6899e81c3004401785dd14a62d7c5898185260e29bc4e4811312522ce44bd82b317b102ce066802f00221d6c3bc87710efa02cc070883d0ff21fd40a580af01de06745e78b13031e06b40db825d158903be5b18b030aa206b40db825d157902ce01780b281c3004401787ed0efa1de4066802b002e03845af83f307ea3dd41db880303ae072a070c02f01bf217c4318b6a819b00bc0668b5f032228ea068c02f108a2d7a066c02f033a032e0c98a3081831e3c3c88216816f51cc0a44081833a28ea017c02f010203041868317016e0044205887901de1fa4a39822f143e28840c98ac4805f03041ee83d9003e125c73a830d062e02dc00b8081005e004420f8419083a00a41d483ad2716037c3bd853f0202034a060c0b70102004424f841f083a00a40688397075a0484060840d06160c0c06680cb2716069c51040c181a202dc008841f083a21e43fe947313c6030453d40df8052127c0908a3514d22ccc560819b020e2b84798850b05462a5a068c0b701c1033600b80291fc9032e1d683a906160cfc45e93ad133d03260908194816f004405b8879080221b4040802f093e125c01480cb14762e7c0c581791402032453740cb832600bc0408a35016e1004008887910da127c24b80290332061c4f58a1b019315642f792f3150d02de05b87ed019a0324065884d108e2f72065ccb317b103260648017003e032a066c0b7051a028c00880c90ef633a43f68017003e2f9c608885f1836032e2b8856d00d1032605b828d01461fb40178011173e2ea4426885f176a2eb405cc77119d102de14680a3002e02040178011083e107400f8029016e0d445da8a350f220f7c29092b10172034459b80db1616070c5ce874f166618441b9857a816f205414680a30fda005c040802f0022127c20f841d0052032442380b707520e5c09080cb271603342b48577146a03640d340cd949224f40d340cb902a128424b87930f1e4bfc66a86f71d2502de06487ed005e004420c841d003e032c39b80b704c5032e040802f0022127c2df8bad146a0d0c3f3857316f616b427c864a819300bc0088419083a007c5d485bf016f1dec29f8567120502060088017003e0ebc064828d0102028c05b8561019a4cec06540b781920a3404080a3016e00441d7802f002e007c5cf85c5015a203c06680cb95da1022040c0c9016e00441d7802f107a21b443c887707fa2f645f38b9f17ba49443bd8081015a2c4c0578a01064e4c1c3b189bd137e28bc8bd91d30196257c59c40cb8f6e0dc406e82af1589032605b8011075e00bc00b801f081621e45cf80ad140205fc5378aed27f502de00883af016e032406580df0815032e2fd94730196032405b801101bf21b42d540cb80220a3405180cb019a02dc1d780df081103361d784a1093e123c20f8025092e0c5c1ec83dd23ca4fa2065c0c900220ebc01780cd01960ff41ef880f0b8a2ed2066c0b701bd032e06480b700220ebc017801f092e10244368ba1176a0ae43bd8081227e03e2064c011075e007c24b80c90ef61714040814701e20a2c06587470ea6033420193cd01f3533c10240cd802203241d785c5093e04f49f483dd016e005c00f8aed0809032e00880c90b8a0ebc24f813d27d20f7406580b724a21dec04080af028e03c441e887701f219cc36680cd080a0c2c18187e8819b0f742fd849f083e107400f8497051a028c3ac831d15f605cc89f82b909f603344d58732827b004406483af0b8a051c078877b083a02dc06585fb083e007c16887bf07b2315c3ac879506164c042028b4906c903e65678a0b163e302c1938aa506e22d0c0c187bf06c229e2078c77b0102127c3f6813d109a21241a18c0a819300bc05b819913f502de00883af005e294c0568b0b01e22ed405b92b7019103c6436933e8197004401780f101f20d045298c3d030220f44368877015a2ea427d81f903622ed2056c0cb015906c65858ae125ae2eb20c0c0f900220ebc017849f256e4cec1ec93e90b8a032207cc011174203c61d7844505763114077c317061a1fa41fd40cd938217ac9838181151d02de41e8877175a4c1c4de8a2f016e03260c38a68816f044c59992810ba617540788b9a815b1dec040c419083a171429f402f815a07dc00b801f010200440178a5300cd025607c802081030204017c0cd005e29140c98bd8810300bc056801101de020404a8b1f002200bc05b8a0b06820334a3983af015a07dc0a587eb01924fec6579340819300441d78029019230da040c0ef00220ebc014808106824adc07dc40907b230da040c0810159025620f8419107a21dc58f8c0b0ede15440d68073036a02545f740ef802e00a45c640cd802e02b40fb82ca810307dc5d04073963e06c4567402f815a))) (q (ReplayFast.packedGroup 6 0x65c5248a53141d02de012801110ea00ac6008793083e107405b8b23059e1df43ac40b7804a004443a802b18021e4c0148c0b056621ac60d883d083e107416b80b3168e0b4453d87e90eb21de45f980b7112e037c6278ad2816f00ac012801110ea1de45f9802918160acc600886b183600bc25084970e222bd433686fb0cc60b1455581b520c902ce1e6841f083625ec3db80ad924628bc9e3881b25b22bd2015c029004a0044435883d083e106c0158bfd18220f340568b1f0ec64c1c4de89bf139228bc8bd8929016602dc168830f16861a543db8382816f00440128b1f10d61e4c014883d0942107c20e849714f61fa43ac877917de087456780f7168603c444b87110cda0342059c029004a00444358c11079a20f401787ad0f7e206c5a186f512f619b403240ad80220094435802918220f343c9832f107a00bc20f841d08360b3c3be87590f5a1efc5a1879f137a272451789291036020437a9053053502061fb836d032e29145298a0a805700a4012801110d620f40568081016603240158b2b151e0f3405b8b1702e226f40c88185145e28a452d80e102261edc57f40b7802e007c65f402b8f26032405b8029065e004441e841f083210743b19307139224a44bd802b0ef2028c3f487590ce21efc0d68c51152100ae06480b3016e00bc015801703aa037416382a91e91037605b8029107a4c1c4e4892912f61d8c197801101a2225c54881c516790346015801703aa1e4c008802f083e107416280a314f607c2064c0b3016e1e4c0148025002221ac41e84a1083e107424b866d0d421a6c37a8711014629ec068832f01921d8c9838bcb137e13e48bd8b85043a2afa068c029065e20f40088897056a3dd406080c9962e2c1c3af824881830cbc3b18369179613e459840b7856600a205ac0651892041a059c025002221ac014883d011e26f451787930efa107c20e82cf0eb21efc05b87ad083606440cb81850166294c50b80dd10364b644f740b38f5a29444f58a1b01ba0cec07387bd1449017605a856b13d50116017801100ba294c022408f80520cbc047408180520094008886b107a0202056c029004a0044435883d0402020660382b3079a020458d8191032e29045298a06811f20f43cf4081865e4ee41bf836914822cfc089818514e900a6017883d002200945b5886b16ee020443a8b6f015a107c20e80b30eb21efc597808f13c227043f58a7b093e00a49838b0316762d5c05a80c9146102ce0178025002221ac5bb887516de2dac41e877b0ef21df45ab8b631606316c4de89c5131628bc4c1808f165e02cc5b3817515be225c55e81b70c8502ce41e802f004a004443a8b6f16d61df4581877916c6316c4df917b0ef62d5c040886b16ee02b43f48419040202cc3318a9528fa06d478c857513ed02ce008802510d60804017883d16d62ddc43a8b6f0efa2c0c3bc8b6318b626f4517808f165e0ca43bd8b570eb6020405687e9083a107c53d84a10832125c33686a10dea1c445a9889709f2108c55e9385179502b616782d116062cbc1948763011e0af44f0408f8f6e0f4c20f841b01ba206c0778ade810300bc012801110d62ddc5b584a1092e106c3ca879325fe2d6c5b386f71dbe3bc421f83a2804b0044056808f0fda1fac3fb8025005e02045af841f08321074a398b6b290613ec3ac8ecd01460a340b481c0811f0094040802f28e62dac047829d1dc5009604080ad005e0044250848f083e009424b88070ff61fbc3f6805f01a203045b791e519860b440518ca528e601947c58ac30d5234645b18b53066a31741e8408181020fd4051808e810302b4008841f083a1fb43fb87eb01661d6409e85c503220202059c0ad00221ffc059413d815a39dc3f6813d0022127c24b8795063a0c5c3c7879115f606745898b9f17ce2ee45ee8323260e175c4de8a6f113a044c59c816f06d20d5a09ec011015a1fac3fb87ff083e107416787590616222c09e8535263504f624f848f14a605f207bc32306d225ec170828d02d5038609e8b1e817307940de40b3a8e6028c6528cf71f1502b6014849f002202b414680a3011e1fb401780f7083a107ca418a7b01662d043df80b9024606549f48a1b030a28c205cc011015a0a34051808f0fda00bc07b841d083e520c53d80b316821efc3d6841b0172051c5b58b77165e13ec1e98c65256a4b8c56f86f501c1051e05680b3051a028c04787ed005e03dc20e8011083e520c53d8b410f7e067405c413d9656032e20f841b01ba206c56e86f50dee414c58d40b980220a34a3980a3011e1fb40178885083a107ca418a7b167200bc5af828d0146004400f84970bba06441a480e71476411c529857b06d22c4a059c0ad051a028c04787ed005e00444348ce90ef21df405980b917ba2f645898bcf18b626f44df89c9131645ec494821d12f62b1459c8897058a2b9c0ba85dd17aa191432340b9833a02ce00880ad051a028c20e808f0fda107c017948314f62d7c2ee80cb0202052a047c02f0022023c05c80b281ef00bc00894830fd103c6017801105360acc44b8b4281d32aec0898a5481bf2c8c1be8ad2819b1d8458540b7879a0f1c5a740b390aa2d7c5b7885f16d502b605980ad005e0044a3980b719d2023e04780f716bd02de0518ca51dc20fd459040ad805e004420f841d0fda02b43fe9483016e) (q (ReplayFast.packedGroup 6 0x12249b741e380624a3a0f0c12d013a01dc0d1834d111a23045aa40db89d6036a098c5a101e5032609880c883bf13b44d841d389da074a0eec25f0cea440a0edd1f704b20dea0bec17d123d075e07787070a99073e00e804d03de073a0c6c47d1a81036e2d086cb01e5034e10980d2817313bc26186c3017205c497f80db142206320e9c60f0b2e2bec26180f30383130c0e18029038107263fd861d195a07220e5c90d14224a2a0e4c90d16d21924508881f17a24a2a0c9c1931f0e0fcc7ba41c78b2e13b407941c5a53a171a0e1c8011b4107061f691f28053183c3fd93470f4e32b443e852900522432075c72701d506f608080a5027629aa0dac33705e506ce11092368363208443e419f809617b2042c0070109066e0099288832b252c4a4892f126e10a4818844283270fbc8ff418f84820b6c3ec838e825304a4592418d900e1ba20c0c17518d105f623a865f26c21dd410f84710f5215c48cb8e6d1712092c17b417584f20b0416283f904b505ce23a821f0076197c0e9936103aa092c0c440118022177a0b8c011226105ae0088d8e82ab0044596414780224fc209ec01123d9044e0088a56820f00443dd40f3802212a2016c011005900be23a865f0d920864079916326b64d8463c93390922124c0c4802f06760ecc8138537105a1f2a07bc5710d6103ce23a8ba681e3409c5c840ef88fa51d2074c21100725034a679359003a16ec5c44057849e087c9ac8057058203f413a40e79262253464940e3809650ba04ac211049a00e432c8dd905d2025487e40e18422000c126865925220b04043911481bf08ec87340dda6d6544a06dc011098644c42528253253d034e96a842513e9034691480c2819b14742da400b8b1a002c00390f6819722c404740c98d8216341a6810f05bd02e636184ef04f64bfc33f80b8818b08ec60740c196ba151c2f740bf8b2e184a05cc0110d8613bc03d84c30a76479a05bc78306720be205ac1e90d3641b2059cb6126ea3fb429190510ab249ea056d297073a51c2047c0c5000202fa040c54116c101ce19c81c9273d019e00881ed03e600b2032c0110f86489441b405f809e07d202ec05109ce119c22440458bd21f0a017c399031100ae06d856f01a500a64108898802f0c0c1868016804b0c2c0ff401fa4e24514176401781460a3420640118052017c012802f002e007c5b180110ad22d5c21188c8802300bc015801f16060b2400b8b63008a00a402f87ed004a0044250849714962dbc3dc91050f0e0ca402e8a6316ae108c5a9855b16b6038c8e485d324be474441b89bd078a0fa463e9039120a2b7c35081dd1529007e00b804500521fb4012801110c20acc051801f220a33a43b88154803f00a43f6884f00be00940178a4b0ad203ca00bc04500521fb4012802f0022005c00f877900ca028c6748a4b0aee2b0c033406580221de4017841f0832019415982ab157a071c6534045805e2dac008802500521fb40228c0b10963044882818514f101760148025002212842478419083a1dec2df853f265a20345ca893c808b00a402f80250ad2080c00880250aee282c014856917521dc43c7802b163e00bc20f8419083a2b0c0328aa7014606343ac81ad00e61b9c7fb402b80521fb4012802f00220b3c3be8ce900562dac608884b181615dc0cb8a0a805700443be82cf19d200a43f68025005e005c00f86d5149500a60088025005602cc3be80b5059e00a4056832f092e128443586750e1620f420f841d016e0f340478191032e017402287610f3626f451780810dee206c3d68e930eb1020604080c8811f249c4e0808e816b02cc0148011005e02d205bc0b300520094008886b0322065c5288a53142d023e04780ac816702b40148025002221ac41e80b318222cac1599307139224a44bd8b4f016e0f2c54281130322294205bd307139224a44bd8b4f065e4ee41bf818514a2044c54240b380220094059802f00ca0a3424b84a110d600ac33a870b01720a6a059c0ad107a02cc05b83c90052004406080c9968606440c28a45022629e2060c0ad00520f341978011004a125c250886b005619d4385883d0dee206c98393b90e7226f41bf80a3131619ec0ef81e1032e061406089eb143a286c5128e9309050306014837d015a20f4012801101d20324060857513e50326089889714b102de014801115fe06440c28a290226296a059c029079a02b4012883d0f6e02dc58f80b3019502de1978369277102ce19789e113ca2704494897b032e27c43cd856b019902b60158029004a00444358875107a302c60d82b30dee0f340568b2301662d1c3db93b512f502ce0148025002221d4056886b18360f340158c0b0dee0acc24b84a10cea1c2c41e841f083a0b443df80b70742225c57a81e101661d643bc8bf3186a05d44c888f7012609c205bc7bf05a22c8c19183cd107a1284247841f0832107406f8ad307ee249c49188fd145e087440d8bf30e6a1de41708759035a3b1476485d90ce102b6012801110d621d460d802b18161bdc01482b3107a107c20e82cf0efa02b45a387bf073a1d64059c31706bd02b61e687b71036279449480c9065a283c5298191149100ae0148025002221ac43a883d083e106c0158c0b1836300415983cd040202dc3d687bf033e2d1c27c80b3171e2c8c3508aab065602b4064c3f706da) (ReplayFast.packedGroup 6 0x3efc26b88170c0a05bc15bc233049a3c0c7dd8f511ece055c0d186c101be09a488388e911ca010c024897313423ea42f1870508d2150433a844c82df015c0b38f8b1f7e205c1f984c30c0a20f41a98e0902de3c0a115ce7f1e7204441158f1e82cf181415888170562135c9f284a7049e201c927828d014639fc7dd811102ce3c7c1158f3882df055c0b78d20853f09c441e8623053e015c15888170c0a0adc15882ad8e3e3dea14fc29f04e2015c10e82ad0562000c3028f6709ae104403c86c11f6e3c0c2c3815718950ac602b8fbe855b205c7df429f9f3609c604b82b9053e0b24138883d00ae3e1440b82cd018e0ab420581931c224f04995945a855b3e1440b82cd0996180441e8f81178e11f41588f171ef208ac2298f311c3e04fc8e0932b280509c6001829f0572130c300883d00ae41cc40b82cb05760934156883923824cdc29691d1060a1ba49cf857b07e609c2156c81701264d7477b8f0907e64d64a678e1101fa00841568ef2859b180441e82b68577205c2618601107a015c1a98db71c7e4d741f982bb1c2205e40bf8cdd185a170c07e80211c9a0e1c6ef42cb8996329412793e50d8e1b140498e5302222f4477981f104563bd2164cf77000632ea15ed32b1a190aee696816f1c210ae6300883d00ae188c14f82bb00060ae47c242bb8c0220f483982b9902e0ade71f82af10720fac0c28d1a853f015c38e829f056b000c7c2429f8e3a41ca0b3c4c3100e059c09f850d02a904f635786b50d021e9409e87590fde0a7a144d1d1060a0a2493586e88553099415442b380f21c7c26b86c104ca513481d42b188ce2eea154c6c105524932157ce3f0a5a380a156c2db1bbd0aa69bb870285470a8c15490a2855736cc4258d8685531c7c87542a78a92111a152cdfb1c3a212c70f421d962a08747cd42a38e521c74856416b82d6453c03e80f2854320e441983050e7e1eaa14fc48d23dd033625980cc83d316840f441e380f2078a056c13f015904465f88110848b166c122429d898641220e1c4c303850a6e31085b8852f14d4a354141806623ca088c14102210a4e23282cc851f01d4152428b89b6347a045c08b21ba1364806428987e209c2141c1571fd10a0630190a884ff00e42028b1d277509c66f08dd306ea383a076c0ed005909be511826f1c822184703426f90b621644298e0484530fac032420b8f2a270a0dfc1bf018f025c06341f787d60f9c38841ed9c2609bc70685b110a638520f0c13501f505ae3e4835e80b3494c02c920504161ea46eb405780ae4b2c0b58fba80af05ac02b8fa882d705ac0f0809725962d120f0c16b00ae072604b80031ef106fe0f08f0281f712cc07d41b3806e09c20b5c16b259608120b7c9d52749034609b803505b643d428e80d082d7015c7d4811381263c0207dd0bb12d2033205cc24104763d7a04cc0d5037e07dc0cd408b8996133c80740578116015c7dd408b8116025c02b8f808117000c0454095807611cc2958af68117081402bc0570cb208641699293011609349f59291058209e404a408b80ae06cc9fa816a80af022ca6780990366022c00191f71dfe114c729828d014602e407d80570006468c11881351dee07242bd40fb8006394c36193e501f502e600191a31ca63bdc14680a31dea049c23e935900ae4e242bd814329c10266045800303663c0a045c09900fa47dc36180b909de233c045804b25fe022473a815d02de044c0f680971eee3df478b8f7f08a62fb20f6c09900fa02e404586c309de4bfc0258e75011205740f68113809600dc08941ed813202e40b784ef009639d404486c325fe022c73d82311e3e08a4228923303d905be261859d02e102e60d9816a813347dc0d980b902d613bc0258089029a2f1c04c80971e623ddc7be8f1708a615fa04cc9e31ef647dc7cd8f39034e0514277804b0112053473a808b02de026423e8e7b244208842fb827d868201ba0b7c2311e3e3ee42ff927882d73bec04b8f02817309f403d84ef0172012c188830d011205ac0b7427d83663bec04b8e7b01723c0a0d9c1b30cb20864169929304f609349f5929105820f6c04a427b812607820d9c0930366078414680a31cfe015a0d9c07f03c206cc8fb8f9b299e3e2c7db81371ea2468c0e4c14b05b6147410f847d26b203d49c484f5191a18dc2b886b483670784a67807f03c20a340518e7f036603ee2ce821f08fa07249ac912f020603f413a82c50b5a4e9407d41b383663e2a0f0c0911ef506ce0d98f38831f04e41f887d9163225b40c741b380ee104c7a88f1f1ece3c0c018809d069a068c11d81e08227044c0d942738c6e4712114d1f70d8613bc97f8f9b23aa24d44998891226e1474259804b1ef639ec7a8813523523ee42d181631e6e3d9c13f825f04fa08d40d182290696504c091822100262e42138c07d014a00b2131d1f9230909563638bd0849311f43d3861d0b05019e0338694848b1fac90a41f1898645e20ebc1d703e1034e0a080d2845f094437842258a3215f2111c2691ed1087625684af1f3904c63638130842f04ac2c68306817f3c1c78280bf1e1d080e260858e84033df45cc8f7683ff3c145cc8efe83f7000c78641f99f922e647d2412d813a04b406141f58c2e43ca0f9c3fd28d907c610f89b91a8107b60ae93fc83d312442cf865b26b5078602481e1111e))))) (q (q (q (ReplayFast.packedGroup 6 0x8c49ae87dd24c218240898453191e468ca678c9e81a7132417040bf8e7a1d243389292804301c405f802109d6165c3078afb042200e46528093258e063413c950d136d02fe0109261023a000c2d48b790006174c04981130992114c594892d126224dc4a680bf018f12c418440bf8ca202fc2a08ef90882077489a4021804201c605a84f3018e025c08b4021821e0084038800305de4984001817d0e32092c10884b109e6044c2298c9f1286194430684fd129624bc06991a3006610a423e863718f101c6087800309e60ac403894cf234501c6930800302fa00cc38c86b909e62de4089863d08a601c411e8cc4823b000c0be4021a4c20a240878021263a0ac2010c7190d72000c0be82b10226084401c8003194a13cc229935d0126468c7298033023a01c431b82d10c1e5034904847d1a8251e4026933902060594328802111161f5c68842d18286183ca06920913a24ce2042c0f501090a26158821f00064d740be8b790c7a091c08782dd24da1144229899700de22c446980f5010a4df478e417d997602d604b809309e605f465280b500763bec239828884e30e6c091417d84e20ac4108817c8563000c64f427188e613cc1438003016a015c64f821f2986060205acb99016907a67cb8f73018a3caa0e4c2d113d1031606280de82e704c404a40b583d202d40b9800304e102d60b980b523ee2d6205ac2b102e6000c0e480970c123e0c38c80b51689072615881c902e50c5618a8f7e816b13cc0018555009600ec23a806b00d2067c246935b086a15ac05a85591c6a386421f8e38862b233c79840c595d203120b9c17303d313cc118417382e6024c8fb8f0882e7031c08782b103d2024c2798c991e0e3c0410284130e32024c2578475043e448c0378ef902e648b477b8993047a23bc36c863728f23c3a0f4c2b109e63264662809309e608147808e53194a00ec23a821f1706448c0f4912f00de013c02681731dee08f40d183151e1e1e9c1c543158826394c36c8993227648f49208ef526da0d2c3a5431387fe5312158c45d007646241888f65251a0ac2188c05108ba4502005c23700150c2e3ff84010f4e187415e91c286131834a4243058c7a031217fd245204500d601a925c85f34c4c4b190f484ab1fec466861d0dde4f9c65685c70c5a095210ac531097e10dc45589d682df18740b7416b86be1f1c0b5411f8ad63242065c0cb11cd047611f8ef88153047c08e8359015208520c1c09d0066163409580fb2176457c0c1915485ef040497e42cf859e531a17ac7dd096618f493882f5126a1224a0542f589664b9c93842f38b463ec2176c219206d0aa640b82a885d31fc437742e588a6181a171c4cf09963c1a170c4cf1e010b5625884c908a6283459442d3896a4d5485d42cb8a2a1deca4640ed88924de40764283806a0b2a10ac215206d002e360826500164b320dac20309e10526454930a81d705240758f8282d324b493840eb829206d416986031cd6028c06381691eee48d47bc803b018e012c2399183033e4d9403580f5091a03ac84f843520a215ac61382831c7210fc71a42d382923dea168d28d20050b3e92191cb25f90b363d3847d0432193435a42cb8c7a4464938401f8d72007a164c63703c10af644383df10f9052604b81491f360aee0b481be857342448288a768293025c0a442b780a2144c28885cf00590ac624689e8855f41c416d904a855b12dc7db414982923eea151d09f053f12340cf4023a0da02d4011419f93c6067a144c9e326c902de01d89e90872123434b8a7680db1b8405b806c829300ec23a86bf0292278c025819f00d201ac24680fd26b610dc21a936d0d4a15ac6b38fc110462212141c5530ab230a205dd17325f214fa042c085017506d60da8fb884df20443398667087508ae01291f7038a3eea101c4c120064a349524095812a193c10141c5804a47dc1378601038a205c02b822a838b071402b8271812e3e12137c1c5004a015c8fb82a2838b1804012883d00ae09bc0e2828304e238fc40b810e84e3015c138428393fa188a138c71d021d09be300805704de09c440b822b8456009441e8b990c4509c602b810e84df015c38e8fd6845720f471f852d23a20a8413741c5a66e474432b410f812607ea012c0251f72043c01281b5812e3dfa0b7c4c3100e093c9f293e70389043e0128fb9004a043a0b3c0931e0d043e04980031e0d0096087829f098609c441e80570562205c26b816f004a3e2c205819302ce3dec41e871f1c2220e48e093370511059e261883d00ae0d4c0da4025845623540f8883d0ad22d9440384c300ae0d4c0b3802503d905be138829f021e0ac440b8605107a015c0b782830816064c7bd8f390e3e054415782bd1c210a0e26b8817045709447bd8f671ea21c7c154416f8562205c261883d00ae0d4c0b7840b032606d61568e1082df135c40b86050455059e261880703e204fc91f86eb0a1a1dfc8f9410f800609c414f805702ce3e2c7df84d7102e181415b816f021e20f402b81671f163efc40b83f31e063eec0ab84c300ae0d4c7c591df234e3d4478f82db036a2754a8393a51ba906d668981b51a09043e02b81671f163efc40b883d0c960a0c0b682b904663c0c79c8f670b260d343e886c1021e25e215cc4c306a633ec62185c30dde34c4a1a83791a0d05be02b81671f16) (ReplayFast.packedGroup 6 0x17e02f80bf038a043c0668231027218f410090bb126644dc64a851d026a43d492d811d2982199205fc05f041601d40e2810f01a6369c11884c502fa135435d80bf023a32540be86bb0a3a024c1088039051a028c20880750d9211f40eb8665026a1f5430580e524b64a540dd80db12ce16140ca8931217618dc35a80c10f4a15a42ae82b10eb102fe63f80d280bf043c64a80c7051a028c10f847d017e448c9ac810301fa09d402f81752465017e343805e818f031c64a40c189d611f435786b50d0e1ea43d280f104f220c40608710818f11f4049817d042200e414680a3031a50348978279018e0b1410083dd07b204cc61b905d27520652105c31706461bd41058fa324c23e7c26c815724c23e7c5b0854108c62f7c9a882e903563e9c10392550b91082e965931104163c9c9308fcf08c62f7c2838fc70bf6060a193c0911e2d082e965820b19350c960488f4884174b2ca4584e700a2082c2078b6108c60a3488680a3290e141c24984bb24c2153c9a8855f00de456410d89dd04ea07dc3888a43024605140d38c3a8273033409c823086474b2c64a43178c5e0c5a18ec0911f050c5e9658c9a862b01f42ce80f2862702447c2430b826a3f22184c23902f9031e12580c6839f0b040e782c685eb138423085fc85df11ec63a410794ba496a020c10700810ba67e489251f390b967d189251fb503fe172804f8422138423d8ba722c64a84027804d01fe124ca6942e588f6087ca488175241502060408f7885c704ac0ca42e18b5200840e242dd896e446a16ac24f05d10a062d183c1274d098691d821100720a020ddc12b029e06ec13042d191d2230ca18428188f64b041409162859f30bc64542c988f6458a137c13b059d0106020826e8457174c11542b18b4a4d2a0b8c2b102e10af68878056839f003c0e741418a3a0502147c4b7051d0aee52e86b6856b16f424085b6856312f402b42af82ae053c79e42ad81223dda12ac23b04a90a2e0a6814f0515032e09982db0196037a145cb050329007e38d801e851311b410f8b8300de0a06283804f0aee0e2a133c26704d23d7a12ac1a30515091e38f903a80430084156420580420aba097c021025d08060108f8a83f7008473c41f580423efa0eec0211cf907160108fbc832b008479c417d80423d9a0b3c02108ad05560108454823b00847dc41178042412a087c0211e3d039e01090e481a700847d440cd80423d4205ac0211f35025e0108f7a8127008473f408780423c0a014c4e50b2e03ca010c097004200a42798057056a059c014c09709e600a408b847d194a021c049800309d205f401480870126000c7be92611efe161c05a8f77082213cc140821d18aa3c5c0668963245a3d7a049d261022e11f40498021016a13cc77f8efb1e0a3c1c10f86090b0e07148488f0f1de60b24a3c40878052045c05a80870096000c7bb8f7d1ef218242298c151e2e2fb49318314810f13cc05a8029043a045c04980211dfe3bec7828f01010e114c77b94cf26b23bcc07a813505ca2fb428e8f0f1e0e0ee40fa82db1df900a604b802901a6000c073811d1ef1039e01480d300063dfc025810f095a104408b847d099a00842298c15281a3c5c7a480331ebe1b04a048f3102aa23540f8861d0a323e1c213871d01cd05561298f7501ba2fe2069c0210986045c0498ca509e6015c05a8e531df6087c0128f0f297e09240e5830b0ff6187412a91e3028614a4069807d09e20552014c10f022e008465284f300ae4984014860f032a01ec0e94195822e11f40498f011e1e114c38e860d1c3105f601b819e82cf024c279802100ae3c3208ec46709e6000c01080571775045e04b8b45193d043e2d4817d00060802043c2190042196412691bd216606a401086591712021c01c84f300ae11f490140e98c6e078479440d388ce32b4652821f0f4e03bc44382bd0d1248cc635407189860952010c02109e601c46bb8c38810b4524348888480871874483402189e601c46bb81bf09e601c46bb80d300420a3410f80a302ce02140498e530086092ca0680c786260b1a021c0931ca600e4301828d0146087c17184b108fa03a40fd92cb1e02114ca06931d031a010c779827900660b140ca83fd018e3c3a074c0e90e863c02074c6f51dfa087c2588453021e5034074894b1292010c1198995126e110c93686dd0cea18dca138f0e810b059c30180d3043e13cc0388d77004202140498ef7022e07ec9658f0108a60b543918f0f08020b1412f811c822f18f4301821f05c6104425886b90e320b5408b8f0108a201448b78ef328123bd40ee81831e09021627980711aee034c0498ef71dfa18f4123820503f64b2c7808b29126a24cca67935911ae22cc0424205848e49b44cb94cf26b222c44698085810a3bca0b3c02109e601c46bb816683bb04fc10f9359225e03f48dc9296823b44d477c4071823a01c20c1c58703c104e6123851d02720bd2069c0d309e635dc64f411789625082069c097016a034c84c402189e6008415d8097016a3dda089c51d0305034e00180b501264022010c003004213cc08e81170462498430480930226114c0698ef7040a533c4a191a30ca21f5464740d388a6000c2798205043e000c8998931129a043c96580d3018e194420082c528a6204a087c0030962043c177947e822f0474001802109e6)) (q (ReplayFast.packedGroup 6 0x2d487a810f02024bf40be9117019906e6006811d01821ae403a84b7138e258c0ec820102ae17fc0ca8587004200ec23981bd021e04d42da8519147210d42468f65036f06ec0694051823a055c26d80210822104c00280b501a6020c01d847300a21bf4034806b17a6414418841af81821ae425b800d023a17fc0ab8587012609b426d80750bc228144b88097053224fc069841114da2f940288467016a0fac01d92da80b3003408e85ff02ae161c06084db0b5201d43328623102e02dc4b8897512ca26544d3897d0122025c0d781c505c2046435c87170faa016432086b7043e24fc433826b0ed641ec54d41af801a0474115866480b31ae402c412d84d205f207cc263025902c630b80b0811703d404540c1804207d205fc63d217502c63d381f2815f246c116408fa4e2238c88b400d801a02d404781c5013747dc64a408f80fe06fc93080d30826003405a80f9015e00840fa84db012609b42d484b70d7203040ca85a3011e026c2398c69225e048c05f878c8137087c64a408f82ca057c4ee8c68801b02c4450827b001a033407c80330a3a12cc09a9261192a023c45988b11266259c2168637035d023e23e8211007200cc28e81350042023c4968933221644dc0a0819500fa06bc32c864d038a496c33280ef00ce026c89e819a835f11f4108802128f2199492d80e10389023e0698049026a00840fa84db02fa09a4041817f011d02c600680cd01f200cc28e84b3026a22bc497842708a249849fc808f01ea458a047c2190072147401984b3084e114488e808a801b498407c851d006612cc0eb88a1125e10b464a8637084e114493881c5115e259447288d1026a01d40698049011e03d400680c3000e02c4a7c81b8816300840fa82330162025c926817c8163087c37594bf0f9a199430582b4801b00cc20880b1035e0032047c02103ea023c0db90e702f9075e0c0827b01f200840fa8049192a4d6423e821f01ea44bc28e84b30822136c0be82690d82032c04180c1040205340ca85a3072903e607c810e837703c40be4197a99e04620c0d26101a505d68ea8933116624b488580330a3a22ec9314169849a033406f817c82cf136c17f8082829311dc280413b8b46531c14040ffa28e123429c82b9147103c6134814905bd036e30d802881b312f430d94fc816f161c8894029900e0a5a00cc985003200a2052c5890b162512045c51d21762a0c04740858c0a0a42039d21b16c2157c9ac405f843e4d6416082c701fa040c2bb83db06620bba02ec24b0929016e23c821f26b253945b840598e2e40ea026c6b90db61b7c0b3893b0e2e1ec44e540298a9626143188028808f08ec066403f832a0334069817d0b1a104c2698406807b1964176402f8d7649bc9534021804200f42a2802e8047090c011402f84f600f4010854500ae00f41438093005e3252011c99d24b5008601e8925009a011c08e8231007e0b8c02b81c50042136403f81bf299e19ac011403f814a00f429c803f020211cc51c81bd01b201cc037404d809a01742a7854109ce00f453b826d259616bc028803b08b6016c501804700ae01fc087811d038a08c409a84d902ae161c010820712e2259418391a90cca14640df862f2576113c05b8084809b09ec0878047046204d402b81c5004209b4049811d007a0134017802382fa17fc2c3815701a6104c02b81c5007a11cc01d926f0ba2258c450897123524c2c2f0851904be205451c80230e1900be017821f0301011e5cc803c801f139c22f8a03008e1a148a580590036003c153827920722b545ae91bb05ea1e942af86ab0f020362026c07f09aa022a01ec1d7007a0134156403d809a017c1068e7101fe3e82015c0a5007a04ec17592fd276e09bc015856b2699013602680db04f652a464d40db81b601349a98c9481b7533c02f40d5882212cc870404d83ae083406d804d01a90266121863d006e1f5439291690b661d34a1289970a320494469809881ab0c740ac80d5055e039404884b500be040423c84111e623d7c09585ff09b201d435d817524fe06ec31085410449035618e815900be035425a841101ca03c42c384d9012249bc9938f7481ab12d40528101006e4bf409d80d50a32065c0b48f7f1eaa0a0c7b5416981e2161c26c84b50822024493781691e91065e25a8f7d1ea60a0c7b4404d841a0a3405184e100be11e408080ff221a4d44a43806f1206124c104821b0422013497f831f04ea4c4420781f7147e1c441618d0b1486096c3f082af032e308206dc0db041b017c07cc07f01f206fa105c51d125a258c85d82730569017e02f81d7a5d2015a0d5c15f093905d625b86bb0122161c3128f870213258c183405f80be02d437a82e50416017c05a84e10a0a3e647ce85650356104c26a847926a64d447cf8fa70b0e17244b1926f1ec502fe1ac814a80bf082c02f80bf064e02fc18e80bf193611e405f80db2952141c9a885fb01ca042409cc1350a3a42ec0f089330b0e44dc92d8fd2821311e428386370c7a02447a482c904325392078c0911ebd03960488f7c817f138405f8479221a141c24980e51e4902fe06d84e108f24d4c8868507092603947ea8faf00ea3f147b680bf1f99039614680a3043e4d6408180fd0aee0834a6940db89c2141202fc05f04f5031e04e81270211030603a858d029e164205fc6bb18fd) (q (ReplayFast.packedGroup 6 0x93c7b482551f190166a6f8028803300a4006801909be02442828f7c8033016400c8021005200340488f7d1efe186c0ab80710816064c7c38605102e34249948e0880e3406c014405980420c4a00cc0210626136c0108029001a02447be80db01b23c5c79880191ef201647bf94dd1f01016604e812704ce26d200cc61b097a10f422f89e701ba00640428f7e805301440e2802904f5011e0248180805305f40388195029e01640698049082600840fa84db001a08c40d681a30d8209a4883930b008e22841008095023a183c014810f013a078a04ac02103ea136c049826d001a08c4127816f0cca0214088810e80e3016400682310986024c136802100fe01c440388d5027e07c4307850d0a6613c48f9831480e301640698049004207d426d800d0462130c100817d03461b0413480df047623a4883891d0516055c087811d02f205fc0c282db071e45ac0654059801a08c402c820100e201f4530817d012600840fa826d001a08c4233866b021e031464a8637043e04f2038c05904020654930802103ea09b40068231023a0254332807102fa0b440b44095823a00840fa84db010a03fa02cc00d0462024c136816f0cca01640ca80ff004207d426d80850117498408e4059812609b4006823102de199446a81f10c1e14c4012405180a201640e2827b001a08c4049802104da09340388665192a410426191a50382009202cc051001a0164040cfc70c362dc47ea405980b2537c00680e480b30034a6f8e83049a08440e794b480a3033400694df1ea5008e15d925a803b16843e080f2801b003480d801d00a20084006807500b202040118fa51f463e9c7cf84db096e182c40b858702ae17844b889750532269c7cc8a0500e63dda011c08100b200340288021142a02cc144831d001a148c28c8fed0c6e008487c802301160c4a011cfd31e463d547bf81350045022e26d800d097211e40ab88f501d2258405b408180b20074006805100423f547eb8fa11f9a43e4059858701e1016600e800d00b215147d04059a952003200ec021003a0c4c02c801d0102022c0ac810126fa0864006861500a2008403f8257050a099c4cf8d6b0332308a045c01d0102056400e8051063a0074193800d00b2007404590bb126a293c35b94ab11e9022e00e863d064a003402c94ab0c7218f431d86b90c2a024402c8219026a147426d801d09661044028802100ea01fc7348e651f0e033c305848b014a0a1413388df03fa350a02ccc9b003b02040288021001a016400e8fd680b3406c02d94cf0c6e2dc49a985fb1f9e04e4791401d89b60a34051800d20360204208847900a216a403a8fd51d163f647e686b90e2e1f5426f861500b2126479f81ab012a3c94737851d05a6496c988896700722f3410888b112620074045806e812b0bc40b2813a810312cc20880510042003403a84d90b0e17fc0ab8081203602540828fd51fb21ae48f580b6820b406c2ff85870ba610842d4805b299e18dc13081e122a63fdc7938f2b10661c5c3ea8a2681030084040831281e312dc2d480751f5e39bc7ec9219021103a64b189930d6e10cc3204059896e1634923821680a30084028805902b2003423c94db0019038623b92af0cb246f206ecf8705363de2060c71f280d016602c8051018202447bb91f71f0103060288081812212cc208858709b6003403a8f5f0d82055c078808124fd0166189805180a2008402c8fa5001a12f480d94b31fbe3f443028587012b3f5c02d94cf01d1016602880211d263a4400684bd0b5243e42358ebf1e523d6c1859151051202547f685230a0e3ecc36382d526e2154c7ca80dd02960b6c1674051801a2b1c0608fcd01820164028800d0dea016c07094cf16e2017c31b8f551e46093c0628f8e8183055c006901b001a014413486c100b203042c384bd1d323a547da847926be03c424d84b31f4e0e7c87c80951fda3d7416a863703d1030626d800d102e02dc4ba8979134e22a4382930b0cea3ebc17793590aee2dc202cd1510019014626d800d097a2b1c7b585ff02ae11e480d935f1ee6126c05b89611eda533c8fb8f151ec604d4105400d8b520304006811d00a2041402c80d302aa043c097809d025a26d20aac5a902aa0b8482f821c82ab014402c80d3001a04740ad85870376030202cc0c1001a0474028815b0cd6043c26d8059038a1ae417081050b5204bc8d78005230a230c452812d010501660be805901ff19ac087405981821b04006811d00a2056c26d802100ea461446380d5040602d2028c00d012609b401085a900fe065402881c500b208740da838c80b3003408e80c10122025c02881c500b217fc0ab8587004206dc3358203021e02d40f08637034a3252028c00d023a17fc0ab85870182136c03a84b70d72055407f89a1134626a449f8973115201442f04155801a047406086b900ea12dc0aa89c712c607641008091012e06bc05a90f5032e043a0d7c00d023a03042ff8157032a161c01d8473037a043c09a85b50a3210d424692bb036d05560108411082602d4069803b0392123495d40ff801a047406081af103212dc2ff81fb03ba00840dc84110826105c20a8051016a034c450847301fe25945bf810f02aa04d449c8a9f0fb626ca0dcc00d023a161c060828f001a047406086b900ea12dc4e3896303b208040ca88ed0372) (ReplayFast.packedGroup 6 0xb8c2c68021023a498406984d305be242c45a88c712c6050464a931d021d008601c802f016a1b0403c84d705f2035408788c705d6040494c810a801707d4006821d0042013408e84d700160652026c237001a087493080d301920652010c367001a0054001821d0096013408e84ed02c6077c2d182f307c22204906816b23fa07ac4a885f9004206cc2ad814b0336220a026c237016a012626b858704ca1b0400a804b08220be487b81a10366043a023c8cf0029010e04b8309038900be00a85550076000c239829f086900a609a810e80431244246921f0be9006e0ca8127021d006604b83f50cc900560028086801b039c0068f7d000a000c782400d846213fc0068fc515ca3f1a006c2311f8a00147828e83246205ec7a98f6928023e72002c091000a012404b80151efe05247c0400580e2533c0288071002a04740518005001a19940588213012611f482b400d80e20014109805100be02d408780330032018c02c80d30826005408e804703f6077402686b909b6003403a87170042264c496801b1142229c45188bf127e269c23e803902fa09a438087030cea19dc3da80290c6e18ec358809f111a0684859805d03a900a600c871700661ae400a800d00ea1b5c36d842d0fa6146c04f873b111a250411380c6803701c4002821300a2012400a811d0b2e183c051804d02fa005408e80470126136c1348083029a053c0c2940d0072065400d818d02460f641f08028804300640268717004201c4002821300a2043c02f8063016a01640698049002a04743078047012607ec0ee84db00ea227c4b79219005e18dc31d817d04d2020c0218185030e146c9ac940d1b9237f407e81ef267100be00c805100b2034c02f8063009a01d490c896f113e1c5c08780b5002a047402381fb03ba00bc03e851f0a1e04b4021c0190d72136c00a800d0e021c0c04186770f6a053ca1b402f803201d490c896f113e043c0198015023a011c0ee82010fae1b5c4cb899912622474216850f02fa0fcc00c87d702661c5c35c84db002a0034134823f02520c843808083015e528c2ca867902a60b644874021800a014402f80b5021e00cc00c806300e20164069804d0a320084100802f085a24d452780430cca1f5c36b404380e2084c0288049002a0474307809301461e9ca5f864d17a21fac0d8402f8426043c01980190c6e18e431d802f297e1992017c201021e005408e804703ba05f41f980190fae1c5c09984130d72136c00a800d04d208fc36e802f015e264c4cb834f113e22c404f84c70105008628c8071000a084c028805f016a043c019805901a6104c00a811d008e028c02480750496010c332807d0c6e074416b807f0042065404e80c3115a539c8594021a06e165c3078021027e0484056820f0f8a12342f7855718ed01fe12581d1042640dc1738015023a165c3078093024a049c0ca94a7024202b41f1815f06b6124c18f8bd10d0618d203ec051009201c40218665000a092c109805f016a043c019801900c60164069841303ba013403a842d126a24b4527889f24321b5c3e787d300fe01f40be826902f24c2a03fc0190d7200540068007013e19dc314407d926622cc4968015023a011c03a88890186068416b8b0c800b014402f80b50032013406680050a32023c0be400580a20334028804d021e006402f80b50c7a001410080c502f900160288049002a0474307804d09b601f42e5813f032a053c002407d80a2017c05a804d00321f348ca817c80bf01c40288015023a024c051804900322dd429884bf00be24ac4e68215021e2fd406686370fe61fac10085db0cc901c6028811880bf012425f8531002a047404980a3009a006438b8665192a091410a405980a200540454051802a01447e694af009101466d28048809b012401080151fa236940fa4049801a08c400a8fc329523f1200ac091002a00340248f7d299e3f12024d4df002a136400c8021001a01d40fa82310d72469c5cc8195016a018c2c98411127e25c43e886650492325200ac019004200540fa86b9001a08c402884d9009206545cc80b500c61044a044049802a055c00c802103ea01643328717102e01340698049025a059a002c00502f9016600a817d0122025c26c805102ae0014066802100fa013464a821300720b3423e80ef225e019a026c01502fa024404b805109b2055c002862f0199001600c802103ea09a435c800d046201d493a823d0346239c89d88ed220e234c4c9800500922e6405a80630c7a023c89a8305128e147c02640158032008400680151f921ae426c901b1f96055c3028717102e01647d5937516c219d42a089a480b30054006801900423f2480d8fcb102e1c5c0ab80490446059a00ad01b00a2186c25d84d90ba60084006807f17322dc403881f91f4e205c0ab80850c0a3cd402f805913aa4ca47c493a5002901c630d8b71097600847eb8fd900321ae425a841109b250240ab85d3004201fc40b86051e7e016402f89d5274a4ca470483f31f21017e30285d303ce14b48e882a11a12344442b8d1c80b3181440b81570ba6008403f813f28e247440f38cc90316064461581cd1c110146087800d1e42186c5b88f24805333f40c38dc2803300a400680810042003402c8fc90052006425e8051158e46cc7e18fab02ae012423c850700e2017c7e24071801a)))) (q (q (ReplayFast.packedGroup 6 0x1c2003c4d7002a007c74b86b90e3614744c9808712de187c37f881700f900060008047023a001c05a809b00160334010811d000e02d429c8035173200340148473007609b400a8003012e07d428c81c505c2090c8d4896b149e0b7431b82a2800f00d40fa84d70016033400a8003012e00040038201082235dc004800d162a161c203817c8013167409f829d009a05f2000c00b006a005400180210002003429a800903ea025c0668195021e0474519817d118a22449264009806a00040068015173202d46bb84c3004201ec276860f0032165c09886c515f609b45e84001801600d400a800303ea024c04b826d00020474930803f002a13b42d4807b095608740b982e08003065400580cd002a0b8c2d480210a32012c000821d0a72043c04e8a330062230445880bd01ea460a000c5ff02a200d40fa84d700ee002c06681dd03f6008428c8007235248bc4b189670002002404e80a12216258491690b712620c64087810d28661af429c8e5d016a2454216863f12a5002e00a8147006a0084003820101260074128800b001a14a429988070986006a005c01d233e001c100800b05ee004200ec015000600e40a38d77016a11cc00e82a28047041c36c401d802a35dc05a8b99004214e401a800d005214ac0e2800b012607d40a3851900f6000c31b84310ca6008c33280eb0c2e13b400e8950803747cc377400b802a024c0a38021000e080400580b51aee006c58a85290a6602ac225401b802a002c05a8d77032a024c0a38035004214640038201004e003406b85290a66112c261810f003647cc31b809d00660064216811d247224b2013c195006a07d40108519002a0b8c2c6802708ce498499e811d0a82135c8d481510bfe495a013c027263a3252013c0350b52001c1008015001602d46bb8251032a00e403d804b0042043c016811302ea009c0d4863708a2019c9fc400b832a005400180350072051c0108519173211cc29c919f001a043c170809d245e002c08e4035802a000c02b84ef1aee018405a803b08e6067a005c4ed033d001e00380150042002c02080cd007200540a3804b006a00f422891d7016a2e9c04984510986015c00a807b009600849fc84e9056e03b494d8314807b01b401e80b5002a012c1b3800303b6325201ec021012600540a3817d253a00d40108519021e00cc02b81f5098600f400a804b06ce006408e8091103a068464a80390cb208640ea8189232d024602b81f504ca1b0447388e512622684215863723b2091c332408f802a0084020cd770a6202d2005c007019a010401085390082005400180e31f02005405a8d7700ae002c0be4041800e0334036801506ce027c0a58041016a35dc02b80110019010600a804b000600841b381db233e09644f18041023631b2020c039028e01ec025800306ce13bc9b28e75085e09fc020816b18c631c41b78c6080db00540018097046e05f200cc07b038d001e0038019006b14d40104019803204cc0874019800e0d9c00c808f0285006600a8367035a000c1298015000602441b381ad0042186404a8c5e800f06b41b380150042000c0038f7d001a090402b8d77016a14e430c8205022e04cc0a5825d18bd001e003801500960062003c0210a3200540258007021e233c93982db006206540a680f8800f027c00a804b004206b41b38231023a17fc01a810f02960b6c00380b5007611cc8c1806d023d001e01882db046217fc2c380150006025c04f8091162a03ec87a80d1031e18dc64a896b000e19948c694be806b008428c8015009609dc5e3866b016a4fe401a409f826e08c2047c08f0266469c087408f802a000c8d3808f012b0b6c08740918482025a047c1ad06ce02e412980210a660bec62f85c11af206640c3819d184a33b46ba81611639004600a80b5011e043c008811d05f205f2008c8cf0021019e033821901ee465a047c08f0169004605a8011011f00546bb805703e900460ca80b5002217fc0a89279021d004608780b50066005437a80110a32012c00184b30822025c08e8c9524c2034c269817d007e1b048cb80f500ee16343308a18805b00b428980ba800b00140ff408b800a3bca043c0051e0902160028ef4810700147804081800a3c3203fc0051e1101f60028f0e80f3001477d4075800a394a038c0051df1018e0028efe80bf0014785405d800a3c1a02cc0051ded01460028e50805f00147504025800a3a7a010c02f002a004402b8d7701690066481847d192900460be80150006025c010802f002a09b405a809303ea35dc2618051019a00449459347048a128c2ce8599023a06549b192cf045e0802008c021002a00bc05a8d77098609b43328011004a488c5fa80a726ad00460fa86650e3e0054001801904ca00bc05a8d770042005400181f10816130c017807b004a371c276860f17ea070c0b180111611014601780b503ea325400a8d77012609b4010807b03a6072c08e804d8cca012626b871f055100860178015009608740068021007a08d405a81f508223254026804927860472026c1ad032a00fc2c68a711e96101a01ec0150006025a010c0150006025c006802f001608040fa8021005e005413680b5012603346bb93b704a2043c17c811d02c6168c64a80ab17fe00f413880a8804307d4360802f00160804006821d00f202d406681950822) (q (ReplayFast.packedGroup 5 0xfd420680c11d21002e310830d0ea620ec3aa830f1dda3bbc05180170e3e0fd40058dff0aa615a42b3933d1c020a9434a8edd087e382a005c61b052a188400b8eef01463bb438f83f5001614645d5400b9da23ba43a287570a7e3aa428e8dfe800f028c00b83f5000d00261f48064800f1c7c70840058012001400a800704c201fa003c015001601e403e807f000e017c008808700120204006808b026a001400a8a1500c61474011823900e1003600a800502020b2403f400ba95601fa004c0150012188403f80150012001400585770591002e00a8011010e002430a805d0b0e003400580630bf6001400d8019001e001c02f8011010e01f43ea8005035a007403c83f50e4a383c205836705d626ec6ee401d802a0014028804e8033003c00a80090c2a01740058063000e017c008808700fa1f5400280511c92304c3928079042601c414986bb010631fca67808a801f001436480150012185402e800d00fa1384003805f0022021c028880f00320074015808502da04ac0a88d29187e1c941d780791a1e084c00782bf109e1acc87d8d2e803b001c008880f010e0054004861500ba161c00580630bf6017c04582cb0a3a078409a8e29196a1b441db8d9a8033001c008880f06ce005404380090c2a01742c3800d0016018c2fd8005035a26ec00c801b8116078431b82190d6900660038011101e0054004861500ba01f42708087000a00ac175808502da04ac0a88c331a060ebc4308d00801b11e400a400b802a001450a807e801301fc5b88014800f001c0408015097a4a8403f4007802a12f4002805100ea01fc0558477000e084c915824d0d6a40dca3d80e10aba15a48f84007802a01fca6e805d0022021c0028ebf00c612cc03884110b0e01e4159800a800b00540068063000e00640028079051201fa002c019010200540068063000a11ac25c909f0c6e016400d805f096e090c004911a8037003403191f700fd006600a800d124a018a006c00d002a0044043901b00fa182c00c808b00fe016ca5486370306017200cc00d299e01fa008c0150c362dc403f400d802a01fc23b800d236e021a006c011002a01fc8f0800c8023005403f800d29ba01742c384b3000e020c268807908260164040840700e1003603c805900be0034040940100e1003602f807f002a0034a54805c801b01fc00a9411010e016431e847700f217fc2c381e10116003449a92710a320404604809900f9003603f80152822021c03c8243149e45a4005d4ab00f900264c9913b249a01c2003c0590cd601fc00a846309ba4dcc3428081011619d4930807300ba02cc03c8063000e017c14d807d0092) (ReplayFast.packedGroup 4 0xf0c3c78041090900a60ce8d8c8017002c0008017107a00960108341003a4b82005c00108f2002c01a94cb0001002e01980350f1e0004003801700160d1c00f801b005211e40128145034e31b44278c62806b44441554033a9be023c261803b000100860198020803b00cc00e4023807a008c7478e8d0069008e02182390046028c01e8035808200d2021c03d006a39847318041802e007c0138479007200bc00d403b8c3600ea012c01f006e006c012802f805e120c01fc01f00d100be00f806a803b0cfc0104005a6524f0400e4003802e00bc00182fd000900f6001804280773fbc00240358006267a019c525000900c68948004805f05c4002402d99e60012015ce75000900a67f08004804f121c0024025a27e0012011c0031cd50086001840c803f012c002401d811a001200dc089000900662848004802f138c002401188de0042005c00500aa079428440098016001411480090119005600182568023001401d804b0972148c18092f0801f0014029815d0111003657280048007000c002400b80f60012003d3531d12001c270918108ee028c3a98745057a52ac4048e8d06060a34186840d1d022f5c74a400796a20c343a9883b0c42002c7428025005e205c003400b861a1d4c41d800b001a188474a400d814618841868303051a))) (q (ReplayFast.packedGroup 3 0x4c25e800b0006001c02080148027000423c8030801700cc39e8747101100169a980008007000400b883d004a00cc0008017003e006c41e802b000601143c88019000e004423c8041001e00bc9a980130012290c00293af106e12f47fb800b005205146319309077e3712014c033005e004c0078121005a052c08192870775002e019812502ed000e005800318e606446c64003800211e4001800f820200dc01f4003806620f40008017003e006c0a58145001e045401a802906361cf43a38003101100a6000883d001600a46d584791b1a005c00f802b000e00ec6dd88611b6d00ee2bb806f04422a6201ac007122e) (q (ReplayFast.packedGroup 2 0x3f4c87a8bed12ce1144498802f00723f647ae800d017e3f72004c00300223e9a001c0010006008c23c8012800b11e40074003800600040038017107a002c00284790012006400a80410f1e07b200cc021003a09f200ac001000611e400a8013897a00c2004c007002e1e440048041097a0052005c83d0002) (ReplayFast.packedGroup 0 0x8005203600249a9803300063f2c74c8f2b002e007c00d8027000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37430 : (runProg 6 (evenMask 217) (s37430,get4 s37430 0) p37430).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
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
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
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
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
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
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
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
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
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
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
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
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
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
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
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
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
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
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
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
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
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
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h16 h52 h68 h70 h80 h85 h108 h120
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37430 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3201,Z7116,(R u1 Z5 1)⟩,⟨(R (R Z1014 u4 4) u52 52),Z4096,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨Z1647,Z4700,Z1647,Z1647⟩,⟨Z2443,(R Z5728 u120 120),Z2443,Z2443⟩⟩,⟨⟨(R u8 Z308 8),Z3313,(R Z7572 u85 85),(R u8 Z308 8)⟩,⟨(R Z1195 u85 85),Z4248,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1875 37),Z5110,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2623,(R (R Z6078 u6 6) u70 70),Z2623,Z2623⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z3569,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨(R u27 Z1377 27),Z4426,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2059 u72 72),Z5236,(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨Z2829,(R (R Z6892 u6 6) u70 70),Z2829,Z2829⟩⟩,⟨⟨(R u16 Z783 16),Z3775,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1513,Z4564,Z1513,Z1513⟩,⟨(R u108 Z2274 108),Z5451,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z2981 121),(R (R (R Z6978 u6 6) u52 52) u70 70),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3240,Z7178,(R u65 Z28 65)⟩,⟨(R u68 Z1035 68),Z4132,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z1712,Z4931,Z1712,Z1712⟩,⟨(R u108 Z2478 108),Z5796,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨(R u1 Z424 1),Z3384,Z7662,(R u1 Z424 1)⟩,⟨Z1212,Z4292,Z1212,Z1212⟩,⟨(R u101 Z1899 101),Z5137,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2683,Z6166,Z2683,Z2683⟩⟩,⟨⟨Z669,Z3613,Z669,Z669⟩,⟨Z1394,Z4458,Z1394,Z1394⟩,⟨(R Z2138 u44 44),Z5297,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2869,(R (R Z6911 u6 6) u70 70),Z2869,Z2869⟩⟩,⟨⟨Z830,Z3820,Z830,Z830⟩,⟨Z1535,Z4598,Z1535,Z1535⟩,⟨(R u101 Z2316 101),Z5481,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3089,(R (R (R Z6997 u6 6) u52 52) u70 70),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3266,Z7252,(R u65 Z71 65)⟩,⟨Z1106,Z4172,Z1106,Z1106⟩,⟨Z1786,Z5071,Z1786,Z1786⟩,⟨(R Z2562 u52 52),Z5850,(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨Z483,Z3445,Z7736,Z483⟩,⟨(R (R Z1250 u72 72) u120 120),Z4336,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u101 Z1937 101),Z5171,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u37 Z2716 37),Z6472,(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨Z716,Z3663,Z716,Z716⟩,⟨(R u91 Z1426 91),(R Z4498 u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2170,Z5332,Z2170,Z2170⟩,⟨(R u121 Z2932 121),(R (R Z6929 u6 6) u70 70),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z911,Z3860,Z911,Z911⟩,⟨Z1551,(R Z4636 u120 120),Z1551,Z1551⟩,⟨Z2368,Z5530,Z2368,Z2368⟩,⟨(R u121 Z3142 121),(R (R Z7015 u6 6) u70 70),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3282,Z7502,(R u68 Z182 68)⟩,⟨Z1150,Z4210,Z1150,Z1150⟩,⟨Z1850,Z5090,Z1850,Z1850⟩,⟨Z2584,(R (R (R Z6050 u6 6) u70 70) u85 85),Z2584,Z2584⟩⟩,⟨⟨(R u27 Z522 27),Z3515,Z7789,(R u27 Z522 27)⟩,⟨Z1329,Z4388,Z1329,Z1329⟩,⟨(R u101 Z1987 101),Z5191,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2779,Z6606,Z2779,Z2779⟩⟩,⟨⟨Z764,Z3741,Z764,Z764⟩,⟨Z1496,Z4530,Z1496,Z1496⟩,⟨(R u108 Z2257 108),Z5415,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z2949 57),(R (R (R Z6960 u6 6) u70 70) u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u27 Z954 27),Z3883,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1590 91),Z4668,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2406,(R Z5659 u120 120),Z2406,Z2406⟩,⟨Z3181,Z7043,Z3181,Z3181⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3205,(R Z7133 u52 52),(R u1 Z16 1)⟩,⟨(R u68 Z1021 68),(R Z4106 u120 120),(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R Z1655 u80 80),(R Z4710 u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u16 Z2450 16),Z5737,(R u16 Z2450 16),(R u16 Z2450 16)⟩⟩,⟨⟨(R Z348 u72 72),Z3317,(R (R Z7593 u52 52) u85 85),(R Z348 u72 72)⟩,⟨Z1199,Z4256,Z1199,Z1199⟩,⟨(R u37 Z1885 37),Z5114,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2630,(R (R (R Z6086 u6 6) u52 52) u70 70),Z2630,Z2630⟩⟩,⟨⟨Z639,Z3575,Z639,Z639⟩,⟨(R u91 Z1381 91),Z4434,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2063 u72 72) u120 120),Z5261,(R (R Z2063 u72 72) u120 120),(R (R Z2063 u72 72) u120 120)⟩,⟨Z2850,(R (R (R Z6897 u6 6) u52 52) u70 70),Z2850,Z2850⟩⟩,⟨⟨(R u16 Z787 16),Z3783,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1519,(R Z4574 u120 120),Z1519,Z1519⟩,⟨(R u37 Z2281 37),Z5461,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z6982 u6 6) u70 70),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3247,Z7205,(R u65 Z32 65)⟩,⟨Z1063,Z4140,Z1063,Z1063⟩,⟨Z1735,(R Z5038 u120 120),Z1735,Z1735⟩,⟨Z2511,(R Z5811 u120 120),Z2511,Z2511⟩⟩,⟨⟨(R u65 Z443 65),Z3390,Z7673,(R u65 Z443 65)⟩,⟨Z1216,Z4302,Z1216,Z1216⟩,⟨(R u101 Z1904 101),(R Z5153 u120 120),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2693,Z6214,Z2693,Z2693⟩⟩,⟨⟨(R u16 Z674 16),Z3619,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u27 Z1398 27),Z4466,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2144 108),(R Z5307 u120 120),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2879,(R (R Z6915 u6 6) u70 70),Z2879,Z2879⟩⟩,⟨⟨(R u65 Z866 65),Z3825,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1539,(R Z4608 u120 120),Z1539,Z1539⟩,⟨Z2329,Z5492,Z2329,Z2329⟩,⟨(R u108 Z3098 108),(R (R Z7001 u6 6) u70 70),(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3270,Z7263,(R u1 Z101 1)⟩,⟨(R Z1121 u6 6),Z4180,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1813,Z5076,Z1813,Z1813⟩,⟨Z2568,(R Z5869 u120 120),Z2568,Z2568⟩⟩,⟨⟨Z497,Z3470,Z7742,Z497⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4348,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z1959 37),Z5177,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u101 Z2738 101),Z6528,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z722 u70 70),Z3689,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u91 Z1430 91),Z4506,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2198 108),(R Z5359 u120 120),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2936 121),(R (R Z6947 u6 6) u70 70),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z924,Z3864,Z924,Z924⟩,⟨(R u27 Z1558 27),Z4644,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2377,Z5552,Z2377,Z2377⟩,⟨(R u121 Z3150 121),(R (R Z7025 u6 6) u70 70),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z3291,Z7519,(R (R u68 Z189 68) u72 72)⟩,⟨Z1164,Z4220,Z1164,Z1164⟩,⟨(R u68 Z1854 68),Z5096,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2588,(R (R Z6055 u6 6) u70 70),Z2588,Z2588⟩⟩,⟨⟨(R u91 Z546 91),Z3522,(R Z7812 u52 52),(R u91 Z546 91)⟩,⟨Z1347,Z4398,Z1347,Z1347⟩,⟨(R u101 Z1997 101),Z5205,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2800 u120 120),Z6654,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z770,Z3746,Z770,Z770⟩,⟨Z1501,(R Z4538 u120 120),Z1501,Z1501⟩,⟨(R u108 Z2261 108),Z5422,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z2953 57),(R (R (R Z6965 u6 6) u70 70) u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z971 91),Z3951,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1597 91),Z4674,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2424,Z5679,Z2424,Z2424⟩,⟨Z3186,Z7060,Z3186,Z3186⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3209,(R Z7141 u52 52),(R u65 Z20 65)⟩,⟨(R u68 Z1027 68),Z4114,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z4720 u120 120),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2463,(R Z5749 u120 120),Z2463,Z2463⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3326,Z7635,(R u16 (R u8 Z361 8) 16)⟩,⟨Z1203,Z4268,Z1203,Z1203⟩,⟨(R u101 Z1891 101),Z5120,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2642,(R (R Z6094 u6 6) u70 70),Z2642,Z2642⟩⟩,⟨⟨Z645,Z3589,Z645,Z645⟩,⟨(R u91 Z1385 91),Z4442,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u121 Z2093 121),Z5266,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2856 u120 120),(R (R Z6901 u6 6) u70 70),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z3792,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨Z1527,Z4582,Z1527,Z1527⟩,⟨(R u37 Z2290 37),(R Z5469 u120 120),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z6988 u6 6) u52 52) u70 70),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3257,(R Z7216 u85 85),(R u1 Z43 1)⟩,⟨Z1068,Z4148,Z1068,Z1068⟩,⟨Z1755,Z5059,Z1755,Z1755⟩,⟨(R u121 Z2525 121),Z5815,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z462,Z3415,Z7688,Z462⟩,⟨(R u8 Z1220 8),Z4312,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u37 Z1908 37),Z5159,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2697,Z6364,Z2697,Z2697⟩⟩,⟨⟨Z681,Z3635,Z681,Z681⟩,⟨(R u27 Z1402 27),Z4476,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2154 108),Z5312,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R Z2884 u52 52),(R (R Z6920 u6 6) u70 70),(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨Z894,Z3832,Z894,Z894⟩,⟨Z1543,Z4616,Z1543,Z1543⟩,⟨Z2348,Z5501,Z2348,Z2348⟩,⟨(R u57 Z3111 57),(R (R Z7006 u6 6) u70 70),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3274,Z7285,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1139,Z4188,Z1139,Z1139⟩,⟨Z1818,Z5081,Z1818,Z1818⟩,⟨Z2574,(R (R Z6030 u6 6) u70 70),Z2574,Z2574⟩⟩,⟨⟨Z504,Z3489,(R Z7755 u52 52),Z504⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4358,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z1969 37),Z5182,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2766,Z6550,Z2766,Z2766⟩⟩,⟨⟨(R u16 Z728 16),Z3708,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1467,Z4514,Z1467,Z1467⟩,⟨Z2222,Z5383,Z2222,Z2222⟩,⟨(R u121 Z2940 121),(R (R Z6951 u6 6) u70 70),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z931,Z3874,Z931,Z931⟩,⟨(R u27 Z1565 27),Z4654,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2381,Z5586,Z2381,Z2381⟩,⟨Z3167,(R (R Z7029 u6 6) u70 70),Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u72 72),Z3297,Z7540,(R (R u68 Z193 68) u72 72)⟩,⟨Z1173,Z4230,Z1173,Z1173⟩,⟨(R u108 Z1858 108),Z5100,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2592,(R (R Z6062 u6 6) u70 70),Z2592,Z2592⟩⟩,⟨⟨(R u91 Z557 91),Z3536,(R Z7849 u52 52),(R u91 Z557 91)⟩,⟨Z1353,(R Z4406 u120 120),Z1353,Z1353⟩,⟨Z2009,Z5214,Z2009,Z2009⟩,⟨Z2804,(R Z6696 u52 52),Z2804,Z2804⟩⟩,⟨⟨(R Z774 u80 80),Z3752,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1505,Z4546,Z1505,Z1505⟩,⟨(R u108 Z2265 108),Z5428,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2973 121),(R (R (R Z6969 u6 6) u70 70) u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z980 91),Z4072,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1621,Z4682,Z1621,Z1621⟩,⟨Z2430,(R Z5703 u120 120),Z2430,Z2430⟩,⟨Z3193,Z7087,Z3193,Z3193⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3225,(R Z7159 u52 52),(R u65 Z24 65)⟩,⟨(R u68 Z1031 68),Z4122,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z4726,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2469,(R Z5770 u120 120),Z2469,Z2469⟩⟩,⟨⟨(R u8 (R (R Z376 u4 4) u6 6) 8),Z3337,(R Z7648 u52 52),(R u8 (R (R Z376 u4 4) u6 6) 8)⟩,⟨Z1208,Z4286,Z1208,Z1208⟩,⟨(R u101 Z1895 101),Z5132,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2676,(R (R Z6100 u6 6) u70 70),Z2676,Z2676⟩⟩,⟨⟨Z660,Z3596,Z660,Z660⟩,⟨(R u91 Z1390 91),Z4450,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2117,Z5283,Z2117,Z2117⟩,⟨Z2862,(R (R Z6906 u6 6) u70 70),Z2862,Z2862⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z3814,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1531,Z4590,Z1531,Z1531⟩,⟨(R u101 Z2307 101),Z5476,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R (R Z3073 u44 44) u52 52),(R (R Z6992 u6 6) u70 70),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3262,Z7243,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1099,Z4162,Z1099,Z1099⟩,⟨Z1762,Z5066,Z1762,Z1762⟩,⟨Z2547,(R Z5843 u120 120),Z2547,Z2547⟩⟩,⟨⟨Z478,Z3433,Z7695,Z478⟩,⟨Z1232,Z4320,Z1232,Z1232⟩,⟨(R u101 Z1932 101),Z5164,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u37 Z2703 37),(R Z6444 u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z690,Z3652,Z690,Z690⟩,⟨(R u91 Z1422 91),Z4488,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2158 108),Z5324,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 Z2923 57),(R (R Z6924 u6 6) u70 70),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z904,Z3840,Z904,Z904⟩,⟨Z1547,Z4624,Z1547,Z1547⟩,⟨Z2353,Z5506,Z2353,Z2353⟩,⟨(R u121 Z3132 121),(R (R Z7011 u6 6) u70 70),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3278,Z7343,(R u65 Z129 65)⟩,⟨(R (R Z1145 u70 70) u85 85),Z4200,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R (R (R Z1844 u4 4) u44 44) u52 52),Z5086,(R (R (R Z1844 u4 4) u44 44) u52 52),(R (R (R Z1844 u4 4) u44 44) u52 52)⟩,⟨Z2580,(R (R Z6038 u6 6) u70 70),Z2580,Z2580⟩⟩,⟨⟨Z509,Z3508,(R Z7765 u52 52),Z509⟩,⟨Z1319,Z4366,Z1319,Z1319⟩,⟨(R u37 Z1973 37),(R Z5187 u120 120),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2775,Z6562,Z2775,Z2775⟩⟩,⟨⟨Z737,Z3716,Z737,Z737⟩,⟨Z1476,Z4522,Z1476,Z1476⟩,⟨(R u108 Z2253 108),Z5388,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2945 121),(R (R Z6956 u6 6) u70 70),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z935,Z3879,Z935,Z935⟩,⟨(R u91 Z1580 91),(R Z4660 u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2392,(R Z5613 u120 120),Z2392,Z2392⟩,⟨Z3174,(R (R (R Z7033 u6 6) u52 52) u70 70),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3306,(R Z7553 u52 52),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1183,(R Z4240 u120 120),Z1183,Z1183⟩,⟨(R u108 (R u68 Z1862 68) 108),Z5106,(R u108 (R u68 Z1862 68) 108),(R u108 (R u68 Z1862 68) 108)⟩,⟨Z2613,(R (R Z6069 u6 6) u70 70),Z2613,Z2613⟩⟩,⟨⟨(R u68 Z593 68),Z3563,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1357,Z4416,Z1357,Z1357⟩,⟨(R u8 Z2030 8),Z5219,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2813,(R (R (R Z6888 u6 6) u70 70) u85 85),Z2813,Z2813⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z3757,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨Z1509,Z4554,Z1509,Z1509⟩,⟨(R u108 Z2269 108),Z5436,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z2977 121),(R (R Z6973 u6 6) u70 70),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z1010 u4 4),Z4082,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1634,Z4690,Z1634,Z1634⟩,⟨Z2434,Z5707,Z2434,Z2434⟩,⟨Z3197,Z7108,Z3197,Z3197⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3202,Z7123,(R u1 Z8 1)⟩,⟨(R (R Z1015 u4 4) u52 52),Z4098,(R (R Z1015 u4 4) u52 52),(R (R Z1015 u4 4) u52 52)⟩,⟨Z1650,Z4704,Z1650,Z1650⟩,⟨(R u16 Z2444 16),(R Z5734 u120 120),(R u16 Z2444 16),(R u16 Z2444 16)⟩⟩,⟨⟨Z326,(R Z3314 u120 120),(R Z7575 u85 85),Z326⟩,⟨(R Z1196 u85 85),Z4250,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1876 37),(R Z5111 u120 120),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2624,(R (R Z6080 u6 6) u70 70),Z2624,Z2624⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z3570,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨(R u91 Z1378 91),Z4428,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2060 u72 72) u120 120),(R Z5243 u120 120),(R (R Z2060 u72 72) u120 120),(R (R Z2060 u72 72) u120 120)⟩,⟨Z2830,(R (R Z6893 u6 6) u70 70),Z2830,Z2830⟩⟩,⟨⟨(R u16 Z784 16),Z3776,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1516,Z4566,Z1516,Z1516⟩,⟨(R u108 Z2275 108),Z5452,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z2982 121),(R (R Z6979 u6 6) u70 70),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3241,Z7182,(R u65 Z29 65)⟩,⟨Z1037,Z4134,Z1037,Z1037⟩,⟨Z1726,Z4952,Z1726,Z1726⟩,⟨(R Z2485 u80 80),(R Z5803 u120 120),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u65 Z434 65),Z3385,(R Z7663 u52 52),(R u65 Z434 65)⟩,⟨(R u8 Z1213 8),Z4296,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u101 Z1901 101),(R Z5144 u120 120),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2687,Z6188,Z2687,Z2687⟩⟩,⟨⟨Z670,Z3614,Z670,Z670⟩,⟨(R u27 Z1395 27),Z4460,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2140 u44 44),(R Z5299 u120 120),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2873,(R (R Z6912 u6 6) u70 70),Z2873,Z2873⟩⟩,⟨⟨(R u1 Z836 1),Z3822,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1536,Z4602,Z1536,Z1536⟩,⟨(R u101 Z2317 101),Z5485,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u108 Z3090 108),(R (R Z6998 u6 6) u70 70),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩⟩,⟨⟨⟨Z88,Z3267,(R Z7253 u52 52),Z88⟩,⟨Z1108,(R Z4174 u120 120),Z1108,Z1108⟩,⟨Z1788,Z5072,Z1788,Z1788⟩,⟨(R Z2563 u52 52),(R Z5858 u120 120),(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨Z484,Z3446,(R Z7737 u52 52),Z484⟩,⟨(R (R Z1251 u72 72) u120 120),Z4342,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u101 Z1939 101),Z5172,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u101 Z2729 101),Z6484,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z3666,(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨(R u91 Z1427 91),(R Z4500 u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2193 u44 44),Z5333,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2933 121),(R (R Z6930 u6 6) u70 70),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z918,Z3861,Z918,Z918⟩,⟨Z1552,Z4638,Z1552,Z1552⟩,⟨Z2371,Z5535,Z2371,Z2371⟩,⟨(R u121 Z3143 121),(R (R Z7022 u6 6) u70 70),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3283,Z7504,(R u68 Z183 68)⟩,⟨Z1151,Z4212,Z1151,Z1151⟩,⟨(R u68 Z1851 68),Z5091,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2585,(R (R (R Z6052 u6 6) u70 70) u85 85),Z2585,Z2585⟩⟩,⟨⟨(R u27 Z531 27),Z3517,(R Z7791 u52 52),(R u27 Z531 27)⟩,⟨Z1330,Z4392,Z1330,Z1330⟩,⟨(R u101 Z1988 101),Z5192,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2784,Z6618,Z2784,Z2784⟩⟩,⟨⟨Z765,Z3742,Z765,Z765⟩,⟨(R Z1498 u85 85),Z4532,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u108 Z2258 108),Z5416,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z2950 57),(R (R (R Z6961 u6 6) u70 70) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z964 91),Z3884,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1591 91),Z4670,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2407,(R Z5676 u120 120),Z2407,Z2407⟩,⟨Z3182,(R Z7049 u52 52),Z3182,Z3182⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3206,Z7135,(R u1 Z17 1)⟩,⟨Z1022,(R Z4108 u120 120),Z1022,Z1022⟩,⟨(R Z1656 u80 80),(R Z4712 u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u16 Z2451 16),(R Z5743 u120 120),(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨(R Z349 u72 72),Z3319,(R Z7595 u85 85),(R Z349 u72 72)⟩,⟨(R Z1200 u85 85),Z4258,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z1888 37),Z5117,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2632,(R (R (R Z6088 u6 6) u52 52) u70 70),Z2632,Z2632⟩⟩,⟨⟨Z640,Z3577,Z640,Z640⟩,⟨(R u91 Z1382 91),Z4436,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2064,Z5262,Z2064,Z2064⟩,⟨(R Z2853 u120 120),(R (R Z6898 u6 6) u70 70),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z3784,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨Z1520,(R Z4576 u120 120),Z1520,Z1520⟩,⟨(R u37 Z2284 37),Z5462,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z6984 u6 6) u70 70),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3251,Z7209,(R u65 Z33 65)⟩,⟨Z1065,Z4142,Z1065,Z1065⟩,⟨Z1736,Z5041,Z1736,Z1736⟩,⟨(R u121 Z2516 121),(R Z5812 u120 120),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u65 Z450 65),Z3399,(R Z7682 u52 52),(R u65 Z450 65)⟩,⟨(R u8 Z1217 8),Z4304,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1905,Z5154,Z1905,Z1905⟩,⟨(R Z2694 u120 120),Z6248,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u16 Z675 16),Z3620,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u27 Z1399 27),Z4468,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2145 108),(R Z5308 u120 120),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R Z2880 u52 52),(R (R Z6916 u6 6) u70 70),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R Z878 u85 85),Z3828,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1540,Z4610,Z1540,Z1540⟩,⟨Z2341,Z5493,Z2341,Z2341⟩,⟨Z3100,(R (R Z7003 u6 6) u70 70),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3271,Z7266,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1132,Z4182,Z1132,Z1132⟩,⟨Z1814,Z5077,Z1814,Z1814⟩,⟨Z2570,(R Z5870 u120 120),Z2570,Z2570⟩⟩,⟨⟨Z498,Z3471,(R Z7744 u52 52),Z498⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4352,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z1960 37),(R Z5179 u120 120),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u101 Z2740 101),Z6534,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z723 u70 70) u80 80),Z3690,(R (R Z723 u70 70) u80 80),(R (R Z723 u70 70) u80 80)⟩,⟨Z1447,Z4508,Z1447,Z1447⟩,⟨(R u108 Z2201 108),Z5360,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2937 121),(R (R Z6948 u6 6) u70 70),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z927,Z3866,Z927,Z927⟩,⟨(R u27 Z1559 27),Z4646,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2378,Z5556,Z2378,Z2378⟩,⟨Z3155,(R (R Z7026 u6 6) u70 70),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z3293,Z7525,(R (R u68 Z190 68) u72 72)⟩,⟨Z1167,Z4226,Z1167,Z1167⟩,⟨(R u108 Z1855 108),Z5097,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2589,(R (R Z6056 u6 6) u70 70),Z2589,Z2589⟩⟩,⟨⟨(R u91 Z550 91),Z3524,(R Z7813 u52 52),(R u91 Z550 91)⟩,⟨Z1350,Z4400,Z1350,Z1350⟩,⟨(R u101 Z1998 101),Z5206,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2801 u120 120),(R Z6676 u52 52),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R Z771 u80 80),Z3747,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1502,(R Z4540 u120 120),Z1502,Z1502⟩,⟨(R u108 Z2262 108),Z5424,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z2954 57),(R (R (R Z6966 u6 6) u70 70) u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 Z973 91),Z4052,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u91 Z1598 91),Z4676,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2427,Z5699,Z2427,Z2427⟩,⟨Z3187,(R Z7064 u52 52),Z3187,Z3187⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3210,(R Z7148 u52 52),(R u65 Z21 65)⟩,⟨Z1028,Z4116,Z1028,Z1028⟩,⟨(R u37 (R u1 Z1672 1) 37),Z4721,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2464,Z5750,Z2464,Z2464⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3327,Z7643,(R u16 (R u8 Z362 8) 16)⟩,⟨(R u8 Z1204 8),Z4270,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u101 Z1892 101),Z5122,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2644,(R (R Z6096 u6 6) u70 70),Z2644,Z2644⟩⟩,⟨⟨Z647,Z3591,Z647,Z647⟩,⟨(R u91 Z1387 91),Z4444,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u121 Z2100 121),Z5267,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z2857 u120 120),(R (R Z6903 u6 6) u70 70),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z3810,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨Z1528,Z4584,Z1528,Z1528⟩,⟨(R u37 Z2291 37),Z5471,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6989 u6 6) u70 70),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3258,Z7228,(R u1 Z44 1)⟩,⟨Z1095,Z4150,Z1095,Z1095⟩,⟨Z1759,Z5060,Z1759,Z1759⟩,⟨(R u121 Z2529 121),Z5816,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z471,Z3417,Z7691,Z471⟩,⟨(R u8 Z1221 8),Z4314,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u37 Z1910 37),(R Z5161 u120 120),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R Z2698 u120 120),(R Z6410 u85 85),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u16 Z683 16),Z3637,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u27 Z1403 27),Z4480,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2155 108),Z5315,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R Z2885 u52 52),(R (R Z6921 u6 6) u70 70),(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨Z896,Z3833,Z896,Z896⟩,⟨Z1544,Z4618,Z1544,Z1544⟩,⟨Z2350,(R Z5503 u120 120),Z2350,Z2350⟩,⟨(R u57 Z3112 57),(R (R Z7007 u6 6) u70 70),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3275,(R Z7321 u85 85),(R u65 Z125 65)⟩,⟨(R (R Z1142 u70 70) u85 85),Z4194,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨Z1819,Z5083,Z1819,Z1819⟩,⟨Z2577,(R (R Z6032 u6 6) u70 70),Z2577,Z2577⟩⟩,⟨⟨Z506,Z3491,Z7756,Z506⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4360,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z1970 37),(R Z5183 u120 120),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2768,(R Z6554 u52 52),Z2768,Z2768⟩⟩,⟨⟨(R u16 Z729 16),Z3710,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1468,Z4516,Z1468,Z1468⟩,⟨(R u108 Z2250 108),Z5385,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2941 121),(R (R Z6953 u6 6) u70 70),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z932,Z3875,Z932,Z932⟩,⟨(R u27 Z1566 27),Z4655,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2382,(R Z5604 u120 120),Z2382,Z2382⟩,⟨Z3169,(R (R Z7030 u6 6) u70 70),Z3169,Z3169⟩⟩⟩,⟨⟨⟨Z194,Z3300,(R Z7542 u52 52),Z194⟩,⟨Z1180,Z4232,Z1180,Z1180⟩,⟨(R u108 (R u68 Z1859 68) 108),Z5101,(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨Z2593,(R (R Z6064 u6 6) u70 70),Z2593,Z2593⟩⟩,⟨⟨Z560,Z3538,Z560,Z560⟩,⟨Z1354,(R Z4408 u120 120),Z1354,Z1354⟩,⟨Z2011,Z5215,Z2011,Z2011⟩,⟨(R Z2805 u120 120),(R (R Z6884 u6 6) u70 70),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R Z775 u80 80),Z3754,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1506,Z4548,Z1506,Z1506⟩,⟨(R u108 Z2266 108),Z5429,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2974 121),(R (R (R Z6970 u6 6) u70 70) u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z982 91),Z4076,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u16 Z1622 16),Z4684,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2431,(R Z5704 u120 120),Z2431,Z2431⟩,⟨Z3194,(R Z7097 u85 85),Z3194,Z3194⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3233,(R Z7167 u52 52),(R u65 Z25 65)⟩,⟨(R u68 Z1032 68),Z4124,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z4728,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u108 Z2472 108),Z5771,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z406,Z3339,Z7649,Z406⟩,⟨(R u8 Z1209 8),Z4287,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u101 Z1896 101),(R Z5134 u120 120),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2677,Z6130,Z2677,Z2677⟩⟩,⟨⟨Z665,Z3598,Z665,Z665⟩,⟨(R u91 Z1391 91),Z4452,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2126,(R Z5294 u120 120),Z2126,Z2126⟩,⟨Z2863,(R (R Z6907 u6 6) u70 70),Z2863,Z2863⟩⟩,⟨⟨(R u16 Z796 16),Z3816,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1532,Z4592,Z1532,Z1532⟩,⟨(R u101 Z2310 101),Z5478,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3074 u52 52),(R (R Z6993 u6 6) u70 70),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3263,(R Z7244 u52 52),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1100,Z4164,Z1100,Z1100⟩,⟨Z1763,Z5067,Z1763,Z1763⟩,⟨Z2558,(R Z5847 u120 120),Z2558,Z2558⟩⟩,⟨⟨Z480,Z3437,Z7696,Z480⟩,⟨Z1238,Z4324,Z1238,Z1238⟩,⟨(R u101 Z1933 101),Z5165,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u37 Z2710 37),Z6454,(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨Z703,Z3653,Z703,Z703⟩,⟨(R u91 Z1423 91),Z4490,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2161,Z5325,Z2161,Z2161⟩,⟨(R u57 Z2929 57),(R (R Z6926 u6 6) u70 70),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z906,Z3854,Z906,Z906⟩,⟨Z1548,Z4626,Z1548,Z1548⟩,⟨Z2354,Z5507,Z2354,Z2354⟩,⟨(R u121 Z3136 121),(R (R (R Z7012 u6 6) u52 52) u70 70),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3279,(R Z7358 u52 52),(R u65 Z130 65)⟩,⟨(R (R Z1146 u70 70) u85 85),Z4204,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u108 Z1846 108),Z5087,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2581,(R (R Z6040 u6 6) u70 70),Z2581,Z2581⟩⟩,⟨⟨Z510,Z3509,Z7766,Z510⟩,⟨Z1324,Z4368,Z1324,Z1324⟩,⟨(R u37 Z1974 37),(R Z5188 u120 120),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2776,Z6564,Z2776,Z2776⟩⟩,⟨⟨Z739,Z3721,Z739,Z739⟩,⟨Z1483,Z4524,Z1483,Z1483⟩,⟨(R u108 Z2254 108),Z5389,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z2946,(R (R Z6957 u6 6) u70 70),Z2946,Z2946⟩⟩,⟨⟨Z936,Z3880,Z936,Z936⟩,⟨(R u91 Z1584 91),Z4662,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2394,(R Z5634 u120 120),Z2394,Z2394⟩,⟨Z3175,(R (R Z7034 u6 6) u70 70),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3309,(R Z7557 u52 52),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1184,Z4242,Z1184,Z1184⟩,⟨(R u68 Z1863 68),Z5107,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2616 u52 52),(R (R Z6070 u6 6) u70 70),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R u108 Z595 108),Z3564,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1358,Z4418,Z1358,Z1358⟩,⟨(R u8 Z2031 8),Z5221,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2815,(R (R Z6889 u6 6) u70 70),Z2815,Z2815⟩⟩,⟨⟨(R u16 Z780 16),Z3763,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1510,Z4556,Z1510,Z1510⟩,⟨(R u108 Z2270 108),Z5445,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z2978 121),(R (R Z6974 u6 6) u70 70),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z1011 u52 52),Z4088,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1636,Z4692,Z1636,Z1636⟩,⟨Z2435,(R Z5713 u120 120),Z2435,Z2435⟩,⟨Z3198,Z7110,Z3198,Z3198⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3203,(R Z7124 u52 52),(R u1 Z11 1)⟩,⟨Z1016,Z4102,Z1016,Z1016⟩,⟨(R Z1653 u80 80),Z4706,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u16 Z2445 16),Z5735,(R u16 Z2445 16),(R u16 Z2445 16)⟩⟩,⟨⟨Z346,(R Z3315 u120 120),(R Z7576 u85 85),Z346⟩,⟨(R Z1197 u85 85),Z4252,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1882 37),Z5112,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2626,(R (R Z6082 u6 6) u70 70),Z2626,Z2626⟩⟩,⟨⟨Z618,Z3572,Z618,Z618⟩,⟨(R u91 Z1379 91),Z4430,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2061 u72 72) u120 120),Z5246,(R (R Z2061 u72 72) u120 120),(R (R Z2061 u72 72) u120 120)⟩,⟨Z2832,(R (R Z6895 u6 6) u70 70),Z2832,Z2832⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z3780,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1517,Z4568,Z1517,Z1517⟩,⟨Z2276,Z5453,Z2276,Z2276⟩,⟨Z2998,(R (R Z6980 u6 6) u70 70),Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3245,(R Z7184 u52 52),(R u65 Z30 65)⟩,⟨Z1044,Z4136,Z1044,Z1044⟩,⟨Z1733,Z4953,Z1733,Z1733⟩,⟨Z2488,Z5805,Z2488,Z2488⟩⟩,⟨⟨(R u65 Z437 65),Z3386,Z7664,(R u65 Z437 65)⟩,⟨Z1214,(R Z4298 u120 120),Z1214,Z1214⟩,⟨(R u101 Z1902 101),Z5148,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2688,Z6194,Z2688,Z2688⟩⟩,⟨⟨Z671,Z3615,Z671,Z671⟩,⟨(R u27 Z1396 27),Z4462,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2141 u44 44),Z5301,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2874,(R (R (R Z6913 u6 6) u52 52) u70 70),Z2874,Z2874⟩⟩,⟨⟨(R u1 Z849 1),Z3823,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨Z1537,Z4604,Z1537,Z1537⟩,⟨(R u101 Z2320 101),Z5487,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u108 Z3092 108),(R (R Z6999 u6 6) u70 70),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3268,Z7254,(R u1 Z99 1)⟩,⟨Z1110,(R Z4176 u120 120),Z1110,Z1110⟩,⟨Z1811,Z5073,Z1811,Z1811⟩,⟨(R Z2564 u52 52),Z5866,(R Z2564 u52 52),(R Z2564 u52 52)⟩⟩,⟨⟨Z485,Z3447,Z7738,Z485⟩,⟨(R (R Z1252 u72 72) u120 120),Z4344,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R Z1957 u70 70),(R Z5174 u120 120),(R Z1957 u70 70),(R Z1957 u70 70)⟩,⟨(R u101 Z2732 101),Z6488,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z719 u70 70) u80 80),Z3668,(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨(R u91 Z1428 91),Z4502,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2194 u44 44),Z5338,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2934 121),(R (R Z6931 u6 6) u70 70),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z920,Z3862,Z920,Z920⟩,⟨Z1553,Z4640,Z1553,Z1553⟩,⟨Z2374,Z5536,Z2374,Z2374⟩,⟨(R u121 Z3144 121),(R (R (R Z7023 u6 6) u52 52) u70 70),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3284,Z7510,(R u68 Z187 68)⟩,⟨Z1152,Z4216,Z1152,Z1152⟩,⟨(R u108 Z1852 108),Z5093,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2586,(R (R Z6053 u6 6) u70 70),Z2586,Z2586⟩⟩,⟨⟨(R u91 Z541 91),Z3519,Z7806,(R u91 Z541 91)⟩,⟨Z1331,Z4394,Z1331,Z1331⟩,⟨(R u101 Z1995 101),Z5193,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2796,Z6622,Z2796,Z2796⟩⟩,⟨⟨Z766,Z3743,Z766,Z766⟩,⟨(R Z1499 u85 85),Z4534,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u108 Z2259 108),Z5417,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z2951 57),(R (R (R Z6962 u6 6) u70 70) u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z967 91),Z3886,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1592 91),Z4671,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2414,Z5677,Z2414,Z2414⟩,⟨Z3183,Z7051,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3207,Z7137,(R u1 Z18 1)⟩,⟨(R u68 Z1025 68),Z4110,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R Z1657 u80 80),(R Z4716 u120 120),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u16 Z2455 16),(R Z5747 u120 120),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R Z350 u72 72),Z3321,(R Z7630 u85 85),(R Z350 u72 72)⟩,⟨Z1201,Z4260,Z1201,Z1201⟩,⟨(R u101 Z1889 101),Z5118,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2639,(R (R Z6090 u6 6) u70 70),Z2639,Z2639⟩⟩,⟨⟨Z642,Z3578,Z642,Z642⟩,⟨(R u91 Z1383 91),Z4438,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u57 Z2067 57),(R Z5264 u120 120),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2854 u120 120),(R (R Z6899 u6 6) u70 70),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u16 Z789 16),Z3787,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1524,Z4578,Z1524,Z1524⟩,⟨(R u37 Z2285 37),Z5463,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z6986 u6 6) u70 70),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3252,(R Z7211 u52 52),(R u65 Z34 65)⟩,⟨Z1066,Z4144,Z1066,Z1066⟩,⟨Z1737,(R Z5053 u120 120),Z1737,Z1737⟩,⟨(R u121 Z2519 121),(R Z5813 u120 120),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z455,Z3412,(R Z7683 u52 52),Z455⟩,⟨(R u8 Z1218 8),Z4306,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u37 Z1906 37),Z5156,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨(R Z2695 u120 120),Z6254,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z677,Z3632,Z677,Z677⟩,⟨(R u27 Z1400 27),Z4470,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2147 108),(R Z5309 u120 120),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R Z2881 u52 52),(R (R Z6918 u6 6) u70 70),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨Z883,Z3829,Z883,Z883⟩,⟨Z1541,Z4612,Z1541,Z1541⟩,⟨Z2342,Z5497,Z2342,Z2342⟩,⟨Z3105,(R (R Z7004 u6 6) u70 70),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3272,(R Z7279 u52 52),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1134,Z4184,Z1134,Z1134⟩,⟨Z1815,Z5078,Z1815,Z1815⟩,⟨Z2571,(R Z5871 u120 120),Z2571,Z2571⟩⟩,⟨⟨Z499,Z3472,Z7745,Z499⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4354 u120 120),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z1961 37),Z5180,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2753,Z6538,Z2753,Z2753⟩⟩,⟨⟨Z724,Z3691,Z724,Z724⟩,⟨Z1455,Z4510,Z1455,Z1455⟩,⟨(R u108 Z2203 108),Z5361,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2938 121),(R (R Z6949 u6 6) u70 70),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z929,Z3868,Z929,Z929⟩,⟨(R u27 Z1560 27),Z4650,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2379,Z5579,Z2379,Z2379⟩,⟨Z3158,(R (R (R Z7027 u6 6) u52 52) u70 70),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z191 68),Z3294,(R Z7527 u52 52),(R u68 Z191 68)⟩,⟨Z1169,Z4227,Z1169,Z1169⟩,⟨Z1856,(R Z5098 u120 120),Z1856,Z1856⟩,⟨Z2590,(R (R Z6058 u6 6) u70 70),Z2590,Z2590⟩⟩,⟨⟨(R u91 Z554 91),Z3525,Z7815,(R u91 Z554 91)⟩,⟨Z1351,Z4402,Z1351,Z1351⟩,⟨(R u101 Z1999 101),Z5209,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2802 u120 120),Z6682,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R Z772 u80 80),Z3749,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1503,Z4542,Z1503,Z1503⟩,⟨(R u108 Z2263 108),Z5425,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z2955 57),(R (R (R (R Z6967 u6 6) u52 52) u70 70) u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z977 91),Z4060,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1606,(R Z4678 u120 120),Z1606,Z1606⟩,⟨Z2428,Z5700,Z2428,Z2428⟩,⟨Z3188,Z7067,Z3188,Z3188⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3211,Z7149,(R u65 Z22 65)⟩,⟨(R u68 Z1029 68),Z4118,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z4722,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u108 Z2466 108),Z5751,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R u8 Z363 8),Z3331,Z7644,(R u8 Z363 8)⟩,⟨Z1205,Z4272,Z1205,Z1205⟩,⟨(R u101 Z1893 101),Z5129,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2646,(R (R Z6098 u6 6) u70 70),Z2646,Z2646⟩⟩,⟨⟨Z648,Z3593,Z648,Z648⟩,⟨(R u91 Z1388 91),Z4446,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u121 Z2106 121),(R Z5281 u120 120),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2858,(R (R (R Z6904 u6 6) u70 70) u85 85),Z2858,Z2858⟩⟩,⟨⟨(R u16 Z793 16),Z3811,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1529,Z4586,Z1529,Z1529⟩,⟨Z2299,Z5473,Z2299,Z2299⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6990 u6 6) u70 70),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3259,Z7238,(R u1 Z45 1)⟩,⟨Z1096,Z4156,Z1096,Z1096⟩,⟨Z1760,Z5061,Z1760,Z1760⟩,⟨Z2537,(R Z5819 u120 120),Z2537,Z2537⟩⟩,⟨⟨Z472,Z3420,(R Z7693 u52 52),Z472⟩,⟨Z1228,Z4316,Z1228,Z1228⟩,⟨(R u37 Z1911 37),Z5162,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R Z2699 u120 120),(R Z6412 u85 85),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u16 Z684 16),Z3639,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u27 Z1404 27),Z4484,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2156 108),Z5318,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u57 Z2915 57),(R (R Z6922 u6 6) u70 70),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z898,Z3837,Z898,Z898⟩,⟨Z1545,Z4620,Z1545,Z1545⟩,⟨Z2351,(R Z5504 u120 120),Z2351,Z2351⟩,⟨(R u57 Z3117 57),(R (R Z7008 u6 6) u70 70),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3276,Z7335,(R u65 Z126 65)⟩,⟨(R Z1143 u85 85),Z4196,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5084 u120 120),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2578,(R (R Z6034 u6 6) u70 70),Z2578,Z2578⟩⟩,⟨⟨Z507,Z3493,(R Z7763 u52 52),Z507⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4362,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z1971 37),Z5184,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2771,(R Z6556 u52 52),Z2771,Z2771⟩⟩,⟨⟨(R u16 Z731 16),Z3713,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1469,Z4518,Z1469,Z1469⟩,⟨(R u108 Z2251 108),(R Z5386 u120 120),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2943 121),(R (R Z6954 u6 6) u70 70),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z933,Z3876,Z933,Z933⟩,⟨(R u27 Z1571 27),Z4656,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2388,Z5607,Z2388,Z2388⟩,⟨Z3172,(R (R (R Z7031 u6 6) u52 52) u70 70),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3302,Z7543,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1181,Z4236,Z1181,Z1181⟩,⟨(R u68 Z1860 68),Z5103,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2594,(R (R Z6066 u6 6) u70 70),Z2594,Z2594⟩⟩,⟨⟨Z565,Z3540,Z565,Z565⟩,⟨Z1355,Z4412,Z1355,Z1355⟩,⟨Z2028,Z5216,Z2028,Z2028⟩,⟨Z2806,(R (R Z6885 u6 6) u70 70),Z2806,Z2806⟩⟩,⟨⟨Z776,Z3755,Z776,Z776⟩,⟨Z1507,Z4550,Z1507,Z1507⟩,⟨(R u108 Z2267 108),Z5432,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2975 121),(R (R Z6971 u6 6) u70 70),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z985,Z4078,Z985,Z985⟩,⟨(R u16 Z1626 16),Z4686,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2432,Z5705,Z2432,Z2432⟩,⟨Z3195,(R Z7099 u85 85),Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3234,(R Z7168 u52 52),(R u65 Z26 65)⟩,⟨Z1033,Z4128,Z1033,Z1033⟩,⟨(R u101 (R u65 Z1703 65) 101),Z4730,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u108 Z2473 108),(R Z5783 u120 120),(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R u1 Z411 1),Z3341,Z7650,(R u1 Z411 1)⟩,⟨Z1210,Z4288,Z1210,Z1210⟩,⟨(R u101 Z1897 101),Z5135,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2681,Z6138,Z2681,Z2681⟩⟩,⟨⟨Z666,Z3602,Z666,Z666⟩,⟨(R u91 Z1392 91),(R Z4454 u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2135,Z5295,Z2135,Z2135⟩,⟨Z2867,(R (R Z6908 u6 6) u70 70),Z2867,Z2867⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z3817,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1533,Z4594,Z1533,Z1533⟩,⟨(R u101 Z2311 101),Z5479,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R Z6995 u6 6) u70 70),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3264,Z7248,(R u65 Z69 65)⟩,⟨Z1102,Z4166,Z1102,Z1102⟩,⟨Z1765,(R Z5069 u120 120),Z1765,Z1765⟩,⟨Z2560,(R Z5848 u120 120),Z2560,Z2560⟩⟩,⟨⟨Z481,Z3441,Z7721,Z481⟩,⟨(R Z1248 u72 72),Z4328,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z1934 101),(R Z5168 u120 120),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u37 Z2712 37),Z6456,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z704,Z3658,Z704,Z704⟩,⟨(R u91 Z1424 91),Z4492,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2162,Z5326,Z2162,Z2162⟩,⟨(R u121 Z2930 121),(R (R Z6927 u6 6) u70 70),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z908,Z3858,Z908,Z908⟩,⟨Z1549,Z4628,Z1549,Z1549⟩,⟨Z2355,Z5508,Z2355,Z2355⟩,⟨(R u121 Z3137 121),(R (R Z7013 u6 6) u70 70),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3280,(R Z7366 u52 52),(R u68 Z175 68)⟩,⟨(R Z1147 u70 70),Z4206,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u68 Z1848 68),Z5088,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2582,(R (R Z6046 u6 6) u70 70),Z2582,Z2582⟩⟩,⟨⟨Z511,Z3510,Z7771,Z511⟩,⟨Z1326,Z4372,Z1326,Z1326⟩,⟨(R u101 Z1985 101),(R Z5189 u120 120),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2777,Z6582,Z2777,Z2777⟩⟩,⟨⟨Z761,Z3722,Z761,Z761⟩,⟨(R Z1494 u85 85),Z4526,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u108 Z2255 108),Z5401,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z2947 57),(R (R Z6958 u6 6) u70 70),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u27 Z941 27),Z3881,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1585 91),Z4664,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2401,(R Z5648 u120 120),Z2401,Z2401⟩,⟨Z3178,(R (R Z7035 u6 6) u70 70),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z3311 u120 120),(R Z7568 u85 85),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1193,Z4244,Z1193,Z1193⟩,⟨(R u108 (R u68 Z1864 68) 108),Z5108,(R u108 (R u68 Z1864 68) 108),(R u108 (R u68 Z1864 68) 108)⟩,⟨(R Z2619 u52 52),(R (R Z6071 u6 6) u70 70),(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z3566,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨(R u27 Z1364 27),Z4420,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2032,Z5224,Z2032,Z2032⟩,⟨Z2824,(R (R Z6890 u6 6) u70 70),Z2824,Z2824⟩⟩,⟨⟨(R u16 Z781 16),Z3769,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1511,Z4562,Z1511,Z1511⟩,⟨(R u108 Z2271 108),Z5446,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z2979 121),(R (R Z6976 u6 6) u70 70),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z1012 u4 4) u52 52),Z4090,(R (R Z1012 u4 4) u52 52),(R (R Z1012 u4 4) u52 52)⟩,⟨Z1641,(R Z4696 u120 120),Z1641,Z1641⟩,⟨Z2438,Z5718,Z2438,Z2438⟩,⟨Z3199,Z7113,Z3199,Z3199⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3204,Z7129,(R u1 Z15 1)⟩,⟨(R u68 Z1018 68),Z4104,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1654,Z4708,Z1654,Z1654⟩,⟨Z2449,Z5736,Z2449,Z2449⟩⟩,⟨⟨(R Z347 u72 72),(R Z3316 u120 120),(R Z7578 u85 85),(R Z347 u72 72)⟩,⟨(R Z1198 u85 85),Z4254,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1883 37),Z5113,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2627,(R (R Z6084 u6 6) u70 70),Z2627,Z2627⟩⟩,⟨⟨Z621,Z3574,Z621,Z621⟩,⟨(R u91 Z1380 91),Z4432,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2062 u72 72) u120 120),Z5257,(R (R Z2062 u72 72) u120 120),(R (R Z2062 u72 72) u120 120)⟩,⟨Z2845,(R (R Z6896 u6 6) u70 70),Z2845,Z2845⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z3782,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1518,Z4572,Z1518,Z1518⟩,⟨(R u37 Z2278 37),(R Z5460 u120 120),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6981 u6 6) u70 70),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3246,Z7186,(R u65 Z31 65)⟩,⟨Z1047,Z4138,Z1047,Z1047⟩,⟨Z1734,(R Z5017 u120 120),Z1734,Z1734⟩,⟨(R u57 Z2490 57),Z5808,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u65 Z441 65),Z3388,Z7665,(R u65 Z441 65)⟩,⟨(R u8 Z1215 8),(R Z4300 u120 120),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u101 Z1903 101),Z5150,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2689,Z6196,Z2689,Z2689⟩⟩,⟨⟨(R u16 Z672 16),Z3616,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R u27 Z1397 27),Z4464,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2142,Z5305,Z2142,Z2142⟩,⟨Z2875,(R (R Z6914 u6 6) u70 70),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z859 65),Z3824,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1538,(R Z4606 u120 120),Z1538,Z1538⟩,⟨(R u101 Z2322 101),(R Z5490 u120 120),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u108 Z3095 108),(R (R Z7000 u6 6) u70 70),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3269,Z7255,(R u1 Z100 1)⟩,⟨Z1113,Z4178,Z1113,Z1113⟩,⟨Z1812,Z5074,Z1812,Z1812⟩,⟨(R Z2567 u52 52),Z5868,(R Z2567 u52 52),(R Z2567 u52 52)⟩⟩,⟨⟨Z488,Z3449,Z7739,Z488⟩,⟨(R (R Z1253 u72 72) u120 120),Z4346,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z1958,Z5176,Z1958,Z1958⟩,⟨(R u101 Z2734 101),Z6494,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z3670,(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨(R u91 Z1429 91),Z4504,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2197 108),Z5354,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2935 121),(R (R (R Z6946 u6 6) u70 70) u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z922,Z3863,Z922,Z922⟩,⟨(R u27 Z1554 27),Z4642,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2376,(R Z5538 u120 120),Z2376,Z2376⟩,⟨(R u121 Z3149 121),(R (R Z7024 u6 6) u70 70),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u72 72),Z3285,Z7512,(R (R u68 Z188 68) u72 72)⟩,⟨Z1158,Z4218,Z1158,Z1158⟩,⟨(R u108 (R u68 Z1853 68) 108),Z5095,(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨Z2587,(R (R Z6054 u6 6) u70 70),Z2587,Z2587⟩⟩,⟨⟨(R u91 Z544 91),Z3521,Z7810,(R u91 Z544 91)⟩,⟨Z1344,Z4396,Z1344,Z1344⟩,⟨(R u101 Z1996 101),Z5194,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2797,Z6624,Z2797,Z2797⟩⟩,⟨⟨Z768,Z3745,Z768,Z768⟩,⟨Z1500,Z4536,Z1500,Z1500⟩,⟨(R u108 Z2260 108),Z5421,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z2952 57),(R (R (R Z6963 u6 6) u70 70) u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z970 91),Z3891,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1596 91),Z4672,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2418,Z5678,Z2418,Z2418⟩,⟨Z3184,Z7056,Z3184,Z3184⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3208,Z7140,(R u65 Z19 65)⟩,⟨Z1026,Z4112,Z1026,Z1026⟩,⟨(R Z1658 u80 80),(R Z4718 u120 120),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u108 Z2462 108),(R Z5748 u120 120),(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨Z352,Z3325,Z7633,Z352⟩,⟨Z1202,Z4264,Z1202,Z1202⟩,⟨(R u101 Z1890 101),Z5119,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2641,(R (R Z6092 u6 6) u70 70),Z2641,Z2641⟩⟩,⟨⟨Z643,Z3579,Z643,Z643⟩,⟨(R u91 Z1384 91),Z4440,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u57 Z2070 57),Z5265,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R Z2855 u120 120),(R (R Z6900 u6 6) u70 70),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u16 Z790 16),Z3789,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1526,Z4580,Z1526,Z1526⟩,⟨(R u37 Z2287 37),Z5466,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6987 u6 6) u70 70),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨Z35,Z3253,Z7212,Z35⟩,⟨Z1067,Z4146,Z1067,Z1067⟩,⟨Z1749,Z5057,Z1749,Z1749⟩,⟨(R u121 Z2523 121),Z5814,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z459,Z3413,Z7685,Z459⟩,⟨Z1219,Z4308,Z1219,Z1219⟩,⟨(R u37 Z1907 37),Z5158,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R Z2696 u120 120),Z6362,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z678,Z3633,Z678,Z678⟩,⟨(R u27 Z1401 27),Z4472,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2150,Z5311,Z2150,Z2150⟩,⟨(R Z2882 u52 52),(R (R (R Z6919 u6 6) u70 70) u85 85),(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨Z892,Z3830,Z892,Z892⟩,⟨Z1542,Z4614,Z1542,Z1542⟩,⟨Z2345,Z5500,Z2345,Z2345⟩,⟨(R u57 Z3106 57),(R (R (R Z7005 u6 6) u52 52) u70 70),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3273,Z7280,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1136,Z4186,Z1136,Z1136⟩,⟨Z1817,Z5079,Z1817,Z1817⟩,⟨Z2573,Z5872,Z2573,Z2573⟩⟩,⟨⟨Z501,Z3488,Z7746,Z501⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4356 u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z1962 37),Z5181,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2764,Z6540,Z2764,Z2764⟩⟩,⟨⟨(R u16 Z726 16),Z3694,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1456,Z4512,Z1456,Z1456⟩,⟨(R u108 Z2205 108),Z5375,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2939 121),(R (R Z6950 u6 6) u70 70),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z930,Z3873,Z930,Z930⟩,⟨(R u27 Z1564 27),Z4652,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2380,Z5584,Z2380,Z2380⟩,⟨Z3160,(R (R Z7028 u6 6) u70 70),Z3160,Z3160⟩⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u72 72),Z3296,Z7528,(R (R u68 Z192 68) u72 72)⟩,⟨Z1170,Z4228,Z1170,Z1170⟩,⟨(R u68 Z1857 68),Z5099,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2591,(R (R Z6060 u6 6) u70 70),Z2591,Z2591⟩⟩,⟨⟨(R u91 Z555 91),Z3531,Z7836,(R u91 Z555 91)⟩,⟨Z1352,Z4404,Z1352,Z1352⟩,⟨(R u101 Z2000 101),Z5213,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2803 u120 120),Z6686,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R Z773 u80 80),Z3750,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1504,Z4544,Z1504,Z1504⟩,⟨(R u108 Z2264 108),(R Z5427 u120 120),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 Z2956 57),(R (R (R Z6968 u6 6) u70 70) u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z979 91),Z4068,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u16 Z1620 16),(R Z4680 u120 120),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2429,(R Z5702 u120 120),Z2429,Z2429⟩,⟨Z3192,Z7085,Z3192,Z3192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3219,Z7150,(R u65 Z23 65)⟩,⟨Z1030,Z4120,Z1030,Z1030⟩,⟨(R u37 (R u1 Z1678 1) 37),Z4724,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u108 Z2467 108),Z5752,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3333,Z7646,(R u16 (R u8 Z373 8) 16)⟩,⟨(R u8 Z1207 8),Z4280,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u101 Z1894 101),Z5131,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2675,(R (R Z6099 u6 6) u70 70),Z2675,Z2675⟩⟩,⟨⟨Z656,Z3594,Z656,Z656⟩,⟨(R u91 Z1389 91),Z4448,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2112,Z5282,Z2112,Z2112⟩,⟨Z2861,(R (R Z6905 u6 6) u70 70),Z2861,Z2861⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z3813,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1530,Z4588,Z1530,Z1530⟩,⟨(R u101 Z2304 101),Z5474,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3052,(R (R Z6991 u6 6) u70 70),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3260,Z7239,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1097,Z4158,Z1097,Z1097⟩,⟨Z1761,Z5065,Z1761,Z1761⟩,⟨Z2541,Z5841,Z2541,Z2541⟩⟩,⟨⟨Z475,Z3432,Z7694,Z475⟩,⟨Z1229,Z4318,Z1229,Z1229⟩,⟨(R u37 Z1913 37),Z5163,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2700,(R Z6418 u85 85),Z2700,Z2700⟩⟩,⟨⟨(R u16 Z687 16),Z3642,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u91 Z1421 91),Z4486,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2157 108),Z5320,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2916 57),(R (R Z6923 u6 6) u70 70),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z901,Z3839,Z901,Z901⟩,⟨Z1546,Z4622,Z1546,Z1546⟩,⟨Z2352,(R Z5505 u120 120),Z2352,Z2352⟩,⟨(R u57 Z3118 57),(R (R Z7010 u6 6) u70 70),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3277,Z7338,(R u65 Z127 65)⟩,⟨(R (R Z1144 u70 70) u85 85),Z4198,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R (R (R Z1843 u4 4) u44 44) u52 52),Z5085,(R (R (R Z1843 u4 4) u44 44) u52 52),(R (R (R Z1843 u4 4) u44 44) u52 52)⟩,⟨Z2579,(R (R Z6036 u6 6) u70 70),Z2579,Z2579⟩⟩,⟨⟨Z508,Z3495,(R Z7764 u52 52),Z508⟩,⟨Z1307,Z4364,Z1307,Z1307⟩,⟨(R u37 Z1972 37),Z5185,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2774,Z6558,Z2774,Z2774⟩⟩,⟨⟨(R u16 Z733 16),Z3715,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1470,Z4520,Z1470,Z1470⟩,⟨(R u108 Z2252 108),Z5387,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2944 121),(R (R (R Z6955 u6 6) u52 52) u70 70),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z934,Z3877,Z934,Z934⟩,⟨(R u27 Z1572 27),(R Z4658 u120 120),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2389,Z5610,Z2389,Z2389⟩,⟨Z3173,(R (R (R Z7032 u6 6) u52 52) u70 70),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3303,Z7544,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1182,(R Z4238 u120 120),Z1182,Z1182⟩,⟨(R u108 Z1861 108),Z5105,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2606,(R (R Z6068 u6 6) u70 70),Z2606,Z2606⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3543,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1356,Z4414,Z1356,Z1356⟩,⟨(R u8 Z2029 8),(R Z5218 u120 120),(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2811,(R (R Z6887 u6 6) u70 70),Z2811,Z2811⟩⟩,⟨⟨(R u16 Z778 16),Z3756,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1508,Z4552,Z1508,Z1508⟩,⟨(R u108 Z2268 108),Z5433,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2976 121),(R (R Z6972 u6 6) u70 70),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z989,Z4080,Z989,Z989⟩,⟨Z1628,Z4688,Z1628,Z1628⟩,⟨Z2433,Z5706,Z2433,Z2433⟩,⟨Z3196,(R (R Z7103 u52 52) u85 85),Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3239,Z7170,(R u65 Z27 65)⟩,⟨(R u68 Z1034 68),Z4130,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z4732,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2475,(R Z5785 u120 120),Z2475,Z2475⟩⟩,⟨⟨(R u1 Z415 1),Z3382,(R Z7656 u52 52),(R u1 Z415 1)⟩,⟨(R u8 Z1211 8),Z4290,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u101 Z1898 101),Z5136,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2682,Z6162,Z2682,Z2682⟩⟩,⟨⟨Z668,Z3604,Z668,Z668⟩,⟨(R u91 Z1393 91),(R Z4456 u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2137,Z5296,Z2137,Z2137⟩,⟨Z2868,(R (R Z6909 u6 6) u70 70),Z2868,Z2868⟩⟩,⟨⟨(R u16 Z800 16),Z3818,(R u16 Z800 16),(R u16 Z800 16)⟩,⟨Z1534,Z4596,Z1534,Z1534⟩,⟨(R u101 Z2313 101),Z5480,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R (R Z3077 u44 44) u52 52),(R (R Z6996 u6 6) u70 70),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3265,Z7251,(R u65 Z70 65)⟩,⟨Z1104,Z4168,Z1104,Z1104⟩,⟨Z1773,Z5070,Z1773,Z1773⟩,⟨Z2561,(R Z5849 u120 120),Z2561,Z2561⟩⟩,⟨⟨Z482,Z3443,Z7735,Z482⟩,⟨(R Z1249 u120 120),Z4332,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u101 Z1936 101),Z5170,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u37 Z2714 37),Z6460,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z707,Z3661,Z707,Z707⟩,⟨(R u91 Z1425 91),Z4496,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2168,Z5331,Z2168,Z2168⟩,⟨(R u121 Z2931 121),(R (R (R Z6928 u6 6) u52 52) u70 70),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z909,Z3859,Z909,Z909⟩,⟨Z1550,(R Z4634 u120 120),Z1550,Z1550⟩,⟨Z2367,(R Z5528 u120 120),Z2367,Z2367⟩,⟨(R u121 Z3138 121),(R (R Z7014 u6 6) u70 70),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3281,(R Z7394 u52 52),(R u68 Z181 68)⟩,⟨Z1148,Z4208,Z1148,Z1148⟩,⟨(R u108 Z1849 108),Z5089,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2583,(R (R Z6048 u6 6) u70 70),Z2583,Z2583⟩⟩,⟨⟨Z512,Z3512,Z7774,Z512⟩,⟨Z1327,Z4380,Z1327,Z1327⟩,⟨(R u101 Z1986 101),Z5190,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2778,Z6596,Z2778,Z2778⟩⟩,⟨⟨Z763,Z3739,Z763,Z763⟩,⟨(R Z1495 u85 85),Z4528,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u108 Z2256 108),Z5410,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z2948 57),(R (R (R Z6959 u6 6) u70 70) u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u27 Z945 27),Z3882,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1586 91),Z4666,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2404,(R Z5649 u120 120),Z2404,Z2404⟩,⟨Z3180,(R (R Z7036 u6 6) u70 70),Z3180,Z3180⟩⟩⟩,⟨⟨⟨Z300,(R Z3312 u120 120),(R Z7570 u85 85),Z300⟩,⟨Z1194,Z4246,Z1194,Z1194⟩,⟨(R u37 Z1873 37),Z5109,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2621,(R (R Z6072 u6 6) u70 70),Z2621,Z2621⟩⟩,⟨⟨(R u68 Z605 68),Z3568,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u27 Z1374 27),Z4424,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2058 u120 120),Z5233,(R Z2058 u120 120),(R Z2058 u120 120)⟩,⟨Z2827,(R (R Z6891 u6 6) u70 70),Z2827,Z2827⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z3773,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1512,Z4563,Z1512,Z1512⟩,⟨(R u108 Z2272 108),(R Z5450 u120 120),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z2980 121),(R (R Z6977 u6 6) u70 70),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z1013 u4 4) u52 52),Z4094,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨Z1643,Z4698,Z1643,Z1643⟩,⟨(R u16 Z2439 16),(R Z5721 u120 120),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3200,(R Z7114 u52 52),Z3200,Z3200⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37430 ok37430)
