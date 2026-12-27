import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s26522 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211631) (lf 155653) (lf 155653)) (node (lf 122606352326799) (lf 9150539907251877609496) (lf 122606352326799) (lf 122606352326799)) (node (lf 8523358271) (lf 8412724220483030745172) (lf 8523358271) (lf 8523358271)) (node (lf 134155788370084) (lf 84671925010446) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 900803497552822404) (lf 963877533110681628) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 125906229469349) (lf 7896161312436369653788) (lf 125906229469349) (lf 125906229469349)) (node (lf 647245) (lf 12013797408) (lf 647245) (lf 647245)) (node (lf 16980549845) (lf 120956211920916) (lf 16980549845) (lf 16980549845))) (node (node (lf 117108257235077) (lf 1144021519279570988) (lf 117108257235077) (lf 117108257235077)) (node (lf 11745468585) (lf 8412670153098246389800) (lf 11745468585) (lf 11745468585)) (node (lf 134155184283796) (lf 693629116385280008) (lf 134155184283796) (lf 134155184283796)) (node (lf 70926889590881) (lf 891800694129475616) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1286173) (lf 1144024269602144328) (lf 1286173) (lf 1286173)) (node (lf 12416622745) (lf 7084387489496965791790) (lf 12416622745) (lf 12416622745)) (node (lf 139103322218701) (lf 6051252709085342334988) (lf 139103322218701) (lf 139103322218701)) (node (lf 3506485) (lf 990900776652734534) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335435) (lf 3506553) (lf 1335435) (lf 1335435)) (node (lf 35736342749213) (lf 8264852999531353325596) (lf 35736342749213) (lf 35736342749213)) (node (lf 1581121) (lf 9372063005305799114848) (lf 1581121) (lf 1581121)) (node (lf 57731273269289) (lf 103363622961166) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 5167751181) (lf 837756401438113822) (lf 5167751181) (lf 5167751181)) (node (lf 15503532199) (lf 9150620974244193681436) (lf 15503532199) (lf 15503532199)) (node (lf 1925339) (lf 135802974306374) (lf 1925339) (lf 1925339)) (node (lf 113643749955258445950943288) (lf 738675007189975066) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10268893319) (lf 878307492533633076) (lf 10268893319) (lf 10268893319)) (node (lf 1466515) (lf 9372080988917983051816) (lf 1466515) (lf 1466515)) (node (lf 53332287348809) (lf 846751503716155400) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178765) (lf 87969521008672) (lf 3178765) (lf 3178765))) (node (node (lf 51131384602653) (lf 1117010368419266646) (lf 51131384602653) (lf 51131384602653)) (node (lf 1126003273486450842) (lf 9297996781644673400884) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 105784551419033653416149022) (lf 738667312084975628) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3408193) (lf 14898937944) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9463472261) (lf 878297595049787416) (lf 9463472261) (lf 9463472261)) (node (lf 123705863954589) (lf 6420241642551826022428) (lf 123705863954589) (lf 123705863954589)) (node (lf 1728707) (lf 1112467182681440268) (lf 1728707) (lf 1728707)) (node (lf 2023669) (lf 9530310670) (lf 2023669) (lf 2023669))) (node (node (lf 7600842271574514024582) (lf 878297596123529256) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 92919941079177) (lf 8412670147600688250910) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695943) (lf 1466478) (lf 1695943) (lf 1695943)) (node (lf 17114816747) (lf 8191246166121964421146) (lf 17114816747) (lf 17114816747))) (node (node (lf 84628054252200188107210772) (lf 1026922978950807610) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9002857884217955877012) (lf 9298023798844391161900) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103972048106303450790821912) (lf 999873892657643528) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3408153) (lf 990882086565675044) (lf 3408153) (lf 3408153))) (node (node (lf 121508719730843) (lf 1135032459752079460) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570810925) (lf 8486511182484352008250) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690051161) (lf 990868890010189836) (lf 53332690051161) (lf 53332690051161)) (node (lf 3293511) (lf 901224) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208351879) (lf 756690508633669660) (lf 11208351879) (lf 11208351879)) (node (lf 15235080355) (lf 7822257242551085383708) (lf 15235080355) (lf 15235080355)) (node (lf 7896134315035445444742) (lf 12013649934) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2007157) (lf 87970862596116) (lf 2007157) (lf 2007157))) (node (node (lf 46731190542357) (lf 810742500255236140) (lf 46731190542357) (lf 46731190542357)) (node (lf 33538124898341) (lf 7084387486198430908456) (lf 33538124898341) (lf 33538124898341)) (node (lf 14698602707) (lf 7305550239107557474312) (lf 14698602707) (lf 14698602707)) (node (lf 139104999932092) (lf 10335666202) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 32437673631771) (lf 1116998270033264704) (lf 32437673631771) (lf 32437673631771)) (node (lf 2023591) (lf 9371909854331165917228) (lf 2023591) (lf 2023591)) (node (lf 9224371956933029675162) (lf 7305577262904345001996) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3424553) (lf 852010) (lf 3424553) (lf 3424553))) (node (node (lf 8117414157133615890572) (lf 7822194189957278826520) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 139101174472885) (lf 8412670170690432434248) (lf 139101174472885) (lf 139101174472885)) (node (lf 123709958095008) (lf 9396289548) (lf 123709958095008) (lf 123709958095008)) (lf 3211609)))) (node (node (node (node (lf 286739) (lf 3342703) (lf 286739) (lf 286739)) (node (lf 122606218076303) (lf 9298122867041077215256) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228243487) (lf 9298185950421209350228) (lf 4228243487) (lf 4228243487)) (node (lf 57731273482279) (lf 720654011610693646) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 1138699) (lf 1026927927893983260) (lf 1138699) (lf 1138699)) (node (lf 8412526040113757855906) (lf 9150539909450900865052) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12175328519692063703050) (lf 16577232932) (lf 12175328519692063703050) (lf 12175328519692063703050)) (node (lf 16443416757) (lf 9932963860) (lf 16443416757) (lf 16443416757))) (node (node (lf 6641530511650192507012) (lf 900827139535339566) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1433769) (lf 8412724196293774934056) (lf 1433769) (lf 1433769)) (node (lf 103367511405016791359471638) (lf 7305631303900850290696) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162371) (lf 999887084515426336) (lf 3162371) (lf 3162371))) (node (node (lf 51129505521691) (lf 1026937272601968724) (lf 51129505521691) (lf 51129505521691)) (node (lf 12416524441) (lf 9298059828740921819182) (lf 12416524441) (lf 12416524441)) (node (lf 9298167940976811344076) (lf 8117288045344570212364) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 3473719) (lf 122059079008326) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1597603) (lf 3375485) (lf 1597603) (lf 1597603)) (node (lf 4362346527) (lf 6346436651858344083484) (lf 4362346527) (lf 4362346527)) (node (lf 11806492703664705601592) (lf 9371981942711529554020) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 66527500509225) (lf 891790800135438350) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 918828891447050372) (lf 954870333990141982) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 15503581351) (lf 9372062967922403770396) (lf 15503581351) (lf 15503581351)) (node (lf 630797) (lf 135804584968280) (lf 630797) (lf 630797)) (node (lf 136905708437688) (lf 738675009874329626) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10671546503) (lf 1008913530995081268) (lf 10671546503) (lf 10671546503)) (node (lf 93091568025198314593337364) (lf 7084360466799689891884) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106505241) (lf 891787499989942280) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293453) (lf 90165859401764) (lf 3293453) (lf 3293453))) (node (node (lf 51131384569869) (lf 1026943873429831776) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738222026797) (lf 9298167918430513791028) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202833862871) (lf 990868890009813004) (lf 140202833862871) (lf 140202833862871)) (node (lf 3522881) (lf 901208) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074117765) (lf 900827138058944536) (lf 11074117765) (lf 11074117765)) (node (lf 106113677893785) (lf 7822194192156302082076) (lf 106113677893785) (lf 106113677893785)) (node (lf 1459212463857270788) (lf 1112479277309526028) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 2007219) (lf 6051225691885624573972) (lf 2007219) (lf 2007219))) (node (node (lf 2214699017) (lf 900827139132686376) (lf 2214699017) (lf 2214699017)) (node (lf 101716168319113) (lf 9298167906335885885470) (lf 101716168319113) (lf 101716168319113)) (node (lf 13893165199) (lf 16576938094) (lf 13893165199) (lf 13893165199)) (node (lf 16846119099) (lf 990876586591584282) (lf 16846119099) (lf 16846119099))) (node (node (lf 84122774184073) (lf 1135009370007896122) (lf 84122774184073) (lf 84122774184073)) (node (lf 1515699) (lf 8265042159511796252716) (lf 1515699) (lf 1515699)) (node (lf 6376104027) (lf 9127854088) (lf 6376104027) (lf 6376104027)) (node (lf 3162395) (lf 11006902308) (lf 3162395) (lf 3162395))) (node (node (lf 103914654638221) (lf 1117019164512288870) (lf 103914654638221) (lf 103914654638221)) (node (lf 95509714830349899919622172) (lf 9298185936127558189114) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 53332690018337) (lf 76973196640268) (lf 53332690018337) (lf 53332690018337)) (lf 3244363))) (node (node (node (lf 1122313) (lf 783712106397941788) (lf 1122313) (lf 1122313)) (node (lf 55528357437477) (lf 9150422815860589019164) (lf 55528357437477) (lf 55528357437477)) (node (lf 5973286983) (lf 12013699092) (lf 5973286983) (lf 5973286983)) (node (lf 8121131061) (lf 8117414150532183326740) (lf 8121131061) (lf 8121131061))) (node (node (lf 83418980732527781374738436) (lf 864785695783780396) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12684992677) (lf 9150422822457658785832) (lf 12684992677) (lf 12684992677)) (node (lf 6241853525) (lf 78074452492296) (lf 6241853525) (lf 6241853525)) (node (lf 70927023726687) (lf 738678305724858400) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 85232590831888008332066826) (lf 1144019867797536832) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362543157) (lf 9298167914032467279916) (lf 4362543157) (lf 4362543157)) (node (lf 68725987057693) (lf 81373255860236) (lf 68725987057693) (lf 68725987057693)) (node (lf 3244331) (lf 990895278289256508) (lf 3244331) (lf 3244331))) (node (node (lf 18144022421519) (lf 7379562404179991855128) (lf 18144022421519) (lf 18144022421519)) (node (lf 103915996946589) (lf 9150548940839411433544) (lf 103915996946589) (lf 103915996946589)) (node (lf 15504023779) (lf 7305577264003856629774) (lf 15504023779) (lf 15504023779)) (lf 3277149)))) (node (node (node (node (lf 1204357) (lf 3506547) (lf 1204357) (lf 1204357)) (node (lf 8191075032088930599054) (lf 9371954879332323426328) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953575583) (lf 9150593984532266614870) (lf 12953575583) (lf 12953575583)) (node (lf 1108012517094375590) (lf 8117306060842591354894) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 352267) (lf 1134992877333479452) (lf 352267) (lf 352267)) (node (lf 8412526040113757855876) (lf 8412724189696705167388) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1925325) (lf 2023466) (lf 1925325) (lf 1925325)) (node (lf 974935) (lf 81372451291156) (lf 974935) (lf 974935))) (node (node (lf 7822230220957683957892) (lf 1008913530592428078) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1581229) (lf 8486529186987256873000) (lf 1581229) (lf 1581229)) (node (lf 1108007568553951382) (lf 738665111585325064) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3326211) (lf 87969520877600) (lf 3326211) (lf 3326211))) (node (node (lf 33537051025421) (lf 1135023663659057236) (lf 33537051025421) (lf 33537051025421)) (node (lf 1531963) (lf 8412724199592309817390) (lf 1531963) (lf 1531963)) (node (lf 9298154428528259072156) (lf 720652914783420428) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3391803) (lf 13288456262) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483101701) (lf 3506557) (lf 2483101701) (lf 2483101701)) (node (lf 4362346525) (lf 7822176177757792567324) (lf 4362346525) (lf 4362346525)) (node (lf 106115691421857) (lf 639585921863368712) (lf 106115691421857) (lf 106115691421857)) (node (lf 7449960491) (lf 9530179598) (lf 7449960491) (lf 7449960491))) (node (node (lf 2080497671) (lf 1026907585788018718) (lf 2080497671) (lf 2080497671)) (node (lf 57727112224777) (lf 7895981169550786134046) (lf 57727112224777) (lf 57727112224777)) (node (lf 14832738445) (lf 16577691740) (lf 14832738445) (lf 14832738445)) (node (lf 2056315) (lf 10335109146) (lf 2056315) (lf 2056315))) (node (node (lf 1253401) (lf 1135014320561684532) (lf 1253401) (lf 1253401)) (node (lf 103915996881045) (lf 7084387488397454164012) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526426865737) (lf 999873890375893000) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326223) (lf 846766896878944292) (lf 3326223) (lf 3326223))) (node (node (lf 88521223397517) (lf 1135030260728823904) (lf 88521223397517) (lf 88521223397517)) (node (lf 68723570860085) (lf 9150485882748046737466) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699579551) (lf 846753701665669132) (lf 140202699579551) (lf 140202699579551)) (node (lf 3227973) (lf 14764802140) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4764852231) (lf 1026904287253135384) (lf 4764852231) (lf 4764852231)) (node (lf 864779649745649816) (lf 9150359765465805717532) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1630279) (lf 1112510063635562508) (lf 1630279) (lf 1630279)) (node (lf 2023603) (lf 8117261028144852451348) (lf 2023603) (lf 2023603))) (node (node (lf 1812111379) (lf 1008913530189774888) (lf 1812111379) (lf 1812111379)) (node (lf 32438613270563) (lf 8412490009113151242280) (lf 32438613270563) (lf 32438613270563)) (node (lf 1679561) (lf 6936606350433440595976) (lf 1679561) (lf 1679561)) (node (lf 70926889361469) (lf 84670985994266) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 101715094446217) (lf 954868683447631936) (lf 101715094446217) (lf 101715094446217)) (node (lf 2023609) (lf 9298059827641410191404) (lf 2023609) (lf 2023609)) (node (lf 14832853203) (lf 639588118806249484) (lf 14832853203) (lf 14832853203)) (node (lf 3293467) (lf 108858631045162) (lf 3293467) (lf 3293467))) (node (node (lf 121506572181645) (lf 1144050654123114616) (lf 121506572181645) (lf 121506572181645)) (node (lf 103916399665325) (lf 8486403099391829803072) (lf 103916399665325) (lf 103916399665325)) (node (lf 70925010313249) (lf 120955675049996) (lf 70925010313249) (lf 70925010313249)) (lf 3162451))) (node (node (node (lf 40134926082057) (lf 878304192388087836) (lf 40134926082057) (lf 40134926082057)) (node (lf 88255274414894044227608610) (lf 7822320292945868685340) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 48933166964745) (lf 1112510064575086618) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852564565) (lf 891794097059708948) (lf 7852564565) (lf 7852564565))) (node (node (lf 83418980840616371656237060) (lf 954870334929666092) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 103365704188044) (lf 9371810772940340330536) (lf 103365704188044) (lf 103365704188044)) (node (lf 6241820693) (lf 8117233999950018412552) (lf 6241820693) (lf 6241820693)) (node (lf 1148555360443547838) (lf 999887084515049504) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 120407194837147) (lf 1008916280780783688) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362543145) (lf 9298185928430976794668) (lf 4362543145) (lf 4362543145)) (node (lf 105181121531399715726983196) (lf 693631311247785996) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 3359023) (lf 122058407919676) (lf 3359023) (lf 3359023))) (node (node (lf 86441664369572614550765582) (lf 8265042148516679974936) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 7084401006900703232156) (lf 8486529204579442917448) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15504007331) (lf 666610817155891214) (lf 15504007331) (lf 15504007331)) (lf 3244383)))) (node (node (node (node (lf 1204359) (lf 3408249) (lf 1204359) (lf 1204359)) (node (lf 8191210140077751713934) (lf 9372080980121890029592) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325179) (lf 9150621011627589025888) (lf 17114325179) (lf 17114325179)) (node (lf 57731273498697) (lf 78072305238030) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1155085) (lf 878294296917508126) (lf 1155085) (lf 1155085)) (node (lf 6912598055) (lf 8486529180390187106332) (lf 6912598055) (lf 6912598055)) (node (lf 1925327) (lf 1112510066856788028) (lf 1925327) (lf 1925327)) (node (lf 2023639) (lf 720660609754202138) (lf 2023639) (lf 2023639))) (node (node (lf 5838675991) (lf 1116999921649516590) (lf 5838675991) (lf 5838675991)) (node (lf 483379) (lf 9150620980841263448104) (lf 483379) (lf 483379)) (node (lf 53332287348821) (lf 891787497708011528) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178761) (lf 990879887542419488) (lf 3178761) (lf 3178761))) (node (node (lf 33537319477269) (lf 1026938372113596502) (lf 33537319477269) (lf 33537319477269)) (node (lf 105016045559963) (lf 9371972905825460846638) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690001951) (lf 8117306059743079727116) (lf 53332690001951) (lf 53332690001951)) (node (lf 3277117) (lf 120953259130968) (lf 3277117) (lf 3277117)))) (node (node (node (lf 106501) (lf 878287699444989976) (lf 106501) (lf 106501)) (node (lf 6510092321) (lf 8486258964412544385052) (lf 6510092321) (lf 6510092321)) (node (lf 12953559201) (lf 98415418343432) (lf 12953559201) (lf 12953559201)) (node (lf 13503516619794991923246) (lf 990869991937769486) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 783713206178758790) (lf 1135014319085289502) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 89464347826474012186542088) (lf 9371720695450234617886) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 5302181903) (lf 16577708126) (lf 5302181903) (lf 5302181903)) (node (lf 17114833147) (lf 846761399320805402) (lf 17114833147) (lf 17114833147))) (node (node (lf 48929945329673) (lf 954870335869190202) (lf 48929945329673) (lf 48929945329673)) (node (lf 6936804533563976614036) (lf 9150422824656682041388) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526963769369) (lf 990866691792273416) (lf 66526963769369) (lf 66526963769369)) (node (lf 3277077) (lf 990882084149723172) (lf 3277077) (lf 3277077))) (node (node (lf 103914386186389) (lf 1035953267949748324) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738221977645) (lf 8486457139288823463994) (lf 35738221977645) (lf 35738221977645)) (node (lf 9371954918371161129118) (lf 891789697939456012) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3162439) (lf 120954869891164) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10134560903) (lf 1135014318682636312) (lf 10134560903) (lf 10134560903)) (node (lf 1008911880453062808) (lf 8264925057125391384604) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12027736546106405347334) (lf 666610813599121422) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1859795) (lf 6936696429023057936404) (lf 1859795) (lf 1859795))) (node (node (lf 7748434236364146507923) (lf 1116999921246863400) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 90068884532267570048622602) (lf 8486285992607378423848) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5839167571) (lf 76974940848136) (lf 5839167571) (lf 5839167571)) (node (lf 139105067049149) (lf 990876589007536154) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 828750302635278484) (lf 1008913531800387648) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1564839) (lf 8486457131592242069548) (lf 1564839) (lf 1564839)) (node (lf 16846151899) (lf 5682263784414951669772) (lf 16846151899) (lf 16846151899)) (node (lf 3178785) (lf 6980042794) (lf 3178785) (lf 3178785))) (node (node (lf 8117288054694580748428) (lf 7379409281792660979736) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 139100906021037) (lf 9298167925027583557696) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101321437) (lf 9396092940) (lf 15101321437) (lf 15101321437)) (lf 3408215))) (node (node (node (lf 110511187370117) (lf 900827138327379996) (lf 110511187370117) (lf 110511187370117)) (node (lf 99517145063587) (lf 8486403079600620503068) (lf 99517145063587) (lf 99517145063587)) (node (lf 7047028745) (lf 1112479278651703328) (lf 7047028745) (lf 7047028745)) (node (lf 16712114405) (lf 81370840498196) (lf 16712114405) (lf 16712114405))) (node (node (lf 117110136283283) (lf 1026927928967725100) (lf 117110136283283) (lf 117110136283283)) (node (lf 11142328850567594852390) (lf 9150485872852442087464) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 120960574963860) (lf 6051225685288554807304) (lf 120960574963860) (lf 120960574963860)) (node (lf 70927023841345) (lf 8117414157129253093408) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 8043492070650799079562) (lf 1117002668079775816) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8120639529) (lf 9371981911925203976236) (lf 8120639529) (lf 8120639529)) (node (lf 139103322218715) (lf 8191048000041778364428) (lf 139103322218715) (lf 139103322218715)) (node (lf 3375413) (lf 990900775847395398) (lf 3375413) (lf 3375413))) (node (node (lf 122606352326811) (lf 9371846792941266337816) (lf 122606352326811) (lf 122606352326811)) (node (lf 9298023808193998979228) (lf 9298194951023394340936) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7047258149) (lf 6051225688587089690638) (lf 7047258149) (lf 7047258149)) (lf 3490145))))) (node (node (node (node (node (lf 286725) (lf 3260783) (lf 286725) (lf 286725)) (node (lf 122608365609119) (lf 9298113859841822457880) (lf 122608365609119) (lf 122608365609119)) (node (lf 4228341807) (lf 9150593983432754987092) (lf 4228341807) (lf 4228341807)) (node (lf 134155788370084) (lf 693632416530776078) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 900812293645844612) (lf 1008892087766876188) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 125906229502117) (lf 8265096193911231774748) (lf 125906229502117) (lf 125906229502117)) (node (lf 745549) (lf 16577200160) (lf 745549) (lf 745549)) (node (lf 16980549813) (lf 990873290472652820) (lf 16980549813) (lf 16980549813))) (node (node (lf 117110136316053) (lf 878300895061114926) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953444525) (lf 9298113868637915480104) (lf 12953444525) (lf 12953444525)) (node (lf 1761367) (lf 84671522357256) (lf 1761367) (lf 1761367)) (node (lf 70926889590849) (lf 108862389141536) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 18143888236565) (lf 963886881576763476) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711622837) (lf 9150422825756193669166) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218653) (lf 720652909012058124) (lf 139103322218653) (lf 139103322218653)) (node (lf 3359031) (lf 120959567364166) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597579) (lf 3539321) (lf 1597579) (lf 1597579)) (node (lf 2214846489) (lf 8412426952121298173980) (lf 2214846489) (lf 2214846489)) (node (lf 70922862567457) (lf 9372081019704308629600) (lf 70922862567457) (lf 70922862567457)) (node (lf 66527500738633) (lf 891790797451083790) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81000834017453136196747268) (lf 864777999202385950) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11745419427) (lf 9298194926834138529820) (lf 11745419427) (lf 11745419427)) (node (lf 1794187) (lf 13289021510) (lf 1794187) (lf 1794187)) (node (lf 113643749955258445950812216) (lf 8191093043734633545754) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14429659287) (lf 900827139937992756) (lf 14429659287) (lf 14429659287)) (node (lf 1482805) (lf 8412499018511429255212) (lf 1482805) (lf 1482805)) (node (lf 66526963769431) (lf 103363220307976) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195149) (lf 10738319392) (lf 3195149) (lf 3195149))) (node (node (lf 33537050976269) (lf 1135024766928781398) (lf 33537050976269) (lf 33537050976269)) (node (lf 1126004372998078618) (lf 8265006135112823734324) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 105785658228184424664121374) (lf 738667313292935180) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3440961) (lf 122053173428312) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000343173) (lf 878300893584719896) (lf 10000343173) (lf 10000343173)) (node (lf 106113677910169) (lf 6862963500321660567580) (lf 106113677910169) (lf 106113677910169)) (node (lf 1859779) (lf 806229005090111500) (lf 1859779) (lf 1859779)) (node (lf 2056437) (lf 9530359822) (lf 2056437) (lf 2056437))) (node (node (lf 1006739465) (lf 878300894658461736) (lf 1006739465) (lf 1006739465)) (node (lf 11342766217) (lf 9298113863140357341214) (lf 11342766217) (lf 11342766217)) (node (lf 1827023) (lf 2023534) (lf 1827023) (lf 1827023)) (node (lf 17114816731) (lf 108861986488346) (lf 17114816731) (lf 17114816731))) (node (node (lf 84628054252200188107210760) (lf 1026927929907249210) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 466983) (lf 9371810775139363586092) (lf 466983) (lf 466983)) (node (lf 103972048137830297584074776) (lf 9127657480) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3424537) (lf 122056797306916) (lf 3424537) (lf 3424537))) (node (node (lf 88521223348365) (lf 1135032463510175844) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570810909) (lf 9150593969139103825978) (lf 68723570810909) (lf 68723570810909)) (node (lf 70925010329693) (lf 999876089399148556) (lf 70925010329693) (lf 70925010329693)) (node (lf 3342663) (lf 1048680) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355835527) (lf 878294296783290396) (lf 13355835527) (lf 13355835527)) (node (lf 1017911383462019235) (lf 8264979100320919928860) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8486430125394151096454) (lf 16577052686) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389599349) (lf 8117306064141126238228) (lf 8389599349) (lf 8389599349))) (node (node (lf 46732801155093) (lf 878300894926897196) (lf 46732801155093) (lf 46732801155093)) (node (lf 24741897609229) (lf 7379535391378320605224) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134419) (lf 639585919782993928) (lf 14430134419) (lf 14430134419)) (node (lf 1139548161054572732) (lf 10335813658) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 32437673615379) (lf 1116999922857476160) (lf 32437673615379) (lf 32437673615379)) (node (lf 2023575) (lf 8412724198492798189612) (lf 2023575) (lf 2023575)) (node (lf 1810525) (lf 666609716570521612) (lf 1810525) (lf 1810525)) (node (lf 3457321) (lf 901162) (lf 3457321) (lf 3457321))) (node (node (lf 1302559) (lf 8412490000317058220056) (lf 1302559) (lf 1302559)) (node (lf 106115557073053) (lf 9150539933640156676168) (lf 106115557073053) (lf 106115557073053)) (node (lf 1859683) (lf 76974404780044) (lf 1859683) (lf 1859683)) (lf 3277145)))) (node (node (node (node (lf 9518673074317735018500) (lf 3482023) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 122606218043535) (lf 9371909843336049639448) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341855) (lf 9371972926716181774420) (lf 8523341855) (lf 8523341855)) (node (lf 61029942616135) (lf 87970459942926) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 106507) (lf 1035935127148740636) (lf 106507) (lf 106507)) (node (lf 8412490009117514285188) (lf 9298113862040845713436) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1695949) (lf 16576610346) (lf 1695949) (lf 1695949)) (node (lf 991351) (lf 81372451242004) (lf 991351) (lf 991351))) (node (node (lf 7822122132367603810436) (lf 954870335063883822) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1581231) (lf 9150593959243499175976) (lf 1581231) (lf 1581231)) (node (lf 103367511432038939215052822) (lf 720650713075810312) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3227907) (lf 87967910264864) (lf 3227907) (lf 3227907))) (node (node (lf 15944730714125) (lf 1035944475614822484) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622825) (lf 9371846805035894243374) (lf 16711622825) (lf 16711622825)) (node (lf 8265136760400524181660) (lf 8191075021639542636556) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3506487) (lf 13288407110) (lf 3506487) (lf 3506487)))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6509830175) (lf 6420223628153316507676) (lf 6509830175) (lf 6509830175)) (node (lf 96718788228421268288241696) (lf 9298276031209849946212) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282196222757368004680) (lf 990869989521817614) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 918828892453707914) (lf 963877533244899358) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 15503515783) (lf 7895963155152276619294) (lf 15503515783) (lf 15503515783)) (node (lf 6241755149) (lf 16576741464) (lf 6241755149) (lf 6241755149)) (node (lf 136905708437688) (lf 846761396367867930) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14429708439) (lf 1026919680415924276) (lf 14429708439) (lf 14429708439)) (node (lf 103916265447589) (lf 8264952087519248678956) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526426882073) (lf 108860778528776) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326221) (lf 990882084149346340) (lf 3326221) (lf 3326221))) (node (node (lf 85837127663781805736280084) (lf 1035951072684589152) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738222026781) (lf 9298023806540972556346) (lf 35738222026781) (lf 35738222026781)) (node (lf 123710025162911) (lf 76972793610252) (lf 123710025162911) (lf 123710025162911)) (node (lf 3547567) (lf 1048664) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 954870333587488792) (lf 11074183301) (lf 11074183301)) (node (lf 123705863938201) (lf 8264916049926136627228) (lf 123705863938201) (lf 123705863938201)) (node (lf 1459221259950292996) (lf 135799081615372) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 2056439) (lf 6936669407425293664276) (lf 2056439) (lf 2056439))) (node (node (lf 149535728975884) (lf 954855489308098600) (lf 149535728975884) (lf 149535728975884)) (node (lf 12416524425) (lf 9298185920734395400222) (lf 12416524425) (lf 12416524425)) (node (lf 14966972559) (lf 5460866824533992112136) (lf 14966972559) (lf 14966972559)) (node (lf 9372081034554964132026) (lf 999883785980543002) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 88520954929289) (lf 1135014320964337722) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564857) (lf 8412616112101741101100) (lf 1564857) (lf 1564857)) (node (lf 6241869851) (lf 5682236762817187397644) (lf 6241869851) (lf 6241869851)) (node (lf 3195163) (lf 103361072824362) (lf 3195163) (lf 3195163))) (node (node (lf 121506840682637) (lf 1135033563021803622) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115557187765) (lf 9371972912422530613306) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010329633) (lf 76974404599820) (lf 70925010329633) (lf 70925010329633)) (lf 3260747))) (node (node (node (lf 2751668233) (lf 878297595318222876) (lf 2751668233) (lf 2751668233)) (node (lf 55528894308389) (lf 9371783744745506291740) (lf 55528894308389) (lf 55528894308389)) (node (lf 7047028807) (lf 16577101844) (lf 7047028807) (lf 7047028807)) (node (lf 8389566565) (lf 103364025614356) (lf 8389566565) (lf 8389566565))) (node (node (lf 83418980840616371656237074) (lf 878307491996762156) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 11611185293) (lf 9297996775047603634216) (lf 11611185293) (lf 11611185293)) (node (lf 51133264076821) (lf 6051198663690790535176) (lf 51133264076821) (lf 51133264076821)) (node (lf 115457138711704186634616894) (lf 8117306070738196004896) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 85232590957989897477251082) (lf 1144021520621748288) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 3825639465) (lf 9371954890327439704108) (lf 3825639465) (lf 3825639465)) (node (lf 68725718556701) (lf 666609719254876172) (lf 68725718556701) (lf 68725718556701)) (node (lf 3260715) (lf 12617187388) (lf 3260715) (lf 3260715))) (node (node (lf 52229017165839) (lf 9371810764144247308312) (lf 52229017165839) (lf 52229017165839)) (node (lf 139100905971885) (lf 9371909869724328706120) (lf 139100905971885) (lf 139100905971885)) (node (lf 15772459235) (lf 666610816082149390) (lf 15772459235) (lf 15772459235)) (lf 3342685)))) (node (node (node (node (lf 1335429) (lf 3539315) (lf 1335429) (lf 1335429)) (node (lf 8191210140627843104918) (lf 8486529178191163850776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114341567) (lf 9371954913417183887446) (lf 17114341567) (lf 17114341567)) (node (lf 135255433986214) (lf 90169483231246) (lf 135255433986214) (lf 135255433986214))) (node (node (lf 1155211) (lf 1135014318951071772) (lf 1155211) (lf 1155211)) (node (lf 1368103) (lf 8486511165991677591580) (lf 1368103) (lf 1368103)) (node (lf 1679499) (lf 16576938026) (lf 1679499) (lf 1679499)) (node (lf 2040055) (lf 6936696432321592819738) (lf 2040055) (lf 2040055))) (node (node (lf 7822230220957885309060) (lf 1026916381881040942) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1581225) (lf 9150611973642008690728) (lf 1581225) (lf 1581225)) (node (lf 1108003719927611542) (lf 8117306057544056471560) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3514795) (lf 8191345248612301635616) (lf 3514795) (lf 3514795))) (node (node (lf 51129237069837) (lf 1135023667417153620) (lf 51129237069837) (lf 51129237069837)) (node (lf 33539064422427) (lf 9150593962542034059310) (lf 33539064422427) (lf 33539064422427)) (node (lf 9298167940976408625308) (lf 6936714439023520940044) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3440955) (lf 13288603718) (lf 3440955) (lf 3440955)))) (node (node (node (lf 73733) (lf 3359103) (lf 73733) (lf 73733)) (node (lf 6509830173) (lf 7895963154052764991516) (lf 6509830173) (lf 6509830173)) (node (lf 12953575585) (lf 720650710592782344) (lf 12953575585) (lf 12953575585)) (node (lf 16779141346) (lf 78073916227598) (lf 16779141346) (lf 16779141346))) (node (node (lf 3154370575) (lf 1026927928028200990) (lf 3154370575) (lf 3154370575)) (node (lf 10920724715757726105608) (lf 8264916051025648255006) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1695823) (lf 135804451029084) (lf 1695823) (lf 1695823)) (node (lf 8523849851) (lf 7305757414586021543962) (lf 8523849851) (lf 8523849851))) (node (node (lf 48929945346069) (lf 1144021519816441908) (lf 48929945346069) (lf 48929945346069)) (node (lf 134702859460773) (lf 7379535393577343860780) (lf 134702859460773) (lf 134702859460773)) (node (lf 66526426865689) (lf 74773770731528) (lf 66526426865689) (lf 66526426865689)) (node (lf 3457297) (lf 103365099356196) (lf 3457297) (lf 3457297))) (node (node (lf 103914654638235) (lf 1135030264486920288) (lf 103914654638235) (lf 103914654638235)) (node (lf 33539064438813) (lf 9298059835337991585850) (lf 33539064438813) (lf 33539064438813)) (node (lf 9371954918371161194702) (lf 8117414146134136815628) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3260741) (lf 120954869842012) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764917767) (lf 1026927927625547800) (lf 4764917767) (lf 4764917767)) (node (lf 1008894837821505688) (lf 9297933718055750565916) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 56630687899719) (lf 135799082123276) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056419) (lf 693635713455046676) (lf 2056419) (lf 2056419))) (node (node (lf 10134659219) (lf 1026913083346157608) (lf 10134659219) (lf 10134659219)) (node (lf 58827831877675) (lf 8486276985408123666472) (lf 58827831877675) (lf 58827831877675)) (node (lf 1843405) (lf 630578720528236552) (lf 1843405) (lf 1843405)) (node (lf 14020102025499227619388) (lf 8191345245313766752282) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 101715631349897) (lf 954870336271843392) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564851) (lf 9371846803936382615596) (lf 1564851) (lf 1564851)) (node (lf 16846135515) (lf 639588119879991308) (lf 16846135515) (lf 16846135515)) (node (lf 3326235) (lf 13288128554) (lf 3326235) (lf 3326235))) (node (node (lf 121508719730837) (lf 1144050657881211000) (lf 121508719730837) (lf 121508719730837)) (node (lf 103916399665309) (lf 9298059838636526469184) (lf 103916399665309) (lf 103916399665309)) (node (lf 70925010280481) (lf 990868892426141708) (lf 70925010280481) (lf 70925010280481)) (lf 3375445))) (node (node (node (lf 79791760605869319544422404) (lf 864776899690758172) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 88255274378863047984037892) (lf 7896107269240841109532) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259986953) (lf 10335182874) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564533) (lf 108861583835156) (lf 7852564533) (lf 7852564533))) (node (node (lf 99516071190675) (lf 1008900883859898412) (lf 99516071190675) (lf 99516071190675)) (node (lf 1433647) (lf 7822320299542938452008) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632852) (lf 666607518621007880) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204243140798) (lf 87967909888032) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 120409073885339) (lf 1026930675532202056) (lf 120409073885339) (lf 120409073885339)) (node (lf 4362543129) (lf 9371972904725949218860) (lf 4362543129) (lf 4362543129)) (node (lf 105181121531399715726917660) (lf 6936669403027247153164) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 3408175) (lf 12617318460) (lf 3408175) (lf 3408175))) (node (node (lf 88521357615255) (lf 8412616101106624823320) (lf 88521357615255) (lf 88521357615255)) (node (lf 9298023808194401697964) (lf 9150611991234194735176) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1876069) (lf 81373390077966) (lf 1876069) (lf 1876069)) (lf 3277151)))) (node (node (node (node (lf 1335431) (lf 3424633) (lf 1335431) (lf 1335431)) (node (lf 1318945) (lf 6198817663272125448220) (lf 1318945) (lf 1318945)) (node (lf 12819226783) (lf 9298194964217533874272) (lf 12819226783) (lf 12819226783)) (node (lf 57731273498665) (lf 9529802766) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 3020005381) (lf 774706006654812190) (lf 3020005381) (lf 3020005381)) (node (lf 11342766243) (lf 9150611967044938924060) (lf 11342766243) (lf 11342766243)) (node (lf 1695883) (lf 135802303348796) (lf 1695883) (lf 1695883)) (node (lf 2039929) (lf 87971265249306) (lf 2039929) (lf 2039929))) (node (node (lf 5838725143) (lf 1135014320159031342) (lf 5838725143) (lf 5838725143)) (node (lf 1482931) (lf 9298194933431208296488) (lf 1482931) (lf 1482931)) (node (lf 48934106603593) (lf 74772696612872) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211529) (lf 122056528871456) (lf 3211529) (lf 3211529))) (node (node (lf 51129505521685) (lf 1026938375871692886) (lf 51129505521685) (lf 51129505521685)) (node (lf 855787295844221082) (lf 9150620984139798331438) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825498701855) (lf 8191093036038052151308) (lf 69825498701855) (lf 69825498701855)) (node (lf 3309885) (lf 14764703832) (lf 3309885) (lf 3309885)))) (node (node (node (lf 2483200005) (lf 711652313336627224) (lf 2483200005) (lf 2483200005)) (node (lf 87046201075363972919820312) (lf 9150341751067296202780) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 12953526433) (lf 135798813687816) (lf 12953526433) (lf 12953526433)) (node (lf 13503584176538449985582) (lf 999877189581914126) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 927828394254614662) (lf 1144001176099864606) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 10920940896786378440712) (lf 8264925058224903012382) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 7449862223) (lf 1466472) (lf 7449862223) (lf 7449862223)) (node (lf 16980599019) (lf 103364428267546) (lf 16980599019) (lf 16980599019))) (node (node (lf 48930482233353) (lf 963877535123947578) (lf 48930482233353) (lf 48930482233353)) (node (lf 9002857885867424759972) (lf 9297996777246626889772) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426767385) (lf 120955406614536) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293461) (lf 11006574628) (lf 3293461) (lf 3293461))) (node (node (lf 121506572230805) (lf 1035953271707844708) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723839311925) (lf 9150539925943575281722) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371954918370892693662) (lf 891789699013197836) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3211591) (lf 14899019870) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208302727) (lf 1144021517937393688) (lf 11208302727) (lf 11208302727)) (node (lf 2885984291) (lf 8412499009715336232988) (lf 2885984291) (lf 2885984291)) (node (lf 127008023060679) (lf 666610818162524174) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859763) (lf 720657310145576980) (lf 1859763) (lf 1859763))) (node (node (lf 1220629) (lf 1134999474403246120) (lf 1220629) (lf 1220629)) (node (lf 90068884532266470469812234) (lf 6862999535715749363752) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12470404365078758055954) (lf 630578723212591112) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 139104664395965) (lf 122056126218266) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 828746454143238280) (lf 1026926277485690944) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564823) (lf 9150539918246993887276) (lf 1564823) (lf 1564823)) (node (lf 14967070875) (lf 5903624713299868942348) (lf 14967070875) (lf 14967070875)) (node (lf 3227941) (lf 720938) (lf 3227941) (lf 3227941))) (node (node (lf 8117414157133615939732) (lf 9297870665461944008728) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 139100906021021) (lf 9371954901322555981888) (lf 139100906021021) (lf 139100906021021)) (node (lf 123710025212065) (lf 76973196771340) (lf 123710025212065) (lf 123710025212065)) (lf 3424599))) (node (node (node (lf 110512261111941) (lf 954848892238331932) (lf 110512261111941) (lf 110512261111941)) (node (lf 99517413499043) (lf 9150485866255372320796) (lf 99517413499043) (lf 99517413499043)) (node (lf 57730333745161) (lf 1112492472791433248) (lf 57730333745161) (lf 57730333745161)) (node (lf 16712114389) (lf 9932832788) (lf 16712114389) (lf 16712114389))) (node (node (lf 99516339658901) (lf 1116987274916986924) (lf 99516339658901) (lf 99516339658901)) (node (lf 11745419407) (lf 9298059825442386935848) (lf 11745419407) (lf 11745419407)) (node (lf 1098999269653364884) (lf 6936669400828223897608) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 70927023808609) (lf 846764697855688736) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 8043618172539944263818) (lf 1117002671837872200) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8120639513) (lf 9298276000423524368428) (lf 8120639513) (lf 8120639513)) (node (lf 139103053766813) (lf 693631315408535564) (lf 139103053766813) (lf 139103053766813)) (node (lf 3391797) (lf 108858631192646) (lf 3391797) (lf 3391797))) (node (node (lf 88521357582479) (lf 7896161310237346398232) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362592315) (lf 9372081006510169096264) (lf 4362592315) (lf 4362592315)) (node (lf 16376439010) (lf 693632413846421518) (lf 16376439010) (lf 16376439010)) (lf 3514795))))) (node (node (node (node (node (lf 90119) (lf 3285391) (lf 90119) (lf 90119)) (node (lf 87421577519247) (lf 8265105198911463276568) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228341791) (lf 9298167936022699835476) (lf 4228341791) (lf 4228341791)) (node (lf 16376438948) (lf 720654008523685902) (lf 16376438948) (lf 16376438948))) (node (node (lf 900812294652502150) (lf 1008913529384468508) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 125906229436549) (lf 8412670146501176623132) (lf 125906229436549) (lf 125906229436549)) (node (lf 876621) (lf 135800692736036) (lf 876621) (lf 876621)) (node (lf 16443547861) (lf 122055723565076) (lf 16443547861) (lf 16443547861))) (node (node (lf 99516339626117) (lf 878304193596047406) (lf 99516339626117) (lf 99516339626117)) (node (lf 1433773) (lf 8265105207707556298792) (lf 1433773) (lf 1433773)) (node (lf 52232775721031) (lf 720650709988802568) (lf 52232775721031) (lf 52232775721031)) (node (lf 70926889394241) (lf 891800695740088352) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 18143888236557) (lf 1008922874092453972) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526425) (lf 8486367060699206123566) (lf 12953526425) (lf 12953526425)) (node (lf 139103053717661) (lf 6936696424625011425292) (lf 139103053717661) (lf 139103053717661)) (node (lf 3408183) (lf 990900778263347270) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 35736342749209) (lf 9150296715071022415900) (lf 35736342749209) (lf 35736342749209)) (node (lf 70922862534689) (lf 9150621013826612281444) (lf 70922862534689) (lf 70922862534689)) (node (lf 66527500738601) (lf 891790798524825614) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 774704907278172292) (lf 878307491057238046) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 15503515811) (lf 9371981903129110954012) (lf 15503515811) (lf 15503515811)) (node (lf 8634058124478226382986) (lf 16577511494) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 113643491687329514818043960) (lf 90170288537626) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10671546515) (lf 954870335466537012) (lf 10671546515) (lf 10671546515)) (node (lf 33538661720085) (lf 9150368781461153497132) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332287348761) (lf 891787498916200456) (lf 53332287348761) (lf 53332287348761)) (node (lf 3244301) (lf 10738466848) (lf 3244301) (lf 3244301))) (node (node (lf 51129237020685) (lf 1144031966183538774) (lf 51129237020685) (lf 51129237020685)) (node (lf 1548349) (lf 9298023803242437673012) (lf 1548349) (lf 1548349)) (node (lf 105785658228184424395685918) (lf 846753699786473484) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3473729) (lf 852056) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074084997) (lf 878304192119652376) (lf 11074084997) (lf 11074084997)) (node (lf 123705863954585) (lf 7084324429206577840156) (lf 123705863954585) (lf 123705863954585)) (node (lf 6778691657) (lf 1112473779751305228) (lf 6778691657) (lf 6778691657)) (node (lf 2007267) (lf 9530507278) (lf 2007267) (lf 2007267))) (node (node (lf 2214715405) (lf 878304193193394216) (lf 2214715405) (lf 2214715405)) (node (lf 12416524453) (lf 8486466131094915432478) (lf 12416524453) (lf 12416524453)) (node (lf 1695887) (lf 1466496) (lf 1695887) (lf 1695887)) (node (lf 17114816699) (lf 891797395997245466) (lf 17114816699) (lf 17114816699))) (node (node (lf 84628054252200188107194376) (lf 1116994971498381370) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 466967) (lf 7822320301741961707564) (lf 466967) (lf 466967)) (node (lf 103972048137830297449857048) (lf 74775381475336) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3473689) (lf 11006705700) (lf 3473689) (lf 3473689))) (node (node (lf 103914654638229) (lf 1144039659006836836) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723570745373) (lf 8486529196882861523002) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332690051105) (lf 76972793987084) (lf 53332690051105) (lf 53332690051105)) (node (lf 3162443) (lf 1048686) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13355901063) (lf 774704907143184412) (lf 13355901063) (lf 13355901063)) (node (lf 1351717) (lf 8412553052910864777244) (lf 1351717) (lf 1351717)) (node (lf 8486466157489704943750) (lf 806234503185203220) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121131109) (lf 90169885884436) (lf 8121131109) (lf 8121131109))) (node (node (lf 46732801187861) (lf 837764098019508268) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538124898317) (lf 8412553059507934543912) (lf 33538124898317) (lf 33538124898317)) (node (lf 8043744303020015894674) (lf 8117206978352254140424) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104597278908) (lf 738678302637850656) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 50031738740763) (lf 1135012668542779456) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653869361316282518) (lf 8486511174787770613804) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725987057749) (lf 8117234002149041668108) (lf 68725987057749) (lf 68725987057749)) (node (lf 3162411) (lf 1048618) (lf 3162411) (lf 3162411))) (node (node (lf 18144022454287) (lf 9371756720948718764056) (lf 18144022454287) (lf 18144022454287)) (node (lf 139101174472877) (lf 8265105225299742343240) (lf 139101174472877) (lf 139101174472877)) (node (lf 6913040483) (lf 5682263785514463297550) (lf 6913040483) (lf 6913040483)) (lf 3178845)))) (node (node (node (node (lf 1106053) (lf 3359091) (lf 1106053) (lf 1106053)) (node (lf 122608365592719) (lf 8486511163792654336024) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953575611) (lf 9298194957620464107604) (lf 12953575611) (lf 12953575611)) (node (lf 135255434215622) (lf 720654014295048206) (lf 135255434215622) (lf 135255434215622))) (node (node (lf 122891) (lf 1116978478823964700) (lf 122891) (lf 122891)) (node (lf 8412526037914533249156) (lf 8265105201110486532124) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1679555) (lf 16576741418) (lf 1679555) (lf 1679555)) (node (lf 1040503) (lf 9933013012) (lf 1040503) (lf 1040503))) (node (node (lf 7822230220957885309074) (lf 963877534318641198) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953428137) (lf 9298167911833444024360) (lf 12953428137) (lf 12953428137)) (node (lf 122609976533143) (lf 720650714149552136) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293443) (lf 10738139168) (lf 3293443) (lf 3293443))) (node (node (lf 33537051025429) (lf 1117009265149542484) (lf 33537051025429) (lf 33537051025429)) (node (lf 16711622809) (lf 8486457132691753697326) (lf 16711622809) (lf 16711622809)) (node (lf 9298167940976811344028) (lf 720652913172807692) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3522871) (lf 108859033976902) (lf 3522871) (lf 3522871)))) (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (node (lf 2214830105) (lf 6862945485923151052828) (lf 2214830105) (lf 2214830105)) (node (lf 11806492703664705568800) (lf 9372063007504822370404) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13282128667113555558440) (lf 999877188910776334) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7527046286980775231620) (lf 1008893187278503966) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8486285992611741450374) (lf 9150341752166807830558) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1810637) (lf 2023512) (lf 1810637) (lf 1810637)) (node (lf 136905708437688) (lf 84668301262874) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14429642887) (lf 1026927929504596020) (lf 14429642887) (lf 14429642887)) (node (lf 103916265447573) (lf 9150395803058917769260) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526963769429) (lf 891787501600555016) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162383) (lf 90166933143588) (lf 3162383) (lf 3162383))) (node (node (lf 85837127663781805736280076) (lf 1117015862219309152) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723839311931) (lf 7896107285733515526202) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202833862815) (lf 9395585036) (lf 140202833862815) (lf 140202833862815)) (node (lf 3178821) (lf 122060555403356) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1006706695) (lf 963877532842246168) (lf 1006706695) (lf 1006706695)) (node (lf 123708011454621) (lf 8412490002516081475612) (lf 123708011454621) (lf 123708011454621)) (node (lf 1459221260487163908) (lf 1112492471449255948) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 2023651) (lf 7305604288900155785236) (lf 2023651) (lf 2023651))) (node (node (lf 149535728975880) (lf 954870334661230632) (lf 149535728975880) (lf 149535728975880)) (node (lf 828755251310133384) (lf 7379472340983537303592) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1695945) (lf 5682227753418909384712) (lf 1695945) (lf 1695945)) (node (lf 2072701) (lf 84669375381530) (lf 2072701) (lf 2072701))) (node (node (lf 88520954912905) (lf 1144021520219095098) (lf 88520954912905) (lf 88520954912905)) (node (lf 1515687) (lf 8486403088396713525292) (lf 1515687) (lf 1515687)) (node (lf 6376087579) (lf 6051171644292049518604) (lf 6376087579) (lf 6376087579)) (node (lf 3244315) (lf 12616957994) (lf 3244315) (lf 3244315))) (node (node (lf 121508719763613) (lf 1135043454868357240) (lf 121508719763613) (lf 121508719763613)) (node (lf 106115557187757) (lf 9150620990736868098106) (lf 106115557187757) (lf 106115557187757)) (node (lf 70925010313305) (lf 8191345237617185357836) (lf 70925010313305) (lf 70925010313305)) (lf 3293515))) (node (node (node (lf 4899151881) (lf 878300893853155356) (lf 4899151881) (lf 4899151881)) (node (lf 55528894341157) (lf 8265006121918684200988) (lf 55528894341157) (lf 55528894341157)) (node (lf 4899528713) (lf 1112492472388780058) (lf 4899528713) (lf 4899528713)) (node (lf 8389566549) (lf 891794095985967124) (lf 8389566549) (lf 8389566549))) (node (node (lf 83418980840614172431630340) (lf 900827139401121836) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12684992653) (lf 8265006128515753967656) (lf 12684992653) (lf 12684992653)) (node (lf 5973385237) (lf 7305577260705321746440) (lf 5973385237) (lf 5973385237)) (node (lf 140204511772894) (lf 90170691190816) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 85232590957988797898440714) (lf 954873085252239432) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 3825639449) (lf 8486529189186280128556) (lf 3825639449) (lf 3825639449)) (node (lf 105181121531399715726983244) (lf 5903651734897633214476) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 3309867) (lf 990895279094595644) (lf 3309867) (lf 3309867))) (node (node (lf 17044242358287) (lf 7822320290746845429784) (lf 17044242358287) (lf 17044242358287)) (node (lf 139100905971869) (lf 9150593976835685220424) (lf 139100905971869) (lf 139100905971869)) (node (lf 15369789603) (lf 8117234003248553295886) (lf 15369789603) (lf 15369789603)) (lf 3162463)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (node (lf 8191210140627843104910) (lf 9150611964845915668504) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325103) (lf 9150612004428334268512) (lf 12819325103) (lf 12819325103)) (node (lf 1108012517094375590) (lf 846754799298101262) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1171595) (lf 1144000076588236828) (lf 1171595) (lf 1171595)) (node (lf 3154452519) (lf 9150593952646429409308) (lf 3154452519) (lf 3154452519)) (node (lf 1695939) (lf 135802303217724) (lf 1695939) (lf 1695939)) (node (lf 2089207) (lf 720660608680460314) (lf 2089207) (lf 2089207))) (node (node (lf 1237015) (lf 1026927929101942830) (lf 1237015) (lf 1237015)) (node (lf 105564794618024) (lf 9298185926231953539112) (lf 105564794618024) (lf 105564794618024)) (node (lf 1108007568553853078) (lf 90169080578056) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3547567) (lf 990879885931806752) (lf 3547567) (lf 3547567))) (node (node (lf 51131384569883) (lf 1144030866671910996) (lf 51131384569883) (lf 51131384569883)) (node (lf 94905178124558541550665770) (lf 9150611976940543574062) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1826911) (lf 7305649320498383061004) (lf 1826911) (lf 1826911)) (node (lf 3506491) (lf 108860241985606) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409392645) (lf 3383707) (lf 1409392645) (lf 1409392645)) (node (lf 4362346521) (lf 8264898035527627112476) (lf 4362346521) (lf 4362346521)) (node (lf 12953559225) (lf 720650715156185096) (lf 12953559225) (lf 12953559225)) (node (lf 69826438291503) (lf 990869990327156750) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5301854223) (lf 1116999920575774750) (lf 5301854223) (lf 5301854223)) (node (lf 10920940896786378440740) (lf 8412490003615593103390) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 6375989319) (lf 135804585050206) (lf 6375989319) (lf 6375989319)) (node (lf 8389615675) (lf 846761398247063578) (lf 8389615675) (lf 8389615675))) (node (node (lf 18143619751945) (lf 878307492936286266) (lf 18143619751945) (lf 18143619751945)) (node (lf 134702859460757) (lf 7822257251347178405932) (lf 134702859460757) (lf 134702859460757)) (node (lf 66526963769417) (lf 9127526408) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178773) (lf 891802892078989348) (lf 3178773) (lf 3178773))) (node (node (lf 121506840682651) (lf 1144037459983581280) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723570860077) (lf 9371846811632964010042) (lf 68723570860077) (lf 68723570860077)) (node (lf 8265145767599913156766) (lf 846753702739410956) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3293509) (lf 14764851292) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4765048839) (lf 1035935126880305176) (lf 4765048839) (lf 4765048839)) (node (lf 1008911880453079196) (lf 9371720694350722990108) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12027736550504854519879) (lf 12013633548) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 2056403) (lf 84672327663636) (lf 2056403) (lf 2056403))) (node (node (lf 10403094675) (lf 1026927928699289640) (lf 10403094675) (lf 10403094675)) (node (lf 90067113590792198824411146) (lf 9150359772062875484200) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1843401) (lf 8117197971152999383048) (lf 1843401) (lf 1843401)) (node (lf 114852675792889672658288700) (lf 990876587396923418) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6789122479188201341064) (lf 963877535526600768) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1466535) (lf 8265096202707324796972) (lf 1466535) (lf 1466535)) (node (lf 14832853147) (lf 78074720927756) (lf 14832853147) (lf 14832853147)) (node (lf 3490077) (lf 120952453791786) (lf 3490077) (lf 3490077))) (node (node (lf 121508719730829) (lf 1144052856904466556) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100906021045) (lf 8412670166292385923136) (lf 139100906021045) (lf 139100906021045)) (node (lf 12986944728738600517664) (lf 122055186694156) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3490133))) (node (node (node (lf 92919001325703) (lf 878307490923020316) (lf 92919001325703) (lf 92919001325703)) (node (lf 88255274414894044026257412) (lf 8265042150715703230492) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7047159881) (lf 10335739930) (lf 7047159881) (lf 7047159881)) (node (lf 7852433461) (lf 990873288056700948) (lf 7852433461) (lf 7852433461))) (node (node (lf 117108257235091) (lf 1008913530458210348) (lf 117108257235091) (lf 117108257235091)) (node (lf 61026049810447) (lf 8412616109902717845544) (lf 61026049810447) (lf 61026049810447)) (node (lf 134705007206549) (lf 81372987424776) (lf 134705007206549) (lf 134705007206549)) (node (lf 70927023841401) (lf 10737762336) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 120409073901723) (lf 1026930679290298440) (lf 120409073901723) (lf 120409073901723)) (node (lf 8120705081) (lf 9150620983040286703660) (lf 8120705081) (lf 8120705081)) (node (lf 105181121517887267174711324) (lf 693631314334793740) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 3440943) (lf 12617367612) (lf 3440943) (lf 3440943))) (node (node (lf 88521357615247) (lf 8486403077401597247512) (lf 88521357615247) (lf 88521357615247)) (node (lf 9298023808194401697948) (lf 9298185943824139583560) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7047258211) (lf 666610818766503950) (lf 7047258211) (lf 7047258211)) (lf 3318163)))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 18144022470681) (lf 6862900449926877265948) (lf 18144022470681) (lf 18144022470681)) (node (lf 17114325167) (lf 9371981940512506298464) (lf 17114325167) (lf 17114325167)) (node (lf 66527500755017) (lf 846754801177296910) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 3020136461) (lf 783713205909569566) (lf 3020136461) (lf 3020136461)) (node (lf 11745435815) (lf 9298185919634883772444) (lf 11745435815) (lf 11745435815)) (node (lf 1794243) (lf 12617932860) (lf 1794243) (lf 1794243)) (node (lf 70926621024345) (lf 720660611364814874) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10268893331) (lf 1144021519413788718) (lf 10268893331) (lf 10268893331)) (node (lf 1532083) (lf 9371981909726180720680) (lf 1532083) (lf 1532083)) (node (lf 66526426882133) (lf 74773770354696) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260681) (lf 10738270240) (lf 3260681) (lf 3260681))) (node (node (lf 33537319477261) (lf 1035945575126450262) (lf 33537319477261) (lf 33537319477261)) (node (lf 1126004373065261234) (lf 9371981913024715604014) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 69825364418591) (lf 738667311682322444) (lf 69825364418591) (lf 69825364418591)) (node (lf 3350935) (lf 120954869743704) (lf 3350935) (lf 3350935)))) (node (node (node (lf 172037) (lf 878288798956634136) (lf 172037) (lf 172037)) (node (lf 88521357631641) (lf 9297915703657241051164) (lf 88521357631641) (lf 88521357631641)) (node (lf 869299194305118368) (lf 12013600776) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 110621361574202983892762670) (lf 122055320911886) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 927837190347636870) (lf 1144021518340046878) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 10920940896786378424328) (lf 7379535385880762466334) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 6375989263) (lf 2023528) (lf 6375989263) (lf 6375989263)) (node (lf 16980599003) (lf 846761399723458586) (lf 16980599003) (lf 16980599003))) (node (node (lf 84626873552489231146975240) (lf 1008908580441292858) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 9002857885867424759956) (lf 8265006130714777223212) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103972048137830297584173128) (lf 990866693402886152) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3326229) (lf 90167336173604) (lf 3326229) (lf 3326229))) (node (node (lf 103914386186381) (lf 1117018061242564708) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723839311917) (lf 8486466146488078221370) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371950412022486253726) (lf 108861046964236) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3227975) (lf 14899069022) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13355786375) (lf 711654512359882780) (lf 13355786375) (lf 13355786375)) (node (lf 11208532131) (lf 9150368772665060474908) (lf 11208532131) (lf 11208532131)) (node (lf 118210990497927) (lf 1112479277443743758) (lf 118210990497927) (lf 118210990497927)) (node (lf 1728691) (lf 8117288049742616723476) (lf 1728691) (lf 1728691))) (node (node (lf 29139004465171) (lf 1135014319756378152) (lf 29139004465171) (lf 29139004465171)) (node (lf 90068884532267569981440010) (lf 7084360464600666636328) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14430150867) (lf 6051171642093026263048) (lf 14430150867) (lf 14430150867)) (node (lf 139105000128732) (lf 999883787054333978) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 828750302635278472) (lf 1026927930309902400) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 2023615) (lf 9298113870836938735660) (lf 2023615) (lf 2023615)) (node (lf 14698569883) (lf 6051198665889813790732) (lf 14698569883) (lf 14698569883)) (node (lf 3309861) (lf 14764703786) (lf 3309861) (lf 3309861))) (node (node (lf 8117414157133615939724) (lf 7822176175558769311768) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557138605) (lf 8486529200181396406336) (lf 106115557138605) (lf 106115557138605)) (node (lf 15101321377) (lf 76974404730892) (lf 15101321377) (lf 15101321377)) (lf 3490135))) (node (node (node (lf 110512261243017) (lf 954870333855924252) (lf 110512261243017) (lf 110512261243017)) (node (lf 125906229436579) (lf 9298059818845317169180) (lf 125906229436579) (lf 125906229436579)) (node (lf 13490512009) (lf 1112510064977739808) (lf 13490512009) (lf 13490512009)) (node (lf 16712114357) (lf 81372451110932) (lf 16712114357) (lf 16712114357))) (node (node (lf 117108525703317) (lf 1116999921515298860) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226767) (lf 7896161319033439420456) (lf 12819226767) (lf 12819226767)) (node (lf 134154714497172) (lf 693629115311538184) (lf 134154714497172) (lf 134154714497172)) (node (lf 70927023808577) (lf 103364830920736) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 8043618171440365453450) (lf 1135017066589290568) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953526453) (lf 9372062976718496792620) (lf 12953526453) (lf 12953526453)) (node (lf 139103322218709) (lf 84671790792716) (lf 139103322218709) (lf 139103322218709)) (node (lf 3424565) (lf 13288276038) (lf 3424565) (lf 3424565))) (node (node (lf 122606352326807) (lf 8265096191712208519192) (lf 122606352326807) (lf 122606352326807)) (node (lf 4362592303) (lf 8265105231896812109908) (lf 4362592303) (lf 4362592303)) (node (lf 134155788370084) (lf 8117261024846317568014) (lf 134155788370084) (lf 134155788370084)) (lf 3211625))))) (node (node (node (node (node (lf 155655) (lf 3309935) (lf 155655) (lf 155655)) (node (lf 105014032031887) (lf 9150548914451132366872) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341883) (lf 9150611997831264501844) (lf 8523341883) (lf 8523341883)) (node (lf 1892455) (lf 6936696425724523053070) (lf 1892455) (lf 1892455))) (node (node (lf 900812294652502148) (lf 1026906486276390940) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 6641602578041397330052) (lf 8486457122796149047324) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 876635) (lf 12013830180) (lf 876635) (lf 876635)) (node (lf 16443547829) (lf 999880489727410196) (lf 16443547829) (lf 16443547829))) (node (node (lf 117110136348821) (lf 878307492130979886) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953444521) (lf 9150548923247225389096) (lf 12953444521) (lf 12953444521)) (node (lf 103367511432038939215151126) (lf 6936696422425988169736) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 70926620958785) (lf 990879885126467616) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 33537319477275) (lf 1008922877850550356) (lf 33537319477275) (lf 33537319477275)) (node (lf 16711688377) (lf 9150485876150976970798) (lf 16711688377) (lf 16711688377)) (node (lf 139103053652125) (lf 720652912099065868) (lf 139103053652125) (lf 139103053652125)) (node (lf 3424567) (lf 999907975907491910) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 53328528793625) (lf 9297870667660967264284) (lf 53328528793625) (lf 53328528793625)) (node (lf 11806208975238779568160) (lf 9298194966416557129828) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 57731139051561) (lf 108861181181966) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 918820095354028164) (lf 900827138461597726) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 11745419399) (lf 9298275991627431346204) (lf 11745419399) (lf 11745419399)) (node (lf 761933) (lf 135802974634054) (lf 761933) (lf 761933)) (node (lf 16712122612) (lf 738675008666370074) (lf 16712122612) (lf 16712122612))) (node (node (lf 14429642899) (lf 963877534721294388) (lf 14429642899) (lf 14429642899)) (node (lf 93091568025198314593337380) (lf 6862999537914772619308) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 66526426882121) (lf 8117459179931387346952) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260685) (lf 87969521057824) (lf 3260685) (lf 3260685))) (node (node (lf 51131384569877) (lf 1026943869671735392) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738222026805) (lf 9298059832039456702516) (lf 35738222026805) (lf 35738222026805)) (node (lf 123710025195679) (lf 76971719868428) (lf 123710025195679) (lf 123710025195679)) (node (lf 3506497) (lf 8590786648) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000375941) (lf 878307490654584856) (lf 10000375941) (lf 10000375941)) (node (lf 123708011454623) (lf 7379472334386467536924) (lf 123708011454623) (lf 123708011454623)) (node (lf 1459221260487196744) (lf 1112477078286237708) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 2007251) (lf 5903651739295679725588) (lf 2007251) (lf 2007251))) (node (node (lf 2214715401) (lf 878307491728326696) (lf 2214715401) (lf 2214715401)) (node (lf 11342749833) (lf 9298122870339612098590) (lf 11342749833) (lf 11342749833)) (node (lf 14966972615) (lf 2023552) (lf 14966972615) (lf 14966972615)) (node (lf 16846250171) (lf 891797397205205018) (lf 16846250171) (lf 16846250171))) (node (node (lf 88520954929301) (lf 1116999922454822970) (lf 88520954929301) (lf 88520954929301)) (node (lf 93696104730989123072213014) (lf 7896107278036934131756) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1794139) (lf 9127706632) (lf 1794139) (lf 1794139)) (node (lf 3490073) (lf 11006754852) (lf 3490073) (lf 3490073))) (node (node (lf 121506840682645) (lf 1144039662764933220) (lf 121506840682645) (lf 121506840682645)) (node (lf 95507501207548606221221916) (lf 9150611983537613340730) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 70925010329689) (lf 9395961868) (lf 70925010329689) (lf 70925010329689)) (lf 3195211))) (node (node (node (lf 13356032135) (lf 878296495806578716) (lf 13356032135) (lf 13356032135)) (node (lf 29140078370853) (lf 8486340029205837201436) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646665) (lf 1112479277846396948) (lf 1646665) (lf 1646665)) (node (lf 8121131093) (lf 9932455956) (lf 8121131093) (lf 8121131093))) (node (node (lf 83417800140907063963435012) (lf 878304193461829676) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538124849165) (lf 8486340035802906968104) (lf 33538124849165) (lf 33538124849165)) (node (lf 1744981) (lf 639585920856735752) (lf 1744981) (lf 1744981)) (node (lf 2089087) (lf 6936714450018637217824) (lf 2089087) (lf 2089087))) (node (node (lf 85231410240267290920763402) (lf 1135014321366990912) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1515577) (lf 9150593961442522431532) (lf 1515577) (lf 1515577)) (node (lf 53332555767837) (lf 666609717644263436) (lf 53332555767837) (lf 53332555767837)) (node (lf 3195179) (lf 108864268189756) (lf 3195179) (lf 3195179))) (node (node (lf 52229017165851) (lf 9371783742546483036184) (lf 52229017165851) (lf 52229017165851)) (node (lf 139101174472861) (lf 8486466154184659615816) (lf 139101174472861) (lf 139101174472861)) (node (lf 7181492323) (lf 6051198666989325418510) (lf 7181492323) (lf 7181492323)) (lf 3244381)))) (node (node (node (node (lf 1138821) (lf 3391859) (lf 1138821) (lf 1138821)) (node (lf 7010483411371519295630) (lf 9150593950447406153752) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953575599) (lf 8486511197877514797142) (lf 12953575599) (lf 12953575599)) (node (lf 135255434215590) (lf 738668410120208398) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 221195) (lf 1116999920441557020) (lf 221195) (lf 221195)) (node (lf 8412526040113556504708) (lf 8486466129995403804700) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1794253) (lf 1466410) (lf 1794253) (lf 1794253)) (node (lf 974951) (lf 9933160468) (lf 974951) (lf 974951))) (node (node (lf 7822230218758660702340) (lf 1008901983371526190) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1417385) (lf 9371954888128416448552) (lf 1417385) (lf 1417385)) (node (lf 1108007568553951430) (lf 87970057289736) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3318163) (lf 87968312918048) (lf 3318163) (lf 3318163))) (node (node (lf 51129237069845) (lf 1117009268907638868) (lf 51129237069845) (lf 51129237069845)) (node (lf 9150449853405299277976) (lf 9150539919346505515054) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9298167940976811278492) (lf 87970325725196) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3359035) (lf 108860241936454) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409359877) (lf 3441021) (lf 1409359877) (lf 1409359877)) (node (lf 35736342732825) (lf 7379454319987958022172) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575613) (lf 639585917299965960) (lf 12953575613) (lf 12953575613)) (node (lf 13282196222757233557544) (lf 78072305614862) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1171471) (lf 1008913529518686238) (lf 1171471) (lf 1171471)) (node (lf 1384489) (lf 7379472335485979164702) (lf 1384489) (lf 1384489)) (node (lf 1679501) (lf 14765416540) (lf 1679501) (lf 1679501)) (node (lf 16712122552) (lf 84669375004698) (lf 16712122552) (lf 16712122552))) (node (node (lf 7895918115861830975622) (lf 1116999922052169780) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716973625493) (lf 9297969755648862617644) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287332377) (lf 990866690986934280) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211535) (lf 11006197796) (lf 3211535) (lf 3211535))) (node (node (lf 88521223397525) (lf 1117015865977405536) (lf 88521223397525) (lf 88521223397525)) (node (lf 33539064504365) (lf 8486403096093294919738) (lf 33539064504365) (lf 33539064504365)) (node (lf 122610245099679) (lf 7305757406889440149516) (lf 122610245099679) (lf 122610245099679)) (node (lf 3195205) (lf 999920072146010204) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4764803079) (lf 1008913529116033048) (lf 4764803079) (lf 4764803079)) (node (lf 123708011454617) (lf 8486276978811053899804) (lf 123708011454617) (lf 123708011454617)) (node (lf 1459221260487196676) (lf 135799081992204) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 2023635) (lf 693635712381304852) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 1008898684836642856) (lf 1204243) (lf 1204243)) (node (lf 32438747504683) (lf 7822194198753371848744) (lf 32438747504683) (lf 32438747504683)) (node (lf 1843407) (lf 5903588682303826657288) (lf 1843407) (lf 1843407)) (node (lf 70926889558109) (lf 10335485978) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 101715631349909) (lf 900827140743299136) (lf 101715631349909) (lf 101715631349909)) (node (lf 1515671) (lf 9150485875051465343020) (lf 1515671) (lf 1515671)) (node (lf 14967087323) (lf 6936615359831718608908) (lf 14967087323) (lf 14967087323)) (node (lf 3277083) (lf 108857557303338) (lf 3277083) (lf 3277083))) (node (node (lf 103914386137229) (lf 1135043458626453624) (lf 103914386137229) (lf 103914386137229)) (node (lf 139101174472891) (lf 9298194943326812946490) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332555800609) (lf 990868890815528972) (lf 53332555800609) (lf 53332555800609)) (lf 3342667))) (node (node (node (lf 4899282953) (lf 837755301926486044) (lf 4899282953) (lf 4899282953)) (node (lf 88253503491431971867082756) (lf 9150449837458353291292) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57730333745223) (lf 135800021516314) (lf 57730333745223) (lf 57730333745223)) (node (lf 8389566517) (lf 8117459186528457113620) (lf 8389566517) (lf 8389566517))) (node (node (lf 83418980840616371454885892) (lf 954857688331354156) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103915460010125) (lf 9150449844055423057960) (lf 103915460010125) (lf 103915460010125)) (node (lf 7852499029) (lf 666607517547266056) (lf 7852499029) (lf 7852499029)) (node (lf 140204511772862) (lf 87966836146208) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 102815008792731) (lf 963880284506996808) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120639541) (lf 9150611975841031946284) (lf 8120639541) (lf 8120639541)) (node (lf 105180088500219139439820828) (lf 6051225687487578062860) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3326251) (lf 120958896275516) (lf 3326251) (lf 3326251))) (node (node (lf 52228882915343) (lf 7896107267041817853976) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100905906333) (lf 9298167929425630068808) (lf 139100905906333) (lf 139100905906333)) (node (lf 15772475619) (lf 8191020979543525720078) (lf 15772475619) (lf 15772475619)) (lf 3211615)))) (node (node (node (node (lf 1138823) (lf 3375481) (lf 1138823) (lf 1138823)) (node (lf 8191210140627843072142) (lf 9298275989428408090648) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819325087) (lf 9298185957018279116896) (lf 12819325087) (lf 12819325087)) (node (lf 66527500755045) (lf 78071231496206) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1269899) (lf 1144021518205829148) (lf 1269899) (lf 1269899)) (node (lf 6912548903) (lf 9371954881531346681884) (lf 6912548903) (lf 6912548903)) (node (lf 1794255) (lf 990895284127760444) (lf 1794255) (lf 1794255)) (node (lf 2023655) (lf 8117288053041151606810) (lf 2023655) (lf 2023655))) (node (node (lf 2080579607) (lf 1116988374428614702) (lf 2080579607) (lf 2080579607)) (node (lf 434227) (lf 9371972902526925963304) (lf 434227) (lf 434227)) (node (lf 9076798001593970114710) (lf 846751500763217928) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3383707) (lf 120957017227296) (lf 3383707) (lf 3383707))) (node (node (lf 18143888187405) (lf 1008923977362178134) (lf 18143888187405) (lf 18143888187405)) (node (lf 94905178124558541550665754) (lf 9298185929530488422446) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825498701911) (lf 738667310608580620) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178813) (lf 999920069864292440) (lf 3178813) (lf 3178813)))) (node (node (node (lf 2483134469) (lf 3408255) (lf 2483134469) (lf 2483134469)) (node (lf 6509830169) (lf 8412471988117571960860) (lf 6509830169) (lf 6509830169)) (node (lf 106115557171361) (lf 891787497708085256) (lf 106115557171361) (lf 106115557171361)) (node (lf 13503584176538450182222) (lf 120955809267726) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 81605370723245044522893318) (lf 1134993976845107230) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 10920940888539839889416) (lf 9150359766565317345310) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 7449731143) (lf 14899634270) (lf 7449731143) (lf 7449731143)) (node (lf 8523833403) (lf 8117414153830718210074) (lf 8523833403) (lf 8523833403))) (node (node (lf 48930482233365) (lf 900827140340645946) (lf 48930482233365) (lf 48930482233365)) (node (lf 134702322458773) (lf 8412553061706957799468) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287234073) (lf 74775381344264) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227925) (lf 108862657576996) (lf 3227925) (lf 3227925))) (node (node (lf 86322065875085) (lf 1144037463741677664) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570860061) (lf 8412670162993851039802) (lf 68723570860061) (lf 68723570860061)) (node (lf 9371954918371161194654) (lf 103363488743436) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3342661) (lf 14764998748) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9597689991) (lf 1116999920173121560) (lf 9597689991) (lf 9597689991)) (node (lf 1008911880453079192) (lf 7822203199355556839452) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12027664488512367419398) (lf 16577036300) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 2056371) (lf 693635715065659412) (lf 2056371) (lf 2056371))) (node (node (lf 10403111059) (lf 1116985075893731368) (lf 10403111059) (lf 10403111059)) (node (lf 90068884478223274941366282) (lf 8412499016312405999656) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123159128408264) (lf 630578721601978376) (lf 123159128408264) (lf 123159128408264)) (node (lf 14020088513050675216444) (lf 120956614574106) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 720660063086346376) (lf 1008911878976176192) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1466519) (lf 8412670155297269645356) (lf 1466519) (lf 1466519)) (node (lf 14967070931) (lf 639588121490604044) (lf 14967070931) (lf 14967070931)) (node (lf 3490079) (lf 122052099637290) (lf 3490079) (lf 3490079))) (node (node (lf 6936696433977169445004) (lf 7822122132363240767512) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 103916399599773) (lf 9150593972437638709312) (lf 103916399599773) (lf 103916399599773)) (node (lf 12987084341976316444704) (lf 999876091680899084) (lf 12987084341976316444704) (lf 12987084341976316444704)) (lf 3359063))) (node (node (node (lf 110511187370119) (lf 900805696709787676) (lf 110511187370119) (lf 110511187370119)) (node (lf 88255274414894044227608580) (lf 8412616103305648078876) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5973286921) (lf 16577151002) (lf 5973286921) (lf 5973286921)) (node (lf 16980582645) (lf 999880487445659668) (lf 16980582645) (lf 16980582645))) (node (node (lf 99516339626131) (lf 1026915282369413164) (lf 99516339626131) (lf 99516339626131)) (node (lf 11142112669538808283150) (lf 8486403086197690269736) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 134155184283858) (lf 5903651732698609958920) (lf 134155184283858) (lf 134155184283858)) (node (lf 70927023841377) (lf 846764696781946912) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 6862900449933387776138) (lf 1035937878545055816) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 3825541145) (lf 9298194935630231552044) (lf 3825541145) (lf 3825541145)) (node (lf 105181121531399715324264476) (lf 8117261023746805940236) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 3506479) (lf 12617515068) (lf 3506479) (lf 3506479))) (node (node (lf 105014166282395) (lf 9150485864056349065240) (lf 105014166282395) (lf 105014166282395)) (node (lf 9298023808194401632412) (lf 9150620998433449492552) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6778806309) (lf 5903651735997144842254) (lf 6778806309) (lf 6778806309)) (lf 3342687)))) (node (node (node (node (lf 1204363) (lf 3473785) (lf 1204363) (lf 1204363)) (node (lf 2214846493) (lf 7822131141761518780444) (lf 2214846493) (lf 2214846493)) (node (lf 17114325151) (lf 9298276029010826690656) (lf 17114325151) (lf 17114325151)) (node (lf 66527500754985) (lf 846754802251038734) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5167620109) (lf 878297595452440606) (lf 5167620109) (lf 5167620109)) (node (lf 11342766215) (lf 9371972895929856196636) (lf 11342766215) (lf 11342766215)) (node (lf 1925315) (lf 16577429564) (lf 1925315) (lf 1925315)) (node (lf 113643749955258445950943320) (lf 738675004102967322) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10671562903) (lf 878304193998700596) (lf 10671562903) (lf 10671562903)) (node (lf 1466531) (lf 9298275998224501112872) (lf 1466531) (lf 1466531)) (node (lf 48934106603545) (lf 9127149576) (lf 48934106603545) (lf 48934106603545)) (node (lf 3326217) (lf 87968313049120) (lf 3326217) (lf 3326217))) (node (node (lf 51129505521677) (lf 1117010364661170262) (lf 51129505521677) (lf 51129505521677)) (node (lf 9224227824150620029082) (lf 7084387492795500675124) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105785658228184424664186958) (lf 90169349013516) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3375425) (lf 122052770775128) (lf 3375425) (lf 3375425)))) (node (node (node (lf 303109) (lf 878296495538143256) (lf 303109) (lf 303109)) (node (lf 106113677910173) (lf 9371702679952213475356) (lf 106113677910173) (lf 106113677910173)) (node (lf 1630403) (lf 16577003528) (lf 1630403) (lf 1630403)) (node (lf 111830139851395718072385586) (lf 999877191192526862) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 927837191354310794) (lf 878296496611885096) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 11342766245) (lf 8486340030305348829214) (lf 11342766245) (lf 11342766245)) (node (lf 7449731087) (lf 16576938088) (lf 7449731087) (lf 7449731087)) (node (lf 16980598971) (lf 891797394520850458) (lf 16980598971) (lf 16980598971))) (node (node (lf 84628054144109948558278664) (lf 1008913531397734458) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 9002839869819446395028) (lf 9150449846254446313516) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103971162662587912732344344) (lf 122054918258696) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3375385) (lf 120957285662756) (lf 3375385) (lf 3375385))) (node (node (lf 121506572230797) (lf 1117018065000661092) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311901) (lf 8412724206189379584058) (lf 68723839311901) (lf 68723839311901)) (node (lf 1843297) (lf 891789700623810572) (lf 1843297) (lf 1843297)) (node (lf 3260743) (lf 14899216478) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10134610055) (lf 878288799225069596) (lf 10134610055) (lf 10134610055)) (node (lf 15235063971) (lf 7379535384781250838556) (lf 15235063971) (lf 15235063971)) (node (lf 8486466157489772093634) (lf 135799216341006) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9224480056518695862450) (lf 720657311219318804) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 29139004497941) (lf 1144021519011135528) (lf 29139004497941) (lf 29139004497941)) (node (lf 1417261) (lf 9297969753449839362088) (lf 1417261) (lf 1417261)) (node (lf 14698586323) (lf 6936615357632695353352) (lf 14698586323) (lf 14698586323)) (node (lf 139105000128700) (lf 10335617050) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 828750302635262088) (lf 1035935129564659776) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1368215) (lf 8265105209906579554348) (lf 1368215) (lf 1368215)) (node (lf 16846119067) (lf 6936642381429482881036) (lf 16846119067) (lf 16846119067)) (node (lf 3375401) (lf 14898937898) (lf 3375401) (lf 3375401))) (node (node (lf 8117414155484147122316) (lf 8412471985918548705304) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557138589) (lf 9298185939426093072448) (lf 106115557138589) (lf 106115557138589)) (node (lf 15101304993) (lf 9396142092) (lf 15101304993) (lf 15101304993)) (lf 3539287))) (node (node (node (lf 756688309476966532) (lf 963856091493089308) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 99517413531813) (lf 9371846795140289593372) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490503816) (lf 135800424300576) (lf 13490503816) (lf 13490503816)) (node (lf 16980549861) (lf 990873288862040084) (lf 16980549861) (lf 16980549861))) (node (node (lf 99516071190661) (lf 1135014320024813612) (lf 99516071190661) (lf 99516071190661)) (node (lf 104465350049934) (lf 8265096200508301541416) (lf 104465350049934) (lf 104465350049934)) (node (lf 1098999269653364884) (lf 8117261021547782684680) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 70927023611969) (lf 891800693055733792) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 8043618172539877081226) (lf 1135017070347386952) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12416622761) (lf 9372080991117006307372) (lf 12416622761) (lf 12416622761)) (node (lf 123709890928797) (lf 693631317019148300) (lf 123709890928797) (lf 123709890928797)) (node (lf 3473717) (lf 108860241805382) (lf 3473717) (lf 3473717))) (node (node (lf 105014166282383) (lf 8412670144302153367576) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362592287) (lf 9150548947436481200212) (lf 4362592287) (lf 4362592287)) (node (lf 15369781412) (lf 693632414920163342) (lf 15369781412) (lf 15369781412)) (lf 3309929))))))
set_option maxRecDepth 524288 in
private def p26522 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cae3ce872aa197017c28950c98d021b7a863c09701aa1b92862c09500ae02ea861c1cb014d430634c86950b7942fe34c90bd8d2a16ca85dc5f91e8d42e61aa865b0c1d42de0e682588e9f20143a750b585d20c52859c321063e00aa858c08301020e240ac50af83f607fc1b245bb871205722dbc5bb092e16da856c499094216d2826c69508324132378c6950de142ae18d80fb07020cf281ac09707370c741cd49b18bf23fc24b0c961136240d44d650a98caa190c27e50a7869e0d2c10c48a18bb6163a3e7c7cf09110e6e20b839a913b228444e498589e2261280ac69320291abe34986aea14b429443783b510c942961db83c511c941be42e80b310d1228644d82cf114120ce83788328d570e34355411d812e0254208812b041d008e0118021001e005c24d812302390e5e18c8161072d428e18c8396a143025c04a834f0696083a45dc3fb080222846d488baa13f20d4419509d8bb208424b0c9b112c11ab634986aca13719ec35350998a9a07bc0b45097921e0b3c47947af904e1eba84ac24b09aa0202849c1691fc61c82848c4dd0a25423e224908d8e561e743db508b801e007c12c83e102111df640e877ca113038c194478f906a1e3a843d08710e608a442e5087843e08c44514611812e0f5457842a185421842842c7a1084d142608d84d90a111aa634986a8a1071a4c35550818936124c26b507f8cfe1b7282fc68b06de417a83ec69307161aaa4abc67f0dbd14064ab8500a0f71a2c33385070d4a1f5e83787d69fdb0d1c7f6875e92d31a0c19f495792ae25a283cc1a71aed40f682e903ca0ef198c33389909b5310646d44329862e0ca266ac6950d721bb2666c097012641dc66a818f199941de0d2818b19fd41ce14a806f20cd417606d80970126417404b809320e541d604b8093049a0f7c0eb5073832e060c0cd8d76a0e30c6c1f0837d0d060cf2837c835102d419e1bc868b20cd1d8e4058762a0db025c04a85ad042136a604b8d71863a1b141d149b59b0636a40c48d7092d325a438389b4a0c31e8c40dc81d1035398e1dc90609c93398c72481931ab90d0618d8340a0d7038c0358cea92af1bec37e8956a0ab025c18e9054a0d31ae436f506785761a9440fc7631016207a832c31b06fa0cf2831c3ab02c23a4a474c3e107d623a438388f2a0c30de434583170cd2099c82fc6a5064e1dec40c49b1a0be26c43818956a0bf1c043838964842b047c208820e842308441ad8214a0bb41740d2903f831e35b281ec097012640f481f503b8cfe17ec32986dc9c97107c81d47a99c96064c73447158e2a1ea281fc0970126417a81ed03d207d417e81e8e50a0bb025c0498d891cba062c74b505b8946124c04b809303b2075c1f68588a0b33b546e781851e29415e2f485fa8e8720743a15055881a0e6a81dc097012a04ac81d480d8d2619f41c186a88e2f1c5c406863ea0a7038c1358ceaa0a317a4308504f8f421dee416877aa09b1b1437847838e2e1e0c1a3504b8f461d8640e8760a0930aa43095047884e1d0c40e87a29c8f067c72350458cae0d92821c3770576050c3b1880b0e89410634a841d0de540fe723819f1ab140f63a38d5b031235923a3c193030a3972389c7130e8d40ee2d88218a0730c7434a86c50cbd2386470826904ce24aa470c8f704d6238219dc31b06750cfe18d833ea06f100c16786b5072b0c641ca50358e0a2732819c8350fad40c635c86eea05f3364816cd1505c6347a815c1c704b140a680480e8a04f0e24812c12302b5408e12e82aca0131ecc39cc8050e7137b626e84fc8dcb15540bc433986360ce2370c6e50c861b82578c31d0d7e0e8246bc6930cf21ab2467c31d0735232e46788d70a5a232a302c693201117c634b82a50be2183a2ffc5ff0c8a18120afc4e909da37b20abc15f069e055a577caf115da1bec577502186960d64166501f8d0a17ea80ec15d02b6070e0e19018a03703f480cc093008e029a80bc15d04060d923ffc38504860572387c70f0ffd1ec640a87b08a171a4428541d18962011c0e880a6a02b0e1c35747e18a8a1ebc41387e088c710fc23149d18d260e2c357450193a226b437f896089f313e43238500a027190c32a84f6a0230bac054500f8542184a356c38b0d59047608f811d0b6a128c0155007a00e28045038519141d403608184fca0170e343575009871a1ab257ecafd160a147457f4afd8a4614b457e5007a00a281428e89fca00b148c29689fa817b025405e50038cf21a9a800c095017602f404180810256106c1c48fd49fbf024c7ef42d781220b5a7ffc8250ec93ff639087ad0892139c05181810b213fee1be843c9ff31c9c7fbc8050fd13fd60618dca8edb1c3c3b64ff3829a04227f8c03f089609d43b3c7b50ebb1fd43ae472f8e5e1d9a355c6770d553fbe416880e8f7320943dc4fed906a1e0a7f5c46d1efd3fa616380829fcf1d9441287209faf107c35c8fd68e5b20943964fe582960d927f1c8250e913f863a5872f904e1cba7efc4af01513f76392875b902a1d6a7edc4c501791fe63fd87f89fb30fec18c82cf07520e52283c4d90a0d3f5e34a85ad0de13f5634b82a106c93f4e20c86c5073d3f461c2824902b13f3e34a8fcd855218527e5c2a10c1d3f261b4831704da0ee41934fc7824614425c1c3fb07fa2e0a214c369074e10a234fc68b0d3d) (q (ReplayFast.packedGroup 6 0xe040ae51718082029a8b4c50522d12f9e3058be6a2df20b40be516d84f200aa8b5c1090d12042a862c201099643128b4c4b70c1611528b3d08d08954596084810b0d120cea8b1c1f902f14586068818b100903b601280cf050e0c8c076515f85c6445a8aec50508ad445e318825b222d456e3188788a2b318c43e25131896e44c28abc3830d5143f6012828a822743f419e410d8226004408651558aba197a8a9c1f52231454620a879ca253062c894514f8eda1cea89fc4a7227d453626480bca29713c4074514989da11228a3c46b2281451602b823d03fe07ec8a1c2c300fd45062fc844aa27f13c4224513d8bd2183a89dc0bb00be0d9226ec4dd0a2144e63a78488a26f15242b74fe582a63f9288fc549223d44c62fc846b226144d63dc87aca26717e423c844aa263112c30587ad0f721162897c5a10fe61efa38cc7b90e314486890912aa25b012417580a4a25703440c78168a25303440b4512783ee05f4892c39d0f3a195432184fd0b211cbe05b872f05ad448e0e584b10155448686d90c0a23f17042b7400b80161f3a88ed0fb00fd446e3b787cea23306bc802511785ea0b5a88ac4970d9202fc17e839ca22713a422450ff84ba00aa877c54b02d543460d2803501453ff60d78ffca18313c4227509b82960b0a84cc8070c71424e2a58788a117152c83dc0d102d9417e3058458a02f1164808c639100e1f02806c045058e01fa802c0d502f1400621990fe828f051c0a783649ffb035408542c385860b2c1b248358992018c05d482d863a43ba415c4a91ff9209e26590c0904b047c80b481d80ae400240ac1c52115204e349909a902300d4849480f8cd2417a405c51d20f514263488508900b023c84c474783161d1a3fdc68920191fd604990108fdb14e480242d581220b5216dc09105b50b7604882dc85b3024416c45078d22141a351c68b0d451a8634586a08d4b1a2c35246eb8d1a1baa0b3c08f02cd05b6047816c82d7023c0b54169811e05a2193c317064d02de04680b688530fec21440a38116028a3cec31d21a11d5e26587568e232074388400b8f3a002a3b7c79d0edd1d4e3ce87528e7b1e7439e47318f3a1cc23e2c8270f891f763fd87dc8fab1fec3ea47558ff61d52399c80b0e651f8e416880e8fa320b44154791905a1e423b8c8350ee11e6e3fa879a8f9b20143f1470b902a1c2a3dec8150f79136e41284da8f1320943c44709904a1c223e5c8250fd918fe409863e8f93204431f44db8fa2136a244c7cb09111f1e3e484888f8b1f1c244478b8f9a12223c4c7c509110d1e3c583468f0f1e241a347118f0e0d1a005c71100151c36386800a8e171c2c00547098e12002a888c097012a084285cc1b1014e123c0bc46ab8d261aaa150c697054140c634a9030a0931a5c82450518d2e4142372c0970dc9400e3499002a01f1a5c807417b812e05ea0bbc09702ed05f604b817c82ff025c0bf4465887e119222fc43f08bd02e604a80b88183025406046ed8d2a1bb21d1c31d07450e8618e83a08ddf1a543774179812e05e2272c44109c902ae04980aa815b024c05640a581260292353c6930d4d1bce34a86f281b30c8406c433d86360cf27e6c6971f99185634b86148c1b1a5c3064fc98ce63f227e5c6971f95183e34b860e8c271a5c3094461887e1182131c31f04c502ee04a80ba9fb702547ed40a9812602a2053c093014d3f1e34c8fc68a1f1a6428745178d32145a288c6990a21145634c85148ca3194485c510f898a431245dc3ff117518ee31d85a310061fce40287f2a127022c0c580d12126028a886c7af0e3515462a98550a217054c165807ea203053487882cb058642bc8808250a213122c24b858aa20f02540fa86e504aa006406b8433087602e4882c2fb06c9201e3fa8806a2071ba431d5101a15e0254219830706ca017c05c50c3829a430a87fc43b21f543f6025828aa1f7016402d8364a1871e140854fef812612c4861462b8c1618aa3c2c01900fd1c7e04984b10396010405340878f3a1c7a042c085001a021a148c3470c7e3fbc3c242898522004c14450f9840a0d922a8c5510cbd1eae3b687508f1b0d1c3d5878c8e97209c3a54757812a156c1048756a1ef43d46c28d73031236ca87ad0f5030a067c75b50f59df2064c7494723904e1c8a64bcc9719320d927e9c31d1fa5432e4ac896b0df6258a3f4c7e9100a1eca769c54f0b1537362748e308eaf1d5c0bc4d799da637340ca8d789da706440d48ed296431b0c3784b1f963e2c3437d8b208ecb432c3b250f388fe135a878c057008601fa877d0d10b1d43b6876819d030e06846bb50eda1da06a40ca8d6ca1db36240c88e96a0171a4c805439f863a0e7a875c3931de90e7618e839c8a271a6428950e98592054403f480f901e18fa873c11f0836083a872c01b05151d6600d82868eaf006405d47498ff61d5a0e8c09303a108ee3a487590475438e2e7856ea1c3047c85850df803a12923ffc11f0ffd43762d986990256144a39bc8150e6d436e3a490cb904a1eb23edc81d0fb5430604a90c10b6a02ec26e90ca8eb320943ac48a18a9e228286cc0570082020a848c699212102fe04a80bea1af0a341978364a1ab03440734c058b9a3012869c4ad0bbe135a868c6bf0739433e221865e95bf2bac1d38ade8ae7170c2b950cd829a02023ccc8050f31) (ReplayFast.packedGroup 6 0x43840a8829d06c93f8680589d1010920160f788051fc2401a953c9d1201601fa952c04506560b2414352a38db6197a950c54f098617642dc42ef80920bbc054529f8aaa084a94ec1e3017d4a6e2ee84d6a5330e0419c476f8c62096c17186390ede0b5a94bc05d01054a56028905ea127023c3189092a527059c11283c6a52313ac29f528f85ce028a946c0d522321574372928ba2d613dc08550e5801a4392944c01b0be2118a22cc4b708b1202625b901108b11dbe3b78808a50f130423e805d08c54a162f4860c8e331c640395283826216fc12b52818262094293fcfdb001a3f7a93ec0571fb549ee0208fdea16f10e485b527983ee09428ddc1f7237549de3a892758eda0b6a939c1c905da02928d8c393032a05b20f9c4b12361035e06b81f302f149c61988286a4df0b0412e82868c6f18c431b463b817602f40f182f30c7549b6260847e85670ddc03582b2a4d70c64202878ca4d3116c82452678702040c0ad526588ee444a199c28b0512097c199865ea4c311c49305263895e1fd2930c04f0a0a44bc22b525f8a9606240b4525d9fc63ffc0b582d503c6471292dc4a90072112222cc04f08b149662ec84d6a4af26fc38089a8a4ab11243f4856ca4a704ac288525183ea20d2901c4af240542c623e808108c2048c8584507840220d20a0c36d0281051608d8506827f05141a2813ea49f0dbc3515179895e45c2032c06522f1493626084c30a2d18de3748636a497208c3524be38d3a11d45f1524988ea350a923c1a3032e3bf2922c54f098e16ca921c4ad0b1549060f28edaa47f0ad491ec81f0d4917962e985c71e3513ce26c84f285231794148523b80c613242305239870a10f291bc1230a2548d61ad834b02b9488e25c9222a467032479252318952028a917c5df0b15483e25c920ea45b192432090af221d48ae2629104a4531b6c2fd52278afa489634086dc967716b420f86f283ab384c2fc8e40815b12c40ea80ac82031a2c1bd81170e2103d608080f500552cc628887ec965f3d841728f7296530b941738f2e964f2c9c5a08b2f074e2cea593cb2716620ec45944b27875a0eec59351af9efa11b469a4c118236202a5f2c10317c92fb62298f7a97d342340514be58d120cfa503c125005527c65038be517d227c429189f697d314ac2928bec97cb281c5f289ef0a722fa2503d1af1822281429a8a06982314ec29b8c10a35f14842938529141d401e02884b9016d300e7d081ef1c612ffe33491ae97fb012c08447eda00e1fb45fe85250a3e300a5fecbff0a5e30423f6c5330fda14ac5fe509980960434085831b2131488e25a8e3ca4430824887521f8ee21d7a2c9c05108b116362c6848f0b25487625780a6825304a408f8080a43705f48e78178a433131426b52178dd2168a90ac1d523e9484e00880a683fb080c0fe82c2a4231414907c05108ad48362ad81f90b69482e84580ef076215d2895c54b2255482626084d6a40f13ac88f52058fd215d2901c47d09ad070e25781c28fd71d4c3f552018e42028a8cdc4b50a0a466a0a7c14f087609628ffc4490fd215ba8fec14d008610cc21c843b22ca43ec0699142a3f712bc8fa51f9898a47de0fa80baa3eb0bb405551f383ea443a893d12702f147c60a8832d021147be332869ea3db0aa4307504b80e218a429d9066854700ac85982a306c91af6825842c8d771aec35e84a4a3d707fc05f51e98962072c2c551e78cd21a928f2c24d07be10f28a6c0632299478e3368373077642228f0c41d2061477e32186470b5214441ad86f0a3bb147428351db8c82193c27e51d987da42aa683c06b046a341a5f8c52d0d452bde34190aa8283038c0a04af597e22be457b861715e92fc68ec86250c3e2fc28eccbf70c362fca8ebc3ff23ab1c0c1ba842b8d46418421551d38d721bc22b9c5490ae518b6316870f0f811fd602487f4a15b126485685b323a3107c377477f8ec61dfa8d3d1a72009473e20b879ca20f06d488351cd836a15542c551cb8aaa05f28e4c1af03f240128b1c55b22c5122688f85490911471e32c8632a38b0bcc05f51c3827203a2139c25b04e547062ad8216a36b1a1c8da509981a60d923c5d0990f150e7e35f839e8ecf1d9c1395159896e45628dfd105237b082c05d51bba0260e728dcc7bd0f8d46de02381b7014d46d6141833a903b132402e881ca36301048d851b3896246c60df80a6a26f129c278913f0fd244da8d7c36f0d4146b6068803d22ea465c39a84831fc605a28c0c0d1230146ae36291a988321bba8d3c41702f944fe01e913e8f9f0bd4397473d8e7a1f3a244cff7091143868708080a1c713a487151a380ae441416191a2a34b0d948d1c15121e146860958514a33f19fc2fe519d89761e228c7c057231e464a40ec461103a118a8cdc1850a9a079c2d087ef0fe21d2c3de8169000e115a882c0bb220a02f28ccc3810679465e2769175201211228cac73d0fd5464e02b900ca323082c1068364a31f02ec05e81510292441620d9104a31b011402b8fe8a26f171489b518b837603540be5189894a05f4363839ca30f153c2c4518584fa00aa8c1c34b042546060f3854d02d143e631882d6a0bf12dc82f47d5840e43e23e4c7d50f9145fe20c86c5073945f60a890faa2f71e0c3af82baa2eb13b48ba517980ce0d928bbc0d101d145d609b80e8a2e7))) (q (q (ReplayFast.packedGroup 6 0x8c07d8097012a1c9c1078735083e1044448889510e61be47884727804603ec12289648d9f052c08f802301f6040c04b809504360844107841b0ae61b3c393809512a11c9e0a58097012a047c10d820f0822008c07d841b083e040c10885730d9e06144398895018a1c9c44886f91c651b3e04980951b4e35446e0818910d20bd46e445738946124c280c5d90b15052e0498dc70d9e052c2808573004603ec1c0809511de061445b885d129217647158e330e4e22443688e1d066a0cc43548e0f111a0b8c381873c8e4f008c07d80950c2221bc1c98e1d06620fac3938e0e8d9f052c2808573004603ec08184a30926024c04a8d871dde1b3c0c881931dee3c1c19885d90b223ba44a483eb05c6226a367c14b1dde024c6c385010ae6008c07d8381012a21744a485d91e0e3c4439a88910da21b3c77b833506621aa4774888d05c6475c39ec86507ba21ca39aceef0126361c01180fb0e6915ce01180fb0206128c24980930b1615cc6c38eef1e0e064c44189910e6b184443783931dee0cc41f58ee90e4f0b8c43245738946124c2c58093012a15cc6a88dc103ca062442e45738946124c2c58095030a22dc4418e2b0ba238ca280c095012e37ec0498d75113a052e0118097012602540a6814b1bf635d4168c0c319f9052e9548023020603ec050814d012a42e40c9896510ba177460140a18946124c9174089882a233a011c14b012e022472780951bf6008c050850107020b4476481a512ca1774127906f1da221cc82088950dfa1be444690831121052e04b80891c9e008c05085010702124c007849b023e09140ad84d712ca01f40d292af1d91022601180a10a0202540448deb031625941228095011237ac280818b02620c8c01a80d101ce1cdc3f387390e4e1cd47f18e17004602844b282d10bba093c7158e331c5a152c255908b21a215cc8d8839105be1b341fb8e1c8113008c0508501070204c4191808902960d6c0ad890f0bba177c122842b10ba07bc05a8f571cee3e5c7d1803501a2152c25586310e7a039a487c02301421404249800f093624f20a5c023014214041c08493001e126c0a5815b121e091449ec96509ae2614215490f80460e040a5815b0142140418d800f002e0b44215885d12ca07bc2ee8ca9058623ce26a80828857062c0c98e7485a3128c24985df0b1e41c412a414b8046052c28082d10316030c67742d1823e008c0a580a10a0221744b281ef018617746984023814214041c081310646128c044849b012a0564091811f085623bc45688b71cb600d4068818b01ce217439a8739129202c439385bd00461c246d48f0710de12ac16890d091df02547778e17116f06140f2885c8857025c04a889d1bf502862808097012a0b4c0508dfb085622760628e9488570b4c05083df07da092c04b8ed1101a2582169c097012623ba050c381012a2274050815906b60d7c17f40a1913a0fa41e9824b047a24f4215816502c6126c24984d70a02128c044800f116e23cc050809b115a07bc06180b1016a002c7ab8d1b0b7216d423e841d246e1954377400b85a20b4c00548ad812a38c244ec3e907a614041c0800f012a2274125823d127a10ac45b88ad212e385a456c00f116e02cc487442b801e10ac456489d812e024c04a815903b2047c0118949113a3bbc4a8c0c51c2d008e2ec80229293252470481e71c5925260f781e51e1114061c08097012602546b18da71aa235d44a4850102b2361c1ad835f023e060c0f2885d07a60fa417f889c8a03252404980971aea358c1c084a30926003c24d89510302063c6e085df0b1e184483883eb2106372c28091e112d2008c0ad84d7130b01f495749698126025c6ba80951aa2369c6e191d303de107c44e49518126025c6ba80951aa225444b485dd048a370c0f7885c92d325444b2c883001e10aa4a8c949039a092c0498dc11ac6003c45b84f9130924f6007842b1279252604980971aea369c6b18381067a36c43218393031a0e8443788ef83ae092c95681de91d3025c76748db91d223ea45bc42b02ae124c04b80930042126c1c084d700fa22dc957905b03ae1a245f284fd07d20a2c32c901e916f0e040ac811f012e024c0ec903d1f36217411588ee885725a407d92ad09f225a407d83810436092411e92ad012e024c0ef83ed23aa0f4c1d284930936135c8708f9b0d5225842159077131a15944e6442b92a222dc4b28949139a236c202837108554386251849b00fa3e6c81285b521c1475633e89611f5525462b28951131a22ec8ea52ad81f6128c2498381039a0cf457b86890b1123be1c084f913221a0c30890710d520cf41d283eb11de21ec446886f10e6199c1fd870706ea2fc4830842691df025c049856711de02746b192ab831e35d24b4d2ab0926008424d838109ae4ab403e92af09f23e6c4c8868312d20cf41f5903b0515264695885670ad22642958c87b0aca2242957c4a3092600841c0858b0b1e1a245f284fd067a19641f5922905154ab695584a309260e040ad8023023e438412a90b920e2163a955c14d255234d404a80c31c614aa60498dc6a1c3024c04a90e11b86170c6e550e1a1c2030c71685c31c65438669885c31a6d42e604980951a5e37040618e2a88bb10fc2209236825b04b422e9090853b07d40d890b9014e006424580ba8253106c04080830252) (ReplayFast.packedGroup 6 0x1acc37c83290daa158c82e42158196025c04a82151282105c107811f0459085604980cb02960084007811d12b6085414682f1074a24ac85088d306e2025c04a822d023e083c0ac841f01b627141d584290dfa1be41e6c9bd0d5627021d5c7a30efa0ca433486af137908b60a5800f11a604744ad801710a201fc11a806b1a1d0856888859511a60dc404b8095003e08541d283eb07a20fa44e08941110e0fec11884270f3e427c09989c520da392c20f89a71332083c292811f10a1085685091110946124c04b8093206a250409e811f02b203ec081888704620eac6c2850121e904f64698097001e005c428807f046a01ac6838cf70726341208ec8d3012e00840078095027a099414683dd0e7a2504181831912260a54201821511620474208820f1332045408f869110a20ddc7f682b2842b1cf44a080b3042a088c115821f112a214210ac097012a381470383931bed04f604b8093012a0bc418183dd079a10bc1f18913125625044438295080604f445880b3043e05846fb413d86d60c5c04b8095023a083c4cc8115023e1a443c188510e7e01ac11680df0279052e46980970042003c04a828b029620543d2821511611e9604b8093012a20ec3d28d811a9a07946b7483b91ee238441d88730456087c44ac9a7110e03ec83a483b813a2ca4171888707be3d3240ac8f70296256c18a8815107622c4114887311230b8c77a48738126363a41dc097012a439a40ac00f00420a2c4ad8093002e02543d28d811a9a08e406389a711e634523d2c0951dda03147094735858e0a2a399c6770d4d022604b80888dd71ad485141338df21acc37540cb8196256c188831311ee024c04a814b0492090c18588871162244c04e80b31aa9032e2498021001e126c0658133134e135c182830911a60a2c0a5900b137a20ec7d585230a5a26644c4812324d242444dc847d0c3e499c4708f448267032c09983050612052e47b885101260084007801711a60a2c03f806b205d04ce0658093001e005c1258887060a23dc04e830909aa402c4698973010626f4314806f19ad03361fa84150745032e066891307fa086c18788f713a226f41ba883b1f5610b43d187a50efa1ccc06588510a7214ec4d384d512e5032e4e889bd06ea124c24d83890196269c26b852310e601f44cc892b204a20541dc80db0651032e10d8245049622c444380b3013a032a066c91307fa108410d80930042003c469831506e204cc00f8fa912560a3417883a5084e1e8c3d2877d10361ccc0668851201626f4334924f06521c1c44889a6819b003c00b813100d601fc06682f51a3504ce469829506e20ff410d809302960bc41d284270f461df440d8735125604cc4de86a7201619dc33d88511382478c4c44133862e206c3be88d306e21a2c3348711065204540998851112242044d387070a4614b45ff89991312187c848845b13712246469800f002e177c26a824b12e6020c443806f19991cd61b8880d07d626f44e088910cc61c0c26a86a10c5225ca0a5c8d30842086c010800f05d20a3439a89bd1122177c26a86e112e6270431487030295224684089a70a4614b429c89991312214409190910702040c23e815a90e721cc4de867d0d5921ce291852d0a7226644c48851020601f4813483b8e061bf438389c1138a269c2ee8cd49033109c8278326902b198433486ad13791cd6010800f101a27441464727a0c2493a35ec0c51e1d0b6604b83d915e10b567ff8fe305b20b54243800902d915ce3e88818803f024c00f8dc688570b8c79d42d18d6e1baa141c1eb1d95052e13282830296256a137c4110879052e1b886bd056904fe0ec85630da9008e1c1867d0675007e45680c3003e3d6c1718d350046005c8068f3a803f030c00f8023001e005c09f8d1b201a020423e8f291eb23d3c01b84a917d2451a09fc0c31a6a003c011801700fe0abc0408467003e0c8c806813f1e8a11f479a8051007212a405187210f72417c79e413f84b600dc137875d0e5248c204fc689020e419200fc097013e3ab400f8ec9034a393c0d48eb506623a8412d82d1095602546fd80230646003c00b80c319fa020423389b11d99027e00f80230646003c00b8191032610ac7b48f5506623ce412d82e32172027c040846713623e6200fc097012a007c0c280c51bf5007e2518493030204fc04b801f102a0f842c783cb07ba1c9c39a8e951dde052c17188e502c21764888889a827f027439a8097003e205419685730d1206042518493027e23a42c7818507d63c4435488da827f1cd404b801f0e4e036c011809510e6382474a85d92222252441d88a306e6030c45d9047027d21ce00f8181012e025484e9086902b1c9c75a81851ded1c9e0c8819d1d29007e0c080230e4e15cc39a81810bbe003c011801f06fa128c249858f102a459434483110042003c189828b10bb1b7c32985fa8e7b0f2c82a47358ae61a2401180970d9e1cd421c90648e6b025c36781810e4f177c12c45738302008c04b800f003e042c2b986cf8d9e06140c58e5a8d9f393c0cb8e948ae7060405042d185c60b9475083311d69052e77b83311dd1008e04b8093012a052c6fd8d75113a024c04b814b1aea02546fd8023029a0b420a5d2a90e4e1b3c0a5802301f6040c0c98573029a028485c4573812e025410885731e0d1c9e367814b023e)) (q (ReplayFast.packedGroup 6 0xc7c14643398bd6129213fc27f06fe0fa419c505b8f72140282ac03f228140f60e780a48fab0c6c18f86490cb617ec14642c985920b041b2420b84161f5481e504f8a0a16825fec32f17f904be0a480d3025d411e0c48894a07b36a4109420b808a015c105903c8fab011402b90e90fa940f687483649df3132477c5035831200cc09a80d1229539de26582091cee05fa817c54b031215ba813c5550b2116860f3854d0b41409606a81b917f905ee2aa817a8f13023c3c44e978aaa462a723c05700c611fa3a3c7471c8e065c0d28e969c8f1d1c7238e509ffb0a148c24e07802243f20eec1e11c0e07727f4c05f23793f6619881c51f4710e41fc4f6980c244127abc2fd017d3d56031883503f6441277cc6970d32018c2324e599df206a40d28e589df33be40d18e5c9e9f068c2768f3da11e028a79cc2fd03fe02e203dc07b01093ca689f90db22553c560a690f0940f44fc84689b0903b3c540d28e5e859701ec8a682fd05f620d4264843f00ae02540218da921e242cc0a891a31bd61a5c232407ba29a0bf441a84c900ae0b2c40e807b08c61184328812b1fa92076165914d05fa0bec41a84c9087e015c04a90b3103a37ac23286970be2281a77bc25b21f11e262a687889d9b0c2405e4ecb8a9218c48ce4969809e25a2195c2c506553ad62a681e702d53ab6190831d02f93a862aa80d5125645ba74ec4cb041202ea749c1b503ea1b9473bc0190175392e164807e9c5b157c8aa4e1d8d3a1512706c4cb040202fa704c01500520a1a195c32b0511381e06a817e9c0b1a1c19d4df7a15e44ea6f5c69902560d926e4c3f302de0fe26e1c4bb2205281e02b8095058601ec5034da9829243c26d3c331051119a601f86689a9b06bc9464d31807a4482683c03d232d209e41a88269a0b12d49304637897618da67bc09122b1333601f9130995300f48ba4c03830646b241dc4a710752ffe25c921097e300cc9324be5808647c257bc37d23c92bc63338bf0939b00c489949c5807a4302407c317101d16ee20885ba827b0dbc09e4593808a49ba099c4010265101e25c859285a3101c16849c18982480a4dec4b1242926e61b791e6936312ac86849a7831e422a04fc3df013d04761f0811c93330e045f249918d0647624c4c1232121261631882da8227044c1444973887e12924b4c46b20bd25962aa81b50b1d15762ae84f692c315242d0495b80ba22da4a8c5c3242d2506274846924b5236e02188b7029a06bc46d900124f124f6021814d1ff91cd60228734925707dc21982549227130423e90d2921f176c2c548f780a21c22479c04b24e123be0c0858a91d306ec86348e58aaa07042c848e1833644da46dc8db0102426c04148db80b601647f282c30109234e0fc855b036605e2416c4ad0bb220b245dd12909da1d343d8925a916f010c86648b188fa017445148ad829a4032451c0451fd122763d788009137152c44ac4a721c5221e260846090e7010402e84c1216121460bc849701751d6e3ad87688f1712ec3c5483b89d2447a40ac0f3005515e62bc84a48fa3110486747a5837e15542578093098a487400880150dca081c8c447678306460239ec18322ed1c9e2a484b50f111b4e2ad91c88cd31d9c225461189864a6a2ddc243247114961ec91508a4303540bb4067887e019c87f4501896a45721fac6b50da90fae0c5818f1ba10f3633583cc87c7025c04983d3a1da43da1e8c68902064662169c0fb05a50f3635a83b50da50eae334872685b30a5415a414b8cde0ca209ec669064d04761be86830675032e1c390828113024c06580890626256c09e811d045208d411c8231116221444d388872222428408f81590b5616ec07e8999058e01f44c48973061e146c47b8d9708563ca208ec13d0196022408e830f0042003c1478eec827b022409e80cb012a052c1718e1b018a3bd20a5c0cb011209940a5831312b6024c4398dc71bb208d4428807d08ea25ca116c69d1bb1052e0a582e3205a08560648ef48297024c04a8873027f33640638d54823b0474189895a823b047409ec30f11ed047608e888706fe04f404e8872823b0dfc09e811d074a007c1f483d307da23dc4a089c1027e0cd407d810710a226242999157137904fe35a83fb027e21441b984270f3e1e3c7ec8309122504fe049809703b20dfc00f815702b201f409189731332148428d89a70afe262209ec229046a08c44588851110e047c07d8158823b025c049830f11ee047477e82350462214444380fb03ad04761de83a9138218444a040898196025c04988d3029604744ad8371042a22c445d8229027e08b44e0813d0112036c0eb8887077e36140c58e92827b0e941e883e9084e2504443879f0d6a05843c790a28113052c08e895b045a27041148095027a25046d48089138a244c37c80b31c1904f61148097027a0eb47498e5902c203ec443422d8452025c16c83eb128204f457b9063110d04fe065814b023a256c10a88b1045222ec469837101260084007892b051a08b417883a5084e1e8c3d0877d0fa20eac09f83290cd219bc1e6413f9256256c114813f07c62704381900b13790f8e1f786ab110e26f4072905d0e0e26242be89a6827f036c4a08097027e0fbc44381611d3904fe4a083a51256025c04989c107ea19bc35a813e87570e946d483d907ae27144e088870cde) (ReplayFast.packedGroup 6 0x13a42ee87ad0f66095c7f18ff703c643bc1da8574a3fb44646438c8923ca05348fe82590bba4352930d2611a29499604e81c10bfe0714937814d23c616fc88c85df0bba43542fc9264a1ab3cfc79b8f3b1e8643544a0526f94de40b6061902ca4d3322464391e51e7d498606182e71a4529be16f8a6f1c6e02749308e0b019233a48be88b11c4e38c44a087b31fee22542a58e012406493e0dc924ea4cb29dc26a8a90a4c30b7c930917d0eb20cc49015261813a29bc71b82df095233a48be920324bf3f643668e3109d22fc43d98ff7107615d471e854b0da638028e8c1d3249d29be16f81c1013a29bc70580c919d2480c72281d3249e17fc0ea8a7709aa2a442e98e3094df027416f92031c8a177c0e3915d0872478c36c8255201638c434e8a6f152a1bfc8e88aa8a49f0b1c0124f4b85c60b9c7a550cda27e1ecc7fb873909e23ca406890c703c64a0c0744887a26a43423c2c05d08fa221a0e0c7850952390474481c11f62281c0d280c51e3a2cbc7448fb1227e1ecc7fb8fa509f220ec7dd85dd219a17347e150cd89e22a0c86681b31dbd0706744925f03823dcc7a78fa48383030c6a18e89018a3c744898f8b1f82177c25684a90072073421c924f226e09548748fa5038207e47dd8cd50a2a465c7e1525f8186350c74480c51e3a244c7c585df095200e404e8b2f249f073421c90b704aa04c47d290d109da1eb43d987b90e722ffc0748fbb01a207e476f523f800e1402918c13909da27b28f3c34d23cd485e7b582e51eb548560628e60a423028c39287b1240b434471852039c420b9470d5201818a343a8ebd1d719d147c60d18f6ea37739ac0d48e80a233017423e88b692e749b44b9847e8abb44648b5855ca23324f40d79119237605f28b7d16f0145479e1a582fea3cb05340e385df22aa0962487c54f038e243a8f1c1c5087209628cbc5050b8e1ba46095151894216423c2d151232e39047d28785018a3c723c2ccbb197a12a401c814d23c611243d687b70f721cac051818122aa09642ee85df1f763ec45ff81931f161e1476f5155829a45548fe51e3829a139c2748fb12277071c2ef913b062609628ecc4e91a69475e0648e0a9c330b9470c51d5a26a2ffa8a8d151074a2cba8a8d151018a3902769c5d91da5473e0c28ed6a2a33dcc8cb9151058e47267a282e31ec1454678e81c5029a10e48a851bd99220b8c64451b19eba0b8c79f442b88563d6a8d6cf5305c63cda8ceceb105c63a92448c8911dd944e689c8d20a32f350c8c5c0c31c81461e32784f6a30b064c681517d9c260b8c70d5175a2ee11f41878b4aa1fb010c041917d0109369e17484a9007200946d3818121f91c2606e870891e7011416391811b4e23cc8c785ed22e9460618d831f050d45de23e9296867312b426280950a9e43fc80f8443067145d632085faa1af012c1f4801b00be435a813c8e91d2e473c81350e38636438a012c04b0662369c479802504be407c088516f8f721c8285ac1b304a1421676581a924013d463b28ef69a333d4423c846b1a313d4668e846d1ea122ee2a688ba9fd7015c79c84c91df2453403d846305f619447f24f8f85d20caa7bfc379247d3a2e21c90b49a8b0d6430a495b9a8a119c745847508d639f44ad8f7e9d1735142338fa71d1611a445b805d1f1d35166a2847508f234da6a2cd4508ee3e9a7cccf991a6e11a46964f9988ee3faa7bcc77b210934a6694847508d63de2694cf9908d23e02692d16f1a5211d42358d249a5345bc69984691a5145be23c847708da3dea8b3c7b30e7203c289cc0c31c3d30ee045854d2272458261ccc3b18720d928aec4390bbe095425683f70382105c2ef84ad226e09544508218a2b704c407851598a661a928abc2c721ca22b28aad0012019454612c84d501091d66025814d058e1d6480648db8bbe12b42c7478588fa236a186c14d0086096421d830d0f0a45928a5c3d502f945260128013022144ee021913aa28f0c6c18e83f09e9f00e42548f4ea2832034146513b838e430a6d3c2e91b4d44de12c811f04a944ce1748fd8a26314144b05129807212a44a08be983522fa2815c14d20550b561c9819105aa4802890c06308c1349e2348d26a22334dc2748d3ca20700e42c4858f09ce060479e4e5b9cb613a472e41c18aaa07042c7502586624092813c1bb204d43fe25685d9230d43f605185f322cd43e60c58789240141967d285f91e7506d60c881851df905ee0da817a81a7034c83250f7838e163287ac44304be00aa876c55502fd43a674490e783163b7a871c37d06c943863d890549a633b843058ede90a3152c698478b811e15343c5429d90a20a7286dc4e9240a422a86ac7e910751e2625d8788a1a300f48a450cf8272063c07447eba18e1fac89550cda27e1fa48634851801a00440fa81b110a1431e2a584f1031e15ba197c32f021943063188d1ea1731e243d650b38d321a542db50b1a2b61eb2851c2f31c1942861c98a42a13f14144c1509d87a20cf484dc6830b19392e02281531c95425e0c38135064a4352846c04f0a01422e2538bf0a10f13b439e50818336275a83bc4130de541d636383a0a0df061c75ac3931d6941b627884ed1e0d419606a82129d97024476547c98f9213ca831c20910692ff60a88bfc9a0f03440c18d06a0c300047f1925ea0bb19642fd43e98636)))) (q (q (ReplayFast.packedGroup 6 0x10e417483311b4e0fc415f91fc81bb02dc0e084a90cd2037409790550f6a1db40628886a02347040be48879dea445c791470997fe3c6a097c0c51dd90376334812f038217fc05b84390e12221c80880dd11ef39ec5038f9a81bb00e425490550f6e1cac05187ad0f6a1db42fc808b09f240b45f0847d2296445c12d8ff11d1a281c06e88f71f05452e7338a071eb940b627684e91d01404601c84a920aa1edc39580a303021ed43ae85f9029a0c8c7ad8039095217e482a87b50eba1edc39580a303020534191843904b2177488c87ad0f722a1a191c04304b609cc7f882af064601fc00c8108950f3d4c5ff8f5e910f3cfc5038e65038a44640a68f3704b23cec2ee894123aa3d0a384c1c1016e04bc3348439095200e404589130bbe15d481587c720aa17e486087b50f5a1edc3b687b90e56028c8a5911704b63e447f880510e111f1e3e388871cc91f1e48991608cd304bc0e080b7095200e470990550f6a1eb43db876d0f721f2c39580a30cd2382c0cb8185033e37cc7008e371d2e386c1c8825b130a390a334c181016e070421c86691be6281c0c58e371c02244c8168e311c4e390c8b48e3c8cd3318c630911923ca05347138e3704a2096471881e30b7e177471e9223226104be09781c10952030c68a90550f6a1db46a3915f1a3d04be05b81c1095233a470981d5056219a412d8e1a816f0704097809d016e404454380c51652474445884a90072485c3e385f308961eb43dc900105ca452e7a992951ec540067ba92951ecd1f1e16f803922961f1c27687b30e724032594d00116523cca8b0cf37252a3d1a3e3c4a90072112482a90d10f8d404605b8a8701864892602c6d118092a1e90180b7825e070405b80ef150e03148084e1d8b9a3872808ce61095222444588d319e063c3402890d10f5a1ee482f8f22950f02dc077812f05be07042548df31c1645f46318c61008a0b1c70d8407085e10d488e8e45026238c486884ed10031a742e987e0880f22c471382c7062a0bcc7218631096e182c31c88010f5e4812077d14323ad03b667a80c31be502de04e812f05be07042548039087203b405b9011080e03bc16383151162412427c859308921eb43d987b90e72403480181fd219a1cb40d98ec3252a3b82396ca31150e187c54441fd9f6a4a547c140efa022164c21c84f90e5a06cc8ce80390952164c22487b30e721eb47f185ff01a243348b080e901de32c46578f3f1f5a04c413385f90bba095c0fe8b008e5b13e42ff84a90072493c53885f908fa3cfc86a90cd205a3a922c9c4f109da3e6a203c1c1025e027407680b7202210e416f84a90072073420382c7062a0bcc48985df216e095409881e308360bfc2c9825d06461cd42f9844b0f5a1ecc3968739200e03c42768f7c880f02dc0e0812f013a03b480884a90072244c2ef90b7026215d486884ed0f5a1ecc3dc873901d2033c00380d1235a2ffc203905f1f7a234c69845759e763df42ba8fa8a02310e416f915b058e22c418a8e671ce60bcc74684b900a2182c318901120bd456e73282e31ccd43064898e731d1a15d60288ccc816f03b40618439013a04bc16f84a9007233d405b8d3b227e13c486687b31a061ce47fb81b3205a34fc2a4856f0aea16fc366825922b63e8a816c1f90bba095205bd02d01da030c61e8c3f025e33d421c809d05be12a401c81cd095a177c85b8255226e351c09881e3097e30ec2c584e708921eb43d9872d0e7203c40748323000e0fc405b841705e60b147454c3b897e15542a78d031a7e430461d502da05a03b621c809d025e0b7c0e084a9007237cc923917d008a0b1c9308e37227e13c486687b31c021ce47fb80ed1c7a20ec71840ed8366234c0fc928101d9498671890d109da1eb43d987b90e72498471e89131c4e45a47215261839a10e42ed90b704aa04c40fc80e901a23802806c2c721ca0a24806915b8646456a927c4f91509491e0978df30872027416f81c1095200e4674917d065638dc89f84f1219a1ecc70087391fee38c409c911f01d238f406788d2865737cc0e685df22ba391485b86db248e0cac1c692291c621964276869d09fa2a22923c5df216e10e40e6913702b5452e73582e51ccd29be9238e61033a39aa3e3c2df18d631a473282c70e6a4394733825d114640341728fe51cd639ec2198e8b09d2106c74081cd09aa09523acc2891c0e452a162c2c5057e0d920bdc1f7073205ea097c2df14de04bc3ac80c3018a343c4588f0309721f1c8e8cefd05ca3bd23e3cf0d11623c0c254808b23a2493c78b8e9b1dea25042a587b10f8e18c47915157a2ae06740d48f16a2af3bf40cf8f6e8eb304bc0258a6f05be030c04e9261029a0b1c45691570eb24604042805d00b20cc419b85fb0c9a19648f29217101a144c27b84d50fd9498616f84a9007248940b6cc3d187e012c0e284391fb20cc401283f1057e34d41c886bf23fa34ec90084e9019e03542248d030f5a152c7f1816ca3fb10e40e291fca44b348c1728d1ea403489408851fd8bbe095485b8417028d04be0978a6f018a22428a1c0c3240104be53780c3013a4994930812f20030b8c1738f4c825f05340218c89190e49a488c8f3723fa49bc2199001047e450c0978503242e483c89a8940a4df47f40d78ea52232321c64491e524d205342a58f371e6612a490b90d51282) (q (ReplayFast.packedGroup 6 0x28c39287b1089617cc1828288865712a4367832b1cca3a3473383c91d11214625480391652456c8d88439034a1e24866919c81bb1c8439290e101b920b602b8f39232601148c08fe490573a345038fb4902312a401c88f7014640b484747c7a37606948f847a999220b9464f479d9982330c1b2416782ce42a4884479b9e963cb41728f308f1307d485a47658f5206440d48e508ebb36a48d24759a0aa3d8477b8fc08db732ec82a8c868d9f12a44488eed1e3a1b3c36d4723991e0b8c64347099902320c1b246db9dea3bb477b8f228d9f1d9482a4669a0da396a2c3c26b0c4a203a2bac11f042515760bf817903660e722a9cc8d05c63212203cbd1046a27d21e4cf5120a90cae2548039032e028c39487250eda1ec48688fa91eb63bdc79d40b78c6243e203dc05708ce49f403d80430612020a03dc467231a131405b927d05fa0bec887809900ae0cac23a846b1efa3be403d9121250e047c328860f220a19643228653070a0e0428892210b560c141d186cf24323c3425686dd03b20fcc59482fe8657119c05b927d05fa0bec262910f0132015c1918ef900f64484943811f0ca2183c88286590c8a194c1c283810a2248842d583a3243212b41828f1d0dba07643a383f3165e0bfa191cfa508d23e2a186c6d925450bfe522823914950a8e1e7817c8433192c82241fd8b0e1aec25281df8dbe06d6322863282cf125c24591092192163a097c2f1062904b60bf81de81bb3f047dd8fb11d963d8205bc46700ae22dc862918d0952443c26291f303c6434c7f580b701ba11ac79b8e731f063b0c2fc885081bb3eec7448edf1f62152440840b7a35a11ac8e440a1838a0cc41f84059838202dc050812f01da031402c8f0d018a3bf4254803901163d3c73080dd11623c0c77a805122523c5c256812d0376155474b88e9082e1e74416882b20b63c6a096c0c51dfa054c74d80a305aa0e4c394872101661db47f180ef82ce05ac004848705b503760628efd1e9e398402184a9007217fc77690550bf21eb43db87b90e56028c0c0915702a6155474b88e922ea105c781882d0e110166076812f014202dc0e084a90072016406e812d11ed037606e88b1058e01142548039115a00640da80a30e421c943dc87b101de3df494a8fa8836b05340c0816d0aba430a077c8b1095200e422484e709d224f40fe816d22dd0376254803901de0374096d02d08921edc39580a32376068c5038f6e81df12a401c8f6b1e763e6c5f4905481bb44640a684a90072037482a85f90f6a1eb43db875d0f721cac051818102da0c8c3698a8681bb4464799926922523cda02cc0ed025e028405b81c1095200e425689130bbe06d402c80dd1ed63df47d48e7b034645bc94a40dd81ba1eb43dc90011e9e39cc94a8e8c81bb12a401c844921a2139c7398e8d252a399c3dd872319ee028c2a388ee80b30b1c02285df029a03bc0e3902b115a0214129843301ba006402d8059025a086408490e30986153c85e41b5922612a42ba81b50f8e415486087ad1e9e1ee480041b58bfe177c2b1814d038e49a4815830d0bf240545b78b630a72278a077c14d227503b609780a1016e070407780c31a4606d40768f4f1a6906d60618d23095200e40da8d3b0352028c39287b123b211220dac0c31a4612a401c84ad0bbe071c0da84e708921edc39580a303223a8468141b59a92351c0e38d23121e43dc2c58d3f19aa15542a986e91a06255c36f81910cee295454f8aa9061e189451f417b9cca281c79f416d82da06440d48ed682db3aec0c98f6e82a706d475d819d1d3504be05080b7095200e4710812f1c6e06a405187250f623734224412f8142388405b8153025e02847108c6318c202dc254803923ca382c0ce80a30e521c84392879b1fc61ec422484e71c3612b47108c6318c24794705819d02da3ad41c98e3d21fe1b347228423079104be09780ee82db409c700412f8142388405b812f02a737cc7a78e30825f33a40508e21016e12a401c812f1c6e06a405187250f622fc4718412f8142388405b84a9007212b47218e1b0c620374700819101461c8439287890f6238f422484e7121d03760e385df0aaa3a5c495879d11b5028605b81c101ba04bc0b680a111620b1c6d384a9242a031469840a1816e03740e0816d058e369c1748e8b1162412405084f911ee40b45ac8acf0c3e186c5ad900316ad02861638e8b087201141749181039a12b42ef915d216e095489b86d90db6054c20d82ff06c2016c12e87d10e6a48a432c84fd0142162c151855501b105b6077812f016e05ec0b68a07018634ea0b6c0b701ba04bc0b680ec82f7070405b80dd025e05b417484a90072073425685df22ba1b6436d80c31a8e33d461d858b09ce11243d687b70f721cac94a80a31a56062c2608d0321a613f404b91c712e505b621c82e9095200e40e283311fb2012c6d3914701860fc415f8c3f02da1afc8fe92011a7603548c2412f81ba02dc2548039025e0b1c6d38df302f6382c0cb921082f702dc06e81c1025e0b1c6d38df305d212a421c84071c3504be0778ce901ba0ba405b84a9087204bc71b8a071be607141988fd924be012c1f886bf0326380406a9200825f070405b80dd05d210e46318c61039a12b42ef915d226e1b6c0978df30656062c700817b0aaa0b142c58759203e196427e412f839a) (ReplayFast.packedGroup 6 0x440bc817d082e4492392d16708911c661c0909c81a7034c39246db899646fa31bc8070c6d1b3e25b8505211a1ba43df87f30b3d18b6170862c81cf0c94068839304ea1da43b587370e9e1e6494980e688b311b42fc860b05621162316c39304e9116631684588b4311cc02782b10e32417a242c3790569113e0d289b11ff2481a01bc037251d10ae8058c1887f317ac31986430bf90e36610900b14210c063a987f685e311bc8b442cb91c609ac47c40e78076066419280e68247048c28a427584b62612094c54d031a0e4c12d863105c249dc83d407b864a09d202bc2f102520b1c021807b24c61f5462b805682a30bb481e412987f204a202bc2f100ae43c46d48151245504a603d8ddf221e0bc4021807b18aa315c0949145220104a617882cb00ae010c93e82fb0c2617fc17e910f00f6367c62a8c571b1e36f46ec875d0252182c2fc830700fa0e3450941698a0a079c2d0854d030e1fbc3f8874b0f7a48fc0b442f1889e498c178842b060201ec6ef444f85e210ac180807b07f23682215c44f08ce10ac86c444f88ce463403d8d9d08ea365a180c4850602015c2428f3900f6113c8c9927d05f6315462b8fe4890b49f4242830524f5121693e82fb221e01ec227918d232622c408f8613221e078c6b48d8f1b7a371c6ec860b180635f49108dd50a2a12062e4850509aa303a227c2f100f6367a180c04100ae49ec8bc927d221e0c0411e807e889731ac6348364885749ec180927c85e30bc41fcd27b060a49f21c6c23517b90bfe2658fe885e301ec6ef807b00ae0bc42408483090a35a42628de11b8e0bfc8628dd506731ba42e3863a85ff13b401f807b1b1e04dc2e98dd905fe17e434e87e108990bc617f82f1218a01ec8f98dd51afa12ec6ec8dad20aa18c485c42f185fe0bc2195c32b1b7611d46dc432b88d611a46e242ff80f6376423a8dc685e349f4179807b05fe375491082f085ff36b46ec863120aa1ed44038dc31bc10bc66be8d691b1e341c6e341fd988a310c1b241fb83ea15720bdc0452301034e3d8844e816f36d40c38d8c80f7015c93e910f05fa034c0fd80b700f622b478a8723237a0b0a03dc0b705be034c8f9910f03c649f417d807b02f607f4163882d18d632c47948c7683fb05ec05b80d324fa0bf417d807b10a21c8c8de8fe482f702dc16f80d323e6431488781e324fa0bf417d807b0bbe0c240bd882d18d632b465c88bb18ed05ee5948723237a3f9485b40b781a649f405b83091e2902de88780d303f647cc93e82fd05f60bcc03d8057016e452c41581fd02f6464c7258243047a204410c922d0f8e0e8c17486dd07ed07f60fe8ef6816f443c06981fb23e6431493e82fd05f60bcc03d84a90072015c48985df0c260c2c182830905e2392c416879d192231ac65c80b718ed0bc625480390bfe0bc47328f2f1e8e3d0c05b8ea485e312a401c81fd0eb21edc39580a3030243a412c85f92016082e5b68ad10c3e2dba0fec4a900721da43b687b10e52415487480a281bb062c75b40d3898a082c02180d3058e037416f88f323021ea48c740dd81a60b1c1058043059607f4262807b095200e46d3915701461c943d8844b0be60fa48c78ca5195a32c48948c9e81a7082c93e82fd098a034c7f480dd0e4646f48d140dd80f607f493e82f30d9e034c91082f1098a3fa410582fd095200e405187290e4a1db43d886db0eb20ce2069c07b24fa0bcc367820b059607f417e84c5221e034c8d68723237a46c48d1819f040a43548ce82e31ebe3d6c2e4919a81a7443c93e82fd0416034c03d82f30d9e0b2c0fe84c5095200e417f82050656028c06e8c87067332248d1432b80ae06048ab819f17ca32bc658910485ff12a401c82f10146037486a42f1833e473a105c1fd24fa0bec887807b0132082c16f82f123260b1c458811f02b20e141c0838d0c260a2481d82ff07f237240ec42ff89f202645379217165e0784816872c85e3443c0f1915b112246c44708f29233a488417f420b83fa49f4179910f00f6204419591570e8e464c174820502b20e141c08f8f207637220fed27d05fa0bec262910f03fa0b7c178804306720b1c47991810f52082a19cc2f103fa49f417e84c50e4646f48d183091b510bfe7a182e31ebd0bc60fe82df095a49f417e910f05e246348c98045058e047c0ac838105120a1c26a825f203e17ec33f8339253e1622178c1fd24fa0bcc03d84a922b622441789221233a341c21542f189520bc47978f471e923cec7a1863121a222746e142f189520b8c7b08f5f1eb63d9482a85c9026e13b434e87e083fb1314256927d05fa0bec887807b0952221c0fe9193058e047c0a88da704320e7474b82130a9e176485f9103231e098e32486de83fb221c16584c5095a49f417e82fb221e07f40e988e5023e054410c86ef04c6153c2ec85b32122162a131c4c511ca402c887811f110e07f40e985ff008649f417e82fb00ae025406982130aaa3ab48d1864d197a32246568cc704c617e434e89bf005507f603d927d05e61b3c44384c5095a0bf417d910f0952026404a82f111ca047c0a885bb04320e743778e9702a6084c2a785d90b66440c17f845d03f92396443927d061243c2443c4ad221e49f417e82f300f60cac8c982c7023e05641c0888705d23e3c952825f203e48a419c88e50425221e254803914de))) (q (q (ReplayFast.packedGroup 6 0x1314259874b1d863b84700863105d51d2e26284c3072617147d68f431f7a38f487787ab222d17161c984c1096641bc3a8874b0eda1fbc4c28fb51f2217148278fa8958f3c5c3688f24941305440764561887e11fa277c6590ca615821cdcc45095e46dc0a892630386024c2ff84ef13b628241cd8bc9158703b48758e9a9413276c2ff8acb01da3a6c77a8393179241d446783a1082a1b245cb8c4313c702cc70549db973e3c72277c04724c6311425780a703023f7c8db81d103862b0c4ed8069008e498c2ff8c45095e029c7ef81d1060a0c3c26a9177010a3f84041901b01f6016c30984ef15f62fd45d38af50abd13be2ff8d2913c630245cb8b15185613bc27482950c52419a4f1c9e320c9276e6228047095e029c0c091b71fbe07440a8926313b6130c26b8467158d276e02384af0386498c0e88fdf236e029c0c08c451586270402b85ff0422276c60b8ac903aa07ac92049db8bfe08dc11589db1596406c0918a0920c92f7e2e885d30b963e5a563c5ff06222b1c60b8bd920ca08a40768bff08463f0a563c5ff047208ac5ef90650ba6173c5ff8fb295870c14188830f15862e245f7847f229a2b1a5f7cbef04722f4a5c4c46724123492561c4d5099e17845c48ac71586492469a4b898bfe453405f8fdb1a4a16b40308afb17f62e245fa861317f218d430d8fc0958f2b1c5618d3a958f2b0c69a8ce90a8a340a561c0c71c6238dc700854b12c1285e32c864509ed28265648ac70a322b0a501ca17140614745044c69823e318e2d68212988b07440a886e09887131486f8fda96c310fc5b042eb85ea0baa5ffc5f91d4a0ce479f4b9f8bf23bb25b0c4c10949157e1358f4487d3233c1ce80d50abe0fa24b0c4a721b515d691a8574860344ac180896096bf44d42264ab99eee03a6068818d01d12ace068803d031640a492d4aa588d22ffa547c4af0c2116d628384cb04020bfc70685dd151e144c2da4a8f8caa155c50385b88b6b16d42db8559140d28ce5478621146528fe51f862115492ac607686d11f3516661e083b5173d165e2cb8b5f156616745b545978b322ac42cb8ab88b3316642cd8b6097430ea41de83b9174130fe0cf81971cd11fae25387ea91ef1bf447b40d38952034a227c4ab089d30ee25390c689c73be42714bdd8bb62f721c3c3870d512f9e06a91a6917712b445d49c5894e271231dc4bb0c75002e048800a87d3025c8c4433387d20cca5e8c631237225a231bc9690c1618dc3e04b478d82129244ac46b00b1221e0d8921c8f4b11c4846454583ca0ce62e784e9094e152c44a91ff20c21f92076cf6b110e13045e88d2308ee15147bb87a51dfa3dd407680631d26141c7a68ebb1ee218c42a684bb067103b67b98f751a4638840768db724c6448c79985ff060a0c3c5a382b11e9a0bd456b47a597a2348c5f388871ed62f4469184770a8a20d40f180c91b6e07443d28e6b18063aea2a2cf6b17a2348c23b8033110e3dbc253908b09d21eb43d987b70f9a021c61f8db718763bf409d85cf0a8a3dcc34e8f769877498c79981c31cd604e461d8e21009a01cc1588f72987f129c02c80c91dfa30ee7a685071eea3b2c7b84bd1910e22c4799847d250e3dac26f8f730bfe2d1c7bb84750d3a2fca443cf6b1ece11a45e88d2300ae388402c8db724c649ec7998f4d05be00fc4438f6f094e13a422487b50eda445c7ba4887808212bc44381d103e63bf47358ebb17d307946014bd19ece01a45e88f7117d23dbc5f8c4ad08fe22ea5f4cf6b21161eb43dc8f671ee625a47ba4bd19ed611a45e8908d1ede1eec3d7908a8b4300c42d04be7818e38825f2c46f17cd201617a880497bb153c8f44bd19ed62f747358bd11c4207440618db697a33dac5ee8e6b08e2327c64e81d11b6e03245e84bdd88e2013c28087c3010e00bc09c8073193e32747b982b11e66498c6db80c3019238845e8cefd0bbe441c7bb8f751d76171c2a686ce96db17049484b478bf23dca597c25304aa0e140ad4ad1898a3a4a567c03d21992a1e5a28b4f0a3a2d1a509ca1300b129be406810894ab152c2e081ef09792916711846b1c5d284e7be846b1f49281e20e86ee93eb01644f1c475064524ae27684e91ac9243e32c8fc691ef1bd437d8bd891e73e742788e7c81a700e406948ef91d23762069c0d3014523a62fc8d9e91cb0aa43d448e1837a1d5a45dc4c324b122760e491f4912308242dc48878396029a428c797078d1d4e02b81c0897b12f4282912f241d197608b853b24d6492a26fc6a70d5e19141a6860e829313e406a8bfd012e214432e9013008a43ec26f810302920d94164825d051a00ac34287d089bf13e406a901322d6409427b84df0ea521463209186905b064c636482b80960cc41474121823e048405d481d9b66357c0c78d72902336d434e8db0883702f420d80ba8fef1fdc40e8d8c8fef1fdc6e781971cfd1fde0cd819f1acd138e2648f54824f138c09380d88fe319ec35447e180c61324231472f80863fca18fc1b122e10bae028872e8093196c324831f06360bac02485fb051d01ee12d803b00f505ee163817a8fab156c73b465d8c92197427b47c785ca42123d8c5110caa471a26ec4dd0b211ea62f7860e8f331dfc193476ba3223d5c1b2475da01e4a142f8828a8eb30e140ae4151808e05423a9c39d02f91d3e0df91b30aaa) (ReplayFast.packedGroup 6 0x296c40282cf12f11d2e1c0833d0c820c4414f873504ba438c219815880b70c2c02d42a9881e1a5c15490e280b70c4c009829f07d20f441c0898d225a0c443a58687067a03cc02d8945128e2ce45348ae91ffa027447d8bb10c42293c5e648fb94d22eec03b8a5310ba2f0c2b38dd080b70e041f4829f00262634188874b0d0e0cf40798313225a0f444b488fb15aa29445ad8b2511fa3ff402d8a5310ba2d9c2b38a6b14f6018454d8243041f26141074a9b94a2148455b8161016637f253dc687067a29445358219192e255c5654a6b882210cc29083d2949f0a9489e405b80b601dc02e8b4f20a218845ba496987020fa414f8013131a0c443a58687067a03cc89683d112d20b3c48b891914ba3ff41d9809d149e01dc02e8db1170e11bc6d74a4f971e2974529885d1726159c6d9496987020fa414f8013131a0c443a58687067a03cc896831314d625a403b8a4e94d70f8c447888d1ff9293e89688a300b6017482883e314f628ec3108aa092d30fa414f8013131a0c443a58687062644b44b483e314f628ec3109057154125a61f4829f00262634188874b0d0e44b44b48a4f08fd217642e858c94a7093c0ae4a4fa29a25e41da885d154d25e66d28d17018638524b4c29f131a44b41f1474b978e2e545b782cf225a2a6c1f1c3b3013a3692009c3130622004a17cc38102b1004e1f1829f05f2004c025874a85f325e426a829f12f20f8c17c83e90b7648e41ae8413081e25a44c6c0fb1fa107860f090ed03ad25a62f990e50172381c87a828b08ce0f4418d912d02ee17c44b4909b1319267e6be81871b1d26364b48551248525a61e9896900b226347bb8db31ae636946a78d8514d617440f282cf157526363708ac692f30f8c2f9829f07020c4487288a302b91f3e3e789791ab206546b24979831a41e23e7c1a30ec918d61c0831b067a056c3208fe50a33097439a43e3853e10cc17c85f307020c4428c863507c516de2db8a2d147a0ed451445b78b6e35e42cb83c507662baa31ad0e501fe0534145825d21c61a6434b8465149e11fc57a4519853e0c448728433092a14640a682eb24da097487186970c4f293c57a4519853e0c44219838107c70cf432090e304ba1cd40ad42f98be60a7c007802106220a2a14fc3d107020c6c94c8e050676008c08e80fb0c820a7c00b80210926128c04485910a320c4c17c83e3061610cc15681468a330f4408e829f09264a6407d84a30b220e0470280890676191c011831301f60f4417c83e3049e007c46586250c4e26b44c689790a32116c4cf42f9911a1894430429f87020cec3228641253203ec07980ff023a008c70283e9053e438c2088413081e05dc3e783130c1e0b7c0528a5305f22f1454c8c25184e30a41d986f51eed0be6556861f15ca28dc56b8b15162e1ad41d982990c6a0be2556cbc7185a2c4c54d8b9518561ad41d98635052e0be2529cac71eee294c30d861714762ba4556809d02c235ca529ca530c4a2c6c37a8b1c94a72a8458c809d04d2364a527ca4f0c32189c3118b18949f293c30e86211625293e588862918491f3e189929901f60e0419d8645023a008c702860f06221f3c105496994a2185c527429fa53203fc07d83811c0a008c07983e9023a0cec3228969053e0a941888a5315921f3e0768acb0c2e18943e74acb96f629441db8b3895932b1c0764a6b94c629a437d8a6a958f2b1c1da83c5145a18945344ac7958e0ecc51e8625154d2b1e5e7861b15d5294e188820b01da2014504c3c507662f224c2d01102ed201654e8a65076a2932152c2a5100925a61898029003a252418582ac929310fc306482787020c6c21f806505d520562b58569130d201615582ea8f9f28e456983c516350fa620683e924711e46440886310fa224c447866d0a3a419a3b9c773188e31440d08c4c8ee71dcc64c819d18f91dce0cf81a918f50fa612182490ee610341f49005119d0fa624b849d091e0fa217dc06105f602e23b9c381081a0cf4321839c88b7116c28947519496294c2b28a488e970e0419e81550d0e1cd21cacffd1c090bae07f8814853f0a7c17542f988060b3c17c83950f221dca017c02f09d6433a2e2d1ed08c9145634e8af88973128450385bc840317642a782011c1a4a8441391e121fd12ce2538270873707046da42eb853600aa141c6c10dd909de28285c70a7909d62538eca84e3063c5674217906a02ec02f851483d7252474a82831bf50496826841f0422085c590812502f905ae3218655203213f20a8c58307ce1b82001c277000609c2023c1d1095e46dc1cd8a09008e3b5c3688ee2808f011c0e884af236e029c0c0839b1412070c0a88fdf158e498c0f582eb096617140b582df04b612e471b839300ae34ec7da82750ed21ef44b48fb08973079425c80511f6a18c43e7416b87260b7c368854b0e9605ac3a8876d04ea3f123a5c1e303ca26122e2c2eb05be12bc049874b0b8a078c0f288050da226167228305017d20167c188351c6d1d2e1c985470a963e0c5b09075060a0c447db8fb5229a108c71b82f517011716259839302d61d443b682751f6a1b447e244b3a4c63cfc3688f4882d312d40b441eb85be07ac175cf5d0da23d920f5c4c1098a130c0f5800904b63a947a38e131e6e20147a141eb898a130c17581eb0b8a079471e41eb9db607ac70042eb8982)) (q (ReplayFast.packedGroup 6 0xfa418d84330486092416283110675005e00983e907020c6c0c08311016e037400b9299067a16ec0c287f70c821a1c21982c50675005e05b818107d203cc2908e9702fa090c247801681bb0c440c082d2816f0c440c082d3002602dc12780dd029a090c219818107d20f441c083870d0e21740fe90e305f60a946bd8db5032a373a1c3c3130616004c05b824f01ba03fc121843306220604007846707a2133405f839b038235ec629819521c6373c168811d0b190a962f182a481bb060438c80dc830b0e040c2433b8a4205dc703929885a744b405280ff25310b4612e828a83fb0604320833b067a44b429081fd05a220b464c42d18352064463841fd86c20d7462881fd032a313214fc48d093a162a0a9c153133d03763e7829f0eca069406e429f8f9e20720f5c0f302b1019e89690192531005e1c0815903020fa41c0831b01e64064535877303d6438a007c06705a6004c1f4829f10de21dc007801706220c2c189886510d2020c43082cf00de347214fc0670926126c14f824f09ad0a7e03380970126004c05b4285852a3dfa0a2c295090a0de4333923c80cf122c1c08145067a03cc1f4833b2156004c1e8806706220c2c896831302ba015c02d8521070e02dc14286b70172031470c40b99aa635ec1688daa80cf122c1c08145067a03cc07f83e906220c2c19d90ab225a0c4c00983d1049e10cc121814d0a42203405c885d0b2e019c17d829f1bba36ec6e78cd71af6371423881950b9a29d214fd12d0bc61adc172829e8d6f29245238a510cce1d722f1c19103523b522cbc94521c61a648598c8d196a314c172859681730cec08990e504ba02e48718c3918be030c629448b828a42ac1c0833b225a0cf4009848b0866090c0a685b79b6a326c69080c321c60bec70f448b87020514855833b225a004c22f805722e5117e6da8e1f018a3bea152d1391b69051618883e907a20c6c32086830d0e1f243e980ff01f602940a282c314d6178a0a2c6610cfa1a1c3e487d301fe0c4407d80a507a20cdc189830b00260fa40a28db51eda16ec7a285211d72064c35b879b0eb9051632086830d0e1f243e980ff062203ec05283d101e60fa41c0831b028a29ac87182a503d714840be824303d6016a152c6410d061a1c3e487d3066e004c7a283e901f60f4407f8311062602940a28a6b21c6190c32383d3049e090c37782a50916130c9268b891af216dc39682690b2d0a9617d80ff01f6029426b848d091e0a942dc8d791f8e165c22f82e1053d05163a581448fa70c4c188838125324394451815a8f931a1c189831107021f2494c8fd10e32439412788a302a91f2634383d10d060c4400983e901f63a5c0e8858d049e02dc2f1c5e30e9603b2248c49122a11d2e40284450e951d765248a51148228a429890728e97292453083b515151cb65a58a0901d91ade5178a7704d2291a2f1c14501d90b0e16190fc830b1c641278158816f061405b8d7a830b061475c819d1d3106160c881851df513ce5388a7d0aca29d2267c2cf1b550a1674c8ef31b1a3bec1c98284892f317c0628c528767015c0ae42d18726079450e429f9b5634640e0428585ca290a009c80d002507ae24b8f68828b29f452f83b5148d016e208820e80270f440098687215605140f5885d00b60a1414f912d07020cf41f4830b06220c4c18d84f3128a1b841d9869d05a23ddc53584cf21c6187c34c8afc87671b847d580ed15622c7c30f8aa316ee0ecc5e744f386c20d6481190fb00ca11fa267c4cf0a5a2d641e28c0c899f306c1db8bc085a31cb42968a930c3e28d2142c68720ad07ae14f80130d0e42ac89683e906160c4402d831303d6004c14f85e905a2228c142843324690a1614f83d1028a004c34b83810d0e0cf4855828504fa0c4402d831307d2133c413875c899f124c251801f0b161a74465903b1eee18a4852897c85a31a5c15590e30c2a10cc02e923483d707ac30e862915b22b4c51c83e315cd07ae16884cf03d628bc30f8a78899f2ebc30f8ae285a32b3430f8b4c83d70ecc7bb809d1021051614f80130d0e42ac8968381067a0fa4185831100b60c4c1e8824f24720d64209874b03d605140ae805d20a20b442678b8b176a0f8c5a944cf8c3a18a458e42d1947e29fa0f5c07714a5051600e8017049e48e41ac85bb02ba015c02e9051028a417428941458bf6148489680db0622178c32985eb0dbe133c26984a5028a158c2a782d103d613cc5ac8b8d07c62ee2279c61d0c3e2bca0f5c4f30d6e1f240f58aab0c3e2b123e4c69d0a623ddc1d98a868d6f2eb430e8bbc89e7199c34584d90a3a13cc0f587d30d6e2af430e8abe8d6f0c6435b871685a31a2c396896912f2199c18c86b709b214743e441458d16178453585950e5a199c4b483190d6e25e426c851d0fc620dc3ec82d1028a1bd45134979946629ca4b4ca5f0c3a299a272c4e50d96197a3a5c24f07020a7c0ae84d51145004e1f4829f06160c4402d831300260f44872874b01fe03ec145912d04ba25144b48979049e48e426a88a3246925e618889790df626145328bb7166e14b404e8dca930b1bec4c28a370c3e17c454c4985862216ec7bb80b90a420ecc5918ab502c202cc701497996c62efc54883e3172125a65cc8bcb16e60f8c54f49458d2a104c87143e3859e0f8a3a5c3810e96056a47dca65149a) (ReplayFast.packedGroup 6 0x14b436a882f1052206c3c7869f016e07f430b8acd155e2d342088fd481bb003c1ef83dd07c201e440683cb01ba11140f58b5516ba2cd45ad85350e0219ac8f7881b149220bc0f840dd8c4611145ad4079901a007c00783df07960f8403c805b013a13cc2228a8315162984544853501ba188c1e6857323dd01e600f8075001e0e0403c80ff054e10e40aa8057008a0b4a03cc07500f20a9e13291b080f301d400783dd087201e402b82a705a73bac0628e10854f0b1c153407d87d63b5a03cc00f08720e040aa833107ba0f7c05280751a263bac0648d98803f003c1c0807d003e003c1ee83df07c201e426a81ea80f301e4169805705ab119c02c42d3801e0b161ee83df014a01d46e8401f803e0ae6007838100fb10e40ae401f801e0f7c1ee807509aa007c03c8057014a119c02c8dd0803f119c00783dd07be0f841c082b902b2057407f833100fa029400f805b04d2367c160c05700b1097663c8c49018a317202dc05b04b90ae621c800e83d71d4415c81eb16d10ae62b5856916a9007e15c801f0ad2159451842b996062c342b38a3c803f007c51a41eb8ace2d7203ac2c1049e0e040f582c1001e0f7c1f080750bb212b47e384e109b901d600783dd05a60ae41608075049e015c13084d5056b1a4c34b83130c4d098624b8c7e80eb0b0412782b5001e0f7c1f08075082617642568b210b2101d600782c1049e0e041308074857301040564261866a056203ac00f07c20f7c160824f056a0ae4169849107ba0f2c1c0831b058a01d419f80ff085e110c18d90e321f6098401542b989260b5203ac653088619640228333057201d416ac4a30b210b4e16082d1849e45ca162c55109c90b0600783df07c21634933800f07be0f842c6899907ba011416282c105a10b1600783df07c21634081831b058a10c48ed8fe4858b003c1ef83e1056a163215cc48d092601d6022807522d909f682c827d1af6067c74c42b58702040c0ac42a98662056213ec27d20b10a9e02290e501050a961b08f6884fb06240c98d8c84f713c42768ec8831f09ec0c9818f1ad509ee6e9818b1d0509e66b192ab1b81097654e8a850aca2a420fec405072d07c61db83f483db2224044802a82a721dc43c802a81bb2a0c3808a8881b3207c1bc8295057102de1bc8af080ef1854313406782a603b202dc05b0ace15a4604405b980215ac60b401f95fe15ac586401385ca0b52007c01309a2003a00bc24300b5004e06c81fd00ce02dc00b800f08ce004c1f485bb003e053403b401f86160c441c0801f1c0a04740fe8067002e003c233801307d249b405f88fb038223ba05cc86b052a218a03bc0570ea601dc1cd401f83fa02dc00b801307d20f4400f85bb101a09ec05c827d06220c2c0f68a4b01ba29620f6c30b062209940f8852d143e292452b8405059e07b20f8ca5114ba03761678eae817309ec00f880d03fa005c00983d101ba02e454a81f11eee171c2e68f711da63db20f8c3d107d2005c0fe801f101a09ec13e85bb01ba02e45128405152a08ac132801307020e4c188830b0626294452e8a3b076a02cc14a8aa705ee1dd43bb87610e920adc15a8069068a05740f884330b2a166c8e98aa881bb007c1e883e9002e07f4406827b04fa16ec13280131512287c541840501ba0e4c0f6c30b0626295c51882950166121490f82f681bb3ddc2e387011ee22a2c76986e0817307f406c8067002602e406e8057029a117a06ec5bb070207f4033801302ba10cc2db40b987a20fa400b81fd003e203413d827d0b7614b451084050a3a2a3434c82790d160c641c080d9066e02e413280f301fe004c18d839301ba057421982c521c628d4149825d06f21214015875f054e1dc43c18a5903da0bda06ec01703fa09ec2dd8a2101b2019c00784670026053491c840f14b202cc06e427d94c229a42968a6284f71354007427990f614b444140b990fa1174440851d0d52223a03bc0b91b19007e13d826501b203cc07f81fd00ce005c007801307a20e0400f827904fa46d414082a5005601dc0ae87ff08660c2c19e85b71b8a0b947ac42a590c621f419d866705523dfc14b888a84f3007c13d826501b203fc0fe8067016e005c007801307d20f441c0831b06220c0c13c82d30822103c219923500d2015c19e82a514ae28ac3338379247a0af2152c2a5028a0a143328a84854b28b41528a1a867b28a4524814514810b4e16890e305a631bc64a90a1191509e603e82790ac20baa181c07721ca05742198302867721ac431814510f909ee406801f01b203cc0fe8017001e004c1f48381111e09ec127843304862a54512833b236a0e54528833d128a438c55490b30b363e7a19eca2514d20bec15382a514b90cee18d801307d2003c00b81fd01b209ec219830301fe019c18882d314a10c0e65582c485a70b448718c4f192a0b94645427b94d2223c00f80f30702057402b807700b60bac512827b14a20a941858a5c854b02cc1678e1681b30e040ad80b707020cf432380d90d0e19f4320800f03fa41c494c801700260f4418d806900fa01e403b8159086618d47f2830304f60a4c811845b0f2200ac43d888d10fe147400f41fd816e092407d81db03ae4a640c2c4b10fe902de1f48381016e03cc07d852104860ecc02d40b7870202dc0ac40dd80ae1d4c6a940b787020cf434386412532))))) (q (q (q (ReplayFast.packedGroup 6 0x5a21abc4a724a906762168357033a06840cc8d6488bf152492a445b99e611b473844319ba635fc0c48d90885f12dc80b43778d7219dc36f42b386ee19bc1338799056510b672c83571ab6069c6c4440f8d7e1b8a204c91b0e0624621abc409187e0d5c6d944099cb236121fac55b099622421f5ce3100ae34d21f4c411081e02fa1efc66722b10b663378267064e1dfc16c41418a3e04640a043cd87de0f321e8c71507a107ae34e8de082df05bc20b81ea87bb19cc19343d187fa10b21e6c5830dc10ece2a7858e83571bac0d587550f290e7e34883470fba142a1c3cb470ddd06b60d58035035909e613c8035070d0e6e07280e110850e5e431886d04d6222200bc68f0532005a1b0c11724d50d5e0cd81a11abd0aae176927a84f70ff414a837122f509ce01f827284ef0d841ab418b81923a6a091c477038100d601a818b034a048c67f8ec900ae09dc23e89f484ef036c27c827b1db23b2476a8fe117c507fe3058c0e832f11a48684123832e062c74d812303fe244c7618edf040302bc44a41ff831600d46814123806a062c0918dfb00ae33f2091c18b032e3a6c01a81231226340a091c18b1d86036c874818b1c0211bc0cb818b1d36080476d84a921a21eb43dc82f11dc1037634e827680fb184c82482ab1fb500d60c58ecf009204e403e819703163a6c01a81a301b60604873847b073601642ef820101ba3dc47bb8ebd0c6e3aaa06ec45108f601a421c90b704aa44dc0ad8123201607fc1c08389072e0ba41cf8edd1d4e0ac406e439f8b423a8c75486371d3d0e6e02c85df04020e6c7598ec51d8e3b0485b84390d3a171c374900b04aa30840ff86f28737177c03184e3229a3ce421d830504b20e04076839787e23e8c36c83a280fb069404c807c872b3084611870317b50e1e73a81931c9d0d861b08b410dea2cfa1b0c6fd0df22dea1abcb7f16861c0c5be4353850e1a1c2fd4349891a0054054434581a2152c278913f0f5a1ecc7f187391fee482a19ec6bb219109ce2fc8272867716bc929433781f64a62017c0d1005d05ae0df8555096246cc00886e5243605f42c8841702d60e72199c4c51fde448c190c00d063b0c1405e43038986155c25242f988ea4342177c2ef15521bfc54a42ef8dfa1c1c54b42d38836084a168c2b11dd90b162c085788587199c26c87e2857319bc1dd8326856b19ec30242a980860202131c529041704640a141f18cca14ec35241eb87b60e7a079c5c701e505ee2be84f682bb44d455240f388e21b3a06ec04f0f4a14143e18b05160e021c29c8072809303cc62a804901ba099439140dd81e60d241a9804905be0d541ab8c8718aa05ec61e8c8f05ca03b406e80c90e1103ce324865b24c617f402482df06aa0d2493d82cd0d520d4c32b86ef0ca230f40f88cbb198a0ac431385f91626135458b86fb1611037621c82b48093057432d86570c920d4c1a4831b098a194465d8cc50dde1aa40248ca300c645342318309060a17ec23380dd05120aa430b820a80930d2432486a906a6195c377804901da331465d865102ba015c61e81eb0cb611cc30580dd06220c3c17485fd190e189c15884d515de2c7437e8b1881bb2d345bc8b7509aa1bec5b2404982ba015c61e81eb06aa0d4c1a483570572037465180491976331462a84730c1603243848c8f0c6218dc40490a3196d03761d2815d00ae30f40f5865b06aa0d2415c86151946098c65d82cd190e0ac430580dd15a62c6c18880f285730e940ae831d063645341858305164e098e32b8262856b195c324831d06360fcc1f881cd0db90aa65b78ad5165a2dd4153c61b0abd05760ae8651250e0a9c93d8cbb1946225462a42a782ba194494383490c921aa41a986570dde07ac182831118c2331465d8ca30c160a9c17a8c8e854f2e145ce86fd173505760ae8cbb187a3154130c47900b1057632d864903e209943018355069207c413282cd0c921aa41a986570dde194465d85f90c4e082c26a831105da30f466286df056205720f8d263190d07ae1a4835306ae0d543ce415d95de2c7c37c87030e0a30820aac4af05dd03fe18d83210e5d03ce18e831b15ba0ec457040dd863a0c6c56f831d06360eb41dd8ada816f18744df40a58b62107c09586f10caa145a00bc409022e1e0a007c2b9001e10e41c0800f0552005c3438601001e005c1c0830b062619342f485ed085e0c6c87190fb055901e636587d080eb0de429886290d49016e01e89c509e2459a00fc747016e35dc6b281831b11005e00b9267001e0f7400b89990a32040c344807500b6007c871405b801e005c08183810862056200fc64f09f5005e00783df07ba007c03c833101fe0294477800f07c20f7c06e805b049e01e407f83dd014a03cc00f83cb0702057402b80170a4205546c38d6d09d22a145608161176d05560f5815509d235d20f5ca85043e2b020aac189150a288c27481e51aa1037603c80ff001e007c16240b7816e40fc6ad40b7833606246ac4079801e10e417c401f80f2093c1c0815900f2093c04c801f001e0c6c1688057085e0b0c15a826080f3003c1ef83dd07c201e40f5880d003e0f2c05b8b4b16e22d5c59b8b6f16c62934380866d0a6208cc0f885d70ff220c205bc00f07be0f741f0807903d6203400f83cb074a0e0418d80dd1692291c5998b4516a22d3c35a86710e02) (q (ReplayFast.packedGroup 6 0x110c2208693086226a437f858d138d16de220843f09b916c600e8495167602ea2d7c67b09ed10c622184308b3719e42fd45978452278a2c6c049061a0dda2c0c037093a123400a8441004e224c2c88703111e0ad4406867b08bf042427e426f8bba41320ddc029002a19fc22f41b987c23fea0dbc1b7037206ec21e826f081a07722bec48d002a029a2bcc48d002a0c4405445738b5a41322b4c44312910d0e1a18569136e1bd44d945698df61c044ea4343939e274c37b89ae857b110c21f8fcc856f0af41a182b685970b2c13382691259159e2b389d50dfe26ca2b3c7050df226da2afc4191ae1146628c89cf0e0e26ca28ec51d132d155e1bd81f082f71a040bd455193a61be44e74545883e40c229ac0370a321c0c37c8b3b13a5148e01b896712c61bd4380896b1676256228cc7030e0a26ba28bc8570e06211a27dc443087e257c15088c689e7110c21f89bb05422352272c8dd0df2237a26ec5a90a1d12f634a86b90fa110b64b1861712b90ae61b482b8816f10b405b8974885b186421644938c3e18844bd448f92f625fc37a898088131024483435386a62372218c6790c0110b630b897a866f0cdc4e54353918e1c0c46c433793921c0c4af431d929e25ec381897e847b48e41ad8158825b1274013823d02590b0649486ff126500de19b8de1058200dc91942c19a920cdc01b843f09260c741a982c108d63e9a1a9c31d066e372a077c39301dd0c7623482c1063a1334247431d806e0cdc18e8469086235fc6c880571aae079421685d91bae153425e431d863a0d4c266842d091f0cdc6ee80371b22110c220843f1bc6183430589c9046e123a216c3371bba110c21f8de30c1a182c4d54353866e11a4220843f0bb2375c287850509aa25ba18ec337006e3644220843f1ba6173c18e8d57244210b218ec051066e374c253831d088600a400a84dd1b461cd4163835289bb0cdc6ee8ccd1bc510b66eb850f0bc210b2218cdd31b2235fc21883390a8a078c8878d56844f30ec39e82272255126e24e849508ba16f218ec30f063a0cdc24d80591bc1126e00a801d087e119c24d44939b7e124c782449b81063e62249c0c5019238a402b8d2c88bf1a0c146431d803a125418e4337866e123400a926301520c4422f4337a4c6123400a80470152029c1768fc31eee17fc01b8f490bf23c94747823509260cdc42944978afe03f427c445f8bfe117c4ae4493864a17e4496448b89160ea41d688fe891723ac1da896688e711cc47583af124111ce1d483a711c511b623688e70782252a236c3af076223fa22fcfc30bf23d22138c68909f9063e406810e806f11cc01b818f088210fc2ef85dd0a1e09c469691111a6e427c6a04271887e177c2ee845f0882143c01b8015004e09c412082450216122c2368983109601ac46689d1131e14ac7ce8dcb034a39f2138c01d092a10fc05d82711b7e030c7144271803a125405d849304e2374a249c01d092a02ec220843f0a1e124c7fa8e32892713a44c185051bae030c71f445f8bbe00dc0c781c3087e3e64236849a868b06341a24271818638e201bc037031e125421f847f21a500de1388de109ce0054220802709f213dc3428689006e45ac21f818f1f32007424a8473048a117a239c43f031e123424a90f2806f063c0c081c51eee00a400a843f095200e47cc84490f6e1cac01b80a305be0b941478f2e84e300540e18fef09f1063e220843f031e11cc2ef85dd0a1e09c424b84dd09f213dc6df8dd70926041c3408505038a093449389a31eee0eec4aa427188e6177c0c7848d002a00746e58f9d014e070c44384a70496093473e8ed10102119c1384497888210fc23985dd0a1e177c0c78015092e48742498dbf1bae11b484f4497888210fc23985dd0a1e063c00a801d092e092c4c1807f10962744295898e8923261c251898e88e711cc24884dd83861c7c27c4473891a125426b84cd08e6119c0c7849d002a261c4c784a31b9647a405381c3110e07247ce81811cfa3b447bb8345894e00f41a244cd802a007495344a3888210fc29c8523109648dc4c14491831e3782247c52310aa48dc4ce4473831e139c2478dcb09d2125c2398490891f139c24e91e9091d125e27684e909221c7c0e38d6a8923374c247c1c308db23cc27684e91d05063e0c78015003a425402b848d092a0b5426b445f817601620d4c4a92205063e24e8015004e06a47bb818f11b6177c2398491029a04241f0902a831f11b40d48f770132009c249818f092e234c248848f1d0639f44ad845f09d2126e26a896c891f110421f850f034a3ebc7c28f9d091e427a22fce831cfa3a1c254803909d220542e0845e892f00d472b4493802a1104013814d2515122e248849310fa13a4479446d80ae0054220801d092a10fc16a90d30106020445b89d1246e1244447888110fa147447941a980ae06a41d2846d0916124e248887d08e6123c7414491893a110427c84fd0d02236a247c4e708e613b47ce4473893a1234917446d83520e942b1846d01b613e443e84eb11e511b6239846d0917007400a910b004e0534456916488e739140618d4888db13e473e84e910f906a60d48fb7004e12740c8846d074a11cc90d88da88e710fc7638ed108d20162236c191003a12548fb8ee288c721d449a83b712cd068e0d18036885b14144cb41698b92) (ReplayFast.packedGroup 6 0x3ee4e78037063a110c21f82a1066e04640f680fb132507b630e8531087e11740f64119939e00dc18e8443087e0a8419b861d0d16216429d80fb13260f7c411811903db2fb44d14119887e16a4052904d11720d844a540fb8886407a06fc06d006e135428c406d8b3601b2040c0150882009c15a867b0fe202041c1845e80db005c2b489cb101a274449889c30052005446e828d054d005e01b870501be03ec00b806d0ace281c32186ad03d901b600b80df01f601b42cd84d5057a08842db841d140e2cec37986430d621b142ca86050d5a084408183ff045e23344c5884b130624e41b88297023214a4112422f888a23544dd88531336250c1b882970232147c112c45306320e7a108c8c912da25d4424896f126e25dc1b882970cda046434884d906320fec148401781be03ec00b821100da2cec26a859b044326044e384451329084601b87050421005e06f80fb006e1c1400b821193a207b60f6859b135107b62f988d1005200544068569051a24a415389aa80db110433d80810b0213da00bc0df01f600a400a8441003a009c26a80170b0221e42cd81ed088a16bc43e401781be03ec26a801700d90206220857f0b5d01b600e801501020844041900b00d9084600e84950182235c1c587f10206165c0acc915088a242a081c8b3088a22a2040c01d092a03044848597114d01b600e84950182020448e8841113e16dc112806d121a14a46854081887e165c45e883d113216dc11a806d115630d46198d09023211ac13d401781be03ec210824b0102005c4e883148103135410d8443088224744848841113e16dc036837307fe243413187130f4e109c1dd83ad1206241433e9038802f037c07d84d5002a0074125808104361254060843f07fa005c45e88a7107a16dc03689d106e622ac13188990d220464294873f052a1e0c821846b186d005e26a8015003a092c0408037087e02cc00b885b1302045c0368c31185e3384187846b04f6139200bc0b307fa135400a801d0496020410d843f0b6e040c0ac8319075a005c426896f06e6045c036842719c21e8c23487430285005e10d84d5087e005c6928848802f046c34883fd06e6109c3d1879f0e861c4400b8295042201b41314211888610fc4bb82a11191056649b8845127614a40368ce282070f5c8bf40fb806e1c0c00e8495111e154429a88b501f6251c3628a0701821084204855108321b148bf83a30366165a07dc535006e14642108703075a040c28b824b02b210941b8836906a624bc07d827f11fa0c2420482cf1de9056601b8319116a084401b85510a3241042d489a10236108421f84431f9e0cdc0ac83ff06120d4c14b87110f4608a421342118a32092c45a8421003a125420480c10b2d040e18c8421006e1c0c28c855102b214d445a83ff06e6045c081871103570a4c01b8443087e185419b8299052e1024184835282b300dc221843f0d1e1a4419b89a10c2a16a41ac86f2820700dc3818535116a08941b983ad07fe1e8c21340e58b62084206fc0370e0600540138181077e037c06d81590a3215442b980e50212215c8b5810b066a08bc4a383fb02062cec45a4103888205840d5856309ed03960c0803702b214642a8857301b60efc38180e5116a088415c83ff020624bc1b48f7902950ae611080db077e060400a80270222263c19a856b128e0fec0b081aa82b3060400a802702b20ad4406811082b3060400a802714dd039620f824518d1037e0c080370e06108424e848d087e037c22d851901ca16444c7856b1cde39fc235864881cb00dc38184f902b203944974159830200dc28c85510ae610841df87030886110421f831706d2052c3bc84cd0a2e26244d084fd0d22190c3428a07137e10241fe82b906a60a841c4833702b20a643c144cd877e0da40a5877b0f4200dc2a88421088208bc27e8643140e10241fe842688b7158406f880d0302194427c843f099a19ac3338d6722f2116a333c46b08f235848bc8cec8ac3037c40681810ca213e421f86671cde39fc235866b099b13342b0466b877e00dc3828971124625b44c0900b06d2052c2db88490f0225bc11787130281199e0c0843f102a15ac0c9899509aa15cc4b68e4d08d6394a06fc0df101a00dc38184210a320394333898f01c2145c3358687137e19ce22286488cd70e042a881810842110c220903923320cfc17483f68ccf1104138c68909fd03960c0849d091a110413840df877e060401b8703084212742468443088210fc07285630b1e16443288551125e15cc18b83690cde037c28b8989134213f434886430d0a281c4df840907fa0ae41a982a107120cdc14c81590f0620a436b86b52352251a0acc1150236056412288b485730ff43488369062e09ac14a82b90ef21dec3c187a1022a046c21388b50436107c63140e5806e039427c900b07350396381892f01ca13e44c7439b8736249406f884a8caf159c4b589670dee2562328c49d091a11042c8867b09f9192626a831c8bd317a48654335888611047e98335207115ce24e802702fa15cc0bc45518aa21c0c37e89d484e309c42c846358d2a1ae402487d08c3345042cdc4430b3517b601b858307da1a0c83485e98bd226dc37e89ae8bd31c1c37f89d28bc7234438388d88baf234437f88de8b7b1bfc4a644318886160c218919f0b1b26a438389be8863))) (q (q (ReplayFast.packedGroup 6 0x104c21e83a506220c2c24e8029004e46ac59d90770ad205fc45d862703da09f40608af702a5038616588d5118609b445f40c181c2038c22288ed12122324060892281c7245446a88f9018224b2070c8cd121623c449280c186d60b62052d015013f005c05280c112b2402c04f849d091a204c2c481168183029400b80c0814b005c220843f01c202942878954814b005c29180e3002e258c01b80df12d6027c490866f06de1c044ac80e1209a24d426a831d0a4e2294052849712a615a419b84530c3a14243eb86a481c700dc00b809f12c61c044ac84d5063a038c4a9801701be25ac070904d126a00dc4b1870112b202042f0857f0b62049405240e3908e258c2938921002a009c21f84e701c6043c73684530ad2257a070c017006e258c3808959013e248433780df12d616542d485ad12aa229407289350d6a03844238649002e258c295836f01ca24d408d868b006e03ec3ef87dd24d6208408c89b90c3a13ea07dc01712c614ac08d868b01be25ac285846b01f61972072c01701be46ac4b540e1802e037c4b5803712c61c044ac85a912aa16b4452811b0b2a027c490836f0d160c5c052849712a6477440587d90fbe0b0c93585690c120cda052c391002e22944b1810110e9027e06f801712d61a5401b844308820c6c40689630e02256404f887501c21f4481c86b1126a118c052895501ca16542d688a5029607f408d821d0f26211c3ed821123ba254a072c01701be25ac040880d12c600dc3808959013e15cc08380e51149041e220844301be005c4b580e1207220344b180370e02256404f887503c6040610f814a814b110422180df002e25ac0709039101a258c01b870112b2027c43a843f0b5202947e388a50296087442340e1802e20344b180370e022564344868712a619cc4ae409f806e192400b809f12a6110c233844512ba1a1c300828103d9027e22081070afe09c2040c09f101a005c04f81010102256480580e1022f248400a8027108e204c4a9810f0aca14bc0718e7481c3027c040849d091a204c2c4408181be005c080896b013e16dc4aa80e10bbe092c0408015004e063c04089530496211c28f866d043600dc406892106da050407187411cea1dec368908881c3040400b809f0102254c06f896b0b6e255424e848d10ea16442b5900b10ea254c00a8027108e042c070851f1ce9040680a809f81be00dc24e8027013e1c0408084330872045c0a1884f06220c2c1218249069223d4488888502f2233c1f1893e828710e424e8027048e0934127857d02f220e442d8311061608bc41f884107c6211208bc037020210e404f8701022e050c0d6824d087210cc013849d02f215f40988015003a0c44185831300fe233c0d580b902c2241414a88c482c3058445f83e311810586035829519f6058444f414386220c2c1898142835b007424a8037013e1c040808117017604c421c84330cc6127400a802706220c2c189834900fe050c1268179119e06ac0d688c5117e23041f18862835b01ac825805919a106ae0d58867076e239a0d5c3c5076a21c20a1c0150262007403f849501760d0c45788f5122223448bf80b300d624fc1da8cde822f04c421c8015003a091c11f88850afa0c4418988f511a201fc1e2809d00d63342080c0170a46005c04f80370e0225640d68847048a24d410d88a50356101408b831906f61a2c0808787068e1e4c3b187130286231c187830911d6122c81b840882870dec03582bb0d3a050a122c0df002e09bc4b541ad806e027c380801712b2037c4b5821b048a092c2b9855f0297009c24e817f002e229449a86b510ea118c0fe81610f261e543be8755035a158c2b5895304f6211c108892109f20dbc06d814a84f7101418c81ab0201098e0b080b31a9600d46f2409f802e258c131837d0636037c4e984130d2a12742468015003a125413d824d0492027c11f89af10ae263c2c488b501760c2c18985651232236488e80b300d6339213dc01712c610e406f89d30afa223c188830b11fa24648bf83e3128d098e00b8963125e10e4131888f0afa0f0c4978029002a0c4418988fd11b20a1c04e82671b25098e124885706220c2c18988fd123223641e08295056508be2098d7083e316ac10940df81be005c01b81f10dea258c3738343006e1bd418984d503da25ea112c37d081a0f2c21e4079893e12741ae840d00f1084622087fa83e3005c4b3831301be00dc373834309aa123c0f6c015003a10fc0418d2481bf40543738017006e195c060c08112a6166c036c4d512ba11144a74017806e108400b86e70df2195c2a884d50102166c4bf8993088a270a00bc01713aa00dc03685190842273c1ba80c1138619244e78441087e11144c980df102e208c8198b3b117246ac4a582250d16149c08d926b01f700dc221843f0526185419b829908a6102428585952081037e3118665087e07c435288590a4e26244d140c1802e01b44e78375006e146421089d501be0c7407d83530c5215a419b81ed0812110400e8495087e2cec45c80c10422114c112c4dd1345084621f80b31c4907b601b842100da005c4ea8569066e14644e7837501be03ec1a98119063a107450386f316761b142ca85a91172252c4d183ff0632149c229811b073d046614b8295066e0af420440fb806e110c21f82a1066e03ec14c83090811) (ReplayFast.packedGroup 6 0x26e21387a30efa3f2419389a904ca467a005c027093a05fc49f800f12b222bc1148495003a02ec00b8e0b02823a6c05880b523c20c140b1816503de16e447a8d8b1e263bc4253809b00150476013849d02fe04741e981dd1109047649f800f12b222bc1ff801704aa095c09680831322036c4c389290cea0da41d38f790651046e49783b911f903f61f786e081cf1a6c05c40cb8236124422e852d0a3902e600780170c6a17a204ec6930d2a17a2007c48d002a02e405380170092003c34084bd06220c2c0bc80e70196225c480891d013a2532065c0e7002e00dc37d80cb01ce005c188830b02f2123400a80b9014e223c4a388fd1232027611983e3013a0b3c21c8d8281cf02e4013849d002e0c44185817902fa03f4024848d002a029c2218441110a23d448880e7127d003e024800e822b005c085c44102f503f60248017088205ec007c0b9004e127400b8311061605e40be848d002a029c0078443088221f449c88f11216039e1f1809d059e10e4625830d136902e600b81510172005c1f3800f130e161437040b98172005c1f3800f01ce1b842c289948173005c220810b002e003c05c8036810703f4340808282171a042c284f681731bec065898e810711042c284fe801f052c157800f002e0df408e83e10d06110c01483110bf6044a007c00f0296139c00b849d091a00540138083014e0a7c088810b0172045400f82a303390456278830b10d61b841578029002a0f3c1f28871050e06ac43382cf1e5502e60858017002a139c01380830222003c14f848d014e052c08a811f074a0f3c1f280cb0171045608a819c823f1b8400b4115855e12740148015004e0f3c1f2817d050e06ac724410b802e139c0078083053e10e437040838106005c1f3802702160e1412485bb087a15e420681e08217005c007814b055e12340148015003a125403f857906160c4405e82870356135c23385ff1e8a016468a88e90229020e2bc8015004e139c0878249070a005c1f3814b093a007424a85bb087a06dc05d835b0826126c18881ab002a009c273810f02960abc014801d087e0a1c3ac808308ce01646b78d931b2a365c6c081691b35003e00b815109ce005c00a8027023e41c40c7810b06b6003a08fc0150296139c00b80270222047c09e8311035606b209ec385049e08f208fc01509ce009c088848d014e005c0a582af093a110c0148441074a0f3c1f2817d050e06ac0d686ab049e02e400f811f006a0124624830c823f110c2208c6518ce0c3205cc14b002e06ac0d68029055e0054143801d092a009c436887110ce223c185831706d61a2c09e80bd10d602e43bc811f08060b3c3c1877110be0bdc0f48ee4835b0abc0148015050e139c0138111091a029c00e807f035a21b48358838835b0abc0148015050e0e6c6758d5d00d6027441f41ab855e00a400a82870886467c070418fa0e200540138af70372093c085418384ca110c497826b233e26fa0bcc6bf081a0f3c1ce414b8626005c0a580e711bd052e00b803702f2234400a801d087e1354041814a823f104408f820e82c3166c26a816111a905e637d80cb11b1058622288c8829734944644143935e0a144884115822a23520a0c9591222165c457411b8922046c299852f135d046e427811b10ad037e289812b0b7102de05b84f312ee188c4e4407180e208d411b895880e3211c11c884e802f037c189801700e2259a08ac06b10a5037e0388443087e237408a89c30282037c7a2861b0c1a272a06fc1151386037c4e788dd04d62034498414181be273c0148115002a450208ac0df0b36273a06fc01712ce0c2c00b896701be27542098695028223741bc868b088600a400e891b052a46ac377894b0c860c642018603062215a41328e09055a272c871861f022a3fb424241418282246c00b80df12ce27548d5894b062223744e18029002a23fc1458269059e3cba0a0c0170616259a092c4a1215903fe07f9154823714b4251411988820c0a08bc3bd0b3101de09b8076820f12b4769410189c20cea073c413206101c6366807081cb02445e840e38306039a06cc03d0e49030625391fe814b12ac3e3406180c2435a04fc1890671020623b923080f300c484b4077807a421a038c077013e00dc052807106860c4c209848d088600a400a801d092a0c2c2bc80bd09ae119c02c86ef0c8617ec14588ef24ad01de188809e80e313540384075818e363a038c09f0626029404f807100ea07b446440758ad207b44bb84930af216c48d5893706220c2c0e088ed099e2422038c09f01be01c4185891c80e3037c0388037014a123c46f80771266274c31483790cc6012404f8081052a03041c28075087a0c441d282d9120101d61bc868b088210442068079117a126c4a686851f8e26544d28075023649ac41140c191be0a54060407781be02944e986630092027c040849f093a0894343830b0d9624743e8829506c6003c0604071814a027c06f803700ee274c11089c7091e237c331830b123a0a54038893304220306825885a80e3188c21f826b00e2216c4c48497134a225c29383c3101d01c6311855700e2036203bc0a5013e0204221843f01c60d341be807706220c2c21a80e5018245fc236891f076a238a07dc06b00de2122072c0e5013d038e07180e5882641dc37788bb2025038e00a801d0af2)) (q (ReplayFast.packedGroup 6 0x7d4011406189d20302025c25f0096025403090f5051a02dc07b80f901e1046e4958dc109e2358a012c2e9004904561778a6c82231b44076410f9c56015c69740119fde004425889bd0aaa449a085c0cb1141040e305809c81fb1c342439274811f0634068808f04b60e4c385874d20f503ee0d8916281eb0e4c92e40f1865e4262075c4b10126039e2a784cb016101b60368796813b014404e40e1831a3a6a005c00b070d032e005833c8173002c16240b780160baa05ac00b01e902ce00586ba8163002c252402b801600aa056c1931d35027617a8631085d026e1709116810702fc02f841f042501fe164911c80f713c42b740718d920e82036cfff05b500de39b800080530bb4056402785c201ea011c1af0a4100761bf833e800303c400080ea802f198c1ba86a1106604ca00ac593205a39ea007cf0d026a39ea005c443088210fc00b800b0092003c01180150d26135433b86ab20fa166c841865f097a02c41a783670d621afc110816100da144c34680fb046a00744b789750a3e01fa00ec00b002a005c83e84d503d90056011800f006e020c04d801504421bf404e898e802b008c041848d002a005c00580710b06029c02484430052110400e80270d2a3f5c8f085b1097a15cc18686831fa6044405988a71212054c13189368167002c2d8801723c23f5c011809b00e2003c05a81030bbe165a038c0230106005c059898f00e20272059c0230106003c01b86fd0166026c11040b580460562059c0b5055e02e404180170d7241fc02484bd0016477c2d891e11fae02dc66a8023001e0dd42ca80b312da25bc60888a68167008c007800b020602cc2ee8597121502ce21f84450a6229140598914816b02e400b86b920fe012425e80830376189c05a8f448173005c221843f1a8a40c205ac023002e1ae483f80b1009212f400a8683001616c4246802701c20f34053857302220e5c13c81ed038224aa058c02303da25b204ec97b088a26fa04dc01700e319fc038407f888a19c449b896f06321364105873f0e8a1c5c3b185f50bee0ada036c849088a214a007c00b001e005c03f868112a619fc036407f80fe020e26a800a80ff003c038895d0016005c4a784450216254a038c4430bf5008e08a800b806e003c011800b002e110c220809d00920c3403885e912c61ae425e91e112ae1a04341890712ba254c065892100fe231c312826b028901fe011800f002e012403885e9097a1a04221800b013a110418686b912ae1a0c4908963019625642b1843f0542257c21689b910421fe42a28cd5114a165411585d480e3005c33b808300e2003c01180e712c602744ac800b002e1274246844300520054220858b10ea0ad4119825900920c34406907d0b36248414688c712ba09ac7734071801e008c07389630016005c2468015003a009c1d286df0d7e41f480588c700e201fc423806b0106029c43a91cb04b2333c0c88e9a8107003c011801720fa231c805884700d6005400e807f0b3625740058029004e1614406895312420a3408790528047002c0078017093a123401b80490046162c34084bd0bd220340584023801600dc24680170106108c00a80231fde1fd44ed84308047002c0078037002e020c1d2809b004602c42f480b5061e046c239917f0e0e24fa05ac01723c2003c09740b18886003c01b809d002e020c2118049074a110433b83770cbe0b0435f83a70b7a02c2011c0230bd9026e0078037002e01240148015013606ec25e86190bd1026e005801700520054187907d013617b433f828e810700dc007809d0016005c221844100920c34076400b802e0054246800b015203f4053400b802e002c04180b50cc21a0433f86770d0600dc157800f002e17a48f083150dc20e941ec80b904720dc43838b83125e060c40c40b992c6257449080cb0b0d02d60248017097a003c01b86a70bd1020e024800f002e020c25e809b118e175c01b409b8092005c25e800f20fa17a401b4083801e005c2218029002a10fc33f86770d06020c4ae88c712420c3c15088eb051e257c136842d1e89020e00b86830cee1a04330800b0472020c492892f11861c1c1ba852d0d460c2441183d11205020e00b86770106178c01b408386d2002c11c80170d0619dc33f830f061200dc383858d11fa046c48c8fc907fa3de2005c00f002e110c0148015087e2564005809b00e208c4442816f1322020c49f8929016a2344187907d054223d44d780b9135619fc4d4828f04da185c7a240b5801e256400b80b50d5602e60078959135e02e406583ab085102d64c386750cfe19dc4d489af04d6032c08e409b801e256400b80b5125202c433086810cfe19dc4d489af0196026c468826b0239026e187830911ea24441fe809a823b26bc3128e6302860c1447a40b1801e25641b48049002e110c22084bd136e1004058865f0d7e24fc1d384270f461df401b85e920fa166c46889a904d60f7205ac049002e1a0c25e800f006e20342f440b1813a00da005c00f12b2005c00e8495017622bc11483ff00161afc05881410a4a0c2405a868307aa103a05ac8d111ea01242218029002a110449482870356026c12e86610cbd02c600b800f04aa0f6c370409b86d2110c1dc809a8017003c4ac88af07fe08a400b8443023a0e94005825504ae0fbc1f6808311ea24a44c383690cea) (ReplayFast.packedGroup 6 0x39047008df308ea04dc01e4029805226f404e80a90226031c699411381da011c0638cef03da346a07fc0c71a69027607189bd013a03fa071c9bd02d50276023809d018e340c0718cf481ff26f402384b10e9e3d140638cf919d6038e0f28475180502a60638d10813b02740638d20813b031c6798d0101c63472014c0410052074404e80ed1eb641940548f45004e39e2054ce7b03da3cea04ec4b1008202a416f81d1236600a40dd809d06463b7c5f48e88813b11d404e80ed01fe445c0f687691ce61ef406840ff9cca2fa4752409d88ea399c5f48eb080bb3744010805d1aaa031c66c8d5511620cac4588dd91b7a182c04e405d804204fc6aa80ff00ba044c6e3405d80ba36f20a6c5d9076501760218785250e017423e9177055222ec4878fca822711446ec80e91bc223bc068816f0f821c3c31540ff8136371a068c46f2529026e04d85ff11de376423a8dbd250e11f426f81eb17e5026e23488ef1bb235a41058d9e806f06641928037013500260cc84ed0f6a1ecc3b687391952000400482d7075e0b72065c5d9020e032c1d9403d807a13b40689029089903a62348dbc8023070c2ef81cb137a059c00840dd8a9a03ca05ac47719ad019623a847919a50086074802101fe07da010c0e9004207446c7402181d2037403281d11bb207446aa84c1038e177c0a786af223212b40e881130be6371c6f0869d016a074462b81c70bbe053c3578049095a041c45080211b59044e0e88113038e177c0a786af1bc2371c26085df095a074434e814d016b02d46ea414d8066130486984670bbe071c25681071142139c27a844d0f6a1ecc38787cd0c5e0abc03581e10a821b7c28186b92489044e88c8cd880430bd40a68021057e0c4c0d5402189ea07840898021019505361748305122e032a05ac6e90b8e022661089ad02a1019607481d11bb203a406e81d1038e177c0a786af1b3e371c0e88de118ae17fc4748089038e177c0a7804922323364158869d182a2c4c2e3902106260b346ea806504b20a6c05a810681d3037407481bf0299049e25780930982010402e847d063e049a0dfc1bb1f62498c27c85ff1d023e6c93184ed1a7604e479f8fb70bf21a744ff900b180d06ee020927b061e45da0a6c0dd1ba203a626080e9029a21cc93185ff13b63c740ab8e611e1a11d40dd8d0f027213544f941bb88ea00f4276844d0f661ce44de8093095a343c09c89ff1026032c50a81bf0d3a2ae474d414d8982244c008410ba21a01ca008c5df0396448c04984ad137a0044188825904aa44dc80e90a702162f72074cd8f1aaa376426090d308ce177c48980e90872073485b91372016056c1c491e71d1617fc4748dc71b5a378417a869d172903a609984bf0bbe12b46b48dc719b203b409c84ed009a05340748d7d012e259406591cc829b1cec39c88070f661c740dd844d0c3601ca06ec1ef01ba05340fbc0471b11053606e81ef01ff070c6e840dd83de07446c781ef03a236f40f781c70bbe12b40e8832b01fe11fc30890d32212139c6ec8d55252a1efc3e68dc71baa03746f040ff838e177c0e8902b03ee053462980fe83ef310407f414d8bbe071c0a6825303c64a543e18731200e0bd481581c703a2312c07f41ef83de3e0c0f78fb103de37446948e81002a38dc01e9263252a3cfc3dd85f903f907be0fb820f03de3c0a107c20f03de3c72107c46b24c607bc4ed8f0d1c163bb4730820ba52a00fc2768b5e83fb1ebc22641ef8e3e11fc0f741f79b7a376430584b70656355494a87c1100e06ea0f7d0d30396177c4de816683db17e401341e99afa03e46b441bf896215540df41b789d214fa08dc8ef0bfe046c0db41bf837e163a0f0c1d30049027604e8dac804f026c3ad802683bb37ec34e8e0281233b0c79b80911ea506ee6d68d550c620bd431c418382722aca011c183004506e617e91ea81b313b409c80d8836f13e45f040e58a92039203cc079229e18b20d6c6811bd906ae12a882504b1068e10487d511c202fc20a814a816f07d48a99115016d05f676f8f6101223d120b0c6c702f9003e007813b02c106761f8838104b1052e1ce86c70295065e1688f1c806f00dc3b4418fa29220aa0c4d02f232a1cf2048c54b0c62024488d862c83070e640a3417d8d9202c20bdc469222505e67f389b0811f0144047416f845a371a093c4612512049a0b4c1b304a90596274835682bb05740cb416399ea34d409b8d0e82c304e47304159a342085a0a9c8e508c903be17280ee80f7062403d91952069054614186ed0d8602c2001c32503463f74001414b823a233c04b80b080f7129c03d401183620042072c4b701c904f6801813c825f12a409740178dfa005a0a2c3550289052601e822681c70b84071414586be0a920a1c499097105065b58b3d0df22da209ec80d13a20a22099c033007a00e46654127824e00aa08fc12d023d04be01c8f3c825b0e5447b8c1f0df22f5a08fc12d1eed045e08f8b27022e2e941d78baa825b04b40978ba907722f62097c3c1077a2e8a096cb2b16d20eec59e411f88422e84593411d8d920e7207ecaed161a1be458740d585a602ea03fc4a7138a1fa403d4045838e0534022855501aa035c5f38bfd00fd023e048808e81f301140a6893d035e35340fb8148811f00ec12d839305c2023c06880fc81e3422c89a87a4816f)))) (q (q (ReplayFast.packedGroup 6 0x405780411226284a020c0cf010a04c40008f9b034a036c00a84f9015e3e9444a8f7d11623cec83285ff01a6010402d40cf815e0b52001c4a90bf20b9c00140c788ee060a011c1f505f602dc0d7843900460942060c13908e206143d24077833601dc8ca889a815b13240318507229a20d427781010b8902762e1812c8137031477f408f833e02b203ac0c91e19010e0648f1a802306640704001802201d402180011f6a12bc0e19263016a129c7468f4701da069c19280d91a8e06ec18f8f911ec6023c770408d8caa021e32c86330231004602180750e3e02bc0084075800202bc6ef80691f8101c683a80710161010e02180011e4501ce04b8555016101962e985cf1a7901462568107035a0532026c5d90a9e4374950404380a201340008043000207440f981bb00ca3a345f48ee080cb11a423a8f8c80bb200417c40278a0a009a026c0011f6a013400084a700a2498c02382ab24f606ec7a38e8d01da0b7c7b18f911f820c9412d846921763fc2028c0c50002377a012c2c7004901360008043818e351a01bc0371a8611bc695402788ae1efc3e68542800300040628026807f11c423d8f86806f11c423d8f8a806338b45b040278002030c0008099015e0274018802702263c044588d0c804f000405780688003000406380310002009c023800f24c600cc02680af004211dc84587b7010e065c0394027800200c403a40018002498c66c80011162498c091400989aa29c2000c043008e00dc000856309f213a42ff80090b9e34546a184750bf2300426a8be0801300c46874001808e00c443982ab24f60b7c0008f45007e00240a48f8a80131ed43b691171ec1000601384a708ea00242fc90550f6a03b43b68001222e399a004c027094e03b4797863105ea399409b800905f1009e01889db00a23d1472f8ef3004e3bea028c4a709d200c423a84470f5a1ee40688f02806f010c0238031015e008401e84f9006e055c6788d391a2604dc27685f90bfe27fa01bc04705563a0409b84ed1e7e00dc7ae404380a233646ec88ef0bfe010c057805d094e13a42b18475088e1eb43dc80d11b7a11f4943917717c2285c7e54051815e027402e84a709d2026c6658cd700ca04dc17c87b30f9a387466d404184ce2c0201bc03701d900c60189263015e086c0188099004202342e085490082070c2b184f909d212bc0498051019e13040a880d708ee00cc84580c10f5a060413a80ab05da03b40d38e6681af17fc68a8d431a9217e43748c0a819f17042a484e9019e11dc01980f1018239cc0c081a701560bb407640cf99ea0574695408d808202bc10d8031013200840e184af00a234fc7428f4321161ed43d9876d0e7200bc76d81b101560b7c88b8f5e808302bc10d80310132008425384e9038612bc02884bf011a01048bc831f24e6060407680cf107612243f286310f722a940938f52819f3a1476d834508ea3eea018c0cf015e00c409940cf819e00c402881be819f086c0578031004202bc0994031843602bc0188051116227d401080e91baa36f42b1815d14aa07a205ac1c923f502a635f86dd0d0219fc0c7409189d600bc8ca817880a30244547846700a202a40e184af015e086c04c8021113a129c07680b5009a00cc84587ad0f661edc39c8087019e395493181391dbe3a941588072819f12fc01790931ccd02d667a83451a0502a60e185dd03f2156c0d880d7165d024610d80af016a04cc028c0af0436033c931821b015e033c0209273110e17744e080990042129c25f80ed012205f402880a9199a3cba065c4c3019505ae21b819c81b311dc06c4163801e058a0b3c4b5226101ee2a5807a81df06440774149894e05ea0a2c34d0289012e326804a827f13c40a4413380d20702067c0b5013a22c44fa40b5827e048c03284c700ba158c2ee80b50da607e42ad920d125616e42868b2f030206cc8bf817f019e129c09984490f661ce466c91c31ad102d602e84bf011a129c66c8d7d1b5a422c2a590b080cb019405a413f813a22c4091cdbd1bb202a46d6411b81661b72081c5cd025902a62378102813b00c409f8d8f00630274018811b00d2048c05491191a85046e08d816700d23a240b58f608383048c6a1411b80d23ec2085cd2708f611c47c04031821601746cf811b006206fe6ea8cd921161eb413a8dac80631b4c2ee8dd900ca33646be804d00620ac427488ef0a9606fc38d87fd00e604c48f180ed032a030429c862e837f1ebc8458cd88237017488c8d9f1b7a06ac6ec410b813a376402e8d9f0236019466c8d69009a00c41588139094e042c4e6411b9b3e06fc6de847d08ea046a0dfc05d035701442538ccc82bb129c0ae41858a0a1efc3e68b6c82f315dc241857082d70b8c0bc915e82cf01a47a2411388d2070204ec1130ac6008404e80c31a85044e2b18021022604fe0348f1c822701a448980a98646016204ec563004201a623a8058807b008402e8029830a00a2000c03f026e066419284ed089a40240004029805238c403481d5137a038c023809d19ce387c6ff8df1027611dc01e409d80d202742ff81d5137a086c023815701c633a409d82b108f6277c4e88a150d3a07747bb8df5007b061c01e409d80d23d147078cdd008e04ec23d8de7137a03b40cc81d501c600f46fc4069896201a40209171236607441f581d50302) (q (ReplayFast.packedGroup 6 0x28413080f081430084092405380ee0384008918b00a502060e2843905d20cc405080a9226501de03b80f10186004203bc077095e40640708077021213c4008856301b213e409c908b0f5a020408c81572101020602080e504ea034a03bc0e1010206c407d81c302120104072807701da498c06f812901a502060408047021102062788119002204d406d856301b2055c27c85cf010213544fe4077839e07240de810901f6036403b811881730324008409f83ea05a204dc549030900f601e9196812f1ba4505408b882e05d410940378c8606d2008cd43002234ec01b8bf1024e00dc6a38d2b1a92131469f8d350b8e02aa01bc127002234ec6a484ad098a02540318835229a351c0f182f31a6a347c31880371a7e12ec3748dc30b8e18ec40185470fe602c40a988e50fc100de09380111a76352469a869d098a018c20d914d095a02540208d0f0bb2153c07380070ba60c24185800b11ca04b4585817d0199004609380111a7e010468780371a5620d48318d3503c6340c23a809e806f004469f8451006e049a008cd470a92004466c84ab011634ac68f8cf70f760bc469a408b897615240088cd90956049c045883503c6347c31887c50fde025c6a4407d96ce1ccc0a0406582c20e8a01bc0411a1e01f403284d51a5634d46a48d471a8600dc305869d17ee4054805840680cb004466c8095010e026c0208d0f02f6340c2a58d3500ca00dc05c40878bb2021a05cc039230a0182058c095098a02c2051c6e902f101b60a582070189016601c84a90146004c394872105e61db47f180ee8023498c0238127098a02e469d8d1519ea347c4de80e30666096c0768d491a060044687832505c2108c1c98059078e121c03640b9894e351c0238cf51a3e34d405c82f91a8502e609387ad0f663f8c13a87391fee34fc0208d0f024604fc6814093817202cc0ef4059831a0e4c07a8850808301042da81270bba024c2b185b500b203c40e182ab09f21b8406b80d9002a301407640598196130c2ee84d708ce16d402c40cb8b6a12bc078809181a201a406c40418196024c2da80f901e212bc0e1804101f6158c0c480d701b203b408486d1012103e62da80c2819716d405a80f10187098406840938b6a04942da854f0bb603e404980f123d212c40e5858f0d02448c26181c301960f9412a8203001637b42d94087895a130c2a780030186021c0c740f98b6a03e20c7c513009a0d6c377416b839a05aa048c5cd0121062607681250342069c08c81c3021106162e08060821b018c41a923b083604ac0f840cd8bb2001c60c40ab8dd202aa057c437098a07140a3832d0f12096408680af202602f491380cc83071314869417d8166186c31985eb182905ee3ea91ab07e905e63058c1c82cf08347ab41538b4616942a3850302a625ca055c4bb0a0a182c17887c10f7e201c3f9859f0b4a121c0f191c50c79029e0558321014d057e262815d817e02ec00683051fbd048e25784c5034503be94e80ee800b00144a0410f9a7e3d0c7dd8f890b423ef206ecd7d1baa33646f08ddf1b7a03746e340f981a2225413081231226049a049c093012a03c202ac393021e18b2010c0990ac60082029c0f1004203e2013c4b5004d001e409873321fd001628284b508d213a42e08549094e1eb43d987b90f961f347fb850108aa059c2cf853d036e15b4002800700a6015420586b30cc60dec39384db0f1a179c31f40cf819e0622073c09501cd05363b381e70b9608ea087c7ab134d0006000810e829300040ea41338002057a093c00119d104960008e368247000471341198002382a089c0011be904260008df2820f00046f7410580023162080c00118b503fe0008de881f7000470040f9800238d207bc0011be103c60008d5481d3000471d40e5800238f2070c0011c85037e0008e1281b3000471840d780023912069c0011c3503460008e40819f088c3f540c5882a02fa057c019001a042204dcd3b008b000402b8e36807b13545f54003813602c2000c045000600040578f9b007a3ea2014cfb51a763e0c22c8fb0804300a4010409d823602cc0da409b824a02742d94045808a00047d440458136000407f8001018a3cec02281bb1efa06ac7d240c5a4c60112061c6550ab2027406f85b2813b156436080b0813701142b180011e1a070c27c801524c602d42ff90650dc23eac5588c08810b170c180402b87e60fdc08280f70055011600180011b8d01060d8921301f5000e04280010006033c35e40258bc23c1c788809d1e11000e06882f50006000401288b1018a39ec88c8f0b00823ba2012c0d105ea01240018001004a030c7368f7b1942010479a809b008a03e2012c0c301a20bd425480390006000475f8e6d1ef6031400980411dfe03b479a81c50049034606280011dde033e00080af019e446450940cf8006000473d40c3815e016444a8322812f15244a840858002030c69a405b89560392018c0970061000e062800100063c2c0018001010a3ba402d80031162450a020c4bf0081021600180011e1e3bbc25f82f50083457c3ad804080b7031400180011dfe0804785404185c612a41e482730c421dba001c0c3000234d406780411fc20b1c15780db000202bc7d58fa51e7641942ff889500063df40769287122610e47e584f9002a19143298c0717aa1b743818c088083) (ReplayFast.packedGroup 6 0x8402b80110276086c7c580210b8e13140ac8057002214148cb8a05009e011c0ab403f805600a4039805d007e178478d8fbb00df00842e98057002204ec26281450c261a740378f890c163ef2037c42b141900fe02e80731f5a008426281f5017e0c148fc8019087600ac02b801100ba00fc0148073003e1bcc03784d509a6014404382510f1205cc3708f7102222f4c5a883a91765021e01084c503ea47e405f83050612006c006802b00ba015c0988381050e043a037c02103ea027c12b86e12016040a015c021005201cc024801f00ba1bcc262805b028a015c9288ef9106a45341b2830b060a00c4288802b17be01ba014c02100e6012400f805d0de6131402d814500ae3efc01492511df220d48a6836506160c140188511005617242e08f188063008477c80490c8e195432c860f0c661f8426880308057008402285e100c61314232923b23da23942f884df09a219643228a170162046c598808b02ae0e04015811e8053008402e8fbf00e60124262814500ae184c0ac80870052023410d85e1012e12bc879408d804205640468dbf053a3c12046c021011a0a746f0408d9f7e14142f08f191e4217040ff40298042015c00880c91e4a0084024807300ba3efc02b80111f2600a40118fb701823a3a043c02100ae00447dc8cc91f2a03047488023008e0232039c02100ba131402d814500ae004456884ad01c601cc3d48087012a0274048808d811a378a04ec02100c61ec42324091804201747df80e315a213140ac8091012f36fc6ee8d910a0a182c2408be48123008456880911e4900f637484710a0a00f2027cddb01923c7a013c04f004d02560108087098a051425680730f52038c568805d00ae00442f280950d3a02746ea8ddf0dd202ac04b8dbc813b008402b8011013a0324791409d8042015c008804300421a742f284c5028a1ea402b80110dd202ac0648f03012f1f8401b84d50d4e022204acf1d01923762043c02101c62b4402b8069002100ee09d80c91b7a00ec6ef407b8dd2465c508813b1e0501be2e385cd1e2501a601c8f0c80b7008402f820501750146022817f02c2157201dc505012d00a67df8ca7197e324c664805b1965007e01084c505fa081c05f401d895a176402280210092007417f84cb02ce051402e80410a9e039c0438007217e000c01b914d06ca01446f6830b0612075c87f83ed071d0076022802105fe132c0b38145095e498c00080070a9e176407389bd010e42fc0048037009245341b2834106160e3a00bc02100ae00a479f4015804212bc053400980420c24187927e800300840208015002e1d5c896801f001213e401d801d1b820324000401da25a01bc00e84f100d101be010807f1ac501a60088157026a275a01dc00900d1005e0108041002e048c0aa81da802b002400a8faa803b015c010401580420104004801d0eae39ec7cd8f0d1e763b3c01d85d1002900e60648dc6802b3e6c73d8015094e033a00ec0091f5600840208009002e048c7868057002239ec7cd8ecf0ba201ea00bc04100ba0762004c02100ae008400484cb02ba005c0208162802f00e402e804103b6055c27c80950b5a16ac03780171416146c26a89f8802f01140108009095e169c05885ab09f20554106804102ae004417f805d0996165400e82ed00ca3f7c00680bd013a028421a83f309aa0e0c086847720920fe450189f713d2189c00b40a18042051410c86330c9a196c882401d804201140048155095e017426582ed00ca3f7c00680bd060e027401b801d07e501be00889fb00de13544e889ed0a4e2802037c9dd00de13544f64095804213e4004805d0082076c0aa8157095e132c90c85ff002a27f44ff809513ba055402082ed13c2276c13485cf0ba63d0204ac0211c8e3b3201cc021001212bc26580a680130084004804100ba076400f803901720282004c0210152010402e81d9003e00e404a8011221e16ac27c892b150214a400440a98042010402e81d9003e00e406180a9012a004488781e309f224ac54182370a6e3a6c6ad8f291b11030e01080b980ae055a054c04100ba076400f8039014313e449589d6812b04ec09c8d5a8123008403fc057017100e6010803900ae004201cc041019200e472e805d00ee3a6a01cc477019212a401c80410cd211243d987391cc201040178e9b00bb008403f84cb041202fc02e84d302f5017601080450412156c00c817f00be018c26580b102c201742898142811b0324793407f9d3a0082034c0411e19012e010804500823a6c2658099095a039c45d816708ce01a4059802108ce3c74791814509523c3472380771fb6398417983091dea18cc1e485eb00963bb203bc4ed018d01a62ec84ad0a9e01040d48d8e80bb0114046405980420b9402c405385da076c90e4045812a008604880f1008e014c02e80210089017603480410212036408c84a701a2035c23a805c80d30364061806901e2042403b9263029227143d98ff71076039203bc0a900ed01a6061807700d2036406181070202041400280ff08fa008427c80f71fc20282034c0c301b2008409981a50072129c03485490b82447c227807f0fce0b7c2f98737201a0522034c06901d1030e0108124815306040d2917901e10086048802080bb13b409b805c804303c401080e08143044c0998be280a701dc070801100a6))) (q (q (ReplayFast.packedGroup 6 0x1400685bf0b8e3eb4742800f838e053a006c021000e1a7400080570022002421d834b00821bcc0058077098a0d341a880050092005c0068e81015e03b40b680591eb90036010804506960104379843b098a000400b84ad0bbe060c7238fdb060a019403e816b165203b409e8191025a009c08a400b804201042628007000a005c02b80111dae3b847718edf1db612b42ef869d0dd2171c01940098042015c0088001002e062c01084c50002026400b80090016019c02c80ec80170114010800100ae00440038077098a0d2c0028017086a032478b8e61095a074c196806507e20b7c182804b0051002601080570022085400040078042000402b801100ea00840228007069600147cd84ad098a005c76780010952015c008802d0bbe060c7238fdb05e60c147ad8065002605ac0764007804213140028f9b0002026402b8011000e11fc8698068800f008402480010132015c00884e300d10016010800100ae00440648021002e0004002808f00ae00440168e9b1e1a152c23b80610b9a3c92002c0210092000402b8011000a001c21d8433098a00240a28077195a37da004c021000a001c219843b0002064c0208049098a002c0a28cb91bed001601080410ac6012402b8011000200b400b8ecf18ea31dc6398edb08ee0014262803101363b0c0a2803502da138c0578e54800f00840008193000e00242a580410ac6012402b8011005a1314018814500163e8465c8e85211613a403089611bee051c3d6812f0b7e02bc7f1825701da078c1da90ee801700842628145006200242b1804900ae0044000802d013639ec6568fa91bee02bc07680a51eb500260108057002211e423b8fa4800f0084020800100ae004403b84b31f42119c8d7923b106a3ea47d5850303c612ec0424003804201fc000c0070012002c000834f0006008425784c5028a005c056802501621ea43f040038042001c26284af00ae43cc010800b000e131400a824100350006010800b006201240048003000e000402384c5028a015c00884e300320d8c6fb400b8042002400180070002011c262801700ae055c01184f9001a02ec06a801f0256178435787ec80130084003800124c6011c00b8057002226f419980ed001e00e40048ee11d1a3c8c7e2818708460532004c021000e0ccc0239263000600044de80ed0072015c0ab8011001e1314257801700123a3c7718f251e9201e47b24009808a008403880ed02a217943748a1113ce024c5618a1908460ec44f589e507d23fea000c021008e015c020801d0001001e0228021000613140a280570022315462b8009095a37840b7802f00820bfc0b385d90a9e001c6c78365001604ec2e98a0f02ae0e145eb812d04620bbc0e98026805f00842628de11bbe005c6be800300ae375406e854d0dd2171c031863b0c6236b2004c021002e35f40018057002237442a5908b0f663fdc00490471b1d002601080570022005c6be8dd121161ecc39c802f1ad23fdc62b8c55098a051402080311bee3754057883b032a03b2001cdc70042002400b804724c6000c0208333016a3a147af8edb1f7a3d0c7d6805501d9000e0238009000626f40008fa08007498c023800901da00e400080450042011c25784c5002a009c2ec80eb0a9e43fc01b8ded000500e6010801700ae00447428f5f1db63ef47a180791e35002601080451b8e498c2ff84af0b2a131402b8011001205447d58fa51e763ea483286e905622c5a019c38d011201ac4e8873301f900c601084c5037100960108041098a005c02b8e4708fe3f6c0568025013a02c2015c021098a005c0418fda8053007c05f4027808a008426280b30af61b7c01b80b0804b00848f685ef09de02c2011c047002e014c7ef401d82ae007200fc34f2305006e0af80208033112c1b28cb1197203046524017802e00647d580211f4a494402e805700223e847d48f7d0c6e3d6a00cc021008a005c039801f00ba1bcc262805b028a015c008801900c620d48a6830b00621444232923b23da239426f84d10c8a02c408d8171004a005401c4019802e3eac02e80171f42005c7d28021098a0514309805d00e6178400b801f0de63c347d48f7d17be028a00bc02100e6007c02e86f3098a0514014802b0c26005c320864b0dba006400d8021098a056402b8011004e00f200dc5e1196a01bc78d401980ba32e401091f90032007c32584c503ea02fc011854706161a4c182827706120a74326864106a201740ac80570b8e04b426a801b016e02042fe86270aa6314a00dc02103ea131402d801102b61e24128801b030200ca011c1fb0041005e01084c500b60514024801f06ca01740158159005201cc3798057002200fc2e38027007a47e40fa80230876006405f8309060a013c26a84d300a2151c00b878904a21b84036818100f6203408b80ec80f7004400d80338222258200dc0110216006c4f789f90b3a276200dc13900d6145473f40178042131400f8057002201743798073005200ac0ac803f004e00f40fa91f90032171c21d804f09a601442a380bf060a0c2400d800d0702092c1438177023a3e8c36684770066059400b404f804207d404f82570dc2402c096403d8b8e178479186e9007a013c780869d0719013e09885c700f5009e01085c700ae004410d813b0bc2013c23d869d004e0e343748f90809f) (ReplayFast.packedGroup 3 0x3be436d800100ae010c008400b804213140a28009000a012400582ff02ce0d943278695009a32c2005c021000e015c008800b19723294661854d01e6331a005c021098a05140248009001a0bf41b2805f0176078c0908df702b2001c02b86af0de611fc005400d804213140ac804900120514003801700ae3f6c05f81e3215e15d401586af1c8e002e4f885bf0016000c78d400b8042001c000809900ae00442a68d051e0600ec7c9400980420d2c00380050002015c0088009008210ec379800b00ee004c0068e89001e3ec2009cfb71d1e003e2ef800e801b008400080570022001c004843b06960104379800b00ee)) (q (ReplayFast.packedGroup 2 0x3b6c17f876a8003008402284c5095a000400b8057002216542e386e90a0a03240ac81511826177c74d400b8042000c00b80490012000402b801109c6062a001c00b001a0084262800b00c6002420d8049028a20d46f584650c0e453417984e3000212a40018f231dea18c43c5400d8042002402484e300c6) (ReplayFast.packedGroup 0 0x8400b8049000a001c00484c5028a000c63b8ed71dc23b8c0058ec30002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26522 : (runProg 6 (evenMask 217) (s26522,get4 s26522 0) p26522).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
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
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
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
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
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
  have Z5200 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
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
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h54 h85 h88 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u56 := (R u120 Z2859 120)
  have u119 := (R u120 (R u104 (R u88 Z2895 88) 104) 120)
  have u118 := (R u120 (R u104 (R u88 Z2901 88) 104) 120)
  have u116 := (R u120 (R u104 (R u88 Z2904 88) 104) 120)
  have u128 := (R u120 (R u104 (R u88 Z2905 88) 104) 120)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s26522 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3820,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z759,Z5026,Z759,Z759⟩,⟨(R u27 Z1560 27),Z5796,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2591 u98 98) u116 116),(R (R Z7065 u54 54) u118 118),(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩⟩,⟨⟨(R Z189 u72 72),Z4160,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z924,Z5157,Z924,Z924⟩,⟨(R u37 Z1873 37),(R (R Z6338 u54 54) u118 118),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u121 Z2978 121),(R (R Z7280 u54 54) u118 118),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z500,Z4368,Z500,Z500⟩,⟨(R u88 Z1228 88),Z5384,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R Z2169 u98 98) u108 108),(R Z6775 u116 116),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z3276,(R Z7457 u116 116),Z3276,Z3276⟩⟩,⟨⟨Z671,Z4588,Z671,Z671⟩,⟨(R u91 Z1423 91),Z5521,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2369,Z6932,Z2369,Z2369⟩,⟨Z3569,(R Z7783 u116 116),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3863,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z780,Z5066,Z780,Z780⟩,⟨Z1606,Z5851,Z1606,Z1606⟩,⟨Z2657,(R (R Z7125 u54 54) u118 118),Z2657,Z2657⟩⟩,⟨⟨(R u8 Z263 8),Z4206,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u91 Z971 91),Z5184,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1901 101),(R Z6576 u108 108),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z3074,(R Z7313 u108 108),Z3074,Z3074⟩⟩,⟨⟨(R u91 Z546 91),Z4428,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5417,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2228,(R Z6835 u116 116),Z2228,Z2228⟩,⟨Z3372,(R (R Z7485 u116 116) u128 128),Z3372,Z3372⟩⟩,⟨⟨Z687,Z4640,Z687,Z687⟩,⟨(R Z1498 u85 85),Z5596,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2404,(R Z6957 u119 119),Z2404,Z2404⟩,⟨Z3615,(R (R (R Z7824 u54 54) u108 108) u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4068,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z807,Z5088,Z807,Z807⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6032,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u121 Z2930 121),(R (R (R Z7167 u54 54) u116 116) u118 118),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z352,Z4260,Z352,Z352⟩,⟨Z1018,Z5279,Z1018,Z1018⟩,⟨(R u104 (R u101 Z1985 101) 104),(R (R (R Z6702 u54 54) u118 118) u119 119),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u121 Z3142 121),Z7365,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z588,Z4490,Z588,Z588⟩,⟨Z1358,Z5462,Z1358,Z1358⟩,⟨Z2247,(R Z6877 u128 128),Z2247,Z2247⟩,⟨Z3433,(R Z7556 u128 128),Z3433,Z3433⟩⟩,⟨⟨Z707,Z4686,Z707,Z707⟩,⟨Z1518,Z5688,Z1518,Z1518⟩,⟨Z2436,(R Z7016 u108 108),Z2436,Z2436⟩,⟨Z3649,(R (R (R (R Z7849 u54 54) u116 116) u118 118) u119 119),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4126,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u65 Z872 65),Z5129,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1813,(R (R Z6158 u54 54) u118 118),Z1813,Z1813⟩,⟨Z2946,(R (R Z7199 u54 54) u118 118),Z2946,Z2946⟩⟩,⟨⟨Z472,Z4318,Z472,Z472⟩,⟨Z1100,Z5352,Z1100,Z1100⟩,⟨(R u121 Z2102 121),Z6739,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R (R Z3208 u118 118) u128 128),(R (R (R Z7395 u54 54) u118 118) u119 119),(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩,⟨⟨Z621,Z4542,Z621,Z621⟩,⟨(R u91 Z1391 91),Z5487,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2325,Z6908,Z2325,Z2325⟩,⟨Z3510,(R (R (R (R Z7627 u54 54) u85 85) u116 116) u118 118),Z3510,Z3510⟩⟩,⟨⟨Z723,Z4957,Z723,Z723⟩,⟨Z1539,Z5755,Z1539,Z1539⟩,⟨(R (R Z2484 u108 108) u128 128),(R (R (R Z7035 u54 54) u118 118) u128 128),(R (R Z2484 u108 108) u128 128),(R (R Z2484 u108 108) u128 128)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3825,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z765,Z5034,Z765,Z765⟩,⟨(R u27 Z1570 27),Z5805,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2598,(R Z7075 u108 108),Z2598,Z2598⟩⟩,⟨⟨Z194,Z4168,Z194,Z194⟩,⟨Z931,Z5162,Z931,Z931⟩,⟨(R u37 (R Z1888 u33 33) 37),(R (R Z6392 u54 54) u118 118),(R u37 (R Z1888 u33 33) 37),(R u37 (R Z1888 u33 33) 37)⟩,⟨(R u121 Z2982 121),(R (R (R Z7287 u54 54) u116 116) u118 118),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z506,Z4384,Z506,Z506⟩,⟨(R u120 (R u88 Z1234 88) 120),Z5397,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z2194,Z6784,Z2194,Z2194⟩,⟨Z3317,(R Z7469 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z675,Z4598,Z675,Z675⟩,⟨(R u91 Z1428 91),Z5549,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2376,Z6940,Z2376,Z2376⟩,⟨Z3577,(R (R Z7788 u54 54) u118 118),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3873,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u8 Z785 8),Z5073,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R Z1628 u24 24),Z5856,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2667,(R Z7144 u128 128),Z2667,Z2667⟩⟩,⟨⟨(R Z296 u72 72),Z4220,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u91 Z980 91),Z5191,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 (R u34 Z1912 34) 37),(R Z6636 u108 108),(R u37 (R u34 Z1912 34) 37),(R u37 (R u34 Z1912 34) 37)⟩,⟨(R (R Z3100 u116 116) u128 128),(R Z7319 u128 128),(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩,⟨⟨(R u91 Z555 91),Z4444,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1330,Z5432,Z1330,Z1330⟩,⟨Z2232,(R Z6852 u116 116),Z2232,Z2232⟩,⟨Z3378,(R (R Z7494 u85 85) u108 108),Z3378,Z3378⟩⟩,⟨⟨Z691,Z4652,Z691,Z691⟩,⟨Z1502,Z5636,Z1502,Z1502⟩,⟨Z2414,(R Z6965 u85 85),Z2414,Z2414⟩,⟨Z3619,(R (R (R (R Z7830 u54 54) u108 108) u118 118) u119 119),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4084,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z815,Z5093,Z815,Z815⟩,⟨(R u34 (R Z1734 u33 33) 34),Z6048,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u121 Z2934 121),Z7174,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u8 Z364 8),Z4276,(R u8 Z364 8),(R u8 Z364 8)⟩,⟨Z1029,Z5296,Z1029,Z1029⟩,⟨(R u101 Z1997 101),(R (R Z6712 u119 119) u128 128),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z3150 121),(R Z7377 u108 108),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z593,Z4506,Z593,Z593⟩,⟨(R u91 Z1378 91),Z5466,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2278 37),(R (R (R Z6882 u54 54) u118 118) u128 128),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3441,(R (R (R Z7565 u54 54) u118 118) u128 128),Z3441,Z3441⟩⟩,⟨⟨Z711,Z4700,Z711,Z711⟩,⟨Z1524,Z5696,Z1524,Z1524⟩,⟨Z2442,(R (R Z7020 u108 108) u119 119),Z2442,Z2442⟩,Z3665⟩⟩,⟨⟨⟨Z141,Z4134,Z141,Z141⟩,⟨Z896,Z5135,Z896,Z896⟩,⟨(R u34 Z1820 34),(R (R Z6222 u54 54) u118 118),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u57 Z2950 57),Z7242,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z481,Z4326,Z481,Z481⟩,⟨(R u88 Z1132 88),Z5360,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u34 Z2128 34),(R (R Z6745 u54 54) u118 118),(R u34 Z2128 34),(R u34 Z2128 34)⟩,⟨Z3219,(R Z7404 u108 108),Z3219,Z3219⟩⟩,⟨⟨Z640,Z4550,Z640,Z640⟩,⟨(R u27 Z1395 27),Z5492,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2345,(R (R Z6914 u54 54) u118 118),Z2345,Z2345⟩,⟨Z3521,(R Z7712 u108 108),Z3521,Z3521⟩⟩,⟨⟨Z729,Z5002,Z729,Z729⟩,⟨Z1543,Z5765,Z1543,Z1543⟩,⟨(R u121 Z2516 121),Z7044,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3840,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z772,Z5041,Z772,Z772⟩,⟨(R u91 Z1585 91),Z5820,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2644 u116 116),Z7089,(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z4182,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z935,Z5172,Z935,Z935⟩,⟨(R u101 Z1892 101),(R (R (R Z6440 u54 54) u85 85) u118 118),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7292 u119 119) u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z510,Z4396,Z510,Z510⟩,⟨(R u120 (R u88 Z1242 88) 120),Z5403,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨(R Z2219 u108 108),(R Z6799 u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z3327,(R (R Z7473 u108 108) u128 128),Z3327,Z3327⟩⟩,⟨⟨Z679,Z4614,Z679,Z679⟩,⟨Z1447,Z5566,Z1447,Z1447⟩,⟨Z2380,(R Z6945 u128 128),Z2380,Z2380⟩,⟨Z3591,(R (R (R Z7794 u54 54) u118 118) u119 119),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3878,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u8 Z791 8),Z5079,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1635,Z5959,Z1635,Z1635⟩,⟨(R u37 Z2716 37),(R (R (R Z7155 u54 54) u108 108) u118 118),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R u8 Z305 8),Z4230,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1005,Z5214,Z1005,Z1005⟩,⟨(R u101 Z1940 101),(R (R Z6664 u54 54) u118 118),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z3105,(R (R (R Z7329 u54 54) u85 85) u118 118),Z3105,Z3105⟩⟩,⟨⟨Z565,Z4464,Z565,Z565⟩,⟨Z1350,Z5443,Z1350,Z1350⟩,⟨Z2237,(R Z6864 u108 108),Z2237,Z2237⟩,⟨Z3390,(R Z7518 u116 116),Z3390,Z3390⟩⟩,⟨⟨Z699,Z4666,Z699,Z699⟩,⟨Z1507,Z5669,Z1507,Z1507⟩,⟨Z2427,(R Z6985 u108 108),Z2427,Z2427⟩,⟨Z3635,(R (R (R Z7837 u54 54) u116 116) u118 118),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4098,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z824 u72 72),Z5099,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1765,Z6080,Z1765,Z1765⟩,⟨(R u121 Z2938 121),Z7182,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z411 1),Z4288,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1047,Z5321,Z1047,Z1047⟩,⟨(R u120 (R u104 Z2049 104) 120),Z6720,(R u120 (R u104 Z2049 104) 120),(R u120 (R u104 Z2049 104) 120)⟩,⟨Z3174,(R (R Z7382 u108 108) u128 128),Z3174,Z3174⟩⟩,⟨⟨Z605,Z4518,Z605,Z605⟩,⟨(R u91 Z1382 91),Z5471,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2307 101),(R Z6894 u108 108),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3447,(R (R Z7601 u85 85) u116 116),Z3447,Z3447⟩⟩,⟨⟨Z715,Z4726,Z715,Z715⟩,⟨Z1531,Z5712,Z1531,Z1531⟩,⟨Z2451,(R (R Z7024 u54 54) u118 118),Z2451,Z2451⟩,Z3697⟩⟩,⟨⟨⟨Z161,Z4144,Z161,Z161⟩,⟨Z905,Z5148,Z905,Z905⟩,⟨Z1827,Z6272,Z1827,Z1827⟩,⟨(R u57 Z2954 57),(R Z7261 u116 116),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z485,Z4336,Z485,Z485⟩,⟨(R (R Z1146 u85 85) u118 118),Z5372,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u34 Z2135 34),Z6758,(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R Z3260 u128 128),(R Z7418 u85 85),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z648,Z4564,Z648,Z648⟩,⟨(R u27 Z1399 27),Z5497,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2352,(R Z6919 u85 85),Z2352,Z2352⟩,⟨Z3536,(R (R Z7724 u54 54) u118 118),Z3536,Z3536⟩⟩,⟨⟨Z749,Z5014,Z749,Z749⟩,⟨Z1547,Z5774,Z1547,Z1547⟩,⟨(R u121 Z2529 121),(R Z7049 u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3859,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z776,Z5056,Z776,Z776⟩,⟨(R u91 Z1592 91),Z5844,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2650,(R (R Z7103 u85 85) u116 116),Z2650,Z2650⟩⟩,⟨⟨Z247,Z4192,Z247,Z247⟩,⟨(R u27 Z954 27),Z5178,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1896 101),Z6512,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7303 u116 116),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4412,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5409,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2224,(R Z6809 u85 85),Z2224,Z2224⟩,⟨Z3351,(R Z7478 u128 128),Z3351,Z3351⟩⟩,⟨⟨Z683,Z4626,Z683,Z683⟩,⟨Z1476,Z5576,Z1476,Z1476⟩,⟨Z2389,Z6953,Z2389,Z2389⟩,⟨Z3602,(R (R Z7819 u108 108) u116 116),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z4052,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u8 Z797 8),Z5083,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u88 Z1646 88),(R Z6014 u116 116),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R Z2829 u56 56),(R Z7162 u128 128),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R Z347 u72 72),Z4248,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1013,Z5221,Z1013,Z1013⟩,⟨(R u37 Z1971 37),(R (R Z6680 u54 54) u118 118),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z3132 121),(R Z7349 u116 116),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z580,Z4480,Z580,Z580⟩,⟨Z1354,Z5451,Z1354,Z1354⟩,⟨Z2242,(R Z6870 u116 116),Z2242,Z2242⟩,⟨Z3417,(R Z7546 u108 108),Z3417,Z3417⟩⟩,⟨⟨Z703,Z4674,Z703,Z703⟩,⟨Z1511,Z5675,Z1511,Z1511⟩,⟨Z2432,(R Z7002 u108 108),Z2432,Z2432⟩,⟨Z3642,(R (R Z7842 u119 119) u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4116,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z829 u72 72),Z5108,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R Z1788 u33 33),Z6101,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u121 Z2942 121),Z7191,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z455,Z4304,Z455,Z455⟩,⟨Z1066,Z5335,Z1066,Z1066⟩,⟨(R u57 Z2067 57),(R (R Z6728 u54 54) u118 118),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z3194,(R Z7387 u128 128),Z3194,Z3194⟩⟩,⟨⟨(R Z614 u108 108),Z4528,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1387 91),Z5476,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2316 101),Z6901,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3469,(R (R (R Z7614 u85 85) u108 108) u116 116),Z3469,Z3469⟩⟩,⟨⟨Z719,Z4927,Z719,Z719⟩,⟨Z1535,Z5736,Z1535,Z1535⟩,⟨(R u104 Z2463 104),(R (R (R Z7031 u54 54) u116 116) u118 118),(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3718⟩⟩,⟨⟨⟨Z182,Z4152,Z182,Z182⟩,⟨Z911,Z5152,Z911,Z911⟩,⟨(R u34 Z1834 34),Z6296,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u121 Z2974 121),(R (R Z7274 u108 108) u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z495,Z4348,Z495,Z495⟩,⟨(R Z1170 u24 24),Z5379,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R (R Z2165 u98 98) u108 108),Z6765,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z3268,Z7438,Z3268,Z3268⟩⟩,⟨⟨Z666,Z4578,Z666,Z666⟩,⟨(R u27 Z1403 27),Z5502,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2358,Z6927,Z2358,Z2358⟩,⟨Z3563,(R Z7776 u108 108),Z3563,Z3563⟩⟩,⟨⟨Z754,Z5020,Z754,Z754⟩,⟨Z1552,Z5781,Z1552,Z1552⟩,⟨(R u34 Z2557 34),Z7054,(R u34 Z2557 34),(R u34 Z2557 34)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3822,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z760,Z5027,Z760,Z760⟩,⟨(R u27 Z1564 27),Z5799,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2592 u98 98) u118 118),(R Z7067 u128 128),(R (R Z2592 u98 98) u118 118),(R (R Z2592 u98 98) u118 118)⟩⟩,⟨⟨(R Z190 u72 72),Z4162,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z927,Z5158,Z927,Z927⟩,⟨(R u37 Z1875 37),(R (R Z6340 u54 54) u118 118),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u121 Z2979 121),(R Z7282 u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z501,Z4372,Z501,Z501⟩,⟨(R u88 Z1229 88),Z5388,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2170,(R (R Z6776 u54 54) u118 118),Z2170,Z2170⟩,⟨Z3277,(R (R Z7458 u54 54) u118 118),Z3277,Z3277⟩⟩,⟨⟨Z672,Z4592,Z672,Z672⟩,⟨(R u91 Z1424 91),Z5529,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2371,(R Z6933 u85 85),Z2371,Z2371⟩,⟨Z3572,(R (R Z7784 u54 54) u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3864,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u8 Z782 8),Z5067,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1622,Z5852,Z1622,Z1622⟩,⟨Z2661,(R Z7138 u108 108),Z2661,Z2661⟩⟩,⟨⟨Z272,Z4210,Z272,Z272⟩,⟨(R u91 Z973 91),Z5185,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1902 101),(R (R Z6590 u54 54) u118 118),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z3075,Z7315,Z3075,Z3075⟩⟩,⟨⟨(R u91 Z548 91),Z4432,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1307,Z5425,Z1307,Z1307⟩,⟨Z2229,(R (R Z6836 u54 54) u118 118),Z2229,Z2229⟩,⟨Z3373,(R (R (R Z7486 u54 54) u118 118) u119 119),Z3373,Z3373⟩⟩,⟨⟨Z688,Z4644,Z688,Z688⟩,⟨(R Z1499 u85 85),Z5601,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2406,(R Z6958 u128 128),Z2406,Z2406⟩,⟨Z3616,(R (R Z7825 u108 108) u119 119),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4072,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z809,Z5090,Z809,Z809⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6038,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u121 Z2931 121),(R (R (R Z7170 u54 54) u118 118) u119 119),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u8 Z354 8),Z4264,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u88 Z1021 88),Z5283,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u104 (R u101 Z1986 101) 104),(R (R (R Z6704 u54 54) u118 118) u119 119),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u121 Z3143 121),(R (R Z7367 u54 54) u118 118),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z590,Z4492,Z590,Z590⟩,⟨(R u27 Z1364 27),Z5463,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2248,(R (R (R Z6878 u54 54) u116 116) u118 118),Z2248,Z2248⟩,⟨Z3434,(R (R Z7558 u54 54) u118 118),Z3434,Z3434⟩⟩,⟨⟨Z708,Z4688,Z708,Z708⟩,⟨Z1519,Z5690,Z1519,Z1519⟩,⟨Z2438,(R Z7017 u108 108),Z2438,Z2438⟩,⟨Z3651,(R (R (R (R Z7850 u54 54) u116 116) u118 118) u128 128),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4128,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z878 u85 85),Z5131,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1814,(R (R Z6160 u54 54) u118 118),Z1814,Z1814⟩,⟨(R u57 Z2947 57),Z7209,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z475,Z4320,Z475,Z475⟩,⟨Z1101,Z5353,Z1101,Z1101⟩,⟨(R u121 Z2106 121),(R Z6741 u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z3209 u118 118),(R (R (R Z7396 u54 54) u118 118) u128 128),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨Z630,Z4544,Z630,Z630⟩,⟨(R u91 Z1392 91),Z5488,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2329,(R Z6910 u108 108),Z2329,Z2329⟩,⟨Z3512,(R (R (R (R Z7630 u54 54) u85 85) u118 118) u119 119),Z3512,Z3512⟩⟩,⟨⟨Z724,Z4960,Z724,Z724⟩,⟨Z1540,Z5758,Z1540,Z1540⟩,⟨Z2488,(R (R Z7036 u119 119) u128 128),Z2488,Z2488⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3830,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z768,Z5035,Z768,Z768⟩,⟨(R u27 Z1572 27),Z5806,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2600,(R (R Z7079 u54 54) u118 118),Z2600,Z2600⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4172,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z932,Z5163,Z932,Z932⟩,⟨(R u101 Z1889 101),(R (R Z6424 u85 85) u108 108),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7289 u116 116) u128 128),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z507,Z4388,Z507,Z507⟩,⟨(R u120 (R u88 Z1236 88) 120),Z5400,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z2195,(R Z6786 u108 108),Z2195,Z2195⟩,⟨Z3321,(R (R Z7470 u108 108) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z676,Z4604,Z676,Z676⟩,⟨(R u91 Z1429 91),Z5550,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2377,Z6941,Z2377,Z2377⟩,⟨Z3578,(R (R (R Z7791 u54 54) u116 116) u118 118),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u8 Z786 8),Z5074,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1629,Z5860,Z1629,Z1629⟩,⟨(R Z2668 u56 56),(R Z7152 u108 108),(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨(R Z297 u72 72),Z4224,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u91 Z982 91),Z5200,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1914 37),(R (R Z6640 u108 108) u116 116),(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z7321 u85 85),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R u91 Z557 91),Z4446,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1344,Z5436,Z1344,Z1344⟩,⟨Z2233,(R (R Z6853 u54 54) u118 118),Z2233,Z2233⟩,⟨Z3380,(R Z7495 u85 85),Z3380,Z3380⟩⟩,⟨⟨Z694,Z4656,Z694,Z694⟩,⟨Z1503,Z5661,Z1503,Z1503⟩,⟨Z2415,(R (R Z6967 u85 85) u116 116),Z2415,Z2415⟩,⟨Z3620,(R (R (R (R Z7831 u54 54) u108 108) u118 118) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4088,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z816,Z5095,Z816,Z816⟩,⟨(R u34 (R Z1735 u33 33) 34),(R Z6052 u85 85),(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u121 Z2935 121),Z7177,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u24 24) u40 40),Z4278,(R (R (R u8 Z377 8) u24 24) u40 40),(R (R (R u8 Z377 8) u24 24) u40 40)⟩,⟨(R u88 Z1032 88),Z5301,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u101 Z1999 101),Z6714,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z3155,(R Z7378 u108 108),Z3155,Z3155⟩⟩,⟨⟨Z596,Z4508,Z596,Z596⟩,⟨(R u91 Z1379 91),Z5467,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2285 37),Z6885,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3443,(R (R Z7584 u85 85) u116 116),Z3443,Z3443⟩⟩,⟨⟨Z712,Z4704,Z712,Z712⟩,⟨Z1527,Z5697,Z1527,Z1527⟩,⟨Z2445,(R (R Z7021 u108 108) u128 128),Z2445,Z2445⟩,Z3666⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4136,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z898,Z5137,Z898,Z898⟩,⟨(R u34 Z1821 34),(R (R Z6224 u54 54) u118 118),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u57 Z2951 57),(R (R Z7245 u54 54) u118 118),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z482,Z4328,Z482,Z482⟩,⟨(R u88 Z1133 88),Z5361,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2130,Z6750,Z2130,Z2130⟩,⟨Z3234,Z7405,Z3234,Z3234⟩⟩,⟨⟨Z642,Z4552,Z642,Z642⟩,⟨(R u27 Z1396 27),Z5493,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2348,(R Z6916 u128 128),Z2348,Z2348⟩,⟨Z3522,(R (R (R Z7715 u54 54) u108 108) u118 118),Z3522,Z3522⟩⟩,⟨⟨Z733,Z5011,Z733,Z733⟩,⟨Z1544,Z5767,Z1544,Z1544⟩,⟨(R u121 Z2519 121),(R Z7046 u108 108),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3841,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z773,Z5042,Z773,Z773⟩,⟨(R u91 Z1586 91),Z5822,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2645 u116 116) u119 119),(R (R Z7092 u54 54) u118 118),(R (R Z2645 u116 116) u119 119),(R (R Z2645 u116 116) u119 119)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4184,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z936,Z5173,Z936,Z936⟩,⟨(R u101 Z1893 101),(R (R Z6448 u85 85) u128 128),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7296,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z511,Z4398,Z511,Z511⟩,⟨(R u120 (R u88 Z1245 88) 120),Z5405,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨(R Z2220 u108 108),Z6800,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z3337,Z7474,Z3337,Z3337⟩⟩,⟨⟨Z680,Z4616,Z680,Z680⟩,⟨Z1455,Z5569,Z1455,Z1455⟩,⟨Z2381,Z6948,Z2381,Z2381⟩,⟨Z3593,(R (R (R Z7795 u54 54) u118 118) u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3880,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u8 Z792 8),Z5080,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u88 Z1640 88),Z5969,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R (R (R Z2748 u85 85) u118 118) u119 119),(R (R Z7157 u108 108) u128 128),(R (R (R Z2748 u85 85) u118 118) u119 119),(R (R (R Z2748 u85 85) u118 118) u119 119)⟩⟩,⟨⟨(R u8 Z308 8),Z4232,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R Z1010 u24 24),Z5215,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1958,(R Z6672 u128 128),Z1958,Z1958⟩,⟨(R u57 Z3106 57),Z7344,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z569,Z4468,Z569,Z569⟩,⟨Z1351,Z5444,Z1351,Z1351⟩,⟨Z2239,(R (R Z6865 u108 108) u116 116),Z2239,Z2239⟩,⟨Z3395,(R (R Z7519 u54 54) u118 118),Z3395,Z3395⟩⟩,⟨⟨Z700,Z4668,Z700,Z700⟩,⟨Z1508,Z5670,Z1508,Z1508⟩,⟨Z2429,Z6986,Z2429,Z2429⟩,⟨Z3637,(R (R Z7839 u116 116) u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4100,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z825 u72 72),Z5100,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1773,(R Z6088 u116 116),Z1773,Z1773⟩,⟨(R u121 Z2939 121),(R Z7184 u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z434 65),Z4290,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1051,Z5322,Z1051,Z1051⟩,⟨(R u120 (R u104 Z2051 104) 120),(R Z6724 u108 108),(R u120 (R u104 Z2051 104) 120),(R u120 (R u104 Z2051 104) 120)⟩,⟨(R Z3180 u54 54),Z7383,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z608,Z4520,Z608,Z608⟩,⟨(R u91 Z1383 91),Z5472,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2310 101),(R Z6897 u116 116),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3449,(R (R (R Z7602 u54 54) u85 85) u118 118),Z3449,Z3449⟩⟩,⟨⟨Z716,Z4728,Z716,Z716⟩,⟨Z1532,Z5715,Z1532,Z1532⟩,⟨Z2454,(R Z7026 u128 128),Z2454,Z2454⟩,Z3707⟩⟩,⟨⟨⟨Z165,Z4146,Z165,Z165⟩,⟨Z906,Z5149,Z906,Z906⟩,⟨Z1828,(R (R Z6281 u54 54) u118 118),Z1828,Z1828⟩,⟨(R u57 Z2955 57),(R (R Z7262 u54 54) u118 118),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z488,Z4342,Z488,Z488⟩,⟨Z1148,Z5373,Z1148,Z1148⟩,⟨Z2140,(R Z6760 u116 116),Z2140,Z2140⟩,⟨(R (R Z3262 u119 119) u128 128),(R (R Z7419 u85 85) u116 116),(R (R Z3262 u119 119) u128 128),(R (R Z3262 u119 119) u128 128)⟩⟩,⟨⟨Z654,Z4566,Z654,Z654⟩,⟨(R u27 Z1400 27),Z5498,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2353,Z6921,Z2353,Z2353⟩,⟨Z3538,(R (R (R Z7727 u54 54) u116 116) u118 118),Z3538,Z3538⟩⟩,⟨⟨Z751,Z5015,Z751,Z751⟩,⟨Z1548,Z5776,Z1548,Z1548⟩,⟨Z2541,(R (R Z7050 u54 54) u118 118),Z2541,Z2541⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3860,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z777,Z5057,Z777,Z777⟩,⟨(R u91 Z1596 91),Z5845,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2651,(R (R (R Z7104 u54 54) u85 85) u118 118),Z2651,Z2651⟩⟩,⟨⟨(R u8 Z259 8),Z4194,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨(R u91 Z964 91),Z5180,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1897 101),(R Z6520 u116 116),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z3052,(R (R Z7304 u54 54) u118 118),Z3052,Z3052⟩⟩,⟨⟨(R u27 Z531 27),Z4416,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5410,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2225,(R (R Z6811 u85 85) u108 108),Z2225,Z2225⟩,⟨Z3352,(R (R Z7480 u54 54) u118 118),Z3352,Z3352⟩⟩,⟨⟨Z684,Z4628,Z684,Z684⟩,⟨(R Z1494 u85 85),Z5578,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2392,Z6954,Z2392,Z2392⟩,⟨Z3603,(R (R (R Z7820 u54 54) u108 108) u118 118),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4054,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z800,Z5085,Z800,Z800⟩,⟨(R u88 Z1649 88),(R Z6016 u116 116),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2830 u56 56),(R Z7163 u116 116),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R Z348 u72 72),Z4250,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1014 u24 24),Z5228,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u37 Z1972 37),(R (R (R Z6690 u54 54) u116 116) u118 118),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z3136 121),(R (R Z7350 u54 54) u118 118),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z583,Z4484,Z583,Z583⟩,⟨Z1355,Z5452,Z1355,Z1355⟩,⟨Z2243,(R (R Z6871 u54 54) u118 118),Z2243,Z2243⟩,⟨Z3418,(R (R (R Z7549 u54 54) u108 108) u118 118),Z3418,Z3418⟩⟩,⟨⟨Z704,Z4676,Z704,Z704⟩,⟨Z1513,Z5677,Z1513,Z1513⟩,⟨Z2433,(R Z7005 u116 116),Z2433,Z2433⟩,⟨Z3644,(R (R (R Z7843 u54 54) u116 116) u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4120,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u1 Z836 1),Z5109,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1799,Z6103,Z1799,Z1799⟩,⟨(R u121 Z2943 121),(R Z7195 u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z459,Z4306,Z459,Z459⟩,⟨Z1067,Z5340,Z1067,Z1067⟩,⟨(R Z2086 u33 33),(R Z6730 u128 128),(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨Z3203,(R (R Z7389 u54 54) u118 118),Z3203,Z3203⟩⟩,⟨⟨(R Z615 u108 108),Z4530,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1388 91),Z5478,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2317 101),Z6902,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3491,(R (R (R (R Z7615 u54 54) u85 85) u108 108) u118 118),Z3491,Z3491⟩⟩,⟨⟨Z720,Z4935,Z720,Z720⟩,⟨Z1536,Z5737,Z1536,Z1536⟩,⟨Z2465,(R (R Z7032 u116 116) u119 119),Z2465,Z2465⟩,Z3719⟩⟩,⟨⟨⟨Z183,Z4154,Z183,Z183⟩,⟨Z914,Z5154,Z914,Z914⟩,⟨Z1838,Z6308,Z1838,Z1838⟩,⟨(R u121 Z2975 121),(R (R (R Z7275 u54 54) u108 108) u118 118),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z497,Z4358,Z497,Z497⟩,⟨(R u88 Z1180 88),Z5380,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R Z2166 u108 108),Z6768,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z3270,(R Z7440 u116 116),Z3270,Z3270⟩⟩,⟨⟨Z668,Z4580,Z668,Z668⟩,⟨(R u27 Z1404 27),Z5506,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2365,(R Z6928 u116 116),Z2365,Z2365⟩,⟨Z3564,(R (R Z7778 u108 108) u116 116),Z3564,Z3564⟩⟩,⟨⟨Z755,Z5021,Z755,Z755⟩,⟨(R u27 Z1554 27),Z5788,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R (R Z2588 u98 98) u116 116) u118 118),(R Z7061 u108 108),(R (R (R Z2588 u98 98) u116 116) u118 118),(R (R (R Z2588 u98 98) u116 116) u118 118)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3823,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z761,Z5029,Z761,Z761⟩,⟨(R u27 Z1565 27),Z5800,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R (R Z2593 u98 98) u116 116) u118 118),(R Z7069 u85 85),(R (R (R Z2593 u98 98) u116 116) u118 118),(R (R (R Z2593 u98 98) u116 116) u118 118)⟩⟩,⟨⟨(R Z192 u72 72),Z4164,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z929,Z5159,Z929,Z929⟩,⟨(R u37 Z1876 37),(R Z6388 u116 116),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u121 Z2980 121),(R (R Z7284 u54 54) u118 118),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z502,Z4376,Z502,Z502⟩,⟨(R u120 (R u88 Z1231 88) 120),Z5390,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z2175,(R Z6780 u85 85),Z2175,Z2175⟩,⟨Z3280,(R Z7460 u128 128),Z3280,Z3280⟩⟩,⟨⟨Z673,Z4594,Z673,Z673⟩,⟨(R u91 Z1426 91),Z5537,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2374,Z6935,Z2374,Z2374⟩,⟨Z3574,(R Z7786 u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z783,Z5070,Z783,Z783⟩,⟨Z1625,Z5854,Z1625,Z1625⟩,⟨Z2662,(R Z7141 u116 116),Z2662,Z2662⟩⟩,⟨⟨(R Z294 u72 72),Z4212,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u91 Z977 91),Z5186,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1904 101),(R (R Z6592 u54 54) u118 118),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z3076,(R (R Z7317 u54 54) u118 118),Z3076,Z3076⟩⟩,⟨⟨(R u91 Z550 91),Z4436,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1324,Z5428,Z1324,Z1324⟩,⟨Z2230,(R Z6849 u108 108),Z2230,Z2230⟩,⟨Z3375,(R (R (R Z7487 u54 54) u118 118) u128 128),Z3375,Z3375⟩⟩,⟨⟨Z689,Z4648,Z689,Z689⟩,⟨Z1500,Z5606,Z1500,Z1500⟩,⟨Z2407,(R Z6960 u85 85),Z2407,Z2407⟩,⟨Z3617,(R (R (R (R Z7827 u54 54) u108 108) u116 116) u118 118),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4076,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z810,Z5091,Z810,Z810⟩,⟨(R u34 Z1726 34),Z6040,(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨(R u121 Z2932 121),(R (R (R Z7171 u54 54) u118 118) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u8 Z355 8),Z4268,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u88 Z1026 88),Z5287,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u104 (R u101 Z1988 101) 104),(R (R (R Z6706 u54 54) u118 118) u128 128),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u121 Z3144 121),(R Z7368 u119 119),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z591,Z4502,Z591,Z591⟩,⟨(R u27 Z1365 27),Z5464,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2249,(R (R Z6880 u116 116) u128 128),Z2249,Z2249⟩,⟨Z3436,(R (R (R Z7561 u54 54) u116 116) u118 118),Z3436,Z3436⟩⟩,⟨⟨Z709,Z4690,Z709,Z709⟩,⟨Z1520,Z5693,Z1520,Z1520⟩,⟨Z2439,(R (R Z7018 u108 108) u116 116),Z2439,Z2439⟩,⟨Z3661,(R (R (R (R Z7852 u54 54) u118 118) u119 119) u128 128),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4130,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z883,Z5132,Z883,Z883⟩,⟨Z1817,Z6178,Z1817,Z1817⟩,⟨(R u57 Z2948 57),(R (R Z7212 u54 54) u118 118),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z478,Z4322,Z478,Z478⟩,⟨Z1103,Z5357,Z1103,Z1103⟩,⟨Z2112,Z6742,Z2112,Z2112⟩,⟨(R (R Z3210 u118 118) u128 128),(R Z7398 u85 85),(R (R Z3210 u118 118) u128 128),(R (R Z3210 u118 118) u128 128)⟩⟩,⟨⟨Z634,Z4546,Z634,Z634⟩,⟨(R u91 Z1393 91),Z5489,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2341,Z6911,Z2341,Z2341⟩,⟨Z3517,(R (R (R (R Z7631 u54 54) u85 85) u118 118) u128 128),Z3517,Z3517⟩⟩,⟨⟨Z726,Z4990,Z726,Z726⟩,⟨Z1541,Z5761,Z1541,Z1541⟩,⟨(R u57 Z2490 57),Z7037,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3833,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z770,Z5037,Z770,Z770⟩,⟨(R u91 Z1580 91),Z5809,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2641 u116 116) u119 119),(R Z7081 u128 128),(R (R Z2641 u116 116) u119 119),(R (R Z2641 u116 116) u119 119)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4178,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z933,Z5165,Z933,Z933⟩,⟨(R u101 Z1890 101),(R (R Z6436 u85 85) u116 116),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7290 u54 54) u118 118) u119 119),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z508,Z4392,Z508,Z508⟩,⟨(R u88 Z1238 88),Z5401,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2214,(R Z6789 u116 116),Z2214,Z2214⟩,⟨Z3325,(R (R (R Z7471 u54 54) u108 108) u118 118),Z3325,Z3325⟩⟩,⟨⟨Z677,Z4610,Z677,Z677⟩,⟨(R u91 Z1430 91),Z5554,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2378,(R Z6942 u116 116),Z2378,Z2378⟩,⟨Z3579,(R (R Z7792 u116 116) u119 119),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u8 Z788 8),Z5076,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R Z1631 u24 24),Z5861,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2670 u56 56),(R Z7153 u108 108),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨Z298,Z4226,Z298,Z298⟩,⟨Z985,Z5205,Z985,Z985⟩,⟨(R u104 (R u101 Z1933 101) 104),(R (R (R Z6644 u54 54) u108 108) u118 118),(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R (R Z3102 u108 108) u116 116),(R (R Z7325 u85 85) u108 108),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨(R u91 Z558 91),Z4448,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1345,Z5440,Z1345,Z1345⟩,⟨Z2235,(R Z6855 u128 128),Z2235,Z2235⟩,⟨Z3382,(R (R Z7497 u85 85) u116 116),Z3382,Z3382⟩⟩,⟨⟨Z695,Z4662,Z695,Z695⟩,⟨Z1504,Z5664,Z1504,Z1504⟩,⟨Z2418,(R (R (R Z6968 u54 54) u85 85) u118 118),Z2418,Z2418⟩,⟨Z3632,(R (R Z7834 u54 54) u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4092,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z819,Z5096,Z819,Z819⟩,⟨(R u34 (R Z1736 u33 33) 34),Z6060,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u121 Z2936 121),Z7179,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u24 24) u40 40),Z4280,(R (R (R u8 Z378 8) u24 24) u40 40),(R (R (R u8 Z378 8) u24 24) u40 40)⟩,⟨(R Z1039 u116 116),Z5317,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u120 (R u104 Z2043 104) 120),Z6715,(R u120 (R u104 Z2043 104) 120),(R u120 (R u104 Z2043 104) 120)⟩,⟨Z3158,(R (R Z7379 u108 108) u116 116),Z3158,Z3158⟩⟩,⟨⟨Z602,Z4512,Z602,Z602⟩,⟨(R u91 Z1380 91),Z5468,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2291 37),Z6887,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3445,(R (R (R Z7585 u54 54) u85 85) u118 118),Z3445,Z3445⟩⟩,⟨⟨Z713,Z4722,Z713,Z713⟩,⟨Z1528,Z5699,Z1528,Z1528⟩,⟨Z2447,Z7022,Z2447,Z2447⟩,Z3668⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4140,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z901,Z5141,Z901,Z901⟩,⟨(R u34 Z1822 34),Z6252,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u57 Z2952 57),(R Z7258 u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z483,Z4332,Z483,Z483⟩,⟨(R u88 Z1135 88),Z5366,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u34 Z2132 34),Z6755,(R u34 Z2132 34),(R u34 Z2132 34)⟩,⟨(R (R Z3258 u119 119) u128 128),(R (R Z7408 u54 54) u118 118),(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩,⟨⟨Z643,Z4556,Z643,Z643⟩,⟨(R u27 Z1397 27),Z5494,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2350,Z6917,Z2350,Z2350⟩,⟨Z3524,(R Z7719 u116 116),Z3524,Z3524⟩⟩,⟨⟨Z735,Z5012,Z735,Z735⟩,⟨Z1545,Z5771,Z1545,Z1545⟩,⟨(R u121 Z2523 121),Z7047,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z774,Z5044,Z774,Z774⟩,⟨(R u91 Z1590 91),Z5840,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2646 u119 119),(R Z7096 u85 85),(R Z2646 u119 119),(R Z2646 u119 119)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4186,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z941 27),Z5175,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1894 101),(R Z6508 u108 108),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7300 u108 108),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z512,Z4400,Z512,Z512⟩,⟨(R u88 (R Z1248 u72 72) 88),Z5406,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨(R Z2221 u108 108),(R (R Z6803 u54 54) u118 118),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3339,(R Z7475 u116 116),Z3339,Z3339⟩⟩,⟨⟨Z681,Z4620,Z681,Z681⟩,⟨Z1469,Z5574,Z1469,Z1469⟩,⟨Z2382,Z6950,Z2382,Z2382⟩,⟨Z3595,(R (R Z7796 u119 119) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u8 Z794 8),Z5081,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u88 Z1643 88),Z5971,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2824,(R Z7159 u116 116),Z2824,Z2824⟩⟩,⟨⟨(R u8 Z309 8),Z4244,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R Z1011 u24 24),Z5216,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u37 Z1969 37),(R Z6676 u116 116),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z3112 57),(R Z7346 u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z576,Z4472,Z576,Z576⟩,⟨Z1352,Z5445,Z1352,Z1352⟩,⟨Z2240,(R (R (R Z6866 u54 54) u108 108) u118 118),Z2240,Z2240⟩,⟨Z3412,(R Z7532 u108 108),Z3412,Z3412⟩⟩,⟨⟨Z701,Z4670,Z701,Z701⟩,⟨Z1509,Z5671,Z1509,Z1509⟩,⟨Z2430,(R Z6988 u116 116),Z2430,Z2430⟩,⟨Z3639,(R (R (R Z7840 u54 54) u118 118) u119 119),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4104,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z827 u72 72),Z5101,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R Z1786 u33 33),(R (R Z6090 u54 54) u118 118),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u121 Z2940 121),(R (R Z7185 u54 54) u118 118),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z437 65),Z4292,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1063,Z5324,Z1063,Z1063⟩,⟨(R u120 (R u104 Z2054 104) 120),Z6725,(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨Z3181,(R Z7384 u116 116),Z3181,Z3181⟩⟩,⟨⟨Z612,Z4524,Z612,Z612⟩,⟨(R u91 Z1384 91),Z5474,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2311 101),(R (R Z6898 u54 54) u118 118),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3456,(R (R Z7612 u85 85) u108 108),Z3456,Z3456⟩⟩,⟨⟨Z717,Z4732,Z717,Z717⟩,⟨Z1533,Z5719,Z1533,Z1533⟩,⟨(R Z2457 u40 40),(R (R Z7028 u54 54) u118 118),(R Z2457 u40 40),(R Z2457 u40 40)⟩,Z3713⟩⟩,⟨⟨⟨Z175,Z4148,Z175,Z175⟩,⟨Z908,Z5150,Z908,Z908⟩,⟨(R u34 Z1832 34),(R (R Z6283 u54 54) u118 118),(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u57 Z2956 57),(R Z7272 u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z489,Z4344,Z489,Z489⟩,⟨Z1164,Z5376,Z1164,Z1164⟩,⟨Z2162,(R (R Z6761 u54 54) u118 118),Z2162,Z2162⟩,⟨Z3265,(R (R (R Z7420 u54 54) u85 85) u118 118),Z3265,Z3265⟩⟩,⟨⟨Z660,Z4568,Z660,Z660⟩,⟨(R u27 Z1401 27),Z5500,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2354,(R Z6925 u108 108),Z2354,Z2354⟩,⟨Z3539,(R (R (R Z7730 u54 54) u118 118) u119 119),Z3539,Z3539⟩⟩,⟨⟨Z752,Z5016,Z752,Z752⟩,⟨Z1549,Z5777,Z1549,Z1549⟩,⟨(R u34 Z2544 34),(R Z7052 u128 128),(R u34 Z2544 34),(R u34 Z2544 34)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z778,Z5061,Z778,Z778⟩,⟨(R u91 Z1597 91),Z5846,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2655,(R Z7121 u108 108),Z2655,Z2655⟩⟩,⟨⟨(R u8 Z261 8),Z4198,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u91 Z967 91),Z5181,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1898 101),(R (R Z6522 u54 54) u118 118),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z3069,(R Z7306 u128 128),Z3069,Z3069⟩⟩,⟨⟨(R u91 Z541 91),Z4420,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5411,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2226,(R (R Z6814 u85 85) u116 116),Z2226,Z2226⟩,⟨Z3355,(R (R (R Z7483 u54 54) u116 116) u118 118),Z3355,Z3355⟩⟩,⟨⟨Z685,Z4632,Z685,Z685⟩,⟨(R Z1495 u85 85),Z5580,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2401,(R Z6955 u116 116),Z2401,Z2401⟩,⟨Z3613,(R (R Z7822 u108 108) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z4056,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z804,Z5086,Z804,Z804⟩,⟨(R Z1655 u128 128),(R (R Z6018 u54 54) u118 118),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2832,(R (R Z7164 u54 54) u118 118),Z2832,Z2832⟩⟩,⟨⟨(R Z349 u72 72),Z4252,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R Z1015 u24 24),Z5248,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u37 Z1973 37),(R (R (R Z6692 u54 54) u116 116) u118 118),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z3137 121),(R Z7351 u119 119),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z586,Z4486,Z586,Z586⟩,⟨Z1356,Z5457,Z1356,Z1356⟩,⟨Z2244,(R Z6873 u128 128),Z2244,Z2244⟩,⟨Z3420,(R (R Z7550 u108 108) u119 119),Z3420,Z3420⟩⟩,⟨⟨Z705,Z4682,Z705,Z705⟩,⟨Z1515,Z5682,Z1515,Z1515⟩,⟨Z2434,(R (R Z7006 u54 54) u118 118),Z2434,Z2434⟩,⟨Z3645,(R (R (R Z7846 u54 54) u118 118) u119 119),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4122,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u65 Z859 65),Z5112,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1800,Z6116,Z1800,Z1800⟩,⟨(R u121 Z2944 121),Z7196,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z465,Z4308,Z465,Z465⟩,⟨Z1068,Z5341,Z1068,Z1068⟩,⟨(R u121 Z2093 121),Z6734,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R (R Z3205 u118 118) u128 128),(R Z7390 u119 119),(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩,⟨⟨(R Z616 u108 108),Z4532,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1389 91),Z5479,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2320 101),Z6903,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3495,(R (R (R Z7620 u54 54) u85 85) u118 118),Z3495,Z3495⟩⟩,⟨⟨Z721,Z4943,Z721,Z721⟩,⟨Z1537,Z5738,Z1537,Z1537⟩,⟨(R u104 Z2470 104),(R (R Z7033 u116 116) u128 128),(R u104 Z2470 104),(R u104 Z2470 104)⟩,Z3722⟩⟩,⟨⟨⟨Z187,Z4156,Z187,Z187⟩,⟨Z918,Z5155,Z918,Z918⟩,⟨(R u104 Z1851 104),Z6328,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z2976 121),(R (R Z7277 u108 108) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z498,Z4360,Z498,Z498⟩,⟨(R u88 Z1182 88),Z5382,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z6772 u108 108),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z3271,(R (R Z7441 u54 54) u118 118),Z3271,Z3271⟩⟩,⟨⟨Z669,Z4582,Z669,Z669⟩,⟨(R u91 Z1421 91),Z5507,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2367,(R (R Z6929 u54 54) u118 118),Z2367,Z2367⟩,⟨Z3566,(R (R (R Z7779 u54 54) u108 108) u118 118),Z3566,Z3566⟩⟩,⟨⟨Z757,Z5022,Z757,Z757⟩,⟨(R u27 Z1558 27),Z5789,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2589 u116 116) u118 118),Z7062,(R (R Z2589 u116 116) u118 118),(R (R Z2589 u116 116) u118 118)⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3824,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z764,Z5033,Z764,Z764⟩,⟨(R u27 Z1566 27),Z5804,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2594,Z7071,Z2594,Z2594⟩⟩,⟨⟨(R Z193 u72 72),Z4166,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z930,Z5160,Z930,Z930⟩,⟨(R u37 Z1885 37),(R (R Z6390 u54 54) u118 118),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2981 121),(R Z7286 u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z504,Z4380,Z504,Z504⟩,⟨(R u88 Z1232 88),Z5394,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2193,Z6782,Z2193,Z2193⟩,⟨Z3283,(R Z7468 u108 108),Z3283,Z3283⟩⟩,⟨⟨Z674,Z4596,Z674,Z674⟩,⟨(R u91 Z1427 91),Z5548,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2375,(R Z6939 u108 108),Z2375,Z2375⟩,⟨Z3575,(R Z7787 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z784,Z5071,Z784,Z784⟩,⟨(R Z1627 u24 24),Z5855,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2663,(R (R Z7142 u54 54) u118 118),Z2663,Z2663⟩⟩,⟨⟨(R Z295 u72 72),Z4216,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u91 Z979 91),Z5190,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 (R u34 Z1910 34) 37),(R Z6600 u128 128),(R u37 (R u34 Z1910 34) 37),(R u37 (R u34 Z1910 34) 37)⟩,⟨(R (R (R Z3099 u108 108) u116 116) u128 128),(R Z7318 u119 119),(R (R (R Z3099 u108 108) u116 116) u128 128),(R (R (R Z3099 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u91 Z554 91),Z4440,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1329,Z5431,Z1329,Z1329⟩,⟨Z2231,Z6850,Z2231,Z2231⟩,⟨Z3376,(R (R Z7488 u119 119) u128 128),Z3376,Z3376⟩⟩,⟨⟨Z690,Z4650,Z690,Z690⟩,⟨Z1501,Z5615,Z1501,Z1501⟩,⟨Z2412,(R (R Z6964 u85 85) u108 108),Z2412,Z2412⟩,⟨Z3618,(R (R (R Z7829 u108 108) u116 116) u128 128),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4080,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z813,Z5092,Z813,Z813⟩,⟨(R u34 (R Z1733 u33 33) 34),Z6044,(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨(R u121 Z2933 121),Z7173,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u8 Z358 8),Z4272,(R u8 Z358 8),(R u8 Z358 8)⟩,⟨(R u88 Z1027 88),Z5290,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u101 Z1995 101),(R (R (R Z6708 u54 54) u118 118) u128 128),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z3149 121),(R Z7369 u128 128),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z592,Z4504,Z592,Z592⟩,⟨(R u27 Z1377 27),Z5465,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2276,(R (R (R Z6881 u54 54) u118 118) u119 119),Z2276,Z2276⟩,⟨Z3437,(R (R (R Z7564 u54 54) u118 118) u119 119),Z3437,Z3437⟩⟩,⟨⟨Z710,Z4692,Z710,Z710⟩,⟨Z1521,Z5695,Z1521,Z1521⟩,⟨Z2441,(R (R (R Z7019 u54 54) u108 108) u118 118),Z2441,Z2441⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4132,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z894,Z5133,Z894,Z894⟩,⟨Z1818,Z6180,Z1818,Z1818⟩,⟨(R u57 Z2949 57),(R (R (R Z7224 u54 54) u85 85) u118 118),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z480,Z4324,Z480,Z480⟩,⟨Z1112,Z5358,Z1112,Z1112⟩,⟨Z2117,(R Z6744 u116 116),Z2117,Z2117⟩,⟨Z3211,Z7400,Z3211,Z3211⟩⟩,⟨⟨Z639,Z4548,Z639,Z639⟩,⟨Z1394,Z5491,Z1394,Z1394⟩,⟨Z2342,(R Z6913 u116 116),Z2342,Z2342⟩,⟨Z3519,(R (R Z7702 u54 54) u118 118),Z3519,Z3519⟩⟩,⟨⟨Z728,Z5001,Z728,Z728⟩,⟨Z1542,Z5763,Z1542,Z1542⟩,⟨(R u57 Z2499 57),Z7039,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3835,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z771,Z5039,Z771,Z771⟩,⟨(R u91 Z1584 91),Z5818,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2642 u116 116) u119 119),(R Z7088 u108 108),(R (R Z2642 u116 116) u119 119),(R (R Z2642 u116 116) u119 119)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4180,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z934,Z5167,Z934,Z934⟩,⟨(R u101 Z1891 101),(R (R (R Z6438 u54 54) u85 85) u118 118),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R Z7291 u54 54) u118 118) u128 128),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z509,Z4394,Z509,Z509⟩,⟨(R u120 (R u88 Z1240 88) 120),Z5402,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨(R Z2217 u108 108),(R (R Z6790 u54 54) u118 118),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z3326,(R (R Z7472 u108 108) u119 119),Z3326,Z3326⟩⟩,⟨⟨Z678,Z4612,Z678,Z678⟩,⟨Z1446,Z5556,Z1446,Z1446⟩,⟨Z2379,(R (R Z6943 u54 54) u118 118),Z2379,Z2379⟩,⟨Z3589,(R (R Z7793 u116 116) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3876,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z789,Z5078,Z789,Z789⟩,⟨(R u88 Z1634 88),Z5957,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R Z2673 u56 56),(R (R Z7154 u108 108) u116 116),(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨Z300,Z4228,Z300,Z300⟩,⟨Z989,Z5212,Z989,Z989⟩,⟨(R u104 (R u101 Z1935 101) 104),(R (R Z6662 u54 54) u118 118),(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R (R (R Z3103 u108 108) u116 116) u128 128),(R (R Z7328 u85 85) u116 116),(R (R (R Z3103 u108 108) u116 116) u128 128),(R (R (R Z3103 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z560,Z4460,Z560,Z560⟩,⟨Z1347,Z5441,Z1347,Z1347⟩,⟨Z2236,(R Z6863 u108 108),Z2236,Z2236⟩,⟨Z3384,(R (R (R Z7498 u54 54) u85 85) u118 118),Z3384,Z3384⟩⟩,⟨⟨Z698,Z4664,Z698,Z698⟩,⟨Z1505,Z5667,Z1505,Z1505⟩,⟨Z2421,Z6983,Z2421,Z2421⟩,⟨Z3633,(R Z7836 u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4096,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z822,Z5097,Z822,Z822⟩,⟨(R u34 (R Z1737 u33 33) 34),(R Z6076 u108 108),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u121 Z2937 121),(R Z7181 u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z406,Z4286,Z406,Z406⟩,⟨Z1044,Z5318,Z1044,Z1044⟩,⟨(R u120 (R u104 Z2045 104) 120),Z6716,(R u120 (R u104 Z2045 104) 120),(R u120 (R u104 Z2045 104) 120)⟩,⟨Z3170,(R (R (R Z7380 u54 54) u108 108) u118 118),Z3170,Z3170⟩⟩,⟨⟨Z603,Z4516,Z603,Z603⟩,⟨(R u91 Z1381 91),Z5470,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2304 101),Z6890,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3446,(R (R Z7598 u85 85) u108 108),Z3446,Z3446⟩⟩,⟨⟨Z714,Z4724,Z714,Z714⟩,⟨Z1530,Z5700,Z1530,Z1530⟩,⟨Z2448,(R Z7023 u116 116),Z2448,Z2448⟩,Z3670⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4142,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z904,Z5145,Z904,Z904⟩,⟨Z1826,(R Z6268 u108 108),Z1826,Z1826⟩,⟨(R u57 Z2953 57),Z7259,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z484,Z4334,Z484,Z484⟩,⟨Z1138,Z5370,Z1138,Z1138⟩,⟨(R u34 Z2134 34),(R Z6757 u108 108),(R u34 Z2134 34),(R u34 Z2134 34)⟩,⟨(R (R Z3259 u119 119) u128 128),(R (R Z7416 u85 85) u108 108),(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩,⟨⟨Z647,Z4560,Z647,Z647⟩,⟨(R u27 Z1398 27),Z5496,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2351,Z6918,Z2351,Z2351⟩,⟨Z3525,(R (R Z7720 u54 54) u118 118),Z3525,Z3525⟩⟩,⟨⟨Z739,Z5013,Z739,Z739⟩,⟨Z1546,Z5772,Z1546,Z1546⟩,⟨(R u121 Z2525 121),Z7048,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3858,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z775,Z5054,Z775,Z775⟩,⟨(R u91 Z1591 91),Z5841,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2649,(R (R Z7100 u85 85) u108 108),Z2649,Z2649⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4188,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z945 27),Z5177,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1895 101),Z6510,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7301,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4410,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5407,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2222,(R Z6807 u85 85),Z2222,Z2222⟩,⟨Z3341,(R (R Z7476 u54 54) u118 118),Z3341,Z3341⟩⟩,⟨⟨Z682,Z4624,Z682,Z682⟩,⟨Z1470,Z5575,Z1470,Z1470⟩,⟨Z2388,(R Z6952 u108 108),Z2388,Z2388⟩,⟨Z3598,(R Z7818 u108 108),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3882,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u8 Z795 8),Z5082,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1644,Z5993,Z1644,Z1644⟩,⟨(R Z2827 u56 56),(R (R Z7160 u54 54) u118 118),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z326,Z4246,Z326,Z326⟩,⟨(R Z1012 u24 24),Z5219,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R u37 Z1970 37),(R (R Z6678 u54 54) u118 118),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z3118 57),Z7347,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z578,Z4476,Z578,Z578⟩,⟨Z1353,Z5448,Z1353,Z1353⟩,⟨Z2241,(R (R Z6868 u108 108) u128 128),Z2241,Z2241⟩,⟨Z3415,(R (R Z7536 u54 54) u118 118),Z3415,Z3415⟩⟩,⟨⟨Z702,Z4672,Z702,Z702⟩,⟨Z1510,Z5674,Z1510,Z1510⟩,⟨Z2431,(R (R Z6989 u54 54) u118 118),Z2431,Z2431⟩,⟨Z3641,(R (R (R Z7841 u54 54) u118 118) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4112,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z828 u72 72),Z5106,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1787 u33 33),(R (R Z6092 u54 54) u118 118),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u121 Z2941 121),(R Z7187 u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4302,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1065,Z5334,Z1065,Z1065⟩,⟨(R u104 (R Z2059 u72 72) 104),(R Z6727 u116 116),(R u104 (R Z2059 u72 72) 104),(R u104 (R Z2059 u72 72) 104)⟩,⟨(R Z3183 u54 54),(R (R Z7385 u54 54) u118 118),(R Z3183 u54 54),(R Z3183 u54 54)⟩⟩,⟨⟨(R Z613 u108 108),Z4526,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1385 91),Z5475,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2313 101),(R Z6900 u128 128),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3465,(R (R Z7613 u85 85) u108 108),Z3465,Z3465⟩⟩,⟨⟨Z718,Z4912,Z718,Z718⟩,⟨Z1534,Z5735,Z1534,Z1534⟩,⟨(R Z2461 u40 40),(R Z7030 u128 128),(R Z2461 u40 40),(R Z2461 u40 40)⟩,Z3716⟩⟩,⟨⟨⟨Z176,Z4150,Z176,Z176⟩,⟨Z909,Z5151,Z909,Z909⟩,⟨(R u34 Z1833 34),(R (R Z6284 u54 54) u118 118),(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u121 Z2973 121),(R Z7273 u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z491,Z4346,Z491,Z491⟩,⟨(R Z1169 u24 24),Z5377,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R Z2164 u98 98) u108 108),Z6764,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z3267,(R Z7437 u108 108),Z3267,Z3267⟩⟩,⟨⟨Z665,Z4572,Z665,Z665⟩,⟨(R u27 Z1402 27),Z5501,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2355,Z6926,Z2355,Z2355⟩,⟨Z3542,(R (R (R Z7731 u54 54) u118 118) u128 128),Z3542,Z3542⟩⟩,⟨⟨Z753,Z5018,Z753,Z753⟩,⟨Z1550,Z5780,Z1550,Z1550⟩,⟨(R u34 Z2551 34),Z7053,(R u34 Z2551 34),(R u34 Z2551 34)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3862,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u8 Z779 8),Z5064,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u91 Z1598 91),Z5850,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2656,(R Z7124 u116 116),Z2656,Z2656⟩⟩,⟨⟨(R u8 Z262 8),Z4200,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u91 Z970 91),Z5182,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1899 101),(R (R Z6524 u54 54) u118 118),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z3073,(R Z7307 u85 85),Z3073,Z3073⟩⟩,⟨⟨(R u91 Z544 91),Z4424,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5415,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2227,(R (R (R Z6815 u54 54) u85 85) u118 118),Z2227,Z2227⟩,⟨Z3359,(R (R Z7484 u116 116) u119 119),Z3359,Z3359⟩⟩,⟨⟨Z686,Z4638,Z686,Z686⟩,⟨Z1496,Z5587,Z1496,Z1496⟩,⟨Z2403,(R (R Z6956 u54 54) u118 118),Z2403,Z2403⟩,⟨Z3614,(R (R Z7823 u108 108) u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z4064,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z806,Z5087,Z806,Z806⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6020 u54 54) u118 118),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u57 Z2929 57),(R Z7166 u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z350 u72 72),Z4256,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u88 Z1016 88),Z5253,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u37 Z1974 37),(R (R Z6700 u116 116) u128 128),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z3138 121),(R Z7363 u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z587,Z4488,Z587,Z587⟩,⟨Z1357,Z5461,Z1357,Z1357⟩,⟨Z2245,(R (R Z6875 u54 54) u118 118),Z2245,Z2245⟩,⟨Z3432,(R (R Z7554 u54 54) u118 118),Z3432,Z3432⟩⟩,⟨⟨Z706,Z4684,Z706,Z706⟩,⟨Z1516,Z5687,Z1516,Z1516⟩,⟨Z2435,(R Z7008 u128 128),Z2435,Z2435⟩,⟨Z3647,(R (R (R Z7847 u54 54) u118 118) u128 128),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4124,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u65 Z866 65),Z5128,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1812,(R Z6156 u116 116),Z1812,Z1812⟩,⟨(R u121 Z2945 121),(R Z7198 u116 116),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z471,Z4312,Z471,Z471⟩,⟨Z1095,Z5350,Z1095,Z1095⟩,⟨(R u121 Z2096 121),Z6737,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R (R Z3206 u118 118) u128 128),(R (R (R Z7392 u54 54) u116 116) u118 118),(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩,⟨⟨(R Z617 u108 108),Z4536,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1390 91),Z5481,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2322 101),Z6906,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3508,(R (R (R Z7624 u54 54) u85 85) u118 118),Z3508,Z3508⟩⟩,⟨⟨Z722,Z4946,Z722,Z722⟩,⟨Z1538,Z5741,Z1538,Z1538⟩,⟨(R u104 Z2476 104),(R (R (R Z7034 u54 54) u118 118) u119 119),(R u104 Z2476 104),(R u104 Z2476 104)⟩,Z3724⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4158,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z920,Z5156,Z920,Z920⟩,⟨(R (R (R Z1868 u98 98) u108 108) u116 116),(R Z6336 u116 116),(R (R (R Z1868 u98 98) u108 108) u116 116),(R (R (R Z1868 u98 98) u108 108) u116 116)⟩,⟨(R u121 Z2977 121),(R Z7279 u116 116),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z499,Z4364,Z499,Z499⟩,⟨(R (R Z1200 u85 85) u119 119),Z5383,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R Z2168 u98 98),Z6773,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z3274,(R Z7454 u108 108),Z3274,Z3274⟩⟩,⟨⟨Z670,Z4584,Z670,Z670⟩,⟨(R u91 Z1422 91),Z5508,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2368,(R Z6931 u128 128),Z2368,Z2368⟩,⟨Z3568,(R (R Z7781 u108 108) u128 128),Z3568,Z3568⟩⟩,⟨⟨Z758,Z5023,Z758,Z758⟩,⟨(R u27 Z1559 27),Z5793,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R (R Z2590 u98 98) u116 116) u118 118),(R Z7064 u116 116),(R (R (R Z2590 u98 98) u116 116) u118 118),(R (R (R Z2590 u98 98) u116 116) u118 118)⟩,Z3799⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26522 ok26522)
