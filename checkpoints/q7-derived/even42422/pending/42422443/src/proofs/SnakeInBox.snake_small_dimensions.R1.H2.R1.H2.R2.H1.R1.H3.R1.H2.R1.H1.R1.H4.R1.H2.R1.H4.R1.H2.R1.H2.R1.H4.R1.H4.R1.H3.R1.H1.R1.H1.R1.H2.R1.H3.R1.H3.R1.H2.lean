import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s38937 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140203773386943) (lf 130855843250256) (lf 57349)) (node (lf 88253503491431971867082756) (lf 878296495940796446) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1581121) (lf 7084324429206577840156) (lf 1581121) (lf 1581121)) (node (lf 105785658228184424664121374) (lf 140746616209416) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 40134926082057) (lf 3424537) (lf 122060555403356) (lf 40134926082057)) (node (lf 103915728511141) (lf 1008900883859898412) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912455614661) (lf 9150485867354883948574) (lf 114912455614661) (lf 114912455614661)) (node (lf 9003074083391570215076) (lf 140746884644876) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1220629) (lf 3244369) (lf 1220629) (lf 1220629)) (node (lf 11363716799950966136852) (lf 1035930178205564986) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1513262256791076936) (lf 9371783753541599313964) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16040943791) (lf 8781496933888400261134) (lf 16040943791) (lf 16040943791))) (node (node (lf 120409073901723) (lf 136352529055755) (lf 120409073901723) (lf 120409073901723)) (node (lf 33539064504365) (lf 1117010368419266646) (lf 33539064504365) (lf 33539064504365)) (node (lf 16711868569) (lf 9298167925027583557696) (lf 16711868569) (lf 16711868569)) (node (lf 8523849851) (lf 108861986488346) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1204359) (lf 70926620958785) (lf 120957285662756) (lf 1204359)) (node (lf 125906229502117) (lf 1026927928028200990) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231151800) (lf 7084387479601361141788) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9371954918371161129118) (lf 8117360100739585015816) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 7379454317793297612932) (lf 3440943) (lf 8191345257408394657840) (lf 7379454317793297612932)) (node (lf 61026184060967) (lf 900815592314437678) (lf 61026184060967) (lf 61026184060967)) (node (lf 1695949) (lf 9297933724652820332584) (lf 1695949) (lf 1695949)) (node (lf 6913040457) (lf 130851279847436) (lf 6913040457) (lf 6913040457))) (node (node (lf 99516071190661) (lf 3162463) (lf 99516071190661) (lf 99516071190661)) (node (lf 466967) (lf 1026927930309902400) (lf 466967) (lf 466967)) (node (lf 14698602707) (lf 9371900847131911159852) (lf 14698602707) (lf 14698602707)) (node (lf 15906513073) (lf 90169885884436) (lf 15906513073) (lf 15906513073))) (node (node (lf 51131384569869) (lf 963853892469833752) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115557187765) (lf 1035953271707844708) (lf 106115557187765) (lf 106115557187765)) (node (lf 1117015867118911640) (lf 9298185943824139583560) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 2072701) (lf 1343524) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2483134469) (lf 17248821441) (lf 8191291207615796346916) (lf 2483134469)) (node (lf 15503515811) (lf 864783496760524840) (lf 15503515811) (lf 15503515811)) (node (lf 11953940565910645915652) (lf 9371846795140289593372) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15101305041) (lf 9445732839631948070920) (lf 15101305041) (lf 15101305041))) (node (node (lf 13758734477) (lf 3522871) (lf 8707854103567829532742) (lf 13758734477)) (node (lf 1071961176664227982) (lf 878304193998700596) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832771277) (lf 8486403086197690269736) (lf 14832771277) (lf 14832771277)) (node (lf 16040960235) (lf 81373390077966) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268893319) (lf 3260783) (lf 10268893319) (lf 10268893319)) (node (lf 4362543129) (lf 1026930679290298440) (lf 4362543129) (lf 4362543129)) (node (lf 14832804037) (lf 9371846805035894243374) (lf 14832804037) (lf 14832804037)) (node (lf 2056403) (lf 7305649324896429572116) (lf 2056403) (lf 2056403))) (node (node (lf 990895282651873428) (lf 756690508633669660) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 103915996946589) (lf 1144050657881211000) (lf 103915996946589) (lf 103915996946589)) (node (lf 9224371956933029675162) (lf 9372081019704308629600) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067180253) (lf 1818718) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1006706695) (lf 3195149) (lf 114361826410556) (lf 1006706695)) (node (lf 828759099802173604) (lf 1134999474403246120) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 127008023044231) (lf 9150620974244193681436) (lf 127008023044231) (lf 127008023044231)) (node (lf 6778806341) (lf 6936669403027247153164) (lf 6778806341) (lf 6778806341))) (node (node (lf 14026907785) (lf 3227973) (lf 14026907785) (lf 14026907785)) (node (lf 12953460911) (lf 1135006071473012788) (lf 12953460911) (lf 12953460911)) (node (lf 5302181903) (lf 9298194933431208296488) (lf 5302181903) (lf 5302181903)) (node (lf 15906676941) (lf 140747018862606) (lf 15906676941) (lf 15906676941))) (node (node (lf 1261038683667202056) (lf 3539321) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1531963) (lf 1026937276360065108) (lf 1531963) (lf 1531963)) (node (lf 14967038163) (lf 9150449853951027707962) (lf 14967038163) (lf 14967038163)) (node (lf 16712114389) (lf 9445615752638705991700) (lf 16712114389) (lf 16712114389))) (node (node (lf 999886538786652302) (lf 963877533110681628) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228341791) (lf 6346436651858344083484) (lf 4228341791) (lf 4228341791)) (node (lf 139103322218653) (lf 7305577260705321746440) (lf 139103322218653) (lf 139103322218653)) (node (lf 9335178535360133824700) (lf 130854501072956) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 548869) (lf 1153061708313116862) (lf 130856648556636) (lf 548869)) (node (lf 95119098552483) (lf 878304192522305566) (lf 95119098552483) (lf 95119098552483)) (node (lf 11806208975238779568176) (lf 8412490002516081475612) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 140202833862871) (lf 7231862342004387381256) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 9740205152083657170950) (lf 3195163) (lf 140752387571806) (lf 9740205152083657170950)) (node (lf 130304812916909) (lf 1035935128222482476) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912455614601) (lf 9298167906335885885470) (lf 114912455614601) (lf 114912455614601)) (node (lf 6913024039) (lf 7305649320498383061004) (lf 6913024039) (lf 6913024039))) (node (node (lf 46732801155093) (lf 3391829) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973625493) (lf 1135014320964337722) (lf 101716973625493) (lf 101716973625493)) (node (lf 184724396580936) (lf 9371810775139363586092) (lf 184724396580936) (lf 184724396580936)) (node (lf 17114718383) (lf 8191246159524894654478) (lf 17114718383) (lf 17114718383))) (node (node (lf 8043618171440365453450) (lf 756688309610414104) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860077) (lf 1144031966183538774) (lf 68723570860077) (lf 68723570860077)) (node (lf 16711852233) (lf 9372081002112122585152) (lf 16711852233) (lf 16711852233)) (node (lf 8523833403) (lf 90170288537626) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1335435) (lf 141304359002305) (lf 7231916400593078714404) (lf 1335435)) (node (lf 8412490009117514285188) (lf 1134993976845107230) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1597507) (lf 7379562406379015110684) (lf 1597507) (lf 1597507)) (node (lf 53332690051153) (lf 8117450172732132589576) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 1155211) (lf 3211569) (lf 8781541995173441486908) (lf 1155211)) (node (lf 11142112670088899641358) (lf 963865987097739310) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1679499) (lf 7379535391378320605224) (lf 1679499) (lf 1679499)) (node (lf 6912811049) (lf 8117450174931155845132) (lf 6912811049) (lf 6912811049))) (node (node (lf 6641530511650192507012) (lf 3375457) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1515687) (lf 1116999922857476160) (lf 1515687) (lf 1515687)) (node (lf 1744981) (lf 8412724198492798189612) (lf 1744981) (lf 1744981)) (node (lf 130857723101360) (lf 107762072190996) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 86322065875085) (lf 1026904287253135384) (lf 86322065875085) (lf 86322065875085)) (node (lf 103916399665325) (lf 1135032463510175844) (lf 103916399665325) (lf 103916399665325)) (node (lf 6376087579) (lf 9298276015816687157320) (lf 6376087579) (lf 6376087579)) (node (lf 70926889361469) (lf 108862657576996) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 8707863092075386617892) (lf 4630814725)) (node (lf 1384489) (lf 954855489308098600) (lf 1384489) (lf 1384489)) (node (lf 7822338331541218279556) (lf 8265105201110486532124) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1153045214564942032) (lf 8781289767206029213708) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 9961593105863866925062) (lf 3473723) (lf 9445723872015111913552) (lf 9961593105863866925062)) (node (lf 35737416622121) (lf 900827139937992756) (lf 35737416622121) (lf 35737416622121)) (node (lf 15906480325) (lf 8265096200508301541416) (lf 15906480325) (lf 15906480325)) (node (lf 16846282987) (lf 7674539167076483022862) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671546503) (lf 3482023) (lf 10671546503) (lf 10671546503)) (node (lf 8120639513) (lf 1117002671837872200) (lf 8120639513) (lf 8120639513)) (node (lf 14295802005) (lf 8265006135112823734324) (lf 14295802005) (lf 14295802005)) (node (lf 8389599349) (lf 96766955749396) (lf 8389599349) (lf 8389599349))) (node (node (lf 1302559) (lf 783712106397941788) (lf 1302559) (lf 1302559)) (node (lf 7084401006900703232156) (lf 7084252369413516525592) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 68725987057749) (lf 9372081021903331885156) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224719037) (lf 107763951239216) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 4764852231) (lf 3326221) (lf 130854501072956) (lf 4764852231)) (node (lf 828759099802157192) (lf 878297596391964716) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 8486466157489704943750) (lf 6346436652957855711262) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 59930162274341) (lf 9445426597056309575692) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 114358739894408) (lf 3162439) (lf 114358739894408) (lf 114358739894408)) (node (lf 11879686313) (lf 864793392365174842) (lf 11879686313) (lf 11879686313)) (node (lf 14027448519) (lf 9372080988917983051816) (lf 14027448519) (lf 14027448519)) (node (lf 15906480301) (lf 7231862345302922264590) (lf 15906480301) (lf 15906480301))) (node (node (lf 101715094446217) (lf 3391869) (lf 101715094446217) (lf 101715094446217)) (node (lf 138001528627387) (lf 1117009268907638868) (lf 138001528627387) (lf 138001528627387)) (node (lf 14430036119) (lf 8412616119798322495546) (lf 14430036119) (lf 14430036119)) (node (lf 16980549813) (lf 8781541973183208931348) (lf 16980549813) (lf 16980549813))) (node (node (lf 8191210140077751713934) (lf 1026927927893983260) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341855) (lf 7084306414808068325404) (lf 8523341855) (lf 8523341855)) (node (lf 9298167940976811344028) (lf 9445399573259522048008) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 14093889002893577404510) (lf 122058944790596) (lf 14093889002893577404510) (lf 14093889002893577404510))))) (node (node (node (node (lf 548883) (lf 70927023841377) (lf 140752387571806) (lf 548883)) (node (lf 125905692565667) (lf 900827138461597726) (lf 125905692565667) (lf 125905692565667)) (node (lf 11806492703664705568816) (lf 7379481341585722294300) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 140202699612375) (lf 107761266884616) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 110511187370119) (lf 3490079) (lf 8707746005082144538672) (lf 110511187370119)) (node (lf 130303739076749) (lf 1135014320024813612) (lf 130303739076749) (lf 130303739076749)) (node (lf 13490495625) (lf 6641602578033813061672) (lf 13490495625) (lf 13490495625)) (node (lf 127008828350631) (lf 96766418878476) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 83418980840616371656237060) (lf 3424599) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134702859460757) (lf 900827140743299136) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101206729) (lf 8486403088396713525292) (lf 15101206729) (lf 15101206729)) (node (lf 17248936173) (lf 8781650056275731136526) (lf 17248936173) (lf 17248936173))) (node (node (lf 33537051025429) (lf 878300893584719896) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723839311925) (lf 1035951072684589152) (lf 68723839311925) (lf 68723839311925)) (node (lf 15101141145) (lf 9371900862525073948744) (lf 15101141145) (lf 15101141145)) (node (lf 16980599003) (lf 130852219371546) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1597603) (lf 141304358772929) (lf 8191147092427720228900) (lf 1597603)) (node (lf 1368103) (lf 774711504212951080) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 9298023790048298139676) (lf 1630403) (lf 1630403)) (node (lf 1585337444088922204) (lf 8117459179931387346952) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 1206980094170578948) (lf 3391797) (lf 9445669822222513602628) (lf 1206980094170578948)) (node (lf 131403519221903) (lf 1026927929101942830) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695883) (lf 7379562412976084877352) (lf 1695883) (lf 1695883)) (node (lf 8120770601) (lf 8191291194421656813580) (lf 8120770601) (lf 8120770601))) (node (node (lf 7822230220957683957892) (lf 3391851) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1368215) (lf 1144021520621748288) (lf 1368215) (lf 1368215)) (node (lf 12544308434414017740820) (lf 9150611975841031946284) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1007733) (lf 122055723565076) (lf 1007733) (lf 1007733))) (node (node (lf 121506572230797) (lf 1116976279800709144) (lf 121506572230797) (lf 121506572230797)) (node (lf 139100906021037) (lf 1117019164512288870) (lf 139100906021037) (lf 139100906021037)) (node (lf 14832853203) (lf 8486511196778003169364) (lf 14832853203) (lf 14832853203)) (node (lf 114852675792889672658419772) (lf 130852890460196) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 13221568645) (lf 3547567) (lf 108863462883376) (lf 13221568645)) (node (lf 2751766537) (lf 1008898684836642856) (lf 2751766537) (lf 2751766537)) (node (lf 1630279) (lf 8412724189696705167388) (lf 1630279) (lf 1630279)) (node (lf 15504023779) (lf 6936642381429482881036) (lf 15504023779) (lf 15504023779))) (node (node (lf 7600842271574514024582) (lf 3375425) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1369129474381430828) (lf 1008905281906409524) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 15906480269) (lf 9150593959243499175976) (lf 15906480269) (lf 15906480269)) (node (lf 1639378441399517284) (lf 103363622961166) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1253401) (lf 3539315) (lf 1253401) (lf 1253401)) (node (lf 16711622837) (lf 1144024265844047944) (lf 16711622837) (lf 16711622837)) (node (lf 134705007206549) (lf 9371810779537410097204) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389566565) (lf 129752305074196) (lf 8389566565) (lf 8389566565))) (node (node (lf 10551960982613777367054) (lf 837755301926486044) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 9298010295745849426076) (lf 6346391615862070296604) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 12839492374438441861204) (lf 9445363544462503018504) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139104664527069) (lf 122057602613296) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13355786375) (lf 3260687) (lf 122058944790596) (lf 13355786375)) (node (lf 59926672416805) (lf 878304193461829676) (lf 59926672416805) (lf 59926672416805)) (node (lf 40136939708425) (lf 7822194193255813709854) (lf 40136939708425) (lf 40136939708425)) (node (lf 134706081079493) (lf 103363488743436) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 114361021595784) (lf 3342663) (lf 114361021595784) (lf 114361021595784)) (node (lf 12953460905) (lf 954865384912748602) (lf 12953460905) (lf 12953460905)) (node (lf 14966972615) (lf 9150395803058917769260) (lf 14966972615) (lf 14966972615)) (node (lf 1957999) (lf 9445471634152094990350) (lf 1957999) (lf 1957999))) (node (node (lf 828746454143238280) (lf 3359103) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1126004373065261210) (lf 1144030866671910996) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14430150857) (lf 9150593969139103825978) (lf 14430150857) (lf 14430150857)) (node (lf 9298276040562678857908) (lf 9445669795834234535956) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 15235063971) (lf 1116999920441557020) (lf 15235063971) (lf 15235063971)) (node (lf 17114341567) (lf 8264898035527627112476) (lf 17114341567) (lf 17114341567)) (node (lf 1826911) (lf 96766150443016) (lf 1826911) (lf 1826911)) (node (lf 141304358985967) (lf 120959567364166) (lf 141304358985967) (lf 141304358985967))))) (node (node (node (node (lf 1204357) (lf 70927023611969) (lf 96768029491236) (lf 1204357)) (node (lf 125905692598437) (lf 963877533244899358) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197728441) (lf 6862999529118679597084) (lf 141300197728441) (lf 141300197728441)) (node (lf 140202699514015) (lf 122054918258696) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 11342651529) (lf 3375401) (lf 8781541988576371720240) (lf 11342651529)) (node (lf 1062952877965025420) (lf 878300895061114926) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 876623) (lf 8264916056523206393896) (lf 876623) (lf 876623)) (node (lf 127008761233574) (lf 114358605185036) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 117108525670547) (lf 3195229) (lf 117108525670547) (lf 117108525670547)) (node (lf 1098981675520925844) (lf 963877535526600768) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 5839167571) (lf 7896161321232462676012) (lf 5839167571) (lf 5839167571)) (node (lf 17248936113) (lf 7231817312605183361044) (lf 17248936113) (lf 17248936113))) (node (node (lf 51131384569883) (lf 900803497686532120) (lf 51131384569883) (lf 51131384569883)) (node (lf 33538661785629) (lf 1135030264486920288) (lf 33538661785629) (lf 33538661785629)) (node (lf 1008923978503880856) (lf 9298167929425630068808) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 17114816699) (lf 8191201130125690634266) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1409359877) (lf 17249050817) (lf 8117450188125295378468) (lf 1409359877)) (node (lf 11342766243) (lf 810740301231980584) (lf 11342766243) (lf 11342766243)) (node (lf 55531042054213) (lf 8412616103305648078876) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025212113) (lf 8191291192222633558024) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 10537246853) (lf 3359031) (lf 8117504250012521594950) (lf 10537246853)) (node (lf 1071961176731410598) (lf 1116999921649516590) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1794187) (lf 9298023796645367906344) (lf 1794187) (lf 1794187)) (node (lf 1621361843262521384) (lf 9445723834631716569100) (lf 1621361843262521384) (lf 1621361843262521384))) (node (node (lf 5838675991) (lf 3244397) (lf 5838675991) (lf 5838675991)) (node (lf 3825639465) (lf 963880284506996808) (lf 3825639465) (lf 3825639465)) (node (lf 14295916693) (lf 9372080991117006307372) (lf 14295916693) (lf 14295916693)) (node (lf 2056437) (lf 90169885884436) (lf 2056437) (lf 2056437))) (node (node (lf 121508719730837) (lf 1143997877564981272) (lf 121508719730837) (lf 121508719730837)) (node (lf 139101174472885) (lf 1144040762276560998) (lf 139101174472885) (lf 139101174472885)) (node (lf 16846151899) (lf 9150612004428334268512) (lf 16846151899) (lf 16846151899)) (node (lf 114852675792886373586534460) (lf 1605700) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 11074183301) (lf 3227913) (lf 129754184122416) (lf 11074183301)) (node (lf 92919941079177) (lf 1035920282600914984) (lf 92919941079177) (lf 92919941079177)) (node (lf 98531217785703672605851654) (lf 8486529180390187106332) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007331) (lf 8117234002149041668108) (lf 15504007331) (lf 15504007331))) (node (node (lf 11879440521) (lf 3522881) (lf 11879440521) (lf 11879440521)) (node (lf 106114751783081) (lf 1035926879670681652) (lf 106114751783081) (lf 106114751783081)) (node (lf 7449747535) (lf 9150611973642008690728) (lf 7449747535) (lf 7449747535)) (node (lf 15906726117) (lf 120955809267726) (lf 15906726117) (lf 15906726117))) (node (node (lf 1261021641035644936) (lf 3424633) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12416524441) (lf 963886881576763476) (lf 12416524441) (lf 12416524441)) (node (lf 52232641372183) (lf 9298167918430513791028) (lf 52232641372183) (lf 52232641372183)) (node (lf 7852564533) (lf 7674638249566820237332) (lf 7852564533) (lf 7852564533))) (node (node (lf 122608365592731) (lf 900805696709787676) (lf 122608365592731) (lf 122608365592731)) (node (lf 4362592303) (lf 8264852999531353325596) (lf 4362592303) (lf 4362592303)) (node (lf 12839492374438441811996) (lf 81372987424776) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9445872513900345131228) (lf 108864268189756) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13355901063) (lf 3227925) (lf 120959567364166) (lf 13355901063)) (node (lf 33538124849165) (lf 900827139401121836) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436416069) (lf 9150359766565317345310) (lf 5436416069) (lf 5436416069)) (node (lf 1099008066820260036) (lf 120955675049996) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 10403094675) (lf 3293515) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 1008908580441292858) (lf 1482805) (lf 1482805)) (node (lf 14966972559) (lf 8264979109117012951084) (lf 14966972559) (lf 14966972559)) (node (lf 13503584176538449985582) (lf 129751902421006) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 85232590957988797898440714) (lf 3506559) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 35738222026805) (lf 1026938375871692886) (lf 35738222026805) (lf 35738222026805)) (node (lf 16711950551) (lf 9150485886046581620800) (lf 16711950551) (lf 16711950551)) (node (lf 16712114361) (lf 90170288537626) (lf 16712114361) (lf 16712114361))) (node (node (lf 29140078370853) (lf 1144021518205829148) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819226783) (lf 9297915703657241051164) (lf 12819226783) (lf 12819226783)) (node (lf 69825364451359) (lf 120955406614536) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304358887615) (lf 140750776959046) (lf 141304358887615) (lf 141304358887615)))))) (node (node (node (node (node (lf 90117) (lf 1153061709118554334) (lf 140751448047696) (lf 90117)) (node (lf 88255274414894044227608610) (lf 878297595452440606) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 35738356260913) (lf 7379472334386467536924) (lf 35738356260913) (lf 35738356260913)) (node (lf 105785658228184424395685918) (lf 90169080578056) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 9740061028098481635332) (lf 3490073) (lf 129757136912476) (lf 9740061028098481635332)) (node (lf 97318390243469) (lf 1026915282369413164) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490512069) (lf 9371846796239801221150) (lf 13490512069) (lf 13490512069)) (node (lf 1099008066820014244) (lf 90169349013516) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 46730922074131) (lf 3260753) (lf 46730922074131) (lf 46730922074131)) (node (lf 11363716797751741415444) (lf 1116994971498381370) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1513262256791076936) (lf 8265006130714777223212) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 17114718439) (lf 8117450176030667472910) (lf 17114718439) (lf 17114718439))) (node (node (lf 6862900449933387776138) (lf 702645114081869848) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 33539064504349) (lf 1135024763170685014) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101239497) (lf 9371954901322555981888) (lf 15101239497) (lf 15101239497)) (node (lf 8389615723) (lf 120956614574106) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1335431) (lf 14167680482238421270592) (lf 122056797306916) (lf 1335431)) (node (lf 125906229436549) (lf 1035914785042776094) (lf 125906229436549) (lf 125906229436549)) (node (lf 1153027620231151792) (lf 7379535384781250838556) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 9371954918370892693662) (lf 8707655911099364409352) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 106507) (lf 3457327) (lf 8707854091473201627184) (lf 106507)) (node (lf 61026184060943) (lf 900827139535339566) (lf 61026184060943) (lf 61026184060943)) (node (lf 1679555) (lf 9371720700947792756776) (lf 1679555) (lf 1679555)) (node (lf 6913040425) (lf 140746884644876) (lf 6913040425) (lf 6913040425))) (node (node (lf 117110136316053) (lf 3211615) (lf 117110136316053) (lf 117110136316053)) (node (lf 516119) (lf 1035933476740448320) (lf 516119) (lf 516119)) (node (lf 14430134419) (lf 8265105209906579554348) (lf 14430134419) (lf 14430134419)) (node (lf 17248690353) (lf 1212436) (lf 17248690353) (lf 17248690353))) (node (node (lf 10478164998020038606868) (lf 963877532842246168) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 106115557187757) (lf 1117018061242564708) (lf 106115557187757) (lf 106115557187757)) (node (lf 1794139) (lf 9371972920119112007752) (lf 1794139) (lf 1794139)) (node (lf 70926889607261) (lf 96768029491236) (lf 70926889607261) (lf 70926889607261)))) (node (node (node (lf 4630618117) (lf 9482770506747171569856) (lf 8781587017975575740452) (lf 4630618117)) (node (lf 15503581351) (lf 878307491728326696) (lf 15503581351) (lf 15503581351)) (node (lf 125907840344261) (lf 8412670146501176623132) (lf 125907840344261) (lf 125907840344261)) (node (lf 17248821469) (lf 78074720927756) (lf 17248821469) (lf 17248821469))) (node (node (lf 7527046286980775231620) (lf 3359035) (lf 8781650087062056714310) (lf 7527046286980775231620)) (node (lf 1450033) (lf 864790093830291508) (lf 1450033) (lf 1450033)) (node (lf 15906513101) (lf 9150485872852442087464) (lf 15906513101) (lf 15906513101)) (node (lf 15906726115) (lf 6051198666989325418510) (lf 15906726115) (lf 15906726115))) (node (node (lf 14429659287) (lf 3285391) (lf 14429659287) (lf 14429659287)) (node (lf 8120705081) (lf 1035937874786959432) (lf 8120705081) (lf 8120705081)) (node (lf 16443482325) (lf 7084387492795500675124) (lf 16443482325) (lf 16443482325)) (node (lf 1859795) (lf 8117306064141126238228) (lf 1859795) (lf 1859795))) (node (node (lf 990895282651873420) (lf 878294296783290396) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 139100905971885) (lf 1144052853146370172) (lf 139100905971885) (lf 139100905971885)) (node (lf 1810525) (lf 9150621013826612281444) (lf 1810525) (lf 1810525)) (node (lf 139105067180221) (lf 1933420) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1543577607) (lf 3244301) (lf 120958896275516) (lf 1543577607)) (node (lf 792726454291169416) (lf 1135014319756378152) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8486466157489772093634) (lf 9298275991627431346204) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315693637) (lf 7231817308207136849932) (lf 7315693637) (lf 7315693637))) (node (node (lf 14027202701) (lf 3260741) (lf 14027202701) (lf 14027202701)) (node (lf 1450159) (lf 1135014320561684532) (lf 1450159) (lf 1450159)) (node (lf 7449862223) (lf 9371981909726180720680) (lf 7449862223) (lf 7449862223)) (node (lf 15906676909) (lf 90169483231246) (lf 15906676909) (lf 15906676909))) (node (node (lf 84122774184073) (lf 3187075) (lf 84122774184073) (lf 84122774184073)) (node (lf 1414197357364871227) (lf 1035944471856726100) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 14430134471) (lf 9298023806540972556346) (lf 14430134471) (lf 14430134471)) (node (lf 16712114357) (lf 7674737328758622568468) (lf 16712114357) (lf 16712114357))) (node (node (lf 999903581552459926) (lf 1008892087766876188) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8523341883) (lf 6420223628153316507676) (lf 8523341883) (lf 8523341883)) (node (lf 139103053717661) (lf 7674512142180183867400) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445872510601273245884) (lf 108864805060676) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 155655) (lf 1148555359906676926) (lf 140752253354076) (lf 155655)) (node (lf 99517145063587) (lf 864777999202385950) (lf 99517145063587) (lf 99517145063587)) (node (lf 96718788228421268288241712) (lf 9150359765465805717532) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 123710025162911) (lf 8117306057544056471560) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 9740205152083657170948) (lf 3277083) (lf 130857722298476) (lf 9740205152083657170948)) (node (lf 130304007577741) (lf 1116987274916986924) (lf 130304007577741) (lf 130304007577741)) (node (lf 13490512009) (lf 9371954882630858309662) (lf 13490512009) (lf 13490512009)) (node (lf 7449927751) (lf 7674584201973245181964) (lf 7449927751) (lf 7449927751))) (node (node (lf 46732801187861) (lf 3490133) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025301) (lf 1144016569262653498) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027448521) (lf 7896107278036934131756) (lf 14027448521) (lf 14027448521)) (node (lf 140203773485287) (lf 8781541969884674048014) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 8043618172539877081226) (lf 878294296514854936) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723570860061) (lf 1026943869671735392) (lf 68723570860061) (lf 68723570860061)) (node (lf 14295834777) (lf 8265096218100487585864) (lf 14295834777) (lf 14295834777)) (node (lf 8255266875) (lf 6493992588950267789338) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 1597579) (lf 17249067257) (lf 7305703376888051138596) (lf 1597579)) (node (lf 8412526037914533249156) (lf 1135014319085289502) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 565315) (lf 8265006121918684200988) (lf 565315) (lf 565315)) (node (lf 70925010329693) (lf 8191237149027105013768) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 1171595) (lf 3244337) (lf 7674737355146901635140) (lf 1171595)) (node (lf 11142328850567662002214) (lf 1008901983371526190) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1695939) (lf 8264979106917989695528) (lf 1695939) (lf 1695939)) (node (lf 8121000009) (lf 9445615748240659480588) (lf 8121000009) (lf 8121000009))) (node (node (lf 7822122132367603810436) (lf 3490145) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515671) (lf 1135012668542779456) (lf 1515671) (lf 1515671)) (node (lf 51132995510293) (lf 8486511174787770613804) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153052362329948336) (lf 108861583835156) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 103914386186389) (lf 1026927927625547800) (lf 103914386186389) (lf 103914386186389)) (node (lf 103916399665309) (lf 1144039659006836836) (lf 103916399665309) (lf 103916399665309)) (node (lf 6107586587) (lf 9372062992111659581512) (lf 6107586587) (lf 6107586587)) (node (lf 68727329366109) (lf 120957285662756) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9445732855025110859812) (lf 9463472261)) (node (lf 2751782921) (lf 954870334661230632) (lf 2751782921) (lf 2751782921)) (node (lf 8412634141899923931268) (lf 8412679153700431380508) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6913040483) (lf 5682263784414951669772) (lf 6913040483) (lf 6913040483))) (node (node (lf 9961593105864873598986) (lf 3506491) (lf 8707863116264642429008) (lf 9961593105864873598986)) (node (lf 35737416605737) (lf 954862086377865268) (lf 35737416605737) (lf 35737416605737)) (node (lf 13758931085) (lf 9298113868637915480104) (lf 13758931085) (lf 13758931085)) (node (lf 1941613) (lf 90169483231246) (lf 1941613) (lf 1941613))) (node (node (lf 14429708439) (lf 3359091) (lf 14429708439) (lf 14429708439)) (node (lf 12953526453) (lf 1135017066589290568) (lf 12953526453) (lf 12953526453)) (node (lf 16443416725) (lf 8412580087702768582708) (lf 16443416725) (lf 16443416725)) (node (lf 8121131109) (lf 103364025614356) (lf 8121131109) (lf 8121131109))) (node (node (lf 52228882915343) (lf 878297595318222876) (lf 52228882915343) (lf 52228882915343)) (node (lf 9298023808194401697964) (lf 9150395792063801491480) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 53332555767837) (lf 9372081032898448162936) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224653533) (lf 108863462883376) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 9597689991) (lf 3162383) (lf 140750105870396) (lf 9597689991)) (node (lf 1417261) (lf 810742500255236140) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 7379454321087469649950) (lf 1646665) (lf 1646665)) (node (lf 130307497681093) (lf 90169349013516) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 936845489046913160) (lf 3211591) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 12953460909) (lf 878307492936286266) (lf 12953460909) (lf 12953460909)) (node (lf 14966989007) (lf 6862999537914772619308) (lf 14966989007) (lf 14966989007)) (node (lf 139104127590605) (lf 7674584203072756809742) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10268876937) (lf 3416479) (lf 10268876937) (lf 10268876937)) (node (lf 138001394393243) (lf 1135023663659057236) (lf 138001394393243) (lf 138001394393243)) (node (lf 118211661586583) (lf 9150485882748046737466) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443547861) (lf 8117504222524730900500) (lf 16443547861) (lf 16443547861))) (node (node (lf 1335331) (lf 1035913685531148316) (lf 1335331) (lf 1335331)) (node (lf 12953575611) (lf 7379454319987958022172) (lf 12953575611) (lf 12953575611)) (node (lf 9298167940976811278492) (lf 84671522357256) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 14093889002893577404478) (lf 129755526299716) (lf 14093889002893577404478) (lf 14093889002893577404478))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70927023841345) (lf 130857722298476) (lf 77978150488493595035746308)) (node (lf 125906229436579) (lf 954849991749959710) (lf 125906229436579) (lf 125906229436579)) (node (lf 11806492703664571351088) (lf 7822203199355556839452) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 122610245099679) (lf 108860778528776) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 10268778629) (lf 3195173) (lf 7674737344151785357360) (lf 10268778629)) (node (lf 130304812884109) (lf 1144008872681259052) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027399305) (lf 6862963506918730334248) (lf 14027399305) (lf 14027399305)) (node (lf 131407143297191) (lf 103363488743436) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 86321931657363) (lf 3490135) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702322458773) (lf 954868683447631936) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101206729) (lf 9150485875051465343020) (lf 15101206729) (lf 15101206729)) (node (lf 16040960209) (lf 84672327663636) (lf 16040960209) (lf 16040960209))) (node (node (lf 51129237069845) (lf 878304192119652376) (lf 51129237069845) (lf 51129237069845)) (node (lf 35738221912093) (lf 1117015862219309152) (lf 35738221912093) (lf 35738221912093)) (node (lf 16711950489) (lf 9371909869724328706120) (lf 16711950489) (lf 16711950489)) (node (lf 16980598971) (lf 7305703371390492999706) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 7158066364012550996100) (lf 17249050873) (lf 8707655926492527198244) (lf 7158066364012550996100)) (node (lf 3154452519) (lf 878296496611885096) (lf 3154452519) (lf 3154452519)) (node (lf 1728707) (lf 9371810766343270563868) (lf 1728707) (lf 1728707)) (node (lf 1585337444088922192) (lf 8191246156226359771144) (lf 1585337444088922192) (lf 1585337444088922192))) (node (node (lf 1206988890263601156) (lf 3424565) (lf 8707854102468317904964) (lf 1206988890263601156)) (node (lf 131403384938639) (lf 1035923581135798318) (lf 131403384938639) (lf 131403384938639)) (node (lf 1794243) (lf 8265006128515753967656) (lf 1794243) (lf 1794243)) (node (lf 1621361843396968488) (lf 9445669791436188024844) (lf 1621361843396968488) (lf 1621361843396968488))) (node (node (lf 7822230220957885309060) (lf 3539307) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 104465954029718) (lf 954873081494143048) (lf 104465954029718) (lf 104465954029718)) (node (lf 12544308438262509764628) (lf 9371972904725949218860) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 958547) (lf 129752305074196) (lf 958547) (lf 958547))) (node (node (lf 121508719730843) (lf 1116999920173121560) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100906021021) (lf 1135033559263707238) (lf 139100906021021) (lf 139100906021021)) (node (lf 16846135515) (lf 9298185950421209350228) (lf 16846135515) (lf 16846135515)) (node (lf 114852675792889672658288700) (lf 140748495257636) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 10000375941) (lf 3383707) (lf 114361021104176) (lf 10000375941)) (node (lf 3288670217) (lf 1008913530189774888) (lf 3288670217) (lf 3288670217)) (node (lf 56630687899719) (lf 9150593952646429409308) (lf 56630687899719) (lf 56630687899719)) (node (lf 15772459235) (lf 7231790286609372577804) (lf 15772459235) (lf 15772459235))) (node (node (lf 9597722761) (lf 3408193) (lf 9597722761) (lf 9597722761)) (node (lf 1369129474381430824) (lf 1008913530995081268) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 8707854109071898083468) (lf 9298167911833444024360) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1639370194860933164) (lf 107761669537806) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 13745439023113) (lf 3252619) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526441) (lf 1144024264971190339) (lf 12953526441) (lf 12953526441)) (node (lf 134704470204565) (lf 9371846808334429126708) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389566549) (lf 130851816718356) (lf 8389566549) (lf 8389566549))) (node (node (lf 87421577519247) (lf 878304192388087836) (lf 87421577519247) (lf 87421577519247)) (node (lf 9298023808193998979228) (lf 6420178592157042720796) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 12839366271999406669852) (lf 5460875831733246869512) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139104664527037) (lf 129754184122416) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 10134610055) (lf 3293455) (lf 129755526299716) (lf 10134610055)) (node (lf 33538393350157) (lf 864785695783780396) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436416071) (lf 7895981169550786134046) (lf 5436416071) (lf 5436416071)) (node (lf 134706081079461) (lf 107761535320076) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1204243) (lf 3162443) (lf 1204243) (lf 1204243)) (node (lf 12953460905) (lf 954870335869190202) (lf 12953460905) (lf 12953460905)) (node (lf 16040714439) (lf 9297969755648862617644) (lf 16040714439) (lf 16040714439)) (node (lf 69826438291503) (lf 107761669537806) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1269787) (lf 3383707) (lf 1269787) (lf 1269787)) (node (lf 137451571470490) (lf 1008923973604081750) (lf 137451571470490) (lf 137451571470490)) (node (lf 16711868629) (lf 9298167921729048674362) (lf 16711868629) (lf 16711868629)) (node (lf 2039929) (lf 8191345242015231868948) (lf 2039929) (lf 2039929))) (node (node (lf 15235080355) (lf 1134992877333479452) (lf 15235080355) (lf 15235080355)) (node (lf 12819325103) (lf 8412471988117571960860) (lf 12819325103) (lf 12819325103)) (node (lf 69825498701911) (lf 103363220307976) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304358985951) (lf 122059079008326) (lf 141304358985951) (lf 141304358985951))))) (node (node (node (node (lf 1335429) (lf 70926889590881) (lf 103365099356196) (lf 1335429)) (node (lf 125906229469349) (lf 1008893187278503966) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197728433) (lf 7084360458003596869660) (lf 141300197728433) (lf 141300197728433)) (node (lf 9371954918371161194702) (lf 129751499767816) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 13490135177) (lf 3457321) (lf 8117504237917893689392) (lf 13490135177)) (node (lf 1062952877763625100) (lf 837765197531136046) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 647179) (lf 8412490009113151242280) (lf 647179) (lf 647179)) (node (lf 130857387475110) (lf 120955675049996) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 117110136283283) (lf 3277149) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098979476296204436) (lf 1008911878976176192) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14430150867) (lf 8265096202707324796972) (lf 14430150867) (lf 14430150867)) (node (lf 16040730801) (lf 7305604288900155785236) (lf 16040730801) (lf 16040730801))) (node (node (lf 33537050976269) (lf 900827138058944536) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570810925) (lf 1144037459983581280) (lf 68723570810925) (lf 68723570810925)) (node (lf 1117015867253227672) (lf 9371954905720602493000) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16846250171) (lf 7674737332057157451802) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2483101701) (lf 141304224555201) (lf 7674737337554715590692) (lf 2483101701)) (node (lf 11745435815) (lf 878300894658461736) (lf 11745435815) (lf 11745435815)) (node (lf 11953940565910847266882) (lf 8486403079600620503068) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 141302345490653) (lf 9445669789237164769288) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 11610988677) (lf 3408183) (lf 8191291226307494019142) (lf 11610988677)) (node (lf 1071953480082833550) (lf 1135002772938129454) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1925259) (lf 9371810772940340330536) (lf 1925259) (lf 1925259)) (node (lf 1925227) (lf 8707863078881247084556) (lf 1925227) (lf 1925227))) (node (node (lf 5838725143) (lf 3260781) (lf 5838725143) (lf 5838725143)) (node (lf 3825639449) (lf 1008916277022687304) (lf 3825639449) (lf 3825639449)) (node (lf 121510330785989) (lf 9150422825756193669166) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007267) (lf 6493992585651732906004) (lf 2007267) (lf 2007267))) (node (node (lf 121508719730829) (lf 1144021517937393688) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557073053) (lf 1135043454868357240) (lf 106115557073053) (lf 106115557073053)) (node (lf 14967070875) (lf 9298185957018279116896) (lf 14967070875) (lf 14967070875)) (node (lf 141304224768237) (lf 1622086) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 13221666949) (lf 3293449) (lf 140749300564016) (lf 13221666949)) (node (lf 97318121808009) (lf 1035935127954047016) (lf 97318121808009) (lf 97318121808009)) (node (lf 127008023060679) (lf 9150611967044938924060) (lf 127008023060679) (lf 127008023060679)) (node (lf 15772442787) (lf 8781316788803793485836) (lf 15772442787) (lf 15772442787))) (node (node (lf 14026924169) (lf 3547567) (lf 14026924169) (lf 14026924169)) (node (lf 11879702697) (lf 1035935128759353396) (lf 11879702697) (lf 11879702697)) (node (lf 5436465167) (lf 9298185926231953539112) (lf 5436465167) (lf 5436465167)) (node (lf 16980484331) (lf 122055320911886) (lf 16980484331) (lf 16980484331))) (node (node (lf 1261038683667218452) (lf 3449251) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 16711622825) (lf 1008922874092453972) (lf 16711622825) (lf 16711622825)) (node (lf 1540282755446358038) (lf 9150611980239078457396) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 7852433461) (lf 7305757411287486660628) (lf 7852433461) (lf 7852433461))) (node (node (lf 122606218043535) (lf 900827138327379996) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592287) (lf 8412426952121298173980) (lf 4362592287) (lf 4362592287)) (node (lf 139103053766813) (lf 6051198663690790535176) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513900345131196) (lf 120958896275516) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13356032135) (lf 3277077) (lf 130855172161606) (lf 13356032135)) (node (lf 59927477723173) (lf 954857688331354156) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535120437257) (lf 9371720695450234617886) (lf 44535120437257) (lf 44535120437257)) (node (lf 1099008066820260004) (lf 122055186694156) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 14161191059) (lf 3342667) (lf 14161191059) (lf 14161191059)) (node (lf 33538930286613) (lf 1008913531397734458) (lf 33538930286613) (lf 33538930286613)) (node (lf 16040714383) (lf 8412553061706957799468) (lf 16040714383) (lf 16040714383)) (node (lf 13503584176538181550126) (lf 140747018862606) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 102815008792731) (lf 3539327) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738222026797) (lf 1035945571368353878) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101255833) (lf 9371846814931498893376) (lf 15101255833) (lf 15101255833)) (node (lf 17249018041) (lf 1261594) (lf 17249018041) (lf 17249018041))) (node (node (lf 55528357437477) (lf 756691608145297438) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325167) (lf 9371702679952213475356) (lf 17114325167) (lf 17114325167)) (node (lf 69825364418591) (lf 122054918258696) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358756543) (lf 120960238452816) (lf 141304358756543) (lf 141304358756543)))))) (node (node (node (node (node (lf 155653) (lf 1153061709118554302) (lf 122060555403356) (lf 155653)) (node (lf 88255274378863047984037892) (lf 810734803673841694) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738222010417) (lf 7822194192156302082076) (lf 35738222010417) (lf 35738222010417)) (node (lf 140202833862875) (lf 6493992579054663139336) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 9740205143286557491204) (lf 3522841) (lf 130856648556636) (lf 9740205143286557491204)) (node (lf 130304007577765) (lf 1026927928967725100) (lf 130304007577765) (lf 130304007577765)) (node (lf 110514274869385) (lf 9150539910550412492830) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892455) (lf 6936714439023520940044) (lf 1892455) (lf 1892455))) (node (node (lf 29139004497941) (lf 3293521) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916265447589) (lf 1116999922454822970) (lf 103916265447589) (lf 103916265447589)) (node (lf 184723389923400) (lf 9150449846254446313516) (lf 184723389923400) (lf 184723389923400)) (node (lf 16040911023) (lf 8707745986390446866446) (lf 16040911023) (lf 16040911023))) (node (node (lf 8043492070650799079562) (lf 878287699444989976) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 68723570860085) (lf 1135024766928781398) (lf 68723570860085) (lf 68723570860085)) (node (lf 16711950549) (lf 9298276011418640646208) (lf 16711950549) (lf 16711950549)) (node (lf 8389615707) (lf 122056126218266) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1597575) (lf 141304359002361) (lf 129753378816036) (lf 1597575)) (node (lf 6641602578041397330052) (lf 1116979578335592478) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1153027620231119024) (lf 9150422815860589019164) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 9371950412022486253726) (lf 7305793433487435923464) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 122891) (lf 3506479) (lf 7305793462074738245692) (lf 122891)) (node (lf 61026049777679) (lf 954858787842981934) (lf 61026049777679) (lf 61026049777679)) (node (lf 1794253) (lf 7084360464600666636328) (lf 1794253) (lf 1794253)) (node (lf 8121016393) (lf 8117360102938608271372) (lf 8121016393) (lf 8121016393))) (node (node (lf 117110136348821) (lf 3277151) (lf 117110136348821) (lf 117110136348821)) (node (lf 1396149973103722518) (lf 1035935129564659776) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 14698569875) (lf 9150548925446248644652) (lf 14698569875) (lf 14698569875)) (node (lf 140753462198480) (lf 96766955749396) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 10478164998020038606860) (lf 1008889888743620632) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 106115557187741) (lf 1117018065000661092) (lf 106115557187741) (lf 106115557187741)) (node (lf 6376104027) (lf 9150620998433449492552) (lf 6376104027) (lf 6376104027)) (node (lf 70926889492573) (lf 103365099356196) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 2483200005) (lf 3195139) (lf 8191345250811324891172) (lf 2483200005)) (node (lf 15503515783) (lf 900812293779554344) (lf 15503515783) (lf 15503515783)) (node (lf 125908377215173) (lf 9150539909450900865052) (lf 125908377215173) (lf 125908377215173)) (node (lf 141302345474257) (lf 78074720927756) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 1171471) (lf 3391803) (lf 8707854109065387671632) (lf 1171471)) (node (lf 26941189365801) (lf 878307492533633076) (lf 26941189365801) (lf 26941189365801)) (node (lf 14027432077) (lf 9298059825442386935848) (lf 14027432077) (lf 14027432077)) (node (lf 16846266603) (lf 7305577264003856629774) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671546515) (lf 3309935) (lf 10671546515) (lf 10671546515)) (node (lf 3825541145) (lf 1035937878545055816) (lf 3825541145) (lf 3825541145)) (node (lf 14832803989) (lf 8264979113515059462196) (lf 14832803989) (lf 14832803989)) (node (lf 137455329886418) (lf 8191093040436098662420) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 8117414155484147122316) (lf 774704907143184412) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139100905971869) (lf 1144052856904466556) (lf 139100905971869) (lf 139100905971869)) (node (lf 68725987057755) (lf 9298276031209849946212) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067049149) (lf 1949806) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 2617319431) (lf 3260685) (lf 122058407919676) (lf 2617319431)) (node (lf 828755251310133384) (lf 1144006673658003496) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7896134315035445444742) (lf 9372062967922403770396) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315693605) (lf 7674539165976971395084) (lf 7315693605) (lf 7315693605))) (node (node (lf 14027202697) (lf 3293509) (lf 14027202697) (lf 14027202697)) (node (lf 106114751766697) (lf 1144013270727770164) (lf 106114751766697) (lf 106114751766697)) (node (lf 6375989263) (lf 9298275998224501112872) (lf 6375989263) (lf 6375989263)) (node (lf 16980484301) (lf 6493992582353198022670) (lf 16980484301) (lf 16980484301))) (node (node (lf 10268893333) (lf 3219847) (lf 10268893333) (lf 10268893333)) (node (lf 11585104751533025091610) (lf 1035944475614822484) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14967038151) (lf 9371810782835944980538) (lf 14967038151) (lf 14967038151)) (node (lf 16980549861) (lf 8117459186528457113620) (lf 16980549861) (lf 16980549861))) (node (node (lf 999903581552459918) (lf 1008913529384468508) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228243487) (lf 6641584557038233780252) (lf 4228243487) (lf 4228243487)) (node (lf 9298167940976811344076) (lf 8117233999950018412552) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2089087) (lf 114362363281476) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 286727) (lf 2105473) (lf 129757271130206) (lf 286727)) (node (lf 125905424130211) (lf 878307491057238046) (lf 125905424130211) (lf 125905424130211)) (node (lf 11806492703664705601592) (lf 9297933718055750565916) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 140202833862863) (lf 96766150443016) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 10268778631) (lf 3490077) (lf 140753461313646) (lf 10268778631)) (node (lf 103915460010125) (lf 1116999921515298860) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027399365) (lf 9150611968144450551838) (lf 14027399365) (lf 14027399365)) (node (lf 6912794663) (lf 8117306059743079727116) (lf 6912794663) (lf 6912794663))) (node (node (lf 83418980732527781374738436) (lf 3359063) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103915996881045) (lf 1144021520219095098) (lf 103915996881045) (lf 103915996881045)) (node (lf 14027432137) (lf 8265042159511796252716) (lf 14027432137) (lf 14027432137)) (node (lf 131407411994799) (lf 8117504219226196017166) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1286173) (lf 774702708119928856) (lf 1286173) (lf 1286173)) (node (lf 35738221977645) (lf 1026943873429831776) (lf 35738221977645) (lf 35738221977645)) (node (lf 16711852185) (lf 8412670170690432434248) (lf 16711852185) (lf 16711852185)) (node (lf 17114833147) (lf 6936714446720102334490) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1335443) (lf 17249067233) (lf 7674638258362913259556) (lf 1335443)) (node (lf 8412526040113556504708) (lf 1144001176099864606) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 581699) (lf 8412580074508629049372) (lf 581699) (lf 581699)) (node (lf 70925010329681) (lf 9445615746041636225032) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 1269899) (lf 3309873) (lf 8781541999571487998020) (lf 1269899)) (node (lf 91277957943850287122137102) (lf 1008913530592428078) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1794255) (lf 8412553059507934543912) (lf 1794255) (lf 1794255)) (node (lf 8120999977) (lf 7674737324360576057356) (lf 8120999977) (lf 8120999977))) (node (node (lf 7822230220957885309074) (lf 3514795) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564839) (lf 1135014321366990912) (lf 1564839) (lf 1564839)) (node (lf 12544308438262509879364) (lf 9298167914032467279916) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140753461969072) (lf 114359142055956) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 121506572230805) (lf 1035911486507892760) (lf 121506572230805) (lf 121506572230805)) (node (lf 139100906021045) (lf 1144039662764933220) (lf 139100906021045) (lf 139100906021045)) (node (lf 8255135771) (lf 9372081006510169096264) (lf 8255135771) (lf 8255135771)) (node (lf 68726792364093) (lf 122056797306916) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 103365904662576) (lf 10000343173)) (node (lf 26940786647049) (lf 963862688562855976) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412670170696942895236) (lf 9150548916650155622428) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7181475939) (lf 81373255860236) (lf 7181475939) (lf 7181475939))) (node (node (lf 10671480967) (lf 3522875) (lf 8781650092559614853200) (lf 10671480967)) (node (lf 11215908654132681343016) (lf 954870335466537012) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 15906611405) (lf 8412724196293774934056) (lf 15906611405) (lf 15906611405)) (node (lf 68726792478821) (lf 1163278) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 14429642887) (lf 3391859) (lf 14429642887) (lf 14429642887)) (node (lf 12416622761) (lf 1135017070347386952) (lf 12416622761) (lf 12416622761)) (node (lf 134705007206597) (lf 9150449850652492824628) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121131093) (lf 108861583835156) (lf 8121131093) (lf 8121131093))) (node (node (lf 52231030431771) (lf 810733704162213916) (lf 52231030431771) (lf 52231030431771)) (node (lf 9298023808194401697948) (lf 9371846792941266337816) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 68725987057693) (lf 6493884492663606050824) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224653501) (lf 114361021104176) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 10134560903) (lf 3211535) (lf 114362363281476) (lf 10134560903)) (node (lf 33538393350181) (lf 878300894926897196) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535120453701) (lf 8412471989217083588638) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307497681061) (lf 1146892) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 114361021612172) (lf 3227975) (lf 114361021612172) (lf 114361021612172)) (node (lf 12953460909) (lf 900822189384204346) (lf 12953460909) (lf 12953460909)) (node (lf 16040730831) (lf 7084360466799689891884) (lf 16040730831) (lf 16040730831)) (node (lf 139104127590573) (lf 8191093037137563779086) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12416393365) (lf 3441021) (lf 12416393365) (lf 12416393365)) (node (lf 104466222637210) (lf 1135023667417153620) (lf 104466222637210) (lf 104466222637210)) (node (lf 999917328870719638) (lf 9371846811632964010042) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16443547829) (lf 8707800032884510294036) (lf 16443547829) (lf 16443547829))) (node (node (lf 2617548835) (lf 1035935127148740636) (lf 2617548835) (lf 2617548835)) (node (lf 12953575599) (lf 7822176177757792567324) (lf 12953575599) (lf 12953575599)) (node (lf 9298154428528259072156) (lf 90169080578056) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 14093889002893577273406) (lf 130855037943876) (lf 14093889002893577273406) (lf 14093889002893577273406))))) (node (node (node (node (lf 1106053) (lf 70927023808609) (lf 140753327095916) (lf 1106053)) (node (lf 99517413531813) (lf 954870333990141982) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115691421873) (lf 9150368772665060474908) (lf 106115691421873) (lf 106115691421873)) (node (lf 140202699612319) (lf 114358336749576) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 92919001325701) (lf 3227941) (lf 8117459201921619902512) (lf 92919001325701)) (node (lf 846773498580074636) (lf 1144021519279570988) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 936859236700815496) (lf 7379472340983537303592) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130857387704518) (lf 107761535320076) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 99516071190675) (lf 3539287) (lf 99516071190675) (lf 99516071190675)) (node (lf 846777897163456660) (lf 954870336271843392) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1712329) (lf 9298059827641410191404) (lf 1712329) (lf 1712329)) (node (lf 16040960177) (lf 6051225691885624573972) (lf 16040960177) (lf 16040960177))) (node (node (lf 33537051025421) (lf 864774700667502616) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311917) (lf 1117015865977405536) (lf 68723839311917) (lf 68723839311917)) (node (lf 16711753881) (lf 8412724213885960978504) (lf 16711753881) (lf 16711753881)) (node (lf 17114816747) (lf 7674638252865355120666) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1089541) (lf 141304224751809) (lf 7305757420083579682852) (lf 1089541)) (node (lf 6912548903) (lf 783718703467708456) (lf 6912548903) (lf 6912548903)) (node (lf 1859779) (lf 7822320292945868685340) (lf 1859779) (lf 1859779)) (node (lf 1585337444088905808) (lf 8781541966586139164680) (lf 1585337444088905808) (lf 1585337444088905808))) (node (node (lf 1206988891270258698) (lf 3506485) (lf 9445723865418042146884) (lf 1206988891270258698)) (node (lf 131404458745999) (lf 1035935128356700206) (lf 131404458745999) (lf 131404458745999)) (node (lf 1925315) (lf 8412580081105698816040) (lf 1925315) (lf 1925315)) (node (lf 1621351947657871400) (lf 8191345237617185357836) (lf 1621351947657871400) (lf 1621351947657871400))) (node (node (lf 1237015) (lf 3178861) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 954873085252239432) (lf 1515577) (lf 1515577)) (node (lf 14832804051) (lf 9298276000423524368428) (lf 14832804051) (lf 14832804051)) (node (lf 1007699) (lf 130851816718356) (lf 1007699) (lf 1007699))) (node (node (lf 103914386137229) (lf 1134990678310223896) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557138605) (lf 1135033563021803622) (lf 106115557138605) (lf 106115557138605)) (node (lf 14832853147) (lf 9298276022413756923988) (lf 14832853147) (lf 14832853147)) (node (lf 114852675792889672121417788) (lf 1441840) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11074117765) (lf 3178761) (lf 120958090969136) (lf 11074117765)) (node (lf 3825541129) (lf 1026913083346157608) (lf 3825541129) (lf 3825541129)) (node (lf 98531217821735768226848834) (lf 9298167905236374257692) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15369789603) (lf 7305577262904345001996) (lf 15369789603) (lf 15369789603))) (node (node (lf 11879440525) (lf 3440961) (lf 11879440525) (lf 11879440525)) (node (lf 1369129474381414440) (lf 1026919680415924276) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 5436465223) (lf 9371954888128416448552) (lf 5436465223) (lf 5436465223)) (node (lf 1639378441399517228) (lf 108861181181966) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 31337759285257) (lf 3375481) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953526425) (lf 1144024269602144328) (lf 12953526425) (lf 12953526425)) (node (lf 9003002017000365523092) (lf 8486511179185817124916) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389566517) (lf 140747421515796) (lf 8389566517) (lf 8389566517))) (node (node (lf 105014032031887) (lf 864776899690758172) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564735) (lf 7379409283991684235292) (lf 1564735) (lf 1564735)) (node (lf 12839492374438441861148) (lf 78074452492296) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139104664395965) (lf 130853695766576) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 11208351879) (lf 3326223) (lf 130855037943876) (lf 11208351879)) (node (lf 59927477755949) (lf 878307491996762156) (lf 59927477755949) (lf 59927477755949)) (node (lf 44535120453641) (lf 8264916051025648255006) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307497435301) (lf 108861046964236) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1812111379) (lf 3195211) (lf 1812111379) (lf 1812111379)) (node (lf 1450153) (lf 963872584167505978) (lf 1450153) (lf 1450153)) (node (lf 13893165199) (lf 7084387488397454164012) (lf 13893165199) (lf 13893165199)) (node (lf 13503584176538450182222) (lf 114358739402766) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 32437673631771) (lf 3408255) (lf 32437673631771) (lf 32437673631771)) (node (lf 137451705688218) (lf 1008923977362178134) (lf 137451705688218) (lf 137451705688218)) (node (lf 14430150809) (lf 9150611983537613340730) (lf 14430150809) (lf 14430150809)) (node (lf 1693423836756607032) (lf 8707854076080038838292) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 124255955353763) (lf 1135014318951071772) (lf 124255955353763) (lf 124255955353763)) (node (lf 12819325087) (lf 8486258964412544385052) (lf 12819325087) (lf 12819325087)) (node (lf 53332690001951) (lf 107761266884616) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304358985919) (lf 129755660517446) (lf 141304358985919) (lf 141304358985919))))) (node (node (node (node (lf 1597573) (lf 70926889590849) (lf 107763145932836) (lf 1597573)) (node (lf 125905424130181) (lf 1008913529518686238) (lf 125905424130181) (lf 125905424130181)) (node (lf 869299194305118384) (lf 9150395794262824747036) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8265145767599913156766) (lf 7231916385199915925512) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 13490266249) (lf 3359023) (lf 8191291214212866113584) (lf 13490266249)) (node (lf 8707709976289488437388) (lf 878304193596047406) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 876635) (lf 8486276985408123666472) (lf 876635) (lf 876635)) (node (lf 1071983720075411622) (lf 122055186694156) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 99516339658901) (lf 3293533) (lf 99516339658901) (lf 99516339658901)) (node (lf 1098981675319459988) (lf 1008913531800387648) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14698586323) (lf 9150539918246993887276) (lf 14698586323) (lf 14698586323)) (node (lf 17248919761) (lf 8117261028144852451348) (lf 17248919761) (lf 17248919761))) (node (node (lf 51129237020685) (lf 954846693215076376) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570810909) (lf 1144037463741677664) (lf 68723570810909) (lf 68723570810909)) (node (lf 1117010369560772760) (lf 8486529204579442917448) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 16846119099) (lf 8117504225823265783834) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 4630585349) (lf 17249018081) (lf 8191246171619522560036) (lf 4630585349)) (node (lf 11342766215) (lf 837761898996252712) (lf 11342766215) (lf 11342766215)) (node (lf 11953868501719538221060) (lf 9150485866255372320796) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15101321425) (lf 8191345235418162102280) (lf 15101321425) (lf 15101321425))) (node (node (lf 11611119757) (lf 3424567) (lf 8707800060372300988486) (lf 11611119757)) (node (lf 1071961176731410574) (lf 1135014320159031342) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8634058124478226382986) (lf 8265042157312772997160) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 7449976939) (lf 8781650055176219508748) (lf 7449976939) (lf 7449976939))) (node (node (lf 10268893331) (lf 3309933) (lf 10268893331) (lf 10268893331)) (node (lf 8120639541) (lf 1008916280780783688) (lf 8120639541) (lf 8120639541)) (node (lf 121510330785941) (lf 8265042160611307880494) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007251) (lf 6936714443421567451156) (lf 2007251) (lf 2007251))) (node (node (lf 846763051944411276) (lf 711654512359882780) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 139101174472877) (lf 1135043458626453624) (lf 139101174472877) (lf 139101174472877)) (node (lf 14698569883) (lf 9298276029010826690656) (lf 14698569883) (lf 14698569883)) (node (lf 141304224768221) (lf 1704016) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 13221798021) (lf 3326217) (lf 107764756545596) (lf 13221798021)) (node (lf 101716168319113) (lf 1116985075893731368) (lf 101716168319113) (lf 101716168319113)) (node (lf 127007083520135) (lf 9298185919634883772444) (lf 127007083520135) (lf 127007083520135)) (node (lf 8634112179769926238370) (lf 9445399575458545303564) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 14027202703) (lf 3178821) (lf 14027202703) (lf 14027202703)) (node (lf 11879702697) (lf 1116991672963498036) (lf 11879702697) (lf 11879702697)) (node (lf 6375989319) (lf 9371972902526925963304) (lf 6375989319) (lf 6375989319)) (node (lf 139104127639781) (lf 129751902421006) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10330428896601853558792) (lf 3473785) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16711622809) (lf 1008922877850550356) (lf 16711622809) (lf 16711622809)) (node (lf 1540278906820018198) (lf 9371972909123995729972) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 16980582645) (lf 8117414150532183326740) (lf 16980582645) (lf 16980582645))) (node (node (lf 122608365592719) (lf 954848892238331932) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523358271) (lf 9150296715071022415900) (lf 8523358271) (lf 8523358271)) (node (lf 139103322218709) (lf 81372987424776) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445872513900345000124) (lf 122058407919676) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 7305658333200028598407) (lf 3375385) (lf 120960238452816) (lf 7305658333200028598407)) (node (lf 59926403915789) (lf 954870334929666092) (lf 59926403915789) (lf 59926403915789)) (node (lf 4899512329) (lf 8264979101420431556638) (lf 4899512329) (lf 4899512329)) (node (lf 1062975421309026468) (lf 129751768203276) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 14161240211) (lf 3178833) (lf 14161240211) (lf 14161240211)) (node (lf 33538661720085) (lf 1026922978950807610) (lf 33538661720085) (lf 33538661720085)) (node (lf 8781650092566125265038) (lf 9150422824656682041388) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943847) (lf 7674638246268285353998) (lf 16040943847) (lf 16040943847))) (node (node (lf 120407194837147) (lf 3309953) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738222026781) (lf 1035945575126450262) (lf 35738222026781) (lf 35738222026781)) (node (lf 16711868617) (lf 8412724209487914467392) (lf 16711868617) (lf 16711868617)) (node (lf 140754200461496) (lf 103364428267546) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 55528894308389) (lf 878294296917508126) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325151) (lf 6641602571436743295004) (lf 17114325151) (lf 17114325151)) (node (lf 105785658228184424664186958) (lf 129751499767816) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 140204578824415) (lf 122059750096976) (lf 140204578824415) (lf 140204578824415)))))) (node (node (node (node (node (lf 286725) (lf 1153061709118423230) (lf 129757136912476) (lf 286725)) (node (lf 88255274414894044227608580) (lf 878300893987373086) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 70922862567473) (lf 8264916049926136627228) (lf 70922862567473) (lf 70922862567473)) (node (lf 123710025195679) (lf 6936714436824497684488) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 9740205152082650513412) (lf 3162395) (lf 140752253354076) (lf 9740205152082650513412)) (node (lf 103915728511117) (lf 1035922481624170540) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027399367) (lf 9150593953745941037086) (lf 14027399367) (lf 14027399367)) (node (lf 6913024071) (lf 7231862344203410636812) (lf 6913024071) (lf 6913024071))) (node (node (lf 46731190542357) (lf 3342673) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916265447573) (lf 1135009370007896122) (lf 103916265447573) (lf 103916265447573)) (node (lf 184724396580942) (lf 9298023798844391161900) (lf 184724396580942) (lf 184724396580942)) (node (lf 17114718415) (lf 8781532962685419290638) (lf 17114718415) (lf 17114718415))) (node (node (lf 8043618172539944263818) (lf 878288798956634136) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 33539064438813) (lf 1144031962425442390) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101239449) (lf 9372062987713613070400) (lf 15101239449) (lf 15101239449)) (node (lf 8389615675) (lf 129752707727386) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1204363) (lf 17249067261) (lf 130852890460196) (lf 1204363)) (node (lf 8412526040113757855906) (lf 1116999920575774750) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1153027620096901296) (lf 9297996768450533867548) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1843297) (lf 7674728314962298044424) (lf 1843297) (lf 1843297))) (node (node (lf 221195) (lf 3178801) (lf 8117459208518689669180) (lf 221195)) (node (lf 61027123585039) (lf 954870335063883822) (lf 61027123585039) (lf 61027123585039)) (node (lf 1925325) (lf 8412526037910170271784) (lf 1925325) (lf 1925325)) (node (lf 8121016361) (lf 8117414146134136815628) (lf 8121016361) (lf 8121016361))) (node (node (lf 117110136283269) (lf 3318163) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564857) (lf 1116998270033264704) (lf 1564857) (lf 1564857)) (node (lf 8043744303020015894674) (lf 9371909854331165917228) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140753462198448) (lf 103364025614356) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 10478164998020038557708) (lf 1008913529116033048) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 139101174472891) (lf 1135032459752079460) (lf 139101174472891) (lf 139101174472891)) (node (lf 6241869851) (lf 9371981927318366765128) (lf 6241869851) (lf 6241869851)) (node (lf 70926889492541) (lf 107763145932836) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 8707854084876131860516) (lf 4630683653)) (node (lf 8486285992611741450374) (lf 900827139132686376) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670172896167502018) (lf 9298113862040845713436) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17248821457) (lf 8190993956846249820172) (lf 17248821457) (lf 17248821457))) (node (node (lf 9961593097067773902854) (lf 3440955) (lf 8781641085360360095824) (lf 9961593097067773902854)) (node (lf 35737416622125) (lf 900818890849321012) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832738501) (lf 9371846801737359360040) (lf 14832738501) (lf 14832738501)) (node (lf 16040943843) (lf 7674512145478718750734) (lf 16040943843) (lf 16040943843))) (node (node (lf 14429642899) (lf 3342703) (lf 14429642899) (lf 14429642899)) (node (lf 8120639529) (lf 1117002668079775816) (lf 8120639529) (lf 8120639529)) (node (lf 16443416773) (lf 9297996781644673400884) (lf 16443416773) (lf 16443416773)) (node (lf 2007157) (lf 8707601874500905631764) (lf 2007157) (lf 2007157))) (node (node (lf 990895282651824268) (lf 878296495806578716) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 139100905906333) (lf 6346382606463792283672) (lf 139100905906333) (lf 139100905906333)) (node (lf 68725718605909) (lf 9372063007504822370404) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224719085) (lf 2097280) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4764803079) (lf 3293453) (lf 129754989428796) (lf 4764803079)) (node (lf 828759099802173576) (lf 1144021519011135528) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 8486430125394151096454) (lf 9372080982320913285148) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6778560549) (lf 8117261023746805940236) (lf 6778560549) (lf 6778560549))) (node (node (lf 96766553849992) (lf 3342661) (lf 96766553849992) (lf 96766553849992)) (node (lf 11879686313) (lf 1144021519816441908) (lf 11879686313) (lf 11879686313)) (node (lf 7449731087) (lf 9372062974519473537064) (lf 7449731087) (lf 7449731087)) (node (lf 16980484269) (lf 6936714440123032567822) (lf 16980484269) (lf 16980484269))) (node (node (lf 10268893321) (lf 3375485) (lf 10268893321) (lf 10268893321)) (node (lf 105016045559963) (lf 1117009265149542484) (lf 105016045559963) (lf 105016045559963)) (node (lf 14967038103) (lf 8265042167208377647162) (lf 14967038103) (lf 14967038103)) (node (lf 16980549845) (lf 8707754996888236507156) (lf 16980549845) (lf 16980549845))) (node (node (lf 999903581552427150) (lf 1026906486276390940) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8523341871) (lf 6862945485923151052828) (lf 8523341871) (lf 8523341871)) (node (lf 8265136760400524181660) (lf 8191020976244990836744) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70927023726687) (lf 120959433146436) (lf 70927023726687) (lf 70927023726687))))) (node (node (node (node (lf 286739) (lf 70927023841401) (lf 130856782774366) (lf 286739)) (node (lf 99517413499043) (lf 900806796221415454) (lf 99517413499043) (lf 99517413499043)) (node (lf 11806492703664705601584) (lf 9371720694350722990108) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 140202833862815) (lf 103363220307976) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 92919001325703) (lf 3359007) (lf 8117450194722365145136) (lf 92919001325703)) (node (lf 130304812884133) (lf 1135001673426501676) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912455598217) (lf 9298275992726942973982) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407143526599) (lf 8707601870102859120652) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 83418980840616371454885892) (lf 3408215) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 134702859460773) (lf 900825487919087680) (lf 134702859460773) (lf 134702859460773)) (node (lf 1712333) (lf 8412616112101741101100) (lf 1712333) (lf 1712333)) (node (lf 9372022478413690945710) (lf 8781641049076476379150) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 15944730714125) (lf 810731505138958360) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738221977629) (lf 1035951068926492768) (lf 35738221977629) (lf 35738221977629)) (node (lf 16711950537) (lf 9298113886230101524552) (lf 16711950537) (lf 16711950537)) (node (lf 16980599019) (lf 7674584209669826576410) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1597587) (lf 17249067201) (lf 8117360116132747804708) (lf 1597587)) (node (lf 8412526040113757855876) (lf 1144021518340046878) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1614019) (lf 9150449837458353291292) (lf 1614019) (lf 1614019)) (node (lf 70925010313297) (lf 7674737322161552801800) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 1155085) (lf 3375413) (lf 8117504248913009967172) (lf 1155085)) (node (lf 11142328850567594819598) (lf 1026916381881040942) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1925327) (lf 9150422822457658785832) (lf 1925327) (lf 1925327)) (node (lf 6778593321) (lf 8117504218126684389388) (lf 6778593321) (lf 6778593321))) (node (node (lf 7822230218758660702340) (lf 3309929) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564823) (lf 1144019867797536832) (lf 1564823) (lf 1564823)) (node (lf 12544308438262509879316) (lf 9371954890327439704108) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140753327751344) (lf 120956211920916) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 103914386186381) (lf 1035935126880305176) (lf 103914386186381) (lf 103914386186381)) (node (lf 103916399599773) (lf 1117019160754192486) (lf 103916399599773) (lf 103916399599773)) (node (lf 14967087323) (lf 8412724220483030745172) (lf 14967087323) (lf 14967087323)) (node (lf 114852675792889672658419804) (lf 129753378816036) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 107763951239216) (lf 11074084997)) (node (lf 3288670245) (lf 963877533915988008) (lf 3288670245) (lf 3288670245)) (node (lf 8412670172895966150788) (lf 9371909845535072895004) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7181492323) (lf 6051198665889813790732) (lf 7181492323) (lf 7181492323))) (node (node (lf 11745353871) (lf 3350935) (lf 8781713150650979549278) (lf 11745353871)) (node (lf 1369121227842879528) (lf 963869285632622644) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14832738445) (lf 8486511172588747358248) (lf 14832738445) (lf 14832738445)) (node (lf 68726792429613) (lf 96766553096206) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7895918115861830975622) (lf 3506547) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622745) (lf 1144024264971190283) (lf 12416622745) (lf 12416622745)) (node (lf 121510330671253) (lf 9298023803242437673012) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121131061) (lf 120956211920916) (lf 8121131061) (lf 8121131061))) (node (node (lf 10551960982613777399830) (lf 878300893853155356) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9298023808194401632412) (lf 6198817663272125448220) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 68725718556701) (lf 7231754255613330292744) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224522429) (lf 120958090969136) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 11208302727) (lf 3244303) (lf 120959433146436) (lf 11208302727)) (node (lf 26941055082509) (lf 837764098019508268) (lf 26941055082509) (lf 26941055082509)) (node (lf 4899528773) (lf 7379472335485979164702) (lf 4899528773) (lf 4899528773)) (node (lf 125909316706469) (lf 96766418878476) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 114361021612168) (lf 3293511) (lf 114361021612168) (lf 114361021612168)) (node (lf 1450157) (lf 900827140340645946) (lf 1450157) (lf 1450157)) (node (lf 14027448463) (lf 8264952087519248678956) (lf 14027448463) (lf 14027448463)) (node (lf 9298226494919463764140) (lf 8707601871202370748430) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12416393353) (lf 3539325) (lf 12416393353) (lf 12416393353)) (node (lf 137451705696443) (lf 1144030862913814612) (lf 137451705696443) (lf 137451705696443)) (node (lf 15101255893) (lf 8486511182484352008250) (lf 15101255893) (lf 15101255893)) (node (lf 16443416757) (lf 8781587009179482718228) (lf 16443416757) (lf 16443416757))) (node (node (lf 11208532131) (lf 1116978478823964700) (lf 11208532131) (lf 11208532131)) (node (lf 12953575583) (lf 7895963154052764991516) (lf 12953575583) (lf 12953575583)) (node (lf 9298167940976408625308) (lf 1114120) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 14093884496544365527102) (lf 140750642741316) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1138821) (lf 70927023808577) (lf 140753461313646) (lf 1138821)) (node (lf 95119098552453) (lf 963857191004717086) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197744829) (lf 9297942725255005323292) (lf 141300197744829) (lf 141300197744829)) (node (lf 140202699579551) (lf 120955406614536) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 110511187370117) (lf 3309861) (lf 8191246178216592326704) (lf 110511187370117)) (node (lf 1062946280693858444) (lf 810743599766863918) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 745551) (lf 7822194198753371848744) (lf 745551) (lf 745551)) (node (lf 130857387704486) (lf 108861046964236) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 99516339626131) (lf 3178845) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098981675520925860) (lf 963875882702389312) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1843409) (lf 9371846803936382615596) (lf 1843409) (lf 1843409)) (node (lf 17248936145) (lf 6936669407425293664276) (lf 17248936145) (lf 17248936145))) (node (node (lf 51129237069837) (lf 878307490654584856) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723839311901) (lf 1135030260728823904) (lf 68723839311901) (lf 68723839311901)) (node (lf 1117015867253227720) (lf 9150593976835685220424) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 17114816731) (lf 8117414153830718210074) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 872488965) (lf 17249050849) (lf 8117414159328276348964) (lf 872488965)) (node (lf 6912598055) (lf 878297596123529256) (lf 6912598055) (lf 6912598055)) (node (lf 1613893) (lf 8265042150715703230492) (lf 1613893) (lf 1613893)) (node (lf 15101321437) (lf 8117504215927661133832) (lf 15101321437) (lf 15101321437))) (node (node (lf 9887652997285959254020) (lf 3522869) (lf 9445732872617296904260) (lf 9887652997285959254020)) (node (lf 855780697969049742) (lf 1116988374428614702) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1925339) (lf 9150449844055423057960) (lf 1925339) (lf 1925339)) (node (lf 1621361843396739112) (lf 8707854071681992327180) (lf 1621361843396739112) (lf 1621361843396739112))) (node (node (lf 2080579607) (lf 3195245) (lf 2080579607) (lf 2080579607)) (node (lf 4362543157) (lf 963880280748900424) (lf 4362543157) (lf 4362543157)) (node (lf 14295916741) (lf 9372062976718496792620) (lf 14295916741) (lf 14295916741)) (node (lf 1666398940121808978) (lf 140747421515796) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 121506572181645) (lf 1135014318682636312) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557138589) (lf 1144040758518464614) (lf 106115557138589) (lf 106115557138589)) (node (lf 14967070931) (lf 9372062998708729348180) (lf 14967070931) (lf 14967070931)) (node (lf 114852565098911132447113276) (lf 1540156) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13221601413) (lf 3211529) (lf 122057602613296) (lf 13221601413)) (node (lf 89462576903014139050622984) (lf 1026927928699289640) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 98530627489893313900199942) (lf 9371954881531346681884) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15772475619) (lf 7674512144379207122956) (lf 15772475619) (lf 15772475619))) (node (node (lf 14026924173) (lf 3473729) (lf 14026924173) (lf 14026924173)) (node (lf 11879702701) (lf 1026927929504596020) (lf 11879702701) (lf 11879702701)) (node (lf 6376005711) (lf 8486529186987256873000) (lf 6376005711) (lf 6376005711)) (node (lf 1639378441399468076) (lf 114358739402766) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 10330428896601853558792) (lf 3408249) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16711688377) (lf 963886877818667092) (lf 16711688377) (lf 16711688377)) (node (lf 1761367) (lf 9150593965840568942644) (lf 1761367) (lf 1761367)) (node (lf 7852564565) (lf 7305703368091958116372) (lf 7852564565) (lf 7852564565))) (node (node (lf 122606218076303) (lf 878307490923020316) (lf 122606218076303) (lf 122606218076303)) (node (lf 4362592315) (lf 7895918118056491204636) (lf 4362592315) (lf 4362592315)) (node (lf 12839492372788973043740) (lf 5682263782215928414216) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139104127525053) (lf 107764756545596) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 13355835527) (lf 3195157) (lf 114362497499206) (lf 13355835527)) (node (lf 59926672416781) (lf 900814492802809900) (lf 59926672416781) (lf 59926672416781)) (node (lf 4899528713) (lf 8412490003615593103390) (lf 4899528713) (lf 4899528713)) (node (lf 134705543946405) (lf 114358605185036) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 10134659219) (lf 3244363) (lf 10134659219) (lf 10134659219)) (node (lf 1581233) (lf 963877535123947578) (lf 1581233) (lf 1581233)) (node (lf 16040845519) (lf 7822257251347178405932) (lf 16040845519) (lf 16040845519)) (node (lf 13503516619794991923246) (lf 120955809267726) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 85232590831888008332066826) (lf 3441023) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1548349) (lf 1026938372113596502) (lf 1548349) (lf 1548349)) (node (lf 15101255881) (lf 8265042170506912530496) (lf 15101255881) (lf 15101255881)) (node (lf 17249018101) (lf 9445723839029763080212) (lf 17249018101) (lf 17249018101))) (node (node (lf 1351717) (lf 1144000076588236828) (lf 1351717) (lf 1351717)) (node (lf 17114325179) (lf 9150341751067296202780) (lf 17114325179) (lf 17114325179)) (node (lf 69825498701855) (lf 108860778528776) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304358887647) (lf 130855172161606) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 1138823) (lf 70926889394241) (lf 108862657576996) (lf 1138823)) (node (lf 99517413499013) (lf 1026907585788018718) (lf 99517413499013) (lf 99517413499013)) (node (lf 9445602264933595545776) (lf 9297969746852769595420) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9371954918371161194654) (lf 7674638242969750470664) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 110512261243017) (lf 3408175) (lf 8781587024572645507120) (lf 110512261243017)) (node (lf 1433647) (lf 878307492130979886) (lf 1433647) (lf 1433647)) (node (lf 12175328519692063621130) (lf 9150359772062875484200) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 8121016421) (lf 129751768203276) (lf 8121016421) (lf 8121016421))) (node (node (lf 117108525703317) (lf 3342685) (lf 117108525703317) (lf 117108525703317)) (node (lf 516153) (lf 1026926277485690944) (lf 516153) (lf 516153)) (node (lf 14295916691) (lf 9298113870836938735660) (lf 14295916691) (lf 14295916691)) (node (lf 17248919729) (lf 9445426601454356086804) (lf 17248919729) (lf 17248919729))) (node (node (lf 51131384569877) (lf 954870333587488792) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570745373) (lf 1035953267949748324) (lf 68723570745373) (lf 68723570745373)) (node (lf 1117015867253129368) (lf 9150611991234194735176) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 9372081034554964132026) (lf 9445723842328297963546) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1409392645) (lf 17249018049) (lf 8781541981979301953572) (lf 1409392645)) (node (lf 15503532199) (lf 878304193193394216) (lf 15503532199) (lf 15503532199)) (node (lf 11953940559313576148996) (lf 9298059818845317169180) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 17248821471) (lf 9445723832432693313544) (lf 17248821471) (lf 17248821471))) (node (node (lf 13758603405) (lf 3506487) (lf 8781587036667273412678) (lf 13758603405)) (node (lf 8781505959783715618958) (lf 837768496066019380) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027432133) (lf 8412616109902717845544) (lf 14027432133) (lf 14027432133)) (node (lf 13355992209000642732130) (lf 9445732841830971326476) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 10671562903) (lf 3342701) (lf 10671562903) (lf 10671562903)) (node (lf 4362543145) (lf 1026930675532202056) (lf 4362543145) (lf 4362543145)) (node (lf 117112149942421) (lf 9298059828740921819182) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056419) (lf 7231862348601457147924) (lf 2056419) (lf 2056419))) (node (node (lf 990878240020267148) (lf 878288799225069596) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 139101174472861) (lf 1144050654123114616) (lf 139101174472861) (lf 139101174472861)) (node (lf 16846119067) (lf 9372063005305799114848) (lf 16846119067) (lf 16846119067)) (node (lf 141304224768189) (lf 1802332) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 1105927) (lf 3178765) (lf 108864268189756) (lf 1105927)) (node (lf 6789194545579406164104) (lf 1116999921246863400) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 127008023109831) (lf 9371972895929856196636) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876069) (lf 84671790792716) (lf 1876069) (lf 1876069))) (node (node (lf 11879424137) (lf 3195205) (lf 11879424137) (lf 11879424137)) (node (lf 12953460911) (lf 1116999922052169780) (lf 12953460911) (lf 12953460911)) (node (lf 7449731143) (lf 9150620980841263448104) (lf 7449731143) (lf 7449731143)) (node (lf 16980484325) (lf 130851414065166) (lf 16980484325) (lf 16980484325))) (node (node (lf 1261038683667218440) (lf 3506553) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 9150449853405299277976) (lf 1026937272601968724) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1540282755446259734) (lf 8265006138411358617658) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 16712114405) (lf 8117450179329202356244) (lf 16712114405) (lf 16712114405))) (node (node (lf 855771350710796430) (lf 954870333855924252) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228341807) (lf 9371657643955939688476) (lf 4228341807) (lf 4228341807)) (node (lf 123709890928797) (lf 7231790284410349322248) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445872513899808129212) (lf 129754989428796) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1122313) (lf 3408153) (lf 122059750096976) (lf 1122313)) (node (lf 59927477723149) (lf 963877534184423468) (lf 59927477723149) (lf 59927477723149)) (node (lf 5436416009) (lf 8412616104405159706654) (lf 5436416009) (lf 5436416009)) (node (lf 1099004218327990436) (lf 130851279847436) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 945840594210685075) (lf 3211601) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 11363716799950966136868) (lf 1026927929907249210) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1712209) (lf 9297996777246626889772) (lf 1712209) (lf 1712209)) (node (lf 17114718443) (lf 7305757407988951777294) (lf 17114718443) (lf 17114718443))) (node (node (lf 120407194820755) (lf 109964249595915) (lf 120407194820755) (lf 120407194820755)) (node (lf 68723839311931) (lf 1117010364661170262) (lf 68723839311931) (lf 68723839311931)) (node (lf 14430052505) (lf 9150593972437638709312) (lf 14430052505) (lf 14430052505)) (node (lf 2056315) (lf 107762474844186) (lf 2056315) (lf 2056315))) (node (node (lf 55528894341157) (lf 774706006654812190) (lf 55528894341157) (lf 55528894341157)) (node (lf 9371810785588751483038) (lf 6862963500321660567580) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 105784551419033653416149022) (lf 130851011411976) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 140204578824383) (lf 129756331606096) (lf 140204578824383) (lf 140204578824383)))))))
set_option maxRecDepth 524288 in
private def p38937 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12a4013801f152e15f42bc85810142179409782bd22ee464e5af86af166545de8bb81fd13522e9c59f81090b9246360408de4a2ef45dc4d486af133145de0848f431bb617240408b4aa20f26e440889b4957f00a400f8805100e1c24381856722ed2a5e3af875d0e7229745bb8b83152e2dcc40f8811162e2e1c1f886a3100a1c0c5bd4a978ebe2ddc0fe876116ae00a43b180170456009c00f85930b1e04bc4d080a1166e04240408dda8d072974193833506ae0d7454b86830b1215cc2c28b37162e268457a8b7301020f5c1bc881f10322e0c5c3815f0f1a2204402884d0e122354554cabf15511a0e52e8a9706ba0d5c19a8327015a1a0c4ce8b57162615f42bc8b3316b6020440f881916d62dbc0af878d11020dd4402884d15e21c2446a83d706f22a9455fc2c908112a5e1a8835d06ae0cd419380ad131e2b0c567857d0af22b1c5688081103e20645708ae502be1e3443e8375100a214c55f870911720f5c54b8b0b84660c92341c35706520c9c52e80ab231a441c58b8af50d0608cc5858aa8a20f29748c6801706a21de41ab84a9005600a42be8449220e2c3c3578b1f0ca2458e33f86790dc60892883c017003e0d742be80a10af229748c69107233204243ad802706a204bc19a832b06520c9c25880ad015600ac8b1873f0d321a5c89c81e923261c0c8ca51939676464c50d5195903e20644418793178546368838027002e0d441ae812f06560c9c05680ab231a07a48ca5163864e02b41ba857914ba441c8cc81090eb60cd419480ab22c6220c57c868304662aac585c7050581220e40c8b0b02b60de44418301109e22d28b1c32722c546661ae8357064e26544d689a10af2465e4d29161103226e43c691638e062012883c235220e1a0c8b18af5864e02b457a83750f321e4c5c388131705465600f8017135a2dec51181090afa02845a191938102374a8c6c027002e0d441ae812f095200ac00f918d135a2dec084857d0aca02842248b43232302046ef918f88de37828c6c235220e1a0c8b1832b064e12e425880ad01562bd41ba879903be18928b1c327015a15f42bc86a916762bb440c83750f322d42883c357162e15f43548b0e8d071d6c1ae877906ae0cd4254802b002e0f5c1bc83251172214c457830105fe04240fb81f903fa26844c689a90afa15e422491610dda1a0a52ec0ad14ba463452891071482458c40c875d14ca1df43c68327066a0d741a88807100a0dd44c48a390be21c243818a3d146a29641eb8237231e29342b98617149227ec084813702b643fe19290ff10f9463e09c8325117e213c48990e70abe292422985891489441e8c68a51015a00a400f83570efa1ce43a3875f0eba1d8452a8a611492204453283f1100e20141ba85f10e121c0c51e8a59048e1e1c3258333026a159c5268519220e439a8c6c01f002e164c2c780a12311462e12187050d35462605580a9230f145c07451859102256c46a5183815602a431e80e8a3031d743be517f87e21e348becde7100d44be1df81c29bcf12e425880ad015600ac014801f002e187489781de9baf1db418d4dd3815a02ac6e98de70396375a15ec4a9002e00ac22589a516b62e2c5688b3b087207f415e517b820a3cf28bcc1df0c3945de1238332a2eb39348b9c1971e5d45c62298f68a2df213c441516d8c2e07a28b5cb93097212c45939131103e2eec3c68803100a0ff430e51698f321d128b3d16703f607e456a5167950607f45355165963e07ec539516394c2290440f8a50a2c326944da881f1329457e00f801722bb05ac0504e91a032416413e8e90a2b709fc826515987be455e3c38362a1cb1e648725155903e2eea8a9c0ab22a302a4076514f92e62432704c78d10090af60408e0885770aec19682bc90f7250c43d514d8b6a06123f1c7e30e721f7a8a5c79306e532961a1833d194945263b387e0a28f0f642089145864a450e87f88d08cfb090432c8696884f19f439d86828847109c1938422a28332ec6598815196d44fe3b58678906320c489ec3f1100d44ee1ac8266a27315942325137a23e198c497c8e50d6a2126424892e927324e4470c95311c1437e02b90dea26b0c94450895b117944ce2188466a2632efc5c98819164d228e4a488a284d308fc34d426384c60ca4134512f827e04f430e84b9006544b6121912b8ca21a5a894ca450d4e2d0a543ca870d4e28c2893c04104de44960599123859e448643089651151442e23b910aa23f10ac331803d087d211e0598863108e238421f511d8cc61b4a88dc34b084144662ea911790ca44564a1891aa2271b0425e4897924e225a888c2a30191443e33d87130d2d44362dd84bca1df010487780b3814602ca885c067010d032605280c8a2130d5421251078e6e243c882c96b129923a64b188e8a207259442b5101864a22bc87fc973117143ce018801b21e543f603480c8a1f7217c87cc96310d543de4b18886a1eb22244b2886ca1e712fc22550f1927a249c43350ef840a22564318953112943b61908323081943ae2e487530f6524ae496892aa1d30f5c1bd8362a1cf14642ad50e587ee0dd2871c4fb01a14386106821d0065437e265844aa1bb0f6c20850db84861a7286cc33d0686352a86bc23f0d2d43562b681430b41434e05e81c6a1a30cdc0ff838d05fd34ee1eb83d91a752f2e19b83411795) (ReplayFast.packedGroup 6 0x2a960fe86af1332042479f8ddb0d46198c1298b431e8e3cec4a5c7150d291e8e01482f9002e220c3be875f04561d843ae87470e72297415e8aa50f46252c5b58b5f10222dbc1f888050e061a8c5b1494b94ba0af4441877d0e8e1d7c3ae876100520be400b822b0f462a9425484b90bca1ce419c8557004e441c5d3881117560fc44038de7025e26a44a5916705da1092883c4a9097217942ab86af220e16545a5881116a20fc48be510783fa0ce417c8027002e04bc4a5910707e220143518aed8e0626b24a5c13902120c0c7a188af0c56214c8c747a3895212e42f2802b002e113c19c82f9004e2d6c5c58b970a3207f43578b3b0b2a04bc4d2810906063d0c79f88af0f4619844a54aa586722a945768b5b17162e5c0fe839105fe22c4425887f0d5e2cec2ca916102722e1e084815a95db2a9419c881f22ee2e9c0fe8aed22c216543578b4a95db04e40848303159f465c0ad4aa5895212e42f2802b002e113c17c802716262c6c58f8b2b03fa172481c8439161e1654097916102123d0a441ca5d05f20af42ab84b9096202b40558027002e0c9c19583570ef20d74576858f0b1204bc552888316262c6c4ca875b021204e45678ae9170e2cbc7a29178a31b21f40ad517996262c6c25c84a90bca2cac7a7c5c91e9d2e1e1f189a0959f02b41ba87930f322cac4088b2e9107155c01580270972149c1958327170e04e44418b5b0eb604248bc873f159e2be43c99169172e204c5cd4acf8eb62b3a8bcc0ad06ea2be4567c3d71341252e429894b0e6d220e09c832b06520c9c19c8557015a2064567917906ea220c8c68b6e910704e43ad810902b6220c43e880710a617c48c7c90d21cd45e609c873f22f21a6428c810908a2056c2ae8dd3a29e21f2567c8190056009c25c852706722b3c39f91790eb604246e99169232945e68bb878d16dd374e40f83390eb604240ad888310fa1e344298bb3160e22e411a919a959f12c440c84b9067202b41ba8acf0c3a201c8c74b87897212c405680ab22f12a9615e8557005612e457685890b1e0d741ab832b064e297419c84b1015a02ac00f8b8708d2374c5529179a2c2269440c89b91e8b1e348bc8806954b0c9c19c80ad02723d145ad8aa522ee20640af8b6f10fa1e34429837511722bc48cdc3d706493d1609c80ad0a321d6c084815d10fa21fc429884b121a22c448490e7060214bc1bb83790c560db457c4dd396262c6c4ca85190eb6042409c815d10fa21fc429884b121a2424873862b0a5d2e1e57685890b1e0d743bc835706560ca41938a5d06720be415e80ad0052005c6e9822b170e122c34c873f06ea3d145898995163e1d6c084813903fa0574181919796ae21fa7a2c027002e0be409783390aae12e425880ad0156465c09c91430c3607a47a28819231f2dbc3ad810911053d1625c85570962186c5ad8b8b1736286c08481fd0bf63d126e9c029002e4664328848322c52e1e2ab8027002e0be4097832b064e00a41158b87232e374c8c6c7031bbf0ca419388050e7e1a5a6e9c4b9096202b4055861b03d2377c40c8b5b1ba6286a6efcb6f145a374e0848dd2970f009c00b82f9025e2c4c4ca8b1f021207f46ed4aed86ba0d5c1948327057a155c52e84b10056007c2328b870b0a377c09c8aed0d52463459191990d5e2c7a8c6c0810962007c0158465065246348c79199171e20645db51998ca21a628c7c6af175620645c5518d86520c9c19c80ad22862e3c40f815f176621f43c6885306ea201445c8b010e120f5c5858ab2a2871c0c34d4aed867202b45878b3b103e20645a58b510f1a0dd44028aed0e061c241eb837916862a8411a82c9064a450c2044ddf932a45844d28999103226e43c688050e061aa44d64b87857a155c00f801706ba028405580a9230e16625abc96b11612c5e32080e895eb0cac1938acf815a02ac0ef4aa98f32201a552c23504662d8c8c58aa493430ce4128824b22020c0a341c85311720c9215eca5d096212a40158027003e005c15e877d06ba0d4434185850af2163c097844916ae2b3c4d08465166e0284509c10923211a0e15e877d0d060c8c1a8835d06ae0cd41938a5d142616242be8b57159e2c5c4d08b730eb6042457a881f10320de45c18b8706021e34458880510961c244698aa894270af43be868306ba0d5c1938a5d003e005c0508a130ae62c5c5b98b37103e20645c18b870f1a201438186a916f5284e3be835106ba0cac19384a9015a02ac0158027002e04bc2cc844914262b445ad89a51676042409b80811bbe463c50d4a138efa0d742cc835106ae0cac19380ad015646345098ac3131e206409b8ae522da2812509c017095200ac22480270efa0d441ae812f06ae0cac19380ad0156284c5898995161e042409b8081233a282a8c7d18f03d1284e00b84a900561124013877d06a20d74097832b064e02b40558819233204dc8cd8a1322da2dba8ccc35d23321aa44cc519b815a02ac09b810923362d445168081233b07a46ef918f8aca463a8cdc78d100a201c30b8a0f0d521c0c511518d804e005c09784b9095202b405591610bca04dc54b9177021246345958a29103207a430b8bc2a31b207c2e4918d161d45de5b5881f16252a5e570881f15850af652e875f0ec60af45678ad50afa1abc56342bd80521d8c00b875f04561d843ae8a5d0972)) (q (ReplayFast.packedGroup 6 0x4042988a5d057a1e8c56e8339015a02a401380170b1615c44d8812916fe070c09c8377113a0efc5dd8755159f2b3c180489d8b0615c478b453194ba0af43d1853115ba0ce45b3875b231e040405480ad004e005c09881c306ee0c044578853113a46945dd83bf164e0f1c54582cb07662c0c1eb812f0afe16448b586f1226246ac5d782350e120aac55b518f815a02a40df89ef0216464c8c751ab815a02a40138017025e04c42c8857f03860efc8b587032261469656e8b670eb602b40548027002e46ac0df81c3020204bc1bb85910afe0c045c98b7f116a172428c884f121614ba298c2bd0f462b745b3875b14ba0ce425480ad015200ac0138017168e112488391a517761aa45d7865122c61ce48d581bf03860404097915f02da0ddc18088b5109e242c298857b1726204440f8bbf164e0fc455f4531968e12c4015801f16fe119428c85311c2711bc23e8e12a3572d9c56e8027002e27bc098810b0b9e463a8b1c029002e458a8d2ca5d057a2d1c00b84a9005611248cfd1070eca37928cac7650dbe19e47a2c73f0fb13c5e5c98b27226245ac40f870317762ebc3c687670fb21b7c3518ba291330ff47a248819e2e065c7ae47a3a33e0af48ca89ef11322d1c3d18a5d015a02a40de916d06ee0f041d583b70b2215dc5458b03164e26c45bf82cb067e0f5c09c840911a22354429884d11722204192824b02bd467e15e919513de22645a387a316ce297405580a9020204744d88345233e170c0dc91a50aee19042f08b7f1776146409c87530a5e24248d4c84b10fe05748d3c07f01d1469625c84a9015a00a400b85e50ed2452c58191a5164e44c43c687db0dce1b7c5458ba304520dec0fd8fa4a34b2e4c25c84b1069610841f883ef177e468e3108a250bee3f028cfca5d057a46544f7811d136222645a387a3233e2d9a8d0c7690fb9467e1a280ad0152070c1bb83c1078a0eac1db8a8b17762c0c59382cb07ae207c5c985110aee19245bf85f10272439c48a8409233b214446c5195857a22645a387a316ce297425c84a9015a02a40138017031a4654095816b0b222e4c2f385cb1f0639e40ca8df91fb609441868faaa32b063415e8899168e1e8c5b384b9095246542f385911362041c791519b85ee03b28cac2bd11322d1c3d18b67232645f28c7c0ad0152463a8c9c0ad0152172c5c985911362041c8bad1751e25463e8ba8f1ca2fb02b40548e791e5e252e0c78f8291330af43d18a5d095200ac00b846b089222644d8834f12962e4c3578ba30eda37945dd881f10222c9c5df917985ee45de1f88424a2db12e425480ad015206fc0de83c50bc9252e15e8a5d0f4622644d8846b002e007c254802b089212c42bd84650a2e454c35486af175e2e8c328876d129619e28b3c6410bcd37963548baf0dbe2a5e32886789133005c235801f02a202840a8846b0b422a5c00b84a9005611240408b670d5e2e8c3b686a9175e194433f86790dbe2eec44c916713de041c2e78de4a2cf02b405481bea2c346140af4f4792b6220254bc0ab01522c5a44cc151015a02ac0548027002e04ac1868b1703851e8e15e8a5d096202b4015801f0f46161c2c1856f13622d1c2328b7f02721aa45d788991e8e2a5c581911b87d60db27a3c3a116062a5e3578ba32316466455b832d152d226615e8a5d0f4615bc5bf8583168e12c400f802b08ca161c4d880810d522ebc09c876f164e3d1c5df881307ba2eec8c585dd156e08cc16488990fb21b7c883c6af174522661a2873f0d320ca419288b910a621f444c815d04ae04040fb831a9e8f0af452e856f0b062d1c258801f005611943548baf1e8e1c0c402873f0d293d1e19691428f471dbc15e8a5d17261e8c5bf85710a362d1c7a38b272262207c5dd878d0e8a1aa43578baf0ca22e8a7a3ca5d057a1e8c5bf857513620d142b88b4701022e4c1a58b43177620445df83f1157e1e645818f45144a04dc0af887d10a622e47a388090e122a5c55b4f478f322c0c7a28a2507c2159c199823106493d1605680ab029645b25a1c34b0ede00a400b8f448f470af45c9876f14ba00a400b87a306962d0c5df881117763d161dc8317063215143f186df0dce08a254bc345069608cc1ef83251176212c4628a970841376e080815a96870fc45c984b90952446c1dc83b7177627bc2f58aa58b9a3efa54bc3df06ee0ee48ab8bba8f47155c5c9876f164e44c48b5881f0e062eec5d787a31362284e2c586a9168d1e8e3848ab707b21c0c5d782350f1a155c258802b003e11a419f81510272167c3d190ff02bd1e8e05580a900fe145407584950e2a15043ec42bd94ba12c4015801f057a155c3d18883142616243b0858508ca2b1c3be8ad106520d5c3548ac315b2206434d870315c9284e44187a3057a155c52e84b9096202b40558a1315a22a943af877d064e0cac1ab8ac3152e20647a28ae4954b220c56885570056009c25c8527097600a456a8aa50efa0c9c1ab8ac3152e2064572878d0e8a2014381865c954b1ce43ae8a9715c2204457283f1100a1c0c3518ad89427220c2ab84b10056007c2c78465158e1aa456c8a130d5e2b52509c75f23320ca43be48838ec60d443be47a3857a155c52e84b1095200ac0148027003e005c17c88830efa1cec3af8761089e08ac3d185930b1e04bc050846523262a944d48a13167d) (q (ReplayFast.packedGroup 6 0x26342f385e5134206e4097876922da45948d6c2f7084545961358029002e46d48d6882114822cbc3c687db0dbe08a48b28fa0a35b46d41358029002e29445cd878d0fb61b7c1148b8b03f63e828b6c4a9097217943b491ad236a45b454091b3173546b6211834b08420fc48c782eb1501463e40a82ed1525268615e898d095212e42f285e7015a02a44d08b5b037945b60548029002e20843d18a730ed21d943e8822b05352d6e1df83c72359268615e898d095212e42f285e7015a02a4014801704d606f48b683bf07661f5c11291b5134220845618b13148226540fc81091e4126861358029002e08943b9859b0b4229445ad89a517362be45688b1b231e1d3444c81f902120f5c2488a1b1c0604dc4d051bf8ed245aa8dec15f237745bc4af498d857a14d42a285410a8626328dac815102e2c6a88dc5150e5d3e3638482ba9d0b02b488d495d8f1a1f6a4a4c0ad01523cf47c6818f1d09226e44d894912b945ee0549107152545ae1a583188f4746ec3d151078dce0a624c6c4b9095202b4054916b037a17ac883917b237a46ec21191bf131a46d48e0c2ed13892636176898ca37f0bb453551bd815a02a40de8ad1134a46d44f1517b815a452c05481bd01560c64193832b0696077c8dd89e315f22c6c50d837d22f546ee40a8821165e29cc8d9c78d0dce1f6a883c0ad095212e405481bd0bd6452c0558029002e09ac883831d063208a4193832b0696077c8d9881510422cbc3c691b78dbe1f6a8d9c0ad13c62be458d8a1b072645ee0ba8f7ca20f09ac05684a9097202a40de85eb229600a400b8225220e294456889a513c607e48dc917aa20f09ac0148017044a02b405481bd102a20848d99107236e2b0c4ca89d5236b04148da51078f1a1f048838ae4a36f108c3ed91b703f23e828dcc399070227428dbcae50e2a0fc440251b5815a02a47268f13032a3c9a8d9c0ad015206f44c489c114720e640828f26a2d72d9c2f187c50fae45ac4c48a511382208452083b9236628e28b5d16b235e46d456889a52366278a8dac347102a20848d883bd138a263453591b3820a3c8a8d8c377015a02ac5618a73165e26544ea874f0762041457483011e2622c40ba884b141621fc1fe81df026a056a8d7c3b9078646b65398821150145ae25d802b005209ac8b583b9075a46b458d881717361d148d7831b064e201438184270cb946be0148017045219443538b8ea35b09ac014801710422ba44ea8745235a0c6c11486510d4e2c8a8d6c0ad01560c9c19581df2357282c8d4c1751ef545ae1358029002e08948b5518f8d5a109c5c5516b8152458e7d08fc304fa39b2883c1f90d5a109c4f389a9175f04147904b67897212a42f589b1168e0edc2984b4794a2206c5304b1795a2206c5704a5d96ae255a4d8c7a3172e207458d47a39036208459545318d4e1ab4298881b1716458c5c74531974e458c5d942bd815a02a4014801714ba0af43d18add067214c42e1916b162e2d1c5c989b10a8a178c2a081bd17760ddc3aa881f164e0eec1d28a8b044a2c0c0fc878705fe22cc426896d0f6e1b2c3678427174526c64d88add097212a405680a90052009c00b8b67025e179408481bd078e2a2c5bfc22503f23c825a3c9b115ba02b405580a9004e005c32086370bc2177c0f08bbb16ce04bc5128755021206f409b8377060246a44584b178a6245ac25c84a9015a02ac054918f168e06f42a2816b162e17925a3c531231e46ac15e87a315ba2eec3aa8a5d067212e42548377220e2a2c0fc82ff115e22d4429884f121a242c5a385e50a862eba5a3c5c3015a02ac31b85870b2215ec0f08b67168e2dfc512851902761574237852ca20f45ac1d783bb220d46ae25c84a90056005c2a085e50b221122883c2bd231e2eec29887a314ba12a40158017164e0f2c40f8b930c82161c2c88b470892441c371842705021cba8c7ca5d057a1e8c56e853122d60ce42f18b670eb6463c1bb83bf07660f1c5938b0315160f5c0fc82cb05fe22c442591a591a610228cfc3fd03bd463e15e87a315ba02b48a58b03231e0de41c08b271516464e1768422a31f0af4056916b14ba1e8c56e8531015206f408085e316ce1d6c2e18339060222d4427890b0a6614bc21b851916fe15fc8cf8b46a2d714c43d1917d22d52ebe2c58baf168d45f601380170a8a04c20f2c3ef03bd07860f0832f03c945ae15e89ef0a621e8c56e916b1e4545d6177872e975f1aa43578baf1746458e3289162a2d712c405680a90056007c085810516ce26c42a085750b1611945a3916b031e39d42378e72a2d73dfc2378f808a630af405680a90a6206fc4f78f17913a37968be819d1427064c72f489d815a02a48ba45318a620af43d18add14ba15242a5889d168e463c5098f170eb237945d14a1394ba0af43d18531113a2d1c8c78add097212c40568027002e27bc09485870aea2e4c5bf8a1322fe464c30d8bbf229617cc58183831fb9284e2ba858722d644c43818a13175d464e5bf8b9315ba12e42588029002e0ef4545822503f245fc30d8bbf0be63eb28c7cadd004e005c5dd87551e2e04a42c3857502da2e4c408881f177e2c9c1f884211bce109440382ed0f320f4278bc101067202b405580a90386047c1bb89b106020204458884b10fe057409a8139026e2dfc512856f03be22641f79130913b) (ReplayFast.packedGroup 6 0x4d40af49cd869212e425889eb139a04244ee85dd0ade1894502c5170c9127ae0828a05134b04dc0af488f857a144c1d3887f109622c44d2874d0a520d240138017147a04ac52c8529004e005c09580ad0156223c31b81e1156627344f58a049567042418083772359223e294888f22ca04244e0830106060ddc0fc91c10845269628983a7134a2acc51ec5e114792ace05580a9004e005c09589dd14b22b2c8b28a8f8c82466a52cc3b9237d288e3b48318934b269415e8513074e17745118a3d815a02a48974a238b06288c51ac6b113b1288e2c185dd004e005c5a1812922ca27463588ac6934b144c1d380ad0152009c00b8a490bba27445a181c31349282e42988c306c526562c18a348a2707441d382bd0a26265451185831416205c5328a358d622d42505ca0b1481288e05680a9004e005c095812f078a070a505c583135b1ac458749958a2626b405480ad037e205c78b89f68a2702b40558027002e18dc2f085dd03c204ac2898817137227dc5b789eb1459144e0138017025602b405581e113aa2c4c4ca89eb141507461d382bd03a2144a4f5c107106127464c48027002e0efc1dc89a4935b02b405481bf1e2e2752447cacb15262732152c6df0fc50746547878d004e005c0e886370bc21774403880302560fdc38182a5135a288c418888f13a2041c578488f815a46a4426c6a713d520c605680ab1d823cc40e58f12854b009c00b812b015a262451e89fb138229240ba81071e250746547878d0ee602ac054883107aa0fec55988030be218f43048a59131228d44fd8349131a213444788b903a20c941528fc494b31e343b988311566200c31e8a5895670cbc3c684b1003e200438186490a221c4c89987d90e7a1d9c2b6859c94b30cb405580a90d621a9c35687250dbe2cfc5cf80e90916450a418c831151e1e345438805100e1c0c38485f10c7a182455d8349131a2acc05580a9148228f451a8a5907ae08dc19288b9109b214c43e91a702bd20c6547878d015602a41f88831238e2a1c402863d0c121bc43818abb0692263456c8a3d146a29641ef8237064a22f442688a105562c0616180ec95b320c430491c707e22a1c2f888050e062aec4c6834915671a9c5598b0116f608cc1ef8325117e213c48990e70d622d8c2c1912893ff25cc4aa45138a2627fa55dc989135b1a9c4d64a238d4e288a4ffc3a7057a02ac0548ad914c226d459589ff00fe461a4ffc34713fe057c43e86a70d5a214c5d98ba711721c0c583912d15752b661d382bd103a29048e786b10d4e1cfc5878b230e061a5c34a832d09162b62583c3d916152b668c188088a270e9c05580a9003e005c28980a115570bdc0734513815602a4289919a9527041c44e4a8f815a02ac30781e0950f02b453dc79906e929be0fc8fa2942f028407349a5825245b24c6c139026e285a3efc0a905da0a640548029002e0bb4371822b05290e9e15e80a90052005c4c68ad9074e29444d28a81068e28c45b987df13620fc48e382ed155608cc5378299052a107c371834b045529be5cb874913620ddc1da83bb07462c5c4f18af9020a0f7c88083008fbf2a0451889a514a200a401380170f1a1b9c3ef87d9235e2d6c3b28ad113c604a41158b8b020a07f478a4a31a3962e6c53791b4874f2b644c682bd103620548ca8a31074e463c8e48a93077a45ea518ca61146229be1de8a6b8dce1f8a1d3d19507e20af440d8ad9015a0d1c1d38a8f136a0bb48e38abb046627fc535815f10fa214c45c832507be2c1c1d1836c94d702ac054807f01022d2c28a80ea93ff04e409b8b83113228a21d3d19507e21e344028ad9131a0af43b98703074e166c3b387dd077a2a1a1d3d19507e21e34402870315b2263415e80ab0152007c00b889913fe0e9c3b385710fb2028438a871301d527fe1f8834b157d0e9e0138017025e0e9c3f186e7150d0e9e0568b5b074e0ef453d89c514de27fc53591d38216172c0ba8f1ca32b0af4410881515b226340138017136229cc5208b2f0dce0d1c3c687df078e46bc09491b095b30af456c91b5232a473659788211735465615e8ad9136226343b991d314a21ac435691cd16762e2c2cd84452329475646a895992b625628e9c2bd13621e3441091d19482473e35386ad16462c7c576c7030ca21a5c196880495b3263415e8ad92396474440d91cf2396471c55d83f1168e0d1c8d68377162e2bb43a781f913e60bfc35383a5115e2ecc58388530e060f7c46188050efe0d8a8e8c2bd15b2472c5a3877323a21ac435691cd16762e2c2cd876b088a14c28e8d1cb239f0d2c8bc51cd8d621a9c3568b3b171e2e2c381865108b61a525b9c139026e2dcc44c8a1aa39747245cd880f172d472640d88151785471e05582e11f194716014801f0e061c2412351b385ee1092576c18d168e46b41358029004e005c1128129162e0f448e28aed07d61e644024ad9857a26348d6826b0052005c1df83b9044a46cc56c91c5802e009c09491c3238e20544d291c515a1471e4dc8ae5238b04140fc8f14a387278c40a89f695b3005c013812907e21e344028ad915da1a9c38189ea95b31c0c3538ad895db07e43538f15020a2bb278ac0ad01523d0c78a81971c9d46ce00b8027131a46b41df83b9025226248b6c9c114724596082889c93431d943ee498d857a12e42548027002e)))) (q (q (ReplayFast.packedGroup 6 0x19743ec89b98a6a1d124dac2c705ea3ed24cac1d1121a0d4c1798995177e2e4c25c84b1084a0fbc8d149ad87de10924cac2f306a645da160c4b909520b024c7d1c313dd212e3a2856d0f8a167c2cb816b0aa90b0629a85e6857b0fec384823b05810a9615e888303a20af41a68769062e086c18c84a90056005c425878d054a1f743ed8545089e16842cd898f04b61c5439089990aca12524c7c0ab01520274073494996062ba44108af8857b074415e890d86b6460215ec0ad22960744014801710961e343d182bd05d224241168949131e208457c8ad117162434540498f802e00a41168ae915862c7c53981ff0702406a4a4c017005208b45818add164e2e8c545890d86f207fc80d49098eca46da45cc32d064e099a45bc0a9220d22c625c84a9004e005c45b42bd83a2212c3d182bd097212a40138017116222de2f38131074e278c4ea882113dd22c615e88b1015602a407348b1815a02a40138017037a05ac097489d813a1682425c1d10fbe144e44e9130857b02b405482bd0bc6070a15ec767015a452c0e88029002e0af4425878d0fba1f6c8be888f16062b744f783830dbe1b9c5d185131515212e0e8884b2262223e1ad877c909707441a9877d06a612e425880ad17262c0c56e89ef177e0e0c179841f07de289431085f702ea3e6215ec76703a20af43efc2f308451e8e1a983f105e2107a15ec89d0f1a1f748be82bd15a2208456142bd913a1e343ed80ad229600a400b87a315f2278c58d83790dbe1b9c1168b8b057a2a023d1c0ad229600a400b88210f46275413591b90dbe2c7c289c22d057b07fc4a442a5897212a43b4834f06321f7408e81230bcd0a6e4ff890c83a30af41528821102a144c14d81d1015602a43ef884b14ca1ac435386ad16a22edc5d586510eca1b7c33c848d092203a2425c35507e2212c1df842090970d5425c84a922fe0fc43c6857511322014212884b0bce1c543ec47df91622272152c51305360af4014801714a222dc15286a70d5a2e3c5c586510eca1b7c33d8225077a1f7a152c29b057a07442898a51116e22e41aa84b9095200a400b876914b22d0c1dc811d08460c5c2f3888f054a08a245cd17f0afe1ac459d48b7857a0a6c5288513113a1e3435386ad171e2bb45c548b18f1a474244ed1b52399223e135918f1461214e0cf8e668a6300a400b916b06360ed4114451383a2144c15e829b0a62213c42989b123960fc48e38355097212c405680ab0052007c0ef8333048e471440488050c3a1cfc2b2869490a705941d3484f93c6206c4f943a7874e2272298c513057a0a6c4d891cb07e207441aa8b47095202b405580a9005600a400b81c3037e10941db83bb023e059411281df109614c422784490afe379c40388090e7e1c5433d484b897212c439c8807157e1872289c2bd053626c48e583f103a20d5425c84a90bca15042a18b6708410a6e0e882bd015a02a42c88513053606fc32085e11096263c447884e909702b4054884b0379213e530881d1481212e8a982f705de0f2c4ca8817103a2f0c418c3f7150d0a6e05680ab135a07842bd85910b0e040408e816b05361d343a78aca853720c400b84a90056112414d8a49148a293451c89fb0a3204ec427884b121e157423b846f1be9213e05680a911622424180852f06ee170c0e1429b90622744258801f0056119445b829b06ee0c04457885311721ac43569129166e283c59f91990276462c118832507ca2a8214dc0ad0152070c2e1829b060622d4427890b0a5e1ac428c8b36853702a40fb81f903fa1ac453b8b3f0dc60a6a4d6c0ad015218dc0df816b230522de3588b3290a3214445b4831868e0cf451c451383a2164415e8513146a2702289c51303a2164415e883102d646224ccc78d100526564d68a40906302b4055889d0c6e078441889fb0d62283a447c88f103a26b24c4c0ab01522aaa4c1c96b1211144e0e889830a2627024c1c1d10b220af42898a348bbf39d4739846d1ced144e2c38017095200ac2c884490af612c400f8465015a02ac05483a70c8218dc0f08513031e390c73a8e731cf639dc0e5846d141d144e0568f7a874f040405680a91bc907960c98f7e83a30af41d381d103ca144c4c48995102e203c5958a611306177c4f984b909522dac2f68a928bbf02b405580a9037e263c31b85df15c207845b58109106228a24cac51314ca2f0c40e8b2f132a2dbc4cc8109020e2b944c789f6933302b405580a9133206fc31b81e1106228b24ccc4b9095217b444e89f6931f02b405483b70379262615e81d103ca0e9c0138017131229945e1881d165e26644ca898e933b46ec0ae4999804e005c4ca812e93130af40f283a7004e005c40b880f165629844c48983025d262601380171312263e095898d876e46b24c4ca611307160c447c6b11695144e4da880f137107961d382bd004e005c2898a3d03ca260c4478128930702ac0548a8f14b2263c51e898313122274085899d0b061ac44cc41e5874e079403f9188911f2d0c09541e5857a0d2428983a7004e005c4478a3d03ca0404094812b02ba0ee41a5856f08420fbc4c641e5874e144c15e8349111e28f405680ab14b227340ae8135026e27ac0f289bc93d702b4055801f002e22746ec8637014207842bb898c939b0e9c28982bd0692223c51e81d1015a02ac4e683ef03be) (q (ReplayFast.packedGroup 6 0x128c2508b229453126c2638467144b135c802449b88ce2c2c56c84d709b2136c24d849709fe41c45148a2500ee3bca514cfe7099e39ca512c627015e134c25284a309423b4c7f685652272187430d8469091607240ed81dd03ae1ff434786931bea0ccc7bf8037144a1d142a187790b3605b4794818f1451289625284a30a6a149c07980fb1e52063c51244679616119c26b84db0c5e2b847708077094612848088b23890644e2585c46709aa2c2c3178ff8961713545858fe2963700dc043446788ce13547dd4b0f82560edc0974b0b898e135483c488b9286222a233cb0b08ce159423384d909b6189c25284a30942186c3fb8b0f09963924241807708c92c3e26c8fec9617119c56c84d909b6189c5858b0e8f93014405047bf8f7e1f243a24b1780e212148994b13849e449a587c4a5094612842b2861b0fee2c3c03b913909063fb2587cf07098e3c3a585c0af09b2136c31384ff094a128c25085c309a61594241861b08ca1fdc03b8ede960f1dec2cf4add8ff202ca233cad908ce2b72581c54902552bb63d68aec95f3152407c805b02552bb613f81a10daa43c405a4acb958624723fcd0f10da9119e26a84d709b2136c24d8499092e189c27f84a309422be47f9900f201a3b6c241807708ca119c2b185690d1e1a4c58187f90b42132c565833302de1c640784acb899639ec25184a9056a438c0ea87191f0a3f44078819704ee2acc0b5865f15963cc23fcc4a90ef60ccc3fc82b515da438a581c4cb1cf6129c25285290ae615242a38f310e8a00fc0ce87f1016221a4467891f0bae1e843d688430f3e3f741f5841906652be6263900495e31e84200884295db129c25288330ef61ddc199874507ea1e7a574c03704a64492572c70910852b7626b907095b3135c264907115ca132456c871115b92b9626684c91fce2b863178fee915b249c4564add89aa13642b290ac95b3132426c8627094a128430d87f71fd9282e0218a0a95a3016c263854f08912b2e01f80b7158f43c43694ac3924e24f2311c4cb0185187e31184ad0c3d2afe25784b70c392aee38386ff09792aa61fb8aa8956f0ec43c987da95670144248844c95570d6c1334a9b823a2a4e1a78318947302b453b486b90d6258c42a49b1947226c48aa8b92951f39bc0cb8fce91f723ec24f4a8b91be23fa543c503150321a4467890694ef0fd41b64a7381560b02532c863010e21664a98858909f213c4f74a61861a098a528c965126d0a9640682a4949b02a4055809b01cd292605680ab07de052c0ef4a4587e220bc2124a418af6189251ec17506c925ce195832703bd25c64b98970947326c45934a358b52072c0bb4a31865e1092516c9ff0165237e4b288de945303d4512c0b1143705dc507d0f710bd282e058843d13ff21a446788e693ef04e48a349eb91da254c43749d59242258c47e42bd857a07447e348d994162342459c8d911b625ba15ec2bd1f8d22664ad88b2857b0af41ad877d0ec2220c25c84a9015a02a400b80270156226428b85e501ce026409783a7037e27cc40f89e2939b042418042bd906202ac05489d516062eec1bf8787057a207c5c985171161230e4b988c2857b02ac77d80ab057a2adc4188b03139a02a482d8363058e0a8c4628a8b211a25ac469840d066e2b7410a91530e260a5a4eac0ab080202a4076851713623f1a4e6c3d707b22a6a4dac3f9056d263e0cb8f18854b07444c782a4932b02b41d6914a931f0bd428b915292931a943558b9e91630bd4076489985ea454a425c23f0d310b061f6823b05b20ada152c2a503a200a400b82c106a60bcc1de83b910962264393484b854a0b041dc83bd03a20bcc1a98029002e212c44cc6df045a098419684249097074416082f30e5e0a941dc83bf077a0d4c48684bb096212a40158029002e109419683f107da0984133898f0e1e08b424987650ca219e422485490a820e9a160c99503a2243415284bb096212a4054802b0052007c00b85130f1a20c44a48899064e0cb419783fd139a27ac4ea880113ee0f2445886e705d20a5c4da87670fb2099c10c913308960b0432e884a93ef27540e882a5132a24342898831129222641fe89cd065e0f1c17a89fe93ab07444ca890d0a26226419683fd13d6275436f82f50e4d27ae25c84b10e06450c4cc89d18aca18724e6c3c5139a02b48d580ad104246a450d489993ee00a401584a9097212ec0e882a5121a144c3c688050e06201c25888990c3a15844f58567132a46d405489ff04d61b9c1e38297116208642ba8a0f10422742507c017004e04a4561833d236127ae3c6876913d61d1436f865c93ff074448685130e0620c43c68995054a0f244ea87650dbe1f6439785e3037227ec28a85a093f70d6404c817093ef0bd40e849eb8f1a1da41e287450fb219742f385410436109a4eac9d110422c7c34f8b2293a32e2c34f8b8e9133074448685130f1a20143818831054a12c405680ab0056007c44c81df08d20cac198813f0b3e166c3b389b513a21c5438d87d90a8a178c2a083c9092a096c18d49d183a226d44ca82a50052005c130826709261cbc3eb86df045a0f1418683a7139b278c41089d4936b1b9c174872f0926099a4cac1d1121a265459380ab0a260af455b878d054a12ec054802b005226d454586e707860f1c17482970e4e22c410c87030ece) (ReplayFast.packedGroup 6 0x49069209102a3fb063c8fe5241a25e2c9a91fc19d0a5625aa91ec1cb018d46c602e8675236148ee49185fea47310bc91bc44b089212f433586710a3a16e43a252358a560432919c46f245948c687d90fca45f13242428675238948b6333843ea45714ac21e522990be02da913c05d0cea113a912d21b088d202e1fb87991015473626f91cca4470a7c16752218a92113a8f5c4e723d5487e129847d010e470421e521d8d8a1b0c90dc5370a8e1d1290cc8e7242f21a4058521590be02c2907c66708de483a909c569029d4846333847d087d483e21f868b11ba23a422c520d899219c43778767089d482e028854923e1482647588610161481e38f86ef240b1d9c3ee52038906437a900c0f5032605da0a4c145029200ca8ffd0f9018d47f607a8176a3f71dac2aa51f98f4a1b5a8fbc6cd0bad443627b910ca3eb11248f9c76b0cf547c62488448a3df15d423251ed8aca118a8f5c061222147a64008332a3cf231446951e583de00ca8f1c53f0e894786466897aa3bf067401f80b6a3bb19bc33b8744a3b714ac22051d98ebe194433d51d7928a1bda008d0f70b4e00440bb51d18a52174a008c0111179473e2d380f502f147363458458a397251447751c9919a0d8a8d1c0f90309461e01b80b0a2ff131c02d854f089d45f62d48964a2e70184063513984ee2c9a89bc4f308c9443e45987b29ceb13d403b80d0973703e40954b978f320fdc1b74a35854643f250dc1cb1266002c0634a0b805a04a24bec06110be43e4064449b8856126a4aec4f712b925ae0518a0a925f11f449748478086211a4b4c651221d259601f8a1a92c713548c3495b89aa45fa4a9c4d522f925462158e748a630d2c298494f88fa44da4a6c42b234524ce0538a34925b063c8b948db89e244e221ec42b087911062158440887710ac21d443f885610fa0bcc0a702f11156216845488b310b422c4177814e05da065c0a50195031e05280c688af10b422b40b1814602c205ac0a3016902de05180b6919f2e6c26a8b968c7713dc31d48cd91b62332442c8db110922ee4ad88ba90eb233c43a48f392ca23ca009c9650025224e4b28892922724b4489490b925a242a446c92d111924c64b5894c91eb25ac47a492792d625a2462c96b11892486493897c91db254c47648bd92c622f247cc96312411cde4a8873691ef253c39b46bf92661afa47ac9310d7d127e47b849e91e723d424f48bf91f2127a45ec8f3093d0c9645f8324917722f4192484591760c92009c8450025471e05680ab03c1463e215847d0cc600f48c750fd89c2029487e51c580a2112a559c42f1565188e05486228f4720bc3d1514d815a4532652c3471949061e0568186830702b40c14189815a06220c5c0ad0315447e23e911e88d310c423444638862118a871c0ab21c5034605580d097970d0c5e54185815a0612293c4330a4d030e05480c2889310bc22450d18eb24342232c43108c9197621a865c888f10bc223444f885e113a226c42f0899112e217844aa37f10bc8df4ad1885e2b428e1c8331219074640681d0a1bf10bc86f49438a52179a4a0c941124b250c4924a1b8146063c07a8a1b016d470646f8856a37f0174263854d0cee113a8dcc4f3097943362d990cca36f10c42418ad0a36b13c44e84945924e25128d8c4c7085e150422751af8fce1be28d5c051098e10bc2a084910891469e02c8228a347010c13e8669108d466e036919aa30f028c8c3519b80de0cca8cac325117a256c45082aaa31f10fc8c4c9390da5460e2368043230614128c3c037230d2176467885ca30f45f48c1c8ff10c202c28bfc4730a0945f623a8504a2f709f480d5177885e131c2a0805d089144160338b1a845f0c9439b91051175089e117801b044d45b60e98332a19b16c43a24b9b9736137426f90cc91830c9446d88c0911325944445165805a04ba8aac42f097e11228a1ce711fb6065c7be513184a60222897c85710c325944305129886612f2892c27720cd441e217805d0895440e01b8f14965702b459550c3963a2cc440a8b289237246c4a188e2a1771e5c40350ad8f5a1b52846c03704a602cc89082d4a0e33394669881519d13e661fa83709cbf3e640d081991cbd3e6673c81951f0529a65198a75059229a27c2c73f0d921a643874f198a8a179278bc32905713c56129910a929b253439b4f0f80a606a4783c0f902613bee0118228912324b44484e758086198c4234e49804a12f26f3c5d3126f246447f4877926e259447f408b92ca21da044c08b000202226f2c32f083921e64a98878910f221c4b188dc9223256c4884bc384760ae25dfc6430bd52eee25e8bb78d921b1c3a24b4788fe2d1a5a1c0ab168524f6021893d01652ece21780510922112a5cdcb97217e138c85d4b9789b2135c861493d90ce249c49e911c92bb16bc31d895d0c412e4e8818936971f00bc25e4b8382a204aa5bdc79306dd2dce21a874496df0d5420e4b678c5617525b1c309025d2d6e0b4833290d3233c434491992ca24625a5c4ff165d2d1e12980869687034459dc06b01e118ee2d787f70c76188259bc4ff01dd2cce05680f922992cbe16180f0965703e42dd8184964f00dc0594b238a122c2e16a8ae1915a241256cc77b1bbd28a612e80a0925f00f43338251093724bc21f44678936131c23384db1db228a424d8b0b00ee))) (q (ReplayFast.packedGroup 6 0xca9dcc68f08d124be215892e9117222c43280b6a76f1dbc18d53b58f024d5c3d9892712e94ece4288736a76317cc87353af92e224a28a3c2c90466451a855c47d08ee42aa712c47908e611fc71253ad89b614129d5ca8b0a094ea63aa839d06021ee4428896ea74f230c4b353a5808628b421e53a389aa14129d0c061010d4e7e03c9132a73b11fc9cdc061268d4e6602c8128a43f00f490f48478856211a87ad265126743d449953978ada116c2d051ff80c247fc42f46038392155c3015395839218729c9c19d26fe4e4688b85d2a71f169426b88f2a71b15cc23245ef80d211622f4c5e9094a17ba9c5c7931981251e43489468ff31fe405b538980d2115a9c3d1cf021e0e142eb52018b4e48029c2c91b0ba54e0e5408506a70305a41838128a6ff00fc0ce80b0a6fb019c22b537b951610f29bcc19726ef010c05851f78856010c295819d0162217c4318865117a238488a91f70881453600a80210b6a06c40c4914d018617ac1fa83b116f54dd624580a10b0211929b9c88304494dc6382936f84861a5a9b6c1390676056c43e887f229e2d5c2ad873306014dae2dd8186a6d31e3c3c884bca52f016c2419296a6cf033c0f3536587ce1faa9b1c015004608b29b0c46d0a054d7e21784c709794c4e020866526254d763c48364a6b71d4c2e787b2a6b30edc21053578f021faa9aac75306820e444e651bb8e9a056c8dd8774a6a7204c9a8c3dd08194d3e3818808a69b0f6c206534b95762012994c4bf23893e661e28a9a9b4b1d3440b93290ee9367e3b48a9a9b3b04dc5c34cc182f63e6265fcd9d1986330434f8cbe9b3b367c35686a71b39367e6d286a31b3d4d261ed91d5903a0d0c3ba91d508194d1e26d8505120e03229a2c78d100d2d9e2d28b66a68716bc27b84bca683010413e80b2a67f1264369533d89b2141224fc42d093d4cee48390fca673019c8e69337a62e254a99ac28301854cce3178500a633190c98c5331917a24d436a532f895e2afe55f861b07fa2012009c01304514cb642c8b82a5ab4b548d1532b8b6a179a994d1d50815478e02981b70185154e2a991e2a64f16ec0d491a283d744542e8401383d6004a992c27d20cd153629a92588a771b14361854d0a761d12991d1ff11f9241e43a8906a64322f447e449fa39a1af424f531f807649ee93d895b263b2174483531b8fee187a985d30b08b14c663e585e4a62f23b4480531589f21872989c6d321e202ca988c03712b64c3e54080b2a61b169c479530b8d46442a453d0f9114d28a60b48a28977710c45dd530980420282983c5bb03cd4c16110812ca60714e43a252e791be10f2595c1d71655475e3b692e6917f475c45f4205887e2394473889710ba0814980c00d010d4bfe32f92fd8f421bba979c79306e14b0e13886bd25e64b0a97dc033022e08b297cc85d010d4bde3288744a5eb16e42db92cea5e72b0c45f52f191822582977c0490cd21102976c06909c2031a24fc8ed093d4bae46f911ea5d315a42324b83807a10f4042852917054b9e1108316a58f15249634bbb89e62eea065c2a3019549fe0c4927f03094b9603884310916236a888c4e722214b8e15190fd10de23b48e652e186620ae296fc65708d14b762b2869708d14b6696c810ca5b717ac2f387670f1e1d1296cc00b01091c2e2d785650c6e11a4385861aa5af1e641fb8804a5ab0fd40c4522b808e48aa969c07b0d2e118a968c5bf0b7a4b3e33586710e894b3642a88e923994b2e4a28872a477222491d52c98a824b1e2418448a58b090432c81f4a58719a40b752c18c6e179295fc1c9234505be35e86d282cf05bc0b38332a473487491c52bd8eca19ea95dc4e311794ae62938744a56f10e459052b5948e1ab45a452b387fa1c3a159c2b3056a0cca29ec53d24b14ac62d786370bcd4abe0ed81dd06654ab60d680f903114aae27c84bca55316bc2f252a790ae21848c352a590c6238488f52a3842600ca950c16d03de0cca94fc6430bc92d8e0b68b62a2db01cc03a83328b5b07548b645ab8b5616b429788f7921623da94ed25909794a6e28c855b0a5e260c487529980b64a5e264854908914a56011822aa5272edc886529182da05941995271886249c25cdc16b17354576026915ca51f013c050825b01d94a360b18332a51701ec199528981f24a1e026854502d604aa942c3f506dd15862b08526a507031c87d80b08aa313343e885510bd94a06360910d815a443293fc3f516f549f633a917ea4f70944885527980c2021293bc0430cc6497692e80b093d711644f580c6a4eb18ac2e8527389a20a4402a80c2a4e31b048dc526f93fe476a936c87b10c949ae13780b2a4d3072c4b2525ba4b643f2933c35304c1499627281cb0195498e1058032a4c304a43b7812a88ab137c3458454a4bf010c1378667016649764ff843ea4b721b443080b2a4b31b143618744a4af08941148673063104ce0998200a4ab43343a286c50979494e3558bf6924723cc4915251885e132425e520f89be483a581c05b16054936264924ca47b139491e524f805a08a2926c675220d469e8d3831882670be4096c133003204b2925cb27225e2c6a924c26b0165491626686730cda4912222c4c90cd619c422290cd0bda1b7425e52478b7a1d12894c7d10f8243348948744a48b43342f585e70f8226e2921c3f316f5) (q (ReplayFast.packedGroup 6 0x203405680ab108220fc5c58ba30e920a8452a83470eea25544b887ed0be217dc2f98a1f16ee0fbc0a581e885430a9441f8ba310822e2c40682f31f6a0a8456a82bd26ca25dc4ac89110eea0c841a489a9058208fc4a48b3f0b1615fc5af93b116ed0b0604c8266857b12ec25480a901560a8c3798e45173e08fc130821515061bbc13b8ef885430f9c152880d015a02ac19e940312aa25c43f587ed054217c42fb8683143e04d41f781e8854b12ec00b801f0962009c0558fc703a20a945d382bd1756204c4078811163e2e8c5c582c106a6220c2c9858f0b0a15e45578ad50efa26a459f8b5f025e2ddc232873b0212212c5cf870f0de645c215ecfc703a20af41a983f1084a3f1c0e882f1057b20c43d18fc7054a2e9c0e88b1f103a2e8c15e888305d20f2a3d1cfc7054a2e9c0e884bb09523a1457e87df17561e8c58f881d17460af444182e90dde4c923d1c7df17563f1c3d181d08fbf3f1c1528ba703a2204c3ef8b1e9d0b0a945d388311d0a2eac4098b1e93e727cc57e5161826e0d048b0934ca947163409454a18272056aa4fc8c322ad525e46188aea9272a0ca499496a93b1d5418048b386861d241bf8787081a22cc3d8549b8e9e0bfaa4cc769062d525e0148017045a3e82992cad5015200a400b8a83045a0e0480d93251d25525608e81bca927524c13e8fc2a92702a47364f9d9f3a063c7b554918e9e500aa47c25b045127ce05689f2a91b204ca45c7810fd952261f98374a3ff47fc8c35487815a0ec48a5548583d2287aa41c7750f6650ce49389568df3139c37c5265920e49928eac74923a9283e2d39433141e02d2524c0ad0156078425c84b1149220ec414861aa9031f3c2f5547f861a06fa399c7890fd9156e399855aa54f00dc03092a7010d51f61a6876d04360c6aa3dc7890bee1fb2a3cc3ef084151de07a810ea8eb0d4418c547386a21d8c18b547181520854174829496d71dbc092916a8107216404149f387e60db24eec9dd0b9617345b549dd93ba17244f9546f85a2448405b546d8a8a1662a35c75f111d250637d89410bf951a61dd8422a6774cec4ad54678376515aa32c1b1018549ae020926aa8c71f543a25461849a09bc16a545f86ce0ae29f7c06327dd51762b486930665516e8f582a3114d4f4e27293d2914f229c167545780aa515aa2cc4b50e1d515e14680c2a883019c23a9440a8ab0cc412f5441a882254aa29c34f062928a60278a28a85b01dc482942d128a127437a51ed89e247b237cc6f901914fe62b293f8a8a301a48e64937926e1752a27c4b50065513699085009af320646bc4efb802a3bea37cc873128a1be2a25c0230cfa44caa24c4e90912511e0389132a88b194434a544389b601842829441a63a021aa1fc8ff0a0d4b3623a8953263a4412885c06708ee4b34885543d8546448c05a543b869a0c52a1cc30d044950de12c81ef044950d607b8163025d50ce0cb8176a86319cc3368744a85f4e0c9bf542d89ea241447e894511f218042fe81c90aae0344234829f0d0a1beaa15c62909ae141a233c50508ce1422a14c0510899509e19e83028ff31eb435e87f8a84b13649158a8b266523061f088c0a84713ec03b868f22654c2e01e88ff11fa240446f88e910b24c2c21f542189b2141a5c7c0ad0b7e0dac5c7538989c24e22883c4bf220d507e23c93ab27795076114822703e20c3c3a251f18096132c8f8541b807a11ec21e5419808610f29c4c8e921f201a49c480c70aae4e52a0bc4cd096e1b6c2f6541580ce1162a09c2770165250e0c68942a6971e549a554118e76155290bd10126a9247e2ea9217123d503e3a1873b281e12fc2aa540f8e861cec328844b0aa9236e218848311b5503603b940b8862236a9c8d391016950262d79319899a4c62a03c4d91ea52e1e19d8b868a6704ec87341618b921d4c299415982c20c840ac54058f021fa2a01c33d0ee94a2e03c928aa803132c2244a81807e02c454093a2a65706c499553ff8662099a9fec4e909d615b29fdc19b1fbd4fe62d784f10c354fde0ca8a1aa7eb015c22753f3892605ac2d053ed890e4fb29f8d0d50b2d4fbe0328682803700b400d812ea2cb01648b2822ca7db15942cb53eb817a0a629f4c5190a5d4f861f793e0a7cf240c281524990c24922543ca87016146e621891b88c97018426d917310d64f1a117c64b045d4f9698e8088a7c701dc27a8464a53704ec94d53e186aa10825c7cb8f03114f7e2418446a7bb11ec2815295802a4a5252eca5d06054a160c4928503094f6e43188e12423012490853d989c24e229ebc4790a094f5626d8502a7a7072c8b953d184f202da9e7c4c7088d4f360dc812c9e0b1d343ba4eef8bba1d9c3ec4ee98c1e0ff44044cff99fe3ba43318eee99ff199c3328f0499eb133c0dd80c299d70d2409b88ba9803477402e844e87330e4c1cc83871a852ff66758ced17fa0de46004ced99d60df41c18cec911703d401f888b02f133ae5ff8ceb071e33d2679d3cd1a0e33cc1bc8cfea79b4f3467a838519d94f361bf839119d54f2e2fa929a91af228c46b53b782464eda0a0c141027a00ca9e4c43f1516140a9e3c47b007a02129e2c043016542ae26d80c89c4b38948558e26a78723f42834a1ba1ee43e42728a1aa783218447f8504a77f093c17e8206a77b198c23c843ea4bb010c92e53bb828e) (ReplayFast.packedGroup 6 0x52ae0a58332a9530f2c0bd83d2a8f30d2ca3c54a78cce50528d7c4e3235d52963b2867ea513010c4ad846d2511526e21f949395163be29dfc30d044d1fe613f87f8a29b01149df5147867e451a008c0a7002114c63ad853085d31d441744a0f832e283a459c81d116533b6267914c87330e64676537580e24dd2934c5a924d1222e0c7888aa3770d248dd4d9d867636729a4c74926914ce623f9338a62709f4989520f8092483a96ec4f125b91c2e278870a95db028c57642a58ea20a929f6c63d27d9456e13b915aa70301349c0517b84fe45ea9acc34b26b14d9e1fc9366a4670124919523f885648fa8edc04723b550d60269434a91f0cf4a4d5437809e50daa46c3dd291917be27085ee8e670f8c39954278e9e509a9dcc4f327714d761f1935c8ac316dc2b052c780b64b1a8e7c193239d46268c4843ea90f13e40ee83fb01a1478e26791e2a8cf133ca334b6b876e2daaa00c05728014fd626593f4a76f0d3c9db4f998ed23e62a42c65f282951ee9448504a34f469c113547188de4732944ca8b087d06b60d69288a8730d2c212541588f210fc545933ca80711e499e53e78b4a17fa9e3c76d0cf12e0e02c8b82973701345cd532b809e523a994c04d086202b4992c0f9289600ca97ec65121ad4be6245915ca5e30164a1c526f808649bc9bf52e38c5e141a4a1d41912864dda4b5c42b12d5188e02b8622966706b459952c9890a4712960c48f26514aee03393c6a487135423a9414a47316bc96052278b6a06cc2f652218b4a4e4a8f2c46f24b9478603492e2a38f059c05051718d16126a8a5c4e908c9450e27884bc9efb04540194ef989ae18a42814e8584ee254272fc4bd16e710cc5b94a1f88fa094c50f911e9c8b175435d92fc9b4b0a443774d9f892e140a5d5c03b049a51025d3c48d21bd2e8e03b88da973f00dc881912f28252e2e3078806893f11dc24f4b7780b648825afc5a50bad2cfe2e984d7222a4f9a58fd23908912bf6264922695ab01442428448955f094423f803b28852a0e26392c894e7133c9954a55a456056a524c0570a82500251cc0530185287e97c88e693ef169495d49f388e647324f3c477239926a61d892428f130f8c3c4836323c21faa4cac4d10185252607c818291b310c403d91e48c3b159c30e48b79efa072c7ee48318f0e1eca3acc75906010a863a882a08fbf397c8a147a38bea14ca298c10b0b964fa21c3c76f02462a4a174c3950d9e1ec215ec76f024614c2152c39b03fe0bfa150c6cf0f0e0e243d841e9815a0a9440681e9174e0af41bb914b15fa0ba4541837b07020e1c58f8ad513ce20d41508b6b1b3e2e8c4bb8b5f13522564258c3491e090a8605681e9174e0af41bb914b05422bf2174c1e9174e0af41bb82ef116d0af60f48ba7054a20343d18b1f057a0ba45d58831104a2bf45d184b106862354468895911861dd4398874f15aa0f0c8748a8285d30a940f48ba7057a1f341748afd290e2654a4942e98f121e8c58f83dd11b212c215ec1e9174e0a9415e882717550af605681e9174e452c57e8789057a1e8c58f83d7054a203405588b715061f7c17482c711a22abc4b882bb0de21faa3efd04d057b1e8c58f80ad03d22e9c8a58afd07ae0b0c15e88d111861f7c5d587e98f120d8a3efc1e9174e209c15247a3854a07a441c8ba689630f5c174c1e9174e0a94406840d068620cc5d142bd815a07a45d3914b15fa0a9440683d708160cfc1a18a5523862e8a150c1e9174e0a94406883b105229245c58bab143e0f8ca3d41e9854a07a4150882f163d0a860f4883115fa0f5c1bf82a123aa2e8a150c1e910560a920f4c1e9163e0a8455782bd06ee0dfc4f942bd85422abc0f48b1f0f420a9417488430ef60af419f834114aa26a411d82dd05810af615e82e985422abc5d581e9163e0f743c082a5101a02ac31f87a3238e287c17488d112e21faca4686f10bf60aec5bb82c30ade15e45af8da517450ba615287a30c8e203405480ab0fd10a865d581e9163e0f74152880d015202ac15082e90962191c3d187df0fd32c0420547df854a203446a8959107a2e8c3a487748f470d0c1a08ba30b2626a2174c39505d22a0a258c2a503d21e844218b8b163e2eac3c0880d057a0c841a089a90b1a16045af8b7721d64ec48a78966857b0af40f48b1f26a62eaa15ec2a503d21e844218b8b17562c7c1ee88d1057a25c45af948d0ae617cc5bb42e986ee0e44a388ad4857b2eac0f48b1f07ba1e04152880d11a2234c4b88927291a43ac2fb837706fe287c51c8afc854307a458f82a5101a29541648233067e0a843a4875317462d7c2b9858d16ee27dc4d442a194aa0ba44f381e9163e0b2419f82a117462eac1ee87a1054a203405680ab057a0ddc20588d112e252342f8883d03c22e2c2fb8a1e85d307a458f82c9067e0a845d18bab07ba1e04152880d072e102c46989270f66173441e8b8a857b12e425480ad0152070c0de86431e310a865d581e9163e0f743d082a5101a02b405487730eea210c4b08643233a102c1bb83970386279a0f4cbab054a20341508aaf07ce07a419a835706aa0d4c57a8ba31352295450f87490eea08cc09b92f085432eac3c082a5101a02b40558a7307da295441f82e117460aec15b8749068e1bc4198877512aa25c43f587e907d217c4a4241e997560f9c3c087a1054a))))) (q (q (q (ReplayFast.packedGroup 6 0x452aacec43f087a537632f852929b94d8626a93609e973d2c13c8f38ab37065c50d557580e2122c050888f0b41390627586392ae938fe7208e3d0c5a38fa7eed06b0c5a3f72accc1a11da1565e442815aab2b1ea45b35593896e17b2788c4d91e21274631e84e913a156460cb8f7aab1f401c0cb8f86ab1b05aca75558b861a4bc4016816b0251561e24b8fc2a97f52fc21f55738fae1334377556b8fae537297cc07125f147061fa81848fab51cc0974497892e036424b80e500863ef4ab58ecc892f37bc24b80dd0fa9239613e8fa08fab254413f95871d9a3edc88f88e710ba018458d824912a209ac93b818d11ca2b0c33186cb086e4704791923f031e3efc7bd84c1015a16d432095650bce1e843ea87c50a6a55e45b987451f8a1b1c27684bca73710d432b84bc892f3ef46f7895104d609fcac3939b092d470602c830d2ae64bc401681f1227e04c224bc6cb008610dc7db8663223e507c93b94152512239446e88e1092e126426d84d7031a3f147dd8ac321ee24047668fc11cea077436885090392075c3d085cd0c4e3dec7df85e923fa3c8c18691c107a244fc39f8374a737010c14f939b1d9a198c15894151f8956264b887ecab0f25347d055858d0a47b2ac1c13f02e156062e084bcaaff121c89949ffa3be27fc8ed557d89ca22f271dc47d1c75545ea8b8866aaf71db454955798d7a1b42abbc19b03423ddaabac5af271155ce14093beaae3136ca6b493d8d7a24f2a2ed28b08ca5174899556fa516502aab6c0432ad7136ca0f537ba6f614123fcc1a10ff13b8e13e8ee2a5cf14a4973556982da152c2d055678bca26e62a189b8aacb16d40d985eaa9d70c34a754f198982190478c52a9898218e49544133801a04caa6fc5bb29bd558e0dc85e8aac306547ef488b8b52222aaafc47122092d8e02c8b62aabb094c885494f929e3ef2aadc5ad1ce955663df83caaaaf09dc423c66308de211aaaac43503e200ca98dc63f263542fe23790beaaa715b42cb494f88f2253aaa8c7650d01553e3f693af0c61448e8919412aa9b1364aa0552782d615142d0530fa61e4e8a4a7c94f2a4e02bc078554b86960ccaaa3c57f08d1549e4a7954d2a8e3f4c97295272a95433e26b90ceaa9b253caa38fd32a924142aa5c043283d5526021951aaa8f253c7428fc2a493010c94493a30cbe23fc9248228a04b09bc812554589c6533aaa1c54b062604ba45fc6bd117d550635e86f695972b2c36b553da456246ca9e553f8aae07249f3553d8b4e14ac0c985d2aa7709d43d686d6aa73521c3cb8804aa6f0a5c1e95535870e0c643b485e8aa6721dc36b494f929e3ef2a98c407200554be35e84df117953ce18681b500aa04b40988151005a022412494f2aa5b2104211533184ea1eb4998552b87e220222b0c5390ac138562a293cc929f543470a894eaa4f135c82b494f929e3ed2a90c03d283d4bae3498468929f3f0c6f7952725d6141426b84f500ee094c4a795211f8154a613a8fb6a5d737bc9758fc2aa4f4bac4a98fba8ac303ec2b046b789621adaa90c6852a41215e42b88df24214c0698082008b5716ac78e552583e21972385c4310e15548e03b95218aca11a247bc51911ee4fa2a8fc8ff11be48caa8ec22b005a04c2385c70b2685546e26a941eaa0700f475084d9283d4bae97588fe82d305a4a815519878208aa970c32f25c1545e56186d6aa2b0fbc1dd841caa2708541a683c106295446023941eaa1f198c36b53bd8a0a23fc46f8047277954360698e6c95c3141457082cea46701249164a8b92b62a2c919550b8002115aa84c25d04b20ccaa83c1ab0311541609f8332aa070c249cc550182c603dc0a754ff83ae39eaa7ec1b90bcd4626331804904e2507c24c9188a9f7185c42154f1809e0974a7854f9805a08929e6c30d279907760ee90ad856a39d23d3c27521591b563d386d49d3311e474c54f78c4a15ec31053318d7a4cc2a32c4cf28c953d615a81dd21c54b0e21592c2a9e70a3497854f186120892a77c8c5108953b607c81a9025553ae07c81ab273153a62da8186a9cf190c7c154cf814e533aa72c66904e21b4aa71c47908de41da756c3ef083938be237847d1c5d3a662378eac9c2b11e474c80d31c294ab67c185e70faa433270ac47d1c293e0e2f585e90a86433270ac4791c293c4e2da92ac925b24b4789819d1f053c4e4968f12a547088c951524f8032493aa70c5a7032e1752a6fc1d721c600840c554dd899a505c37754dba9b606840ce8f26a9b73f6c0cd8f2ea70b3f840d09008a0d314ac9c2922aa04f41a48134e418c5218bc72054d98c5a4202834c27920d1535e98785049fef38043178df883b7136426a8ff682cb183c30b859a80e701cc0ed856701ee05940a754d5a02e18b480754d38c5218bc8085255899a4952a68cfc70c5a3f02985c0672615533e2d488bca99b0c348b2822702a209240444145828a04fc9cc54cb9f563de60cb8f78a38311ec02c8227045a092401693990262054429480892382506aa64c46d0a09531e23693a28a0718b428152bf83564afaa62c0f9035601641868130a48f16fc92354c390c252e2a60c43d297f2a2c28454bd894a12dc37754bb88d6502aa5cc8ff285552de9c180b0a96b00740188224a96713e40684305860a089aa58c4a1095e1bbaa57c76d062d52b639c873f0cfd) (ReplayFast.packedGroup 6 0x5602b38c13f2cdf183c0f1566d886259b2b35d66b1f5e199c7f548b7916e3b42b36c4e9097959ae33186651f4d28e60da8a38acd30cb4193825eaccf018450fc03d143d4a7621792f525394d8601e94be9cbf4bb448393608f831f0436d87d11cbd482601b92090bdd599636084f724a14cb646f932cacc7132456a4445895a11123f4c8c30fd1598698b93acacbf16ec8da4a87833a2a1aadad5b52841597621892710aca12f43628abeac5f15b42cf51f78146169427291f6856b0ad48714a3989a20a4c51c485790ae4e826a1c34d29311ee611d962e8f6b1ed439887b888270fbc0f3440f842a51ca18fc413063e103a697c82b2c65349e3158fda9a470e6c1c48d4298eb12b4257879e98e731cc6918c750bf634ba639cd2718e617cc63d4d278bea17dc6934d4786f60e541c68d46a4ab10bc3359254ac171324b05565b80a2121403880a09c0f094c1278e06ac57205cb1555dd870a5772b22c341269955a63bc9568aa870164aa14e2f88f238ba459c3d71165590e3369644ac1f035cb2155c786ae583a96ac0f925a930863ad8c208fd30f8c3f455a38b62568aa80c5bd2b8d3cfe0218f3e80db01b4a805367827e4d9a222c42f088925062718940a85b138ca1652d980724b6297dc05925f54b6e25b92daacb31e5425e5657891a45dab2ac47d2b0d594e6518c990bee31a2b28c46f2b0d51b6320946ca43f018490f50f581ea064c87a4083849a00dc93590ef10c6003404153dd88fe3be2991c4db00c24c8c9ee552f885a54bab27c4872819593623c9060a853010c236930ea3df4b24a1484a123dd547e23c951f27ad592e02484792c93199ca5f564780760934043564583e21a3cb06564381aa253a98ec505263a49e2b20c4db2a41171647f85c528412e0e9278b82ac7f0a8c5895231854648c2b13c05b2c4d032e27380caac7b1c84ac34a49891a2922898c47d226158ee382912cac73130432085b50a82179424684470eca45dc056935f0dbe19ea985c6df257911c6238930aa8a311b4a0c45c78cc61af42158a5111be23cc2e39578a3bf136ca0f8001268d0ade19782b6a04b09dc8125119833a44648ef51cba8a2472cb1bc68b0d7a137c37b56358e2e0aeaa8cd519045158ce38483fb1009411e1378277208d27fe33189fe85bb0b745e1563187f20afab17c3f9295558b64088d7eac57203c40a8d80a433010c90c8440ac53229c743d0730cca3a1a453c6630cce3a3a064c8a70191589e246854922a91c3638682430cad541e2df9506977f1f2c5df56258ada166ab11d3f50c461bb42f6467b8ca619eab10c4f70e1e1fdc397561f8ca2486a91bc42f002a007c91b51438b7602b42189142ac3b0a4c67a561ba43a4942a7ec63929f9586647f93acac2f005403d912b08951e9e35e87a6ac2b18fc2115613806e02dab08c1af28ad52ce03594b28cb3090432c8698ac1f20fc3be4c21867604241814bfd8cea4b021cccbfd0732308460c837b183530861c6838118413a9e02c830d045939867538e5103263982b06c6c30cb94e362c4938cac174b3c964560988de4782306d111120e1422302c60d0c0a12f2a40c1970161051e291814701fd4cd602a9334a66f190ca405243a66e490ab03c04104fa4c4c24c94d6ac0b01dc27a9132ac0722240bb4e49815613ec72490e2ac03151409655ff8d8213349a155fd81b2253aafdc77d0b4148863149220abf313fc07655f792ae1dd2afac0c501d92cee59d90e2abe705f40e155f189fe03c2af7c46d231157b61299440abd712742eb55e98a925002af3c03708fe535aaf2c46d2b0d578e02b8a82abc313349384a87807e2a1aaefcc31070a3082aeec7551061576e0b981beabb30a4c4ca551b808e546a878d0f102dd551eaa39132abaf11ec24b55d58cbe14a4226550781f20daca83532589ea120c03b805b086202ac99255d385c639d2ae8c05d1505195e32b8696ab9f1db43a255cd87fa39d2ae5c479092d572623e8496ab8f158cad155bf8cea2dda99cd5bf26723ef29e4c65f2791571613494450cfa08a2477c7930fb91bd637a88eeab8712b42f64a0b8cea13245bb4085806e0c3402c8067220a0214124815114164bc2ad1c0fd2b4554d61a79534ab83075c06853158b76075c98a55bf81b237ba95dc8ff1202218446f8859230e506c08392ba8bb31e842ec4a81833a2a02ad5c4cd2b55279e03389e6ab7b0f64341523b81f2541a24fc06709be127a885c03b04a2442a8fec5a9247647f29e8c04127a147369d19317239956eeadd901c950311cc54055bb84fa3a52adcca6d03fa2a12adbccef193207f469440459e7e394c0228e869e7f010401f8f3eab6b21dc0b745c78b8e10eaad9c47908de40ea85ec47908de42f2a53c049294d45c63339170a50f18a473d4f97831e3e5a440c881032a068478e41b983724a1aad8c7d7099a56c2a6ec04310c2237c058843f087a0634a6e52b1899a4ac2ad8d2270b0656aaad7d22b1e451bd64a286f4ab5b0fd41ba55ab8fae5592a31c7c528c556a66158c551026315a7c0cf81031e3caaad3cfdd20c14e0e9c180b2ab33566476c55a5a1f223f42825561aac23e1a983d3070311483e034920ea7f74fec79949438982390431c885f11ba250aad1c5350a4d568627f80e8ab3f16bc8da4fdf9fbe068480351678a8a459a8a5c0710912)) (q (ReplayFast.packedGroup 6 0x194e1a38f04817f02fc7cc834f293249cc41c87e2817f0bdc05f84228583206c4088c64817f0b040108c49017e36ec1f796a91b920bdc5e9913b107e04041c386530cbe2f4466b85910afe5abc5eb8bd5188a2f746318c4d0eae30025eac74b0d5a2fb45e78bf918022fba329c12102020d3c1c396b117aa0c4c939865309a62a5c5edcbd119ad134e61d84d28ca70d3c1c396b10b2215fc5eb8bdb23ae19e454b80c30ca61284262870f0e512f6e62d8bdb18863174b578c4b0e9230062e4929a97ab0e1c1a794af17a2310c62e8bf319ae382c2c896b497a705ac1604bd197a21abc9294bd198b61ac45f942c1869e0e1c0108c49017e5ac466f8dbb07de5aa46e482f728a60c640b892730e761d8c3b680e10582026c06089fb18be54b497296af2d72311c60085f7209a2f4c5e882c5179d0b061a7817106321db43b1873b28a6015405489fb0186083c04d808d2d4e10c462f40bf823a0702010cc4907de0bdc62783870042129c25b818703163e6454d811d08461db4a29929f13f6434c927402198920fbcb5482f7189e0b0425084a5030e062c08e802101a202fc0e384c101d9117e1c493b4858336ec62483ef070e0b047cc8a9b023a5a3c39d87630eda3e5c5ea8e4b13f62f5455980ad2d7610c4b2f848b01c2165c65f845f097a168cae18fbead77026c62f56b78c523f32ae1cfc12b863ef4a1588ff1232174c791852b1f71570e3148fbc9f2f0bdca964c5f8d3232fa5eac5b50bc90b0617b952d2b860d3c6278c4907de252418c876d0ec636ec6e482c113f6311cb5785f717aa2f743558bda988f319462086ab18bd30066008fbf0c523cb46238ffe98033f9c3148fe48583570c6278c4907de061c256818300420d3c4a483190eda1cec1c380fd0b7e514c60085b514b24dac6dd82f72d6e5a0c1608f972d76108c3888696ad770a640b880e12d71335e66b8c38ad7340147fe8fe908f230d2160c34f05815ade1a783190ec60e1c2cb56b58b925abe6298c510d5a2fc2ae1cc4f18920fbc1a789492a6b026c0b84dbb85ee54b46dd505d8942570a6ddc18d18920fbc6279535129236ec7db8f879ef606547364dbb98920fbca9a82f72d525abc82e8e7502d603ba6d9d00720ce06647c34daf9b5e172c2e68db29b5f36bc2e78dbaa0bb313c62483ef2a6a5ab4b5782f7084641740c68949070e17a41a796b11efe05ac0778711129d5ac69fa91d70c454176a9a816b2d5e06341c396ad0bd2313c62483ef2a6a252409082f7069e5ac426884cb20b95ace4a780eead6306342f48423018603bc8eb93f51efe253c9399669107e1254b5856af831a02a4a9a812105ee108c1a780e1098a030c8eb96af0e2e108c41f851504ce5ac634d8cbead5f108c1c3834f0862121c274883f0e2e165c133944b197e118411e56ad85ee20e4211505d81de253c7bfd05d20de06647bf5535831a54d47df8fb7033e3c8a664ccc90b9e334ab55c4a1094a1882b54c2f7069e0fb420e56a7869e08f40199453009e05c2b52c46909295a8e1f781e299bf0d3c08a8cdead4320546334c5598a631544078c56a5d701ec27992eaad1f0d3cb475593832a3dfa7cbc9490306493ca294e6183de08a2440c4a30966179a429c8531cc222040ce8f969cc3214c7305339a67237da61ec4a72b2514ce2fd8532986f31044078c3c986b30d461f85c9186d5a7e2309694ad3b20fc441569b885e19e2611cc3f18460e24601569987de1432b4bc61f17ae419261dcc3b0d4a1ac45fa4c3b97d61a9c61d56958a4e1e7c3a25693885e5a4636f86789b930fc4aa54d95902a206c6e4489b999a1ac46ca4257868e095c44d877498c30fb4121954a8a1b4c1c0ef44d3987a2fdc3548c6088871b84221850d09a55a3e08e8170ad1b2acc0b84e4b823a071a429d68d10a6392c0cc8e5890a70644429568d833622026e1c80f19a9335e5f586ad187932fe66b8cbe99bf0c6439e80fe99b3198c7544cd799ae1a8435786ab19bd335e66b86a50d52336266bccd70d62370ab45cd3119361ac468756899022339ab43cc610d462fda983d3070305091612082449b63173c2e68b5c848b091411e4c4f87d631261a782f708392f7e2e785cd1b612f661f5836e97af2f5c5ec8c490bf6315a5ecc5f70bea313a5ebcbd917ae17cc5ef56858d7a2bb2623c7ad033e14ac6234c05980e30342e48c04ad0715fc899856c9efb4a8ca57423d82423df211cc23d047158c611d80cf2c6151561ac89fb013251528f3c3d923cd227e462889ead0311cc4ad931727b159fe38482b8acfb1b2425e51f18a5247c2b3dc7a516cd59863828e74a72b118c2328651048a1d1489585bf0d9246e245ec0a521f222f406385a3272927ce03484732cc227ca4a1c5af128542962d790a4acf316d4b3650a58f824aa224bd05d20c2429424b8e92a14b11cc23c90a49a8708546a156778e961dd211cc2390065479e16390e923ce102ab3ac79510054c062f58529031a25aa91bc4f111b6120c91b807b0cae47b28cfc62b27250afe11d82bea22702ac27d91129c4301e48cf48ab8ff60fe431048a99f463f4c9398e6e840f17841df87e2840700ec45488ab112621649804007840e001c1014e0b9b0240bc1298e0a9b03093c1288e209ab335641bc8d80ace71d0c39f85c0ab0310dcb35465b806207d43a1873f0cb6) (q (ReplayFast.packedGroup 6 0x1f41da83b707420ee4101832d084a20bc0f94245949a026c31180c30942128c262824501de01d4b5241f3822a293404d845d0a2a030c07784a3094a129c03a969503e608f2101c3b5076e100417c8dc92a960fbc1018c4f0c46030c26280ef2c1e41ba101c61f18e638f4822824d04060b52233c09700420ee42c8808f00fa0ed41db834f18d6119c62d807f02e2045482a8c0508b607ec5f6825f0886030c74844678b2211ac0a8902f189a119c62e4c6b80420d3c186953498bb026c7024c5b8b2231746358c5a812f0d3c090809702e131ae27f894f013603ba62ec59118ba31ac04d8e1c98d711ac9fa8ab31b9a581c7114c5d98ba12345598e1e98bb4244847866508b5316e235866708b6428c84d894d1d4a316626280c2989b40bc819902d08b61234331902888cf13fc03f8c0508b603c4077960f0c46030c814846703f64f92625c4db2639116e6d7845a980b30146268c4b1a5931362e785cd1a352fb662c8c4d0b9a17245f64c599996334c2e58bf898a3206c4088d36989f411c75b82711d1931366648bf09897172c68f4c498976513a623c4b9096600ca622c3ef082603642124c43812633d4520408f80fa023c321864105ee1cba600d5bb20e52fd68128e9097e759a4212408f80420edc1dc834f0bd2048c0b88021076e0ee42f493b7076a013c047824184b23982047c021076e0ee42f493b7009e048c1da85750a6a16342c58241095a12e425985b501fe023c5f9424180420edc1dc85e90246162c2c685350aea4edc1da83a10bd609040c489fb249d090625484a1009e00841da80ff04822fce77d955513df119462f4241894612a4047c04f011e498a03ec021076a0edc1dc94bd00fa55ac26685870bd501f601083b7076a01f45ee824113dd2f760258994848300841dc83a1076e0ed412094bd030e0fbcaa549ef869e00841dc83b5296252f41208dc900fa27bc5ee969d05ee026404d8cbf18c2290438984c30cae1bba5eec3ef2956186c0f14a4181da023406849ef80420ee41da884104823724a5e94b113de0fbc28b846093df0d3c17b8a3c9137051c07f851f0b2d01f6120802107720ed41a78171061a01f417b8bf30a1e1bbc36181f488c32904324444f91362fc203ec24100420d3c0b8830d05ee097c1dc83b517d62f4c11e83a102460c4451c81151b925a7422794bd29620fbc20b846107da01f2230d4bd0e26130c377865724b232fc2bf852680fb1cb459d86c100fa1c3c3cf84610d1e4ae2227d54b04830bdc4f7832d00420ed41a784250e3a2fcc0498e61276e00841dc83b5069e0cb4212871d076e2fcc049899501da27bc730809b233620fc3888a3d297a0e84ab5844f17ea165c1208147030e075c5ed8c0118862f747394c439d6a3abc7548e8d1847135ca8f4c019e4606748048fe71ff6529c7d5424197d62f4c0198241197d2fd61a78021065a109438e816b17e703c451c817097df2fbc0cb81931cb92fbe75c818f1eed2fae25484bb0ddd2f766d786671cd52f4e25184b50ddd113e264844e822306749bf926d02212f4628f855494c3061c0a349ef813227ba51ec841084927be1798021069e29840b8445b98ba310c2e48c5080430d3c17b8021065a1072221c4a9094608e205fc7810bee0fa4aa7409f87c228f204ac5f707d2522a048c38b10610086b4e8021017e525466f8dbb1b920bdc6278387069e5ab404a845b0952128c25284a7013e02447be8bd281230d3c1c38c4f1b9236ec0108cdf017e5254b5682f7012a116c25484a3094a129c04f84430122335a221c34f070e313c6e48dbb0042337c05f94952d5a0bdc04a845b0952128c25284a7013e5aa48eb89ef0b2217a422149ef97d6308c6088c03058a413204fc46b17a2134c3b68f7d23321944b4f4095869e098489d8095011e027c10d820b13b22f5435589f113de00ca5eac9e903d200ca4ecc9d913b600ca22dc021017e52546dd82f708b62f445e9ccd708bb026c22e4a97909a5a1c62d484d909a2fcc34f8bf4909b1a9c3568c5888b7008405f94952d5a0e1c17b8cdf1b763724627834f152e116c4268091069e1db4a578223070e3df4aaa84b3096a15fcb4a484d93de21344e04bcf89565162048c09108bb1454078445b8eda4664328912b0862117422d86fd1efa12e4b4a4a97869e1db4a57822305ee008405f94951b760e1c22484d3152e44ac4eec7110845226e5fd85f7179d1d5e4ee89e288bf1d343a98c62817f008466f8c4907de0f546e482f7189e0e1c05480bf0b86133c3ab8f9915360474b4784230e7a1d1c3b1876d28a646ac406864324724a7c4fd84b3096e36945e996a7041e038404d845f20ca226c5ea86ab0d5a3314654838919292f565ea86af1ad636a41c48d1297ab327c657838919c9226e44d8bd50d6234c46e283891ae92f566d08d690712343a44dccdb195a0e2464d445f8e521bc45ea845f17ba226c6dc4bdd8d561abc6684bd597de30042fb8bd517ba1aac61dc6ad198d2f565ea8da30d623372600cc0117aa31fc3588c6c98032f7435586ad18d52fbe5f78c010bee31bc3558c769803328c3568d3297df31e42fb8d3697bb2fbc2fb8dab1b962f746db4bef9902323c6428bdd88721b3c8394bd5991a17dc6e3445f9b36359c6cc845f1a192f4e03880912aa51d5e05f82f7070e108c41c952d0bd1) (ReplayFast.packedGroup 6 0x2463c387530b9e00841da8377068e284c1f0809f118e23344b78091101e1ac45eb8dc90af608c445d813b0b22342a5ebc021076a164468b4a139082161c01083b507720ddc1a78c0514262f5a602c841069e45e25ebcc7b149b0fbc8d94a138f0e203c4f7ca1326b524b6420858703d200841da83a107720ddc1a78c971a3a33dc1a38787125a34844078a4d13de027c9ae8c7102e6065c1f781df1d02035421249ef93de231a496c58700420e841da8cf710820ddc1a78dc90af624b41188d1918e20f8404f813b29dd29362c3802107420ed467b81e91a3a1d241dc8091142725b44f7c95909411176649845d18d124b61f8860f188a201cb51950702e11cce03e816b28f912861a385910eea1d343a486b11b1d116e1ef836288874d7439981730be25a8a15ece9b20aa09bc81042459472188c34042419472188c21341f381de316407341e980fa1db4ae341e580d251c208acc6b1ce504464968a131cf1025e7318ea90326394a03ec0970b1a025c09193b700420ed41a7807d082a05c4aa5808f809e090203ec09702464edc047807d00420ed41a789fb0aea05c42c380931cc204540888e9b1b92401c7e782772a960fbc30f8a4c8223045401083b5012e048c4fd93b7069e05c40498e611df60af492795550136161c2ba8529011e0edc1d0815102225a649f18c5e822337241db83a105f2060c30f81e5022224b45eb8f3083cb372430f83b714262f5c74e411580420ed404b812313f64edc1a781710126398477d82bd249e555404d8575076e030c25089ee819b0794794409785ee07cc01083b5076e091409080cd018607a41868115012e0ee41a7845b147a110c3578bec88870264221825e947b301461a445b804209141da83b70242033406184c5147907ce0668021076a0edc12281210186131425081e9012e11341dc834f08b607cc0b5857b18ba31b67178e2498bb4f8c23280ef082a4a2a61cc4a509420fbc1f88624819b07a4010807d076e0ee4066845b05ee3172066c245024200841868097089a033403e8e8700fa03340108245061a229a0f9cc391b1a173c6d041e9811e01f4803824502d607a4066808f00fa07ccb078e7883e703340478e9b18da0084122830d0242025c04783b5076e054406184c501de32040f99020990307a40478c8108fa38da640c47903d107ce0f98d0e83d331b404b824502421134010830d022a0334047807d076a0edc1a78ea9216640e406184a3098a42bc0b58e2903d203545578f0283d338a481c81e9211e09c41268c9b0472097a636c097048a04842268021061a023c03e8c8118da42ca640d0070cd23eaa509ca131c9931be74882711d05301660285cf0b963662602cd8f0b9a362a122c245069e05c4049968d13f60334047807d004239f407080df147a0ed41db83b90e5e105caa58e61210659ac22d4a3d80fa2526420872e848b0d3c0b880cd00fa00841228417082a1cbc230c0e11cd90916230834f02e2024c4fd8097011e00841da83b70772091417b8a3d2a9639844a4845b17da1b3c35786ad1b51252682a8271204111861a7817101265a344fd80cd012e023c03e8021076a0edc4a492e5180a220c17b842507de0fc42308cbf2d161964114962888c3038406184a1094a1184b554c05876a0edc1dc84170c7e3014122954b1cc25a2c3318c6d8cca40e24a4c34f02e2024cb4689fb019a025c047807d00420ed41db83a10772252420b8c6d048b1d8c122954a98db008420b841b069e05c4049968d13f6033404b808f00fa0ed41db83b9197e21042cb8c052a96398418d873d21aa1a4c39480e12c523a94746824f19352526049834f11060bdc21283ef1292060c0c3924f094a030cb14968a929325245028c049293281421283f107de2f6c3978c6f01c23362233cdbd0b9636d2101d4331061033604b808f00fa00841da83b7069e080c23380cd13f65a344a48bdb18da31ae7f3819d1e5125261da83b707720bdc057907318b6145c6029006819b080c04b808f00fa00841db83a1024204541868c7f18d62f6cac7894924765a640668c47258a32fa63fc09905e2098a635c2f718d531be67d8d311a52365463b81751f3d31ae01083b9076e0ed403e80970406119c090844d18d6023c7f38c6d92a2198c69886b1193531ae6028c5d9082145c3974c5b81e257f407644678406025c03e8021076e119c62d830d17b602bc1788bf498b7025c101846700420edc62d4111807e044262dc9fb17b5119e0478c5b08ce09dc17b905498b701f401083b5069e067462d89fb02e231347998093082a552c13e8e611e41316e03e8021061a313e4728fc2989b067479282771e65119e047807d210511763c3809f274e0242101c02108ba0084101834f02e20c342c08593015e023c03e83b5076e0ee423383ef07e2187c5fa8c05149b31cc8024467869e20fc212445d8836220a122ce610635080e3b18021076a0d3c0b5831b009e0264730954b082e220a04bc2f7012d07ce0f9803b1c2d07ce13e8e9b1c2e038c06a907d18963bda04bc59100fa00841da83b707720d3c233809b012e05c418681f3180a116c101825f17da07ec22e862301861314077960f2039080e2c8845b180a026c2bf9025048a03c42468263114e2fb41298dce83e700841a7809b02e20c44186809708ce15fc2c8846b011e)))) (q (q (ReplayFast.packedGroup 6 0x5024e2c76306a20c6a0a6c14d27750b961729468938304e40ae497d82721464084855d1ba605721d9c3b325e524b63a98301116a2144485896f0a5e1cd43d948fb88fe4cf243bc4d925c51d5e93984cf0cea2bf429d85e31b49195626190a48ca704ac097830d0385147e35e84e711f5119e4be8b268837145465f43a7a28241c4409881d103e36fa154c0372ab909162439604847b00dc11e80b2848343c459340c98546139c064423da25e557a111c47b2885084e3528ba483e7135c316850713aa17fa0f4c8770a0d048630b83fd0296201c3a0856c81fb0f9409b8682812319c494e408d88f6312a03ec62f1fc900861a7802107720edc1da807d0eda07a4048808d01fa05c4091830d05ee04845f9824101e2589c33f865101e2145423382bd1c16327464a86a5193d04861a78021076e0ed403e876d011a05c418682f7024207cc055841709a6552c03a823d0caa091407896270cfd061e3158ffc82ff184485d40fd811a024401083b707720d3c2f4812302e1023604881e900fa00841da83b707420ee40bf841b055227bc186821b011a061c07e80ab095212e47da9337074e27044e282c5139258d48a9418784360c34406876d06ee00bc25184b3266e2fdc0c4811113c6277c4f889f513a6270c22f86530b92080a07ec07d13de023410982230066026c010817f082e0d3c1dc83a1076e01f40f4809108360aa44f7830d0446084c10d876d113603f40c3873f0cda298428f80db05661ca228fd63501d9061e44d80fd082e106c3a285bf030e1d5c076851f03ce31d438e861b0cf215d48aa47578e8a16fc20d80db148a1e7c36c8bb70e511cce7e896b71f9d147e07e87450b7e1fcc0f3818689a710bc21a867e855301f43b68021076a0edc1a780a90096030c04684a309a6375c154824489a700841da83b70096030c251808d19ea188c054807d0eda0c349518bd1069e008418683b5076e012c06184a70742023403e80a909464a8c10984a50136026467a80d301c2188c0bf8417012207a432f83b90b2e155c0a38523030e079c97286170f3e2984630851f08cf2fb451e84d30d621aa45ef84668a3f41e4837907d08da1354a6488ff11fa237c474950b087d05fe04881e900fa1db401083b5076e0e841a789ef061a088c04d808d02fe02a406180df0946129421292a307de147c0c381470b2d05fe7368a0501b2008420a83a113de0d3c1708757061a01f4109873301220edc1dc817f125a19445eb85e90a82491489f4a2d808628b42204bd7842624b4088930701fa301453081e70ffa4b94a22417f940a03640108415074227bc1a782e1011a1d5c186807d04261ccc04883b707722ffc0ef969903ce05fc07e8a6117ae1e7c2ba8c3d09412ffe1098bff180a044407f85350bd1301607e81870b7e29863b692f712592816046809b069e0b843ab802113de0c3404881e900fa1db41db83a1077210941f783f117fe009c28f85e90b2e2814088451f8a3e298407f4bff8446084c0c1884f188e044425485ea9427011ca5f4757869e00844f7830d0eae15d403e822304261ccc048876d076a0edc1dc82e1011a284c6238bf7254627044e489c505ee0b147da4bf7886610bc25185eb0aa9278e4f289e32545284e1d083b505c2088c109830d0eda0edc1dc851f01fe298421280d91426061c0f392e5125a19443a28bd70ffa57125ebcc750c35284e28f85b5142529861f794e9030e284e2aa85bf23b91d5e1a7802113de0c3403e8223012207a41da83b707421d5c05480c301be026c04684a3094a10942cb92a307de29823abc34f004227bc186809103d201f43b683b707420ee4170809b011a165c8d983ef07e210543ab884f028e2816291936b030e16fc50293fd25ee5a0a427c22304261db450947578bd21d5c427908694274a8c6248c470125281604680ed148239d4a5984ab0ada148c95149ef80fa0d3c0b58dd6925b552c8cd82468fd30b8452287270e5e13b4387467b8db219ea049c79f16e5024603e8091043631fa048c091024200841da83b7069e210404944a19f7e11760ce8f2288873dec0c78f228553195411e4091869e210417080910b0e01f401083b5076e0e841dc8dd70af605c411182a9088604445028a4d26d5024e17b851702d61094078857b23c6024c0614443a0ba18dc3208c4505ee310a154c0df01c233d40618425012730e43244091869e21041708021076e02445f180930b223042049c021076e07a43588c148123024442081e900420ed41db83a107720d3c1bb859105ee10941ea83f10a2e024c1628bf717ce2fec22187890de21cb2049d05b0886318c6128bf722b208cc46488a305520aac06286f101de03b439580931329110e2218bf9101e2fea221c4430d6230da221c6b1187d0246420858703d200841da83b707420ee41bb834f01220bdc5f08bff181a302c21283f1181e203c3f4895509410b861f682e1084902460f48021076a0ee40488ca11a6a1ac42c88d14812307a401083b5125a0244221857b1a49110e0f48021076a0d3c42083a119fa1e1c4668377149a34dc63c809f118e24442994091925a00841da83a1069e02446498443119a3402221c0210b0e0ee41bb880f0f0227ba048c92d0ea6173c01083b507420ddc1a7878701222334651880f08ba4d6c4b388c312e2110a466c2f71489) (q (ReplayFast.packedGroup 6 0x347e0948bf70b35347625e85510dd21caa68dc82f2325107e1a583b5083d346612183329a2b25cc7564d138992112232cc6590d3210d40194d0f827e5a8a686c4c122cd31be82782a320e92fd66378bf51d3d25e609c897898df2fd46374caf80a24552656ccaf1959342e2b693fd0c4107a631781e923f1341e932942a97e708ec5f94d018086504a67dc4db270533de245868f288d337e12791708deb1a2c37a89e68a6b3e0c956853528c51f3e3eb87cf0e4d3366a0990fb2221252e0ce894a831f063c7bd408384de020a66bcdbf1b8220746c14ccb86560c9c0f34cc982160c0236ec6dd0dd612f2657ccaf1a0e203c6824caf902e204c69a4cad9a72342440e8d3699534bd4b324c9d836a515a534c249059629a4546963b0d4e2a2264bc0011541324e646828f17a5323e1478ea68f8f164c05047bb8f761f1c5b94c8d8f861f4c5b94c858b4a1e9493a420588f600f41024c81849a00ec49d48e3837655aa43dc0f50b4e14ac91588dd11c643dc43d9115270d31fe02981a917fa03ba638c1af050e188a632c1432d05315e1f08365039e22444654c5384961a0c4688253082131261ec91d48e6f12fc223464d8ea21e0c32687369827238c47091151202367c2e84bfd851626525f5c5a518912cfe3178fda96571e94565967a957f18a42d28b3e926b1af4989416f84ee05bc49a893f21f221a4888800128252a8623991cc910f09c4826487784e20934a2d4655a5da241c4ad46398f0e027a12fc23b04bd1546275850f097914fe0678f8c8a7b0eec210453b92664f4a285d3d3039616a407a960310d9115647e942a887f155c2314367a39e221c8ed40b184ee02c47e141d189d616dc25e40b18162197c137826b1f4219d4339866d1f720d9c7de84c30a1610fc235846f08fa11547dd8def24b21d1421884e922965124038871d2256435c7e3943703a2457495184bd0b7e051a21fcfc50cbe19d47dc83671f7a010c21f925d11ba43e429d8def2aba47ac1298fbb1d9a126c27480770d0a55fa29dcfc5098619b433982c30926036c76682bb054643f45508fbb0dbe1b6428b966d1a7e34f48668aa48a1702c432f826f1f4219d47dc83670e263ef222ac46f08fa3eec6f7856322950d9e0218479282a4a2492e843f1f8a3eec4708431120214149d684d71d9a3f0405595ff1f7e49bc22a40b184e609bc13583671f7e3e847db80b10f421f0c3e987cd16e63f1c2858fbd0c5e14f47e2853f1f72010c29d85a3123e06740cb8f7b08f23c8ca628529298114fe317924d09922bf4235852918c223fc48c94e10ba23dec2d292811f8114f631784d910ee50bc47f8f2312323a9ca7081f11ef61d14a6285bd0a7e14ec7dc450b9f421c4c7e2853d0a1613a4277924d1f763b34b048fb88a7b3e8429e87131f8a036c76682a305860aec5fe8fb91f7e02c428a85512c123eea2a8c08f009e3efca24944b0d2e3a9c116940f1e460f140ce852b182514f67d087131f8a3efc6f78515249a0aa47dc8fbb08fa512c91f8ea71e4511565958f2281632faca5e94b1014614f47de84c30e261c743778fc50d761b142a68fb9085602c442f88e913ee3f0431e965d157e3eec2ab846f08a91536246924c8a7b2faca5e94b10a763ee4b0d8afc8a7702c4431886110b2238447f942b1f8214ec294852b1e460c348b2816b1bde11eca66453ba83651446f792e51f7502c602180b126f24dfc0c68f7b1e46468ca7592d5061a3a9c0a292a0897712bc6178c33102a30aa257c4af18ca206462944af902e208462b43678caa0b0c21580431f423edcab987d7095e12ec35d86c11f8a14ec6f783671ef614f40c680b110be551431c8fc08a7b1f5cab984b7099a55ac2f585290a7a110c4b5847b0c823ef21b3c7d72ae613340d995ab244e0d9c187854c86cf0f4c11383d110820d4c1b3453b9f6e1f5cab986c51f420b0c027853b036656ac2a8873d061e50741e983d104ba21041b3c367084915463eb84cd0a9a489a29ec4b70a7914ee7db9573096e3dec29d818d088655ac29ec5510a7914ee7db95730d823f1402180a30a763eec26f80b12306217c7de90f901b628d4766453b9f6e55cc3608fc50d76010c215853b1f82551490a46559f423edc6388fb88a7713c463f8fa11f6e12ec36087d725ca3f146f786391f7214ec57e46398b5e133423e94dd11fe500c7de86550c724c0263fd5731f6d1bee27282a30fce1bea63dc07b0d2644ca280cde70a0131e623c8e8498eb0a448f1493b80c24e84435911083d716948fc87a50c5607ac49d4c7195fa14ecab94c618c5e1422595c18d032e2cac7bd4c5f8992582c29f8ad498bb09447d74c598f861d12624c0a52af931161ed910117d902fe2e48811017d310e1ce810b125930f61a48c398e92520a14dc74d0a660a6c3ba4c3786861d346ce9197139930d6083881d23aa0c8c8dd4c2586ae1df2608c3f12175290652080f0980b0c3402c951c97ff1734887935292631d3428c893092f317cca4689790abd2fce1fc950497db1d541c882fe97bf0d443b191a728e52f5e6109197170d2f461ee881902b61fb44b8887c8e6b1cc439a852e94c30f148d04a3d8272057a502c3b728f127be1e090d293c717ec1f48533291625e6489897882af0d0443f88d321da055a4e4c76328e908260bd8a76828351544fd8209042e) (ReplayFast.packedGroup 6 0x331c2fa82d91b5a0e4440f964522c2235412588ba85b30cec16c936d20ca041462083c71a2e07e4165840911aa2264488855b05fd0b661bb838f06f231046b685e311dd0b5e4418d5306761d6c5eb8b8710fe2d5c4e69355071a0de46d68d171ada1d744868ab7198e1bb40fe8da2853b04dc09d8bcd0b02364a132c3ed06ae309439d875f04ca331c16c842484cb368c35193711b4d097e1ae85932302366c40f8dac824f17840934141819e03b2093c83714d503066d58d7b0182354c0a0834f04be345c093837723ae368c1328dad072e310408e9513187509961a7837723ae368c6a18c3a824f097c68b80c11aa605041a78dab024e350c1e18d3d198d049e12f8d171b5603046a9812712ae249c6bd8d9b104236b4421874920d60ea41e08d6d18821734418425f828236ac0608d53024e25848ce8d7b1b3620841a1825f069e4d34206831f19060f641658d4117e6331a12fc395072636b47cc8c40828336ac0608d53024e25848ce8d7b1b3620841a18141198e097c1328d17059635ac86e8c8284cb097c0a08cc71b3635ec5e68dab0182354c0938961233a257c8b7882106860a7416b84031a7e350418b813719060c646b6837f1b5a1b9c1324319935208246d6839718810c5e1a18c5302bd0b5e208905b07b20b5c6a0429d84be05046638d9b1af636ac0608d53024e25848ce88210686210c373826508220f641eb8d3284cb0ddc1618d3f1a8226a46b6837d188202f414e82211a71097e0a08cc71b3635ec6d580c11aa6049c4b0919d10420d0c206831f07b20f5c1658d411ada345c1d489a9108641aa0a0cd9b1af62f346d580c11aa6049c4b0919d12be45bc4108343069a050410a8d1704be1034b2283d9190635043dc859e84bf0d0c1bb83951ad636b46418769026e376c18c41418182354c1a68d9b1af62f346d5812712c246744af916f10420d0c0a08377062e1dbc2d04141881a0c7c87683d90586057c6a0807f04bd049e6bd8d9b10420d0c5aa8b511e0a36440a08bcd0eea1d243a58dad1b460f54663947d069a086c080811b024e526411c837704ca098403f82c302b2461418f43d586861dd43a58da30e9236b4398876f0d4e369cb1d86511a824c2c1ec82c9228e088420881391a2e23446c988c30a3643a46ba8744828335ec1a18d9b10423c146c883870282331c6c58d170d5a368c1bb83430eea1cc43a486a71b5a369c1d6963b1ada479c6a041419af60d0c4108f051b22048ca3e96771b4503066d58d9b1af62084a488dab1af6366c6c78bcd02821d3c410834312ae25845ab919d05fe0c04080934d063e103464183d507b2350409f82c303ee2d544fd80cf26ce331c0ef8d3703f2368c68b86e3052e0aec06087012219363e0a0874f10420d0ca48895712be25845ab916f233a0bfc18f90ed03ee0b0c0af807f049a098c663414190420d0c5aa8b5106ee0e341c7839106f2345c6208dad1ada26a43c9938b1a82320ca48895712c22d5c8ce90dd05860b2466380bd0dce0a740fb9427020205045e68c211b2236362f191489b173c143568d911b4608849db4d6b872a35ac6d64d8382722f5a6bac7931ad935ae1bd83931ada31041d9c17b07ea0eca6a1c3c31a8508261d782089ad345646b64d67842a50ea69fc2c50592345c6bd83b5069634f68eb8d398d5a368a69bc6ad1b5534ce6b689a91a8134c61788cc69a3b1d7cae34d1b8a8217a262bd3c101691846308949f115d2bd69458468942f1d846124989864a244c2af47fd804e005c09441a59e3a063c73341a38346063c0d2470782ea315a30cd16d01a1184619d949c883f042c083899088370bdc1f8882f1a360ef41dd841f0c320a4c14680c10e5e02a41f882f7105e10941ab832b2212145428b87070836201439c87970f2a2bd220dc2f707e220bc884842506560d4c1ab80a90a2a145c383841b0c22167a20dc703157610bc213841a8e0f20bc608913d2a561d043ca91b92c5d18661f882f7105e10941a9861922121c1c3fe851513123474608913d2a561e543848abb1c92009400e8a169a3b0bdc1f8882f083e346c1dd83bd22121864212835306ae1c1c3fe85151312347430885170b3d347668e84b52695347628a8551004a007457a80a10e72039cb198e491009262600f80170142262257ac5170a2a1544017801d0b4204a45fb47fd87e20bdc41784250652186407880ed0ffa54ac15c94b28ffb1c2459d47078c3220bc17b84a909461294253850f0dd234c40768b3b0e55186668d83bb074620bc1f882f7084a0cac57a86190dfe1c1c2868413005e185455d8551018203b2383c6190e120fc417b882f084a2bd41a9832b2212346c1de83bb0746107c38388070c2a183ca6f87fd1a3a34ca69acf29031e39ca699c703157617ac017801d085e04a468f89ed0d4e270a68fc1110526583c0668fe68ffb0fc441782f7083e346c1dd9109084a0cac30c8707100e185c30a85f115ea0d5c1bb87fd15762b7c4d989f1170204149b647fd905e0bdc68e47078e0e1bfc3fe8d3303c518661f882f7105e10941ab91091a360ef41dd841f2a56201477486190c2a185c39c802f003a347a699cb8f1a3b143c374872e8c331e543cb83f105ee20bc2128af52a56186468e4d31905e0bdc384952b0aa21cac37492ab057534b617b8d2586ae2912690c7612b8d))) (q (ReplayFast.packedGroup 6 0x36c42e7819716e2163c7118b3508de3c6a085c10b110606347e3881d0802374c6d68db71c46063c2ef8e6116d2041c6d58e630eda2e9421c85911a31398e1a7818d09462a4c18d94570221398621784330ede15522efc18d1f8e36b46db8e230802374c25984a3086a10bc21984310bda1dbc8b48b050c8218dc2c18d191ef6177c0ba8a2703c2034c7174e538b0e36aa085c18d1f8e207c7298e4b083e164c569810b16b9394e40e84011b5a2b7c082810b1b56161c5b4441f883e2b34082899e9c9716146e44e499b722cc45968811163938f65988aeb158a265c58c8383020a17cc9b64e298eba3672712c4b3094617ac2c285ec9c17382c8614e23896600bc0c48dc7030936de6db881d102e2f1270fc435085e4f1a1e1c435085e0f0a70ec6ad14a5382e7058b9d102e2e52705c82110322f02702cb8d10422e926edc42f084d374e2178fb89b9f1db43404dcd886a5a6a6e4c4b30ec22fda629c031003a1d946294a85951a28cc3568a849b8f183c5544da3886a10c46d14dc594c62d343578ba8861f10d42178031003a109c33c830f04491e8e1e883eb0849025e3d180969b8337046e28b9d101e2e626e2c81510362f126e0cbbd178220445ca4dbf886a10c438290da83f756e40fc81fb15ad36ee5cb8b049b7336e45e28819173136e640f8813173936b66d68bbd10422e626dbcbc110262ef26dacfc71b5a20744098ee9178131be6378ef29b5f3f5c2038fc89b5b207440f8b949b5726cc40e89969b531e7ca188c929b4f2d144258a469b471c0c34a4cc7886a10c46638b249b431abc3588ba49b3f10d42188ba11096295a6cec78d16e5366e28a8d7a9b332ca434f8b2097db0cdc5f64d9597521a845a64d53896a12ac26e835305c21c3a109cd5304262d026a9c6a11aa5364e59a86a116c1364635386a91691363e2e489e49b17525c17f4d7b885e10c404e84949aeb2d245a6880f16a90ea61d48a9e9adb35b45464d419a82298a6b6cbbd072a2ca26b5c435085e00c400e93731ad31d7c33f4d538d3e2d2269fcd3f17692a2654686a51511350e5468a890d4e28ca6a0ca43103a297a69fcbb1103a2c9269ecbb50d52298a69ccbb51a6f2ef43538a629a672d24698c6a7168934665888b49103a2d3203ec07d1fcd11c626a84712991209625988249a2f12cc25594f6859b0a7c12982cc998f212c5214c8388e6315a629c769045531063b7831c98772b141c28aea984f4adc58a4bf38d462d125e6cbcd06f60dfc5484bcd94ea0e245964b5396a629d41c08ac496a70dec1bc8a6c96a32d44538839b16112d461c0838515212d3e9539209159f1a8c92e400f801e0802565c4e10146460a55bc99f159a285458a82fd22c129ae129893a90f7064443d4a31a22e175a43dc04710f526a63b28678933b13e405585b92cf90246264809090af094423e8856843f083c10f8032931f04e41a4899d0ee9252e1958a30925b399472b81931d5d248eaef83790722309a486c19b27a123be263854127bd20d605685b52bc120960178185075e062a3f0c02f24fd1f6ea3593728a07135c28147b79eee18b47b947a39296263c7af4527802a00642b18527095a119239ac5b728611cc62dc94308e0341ac139905a8c9b497473c460199521324225455ba802437c294865f1596175a29ec27701920a8c00091228a631b9c41987e28a5b1e343ae88250fb50c8e2f98971229e522c19193b089bb0d4c1798a4485f7536c17d8e4d033e39e2204c7930fc10f5683090671da2477c7eb43c38ebe19e21d4cabd103a2ae218cd4f1005a05a218bc74923aa1dd419191bc85f7536c73842e5827e0ff430781e315523c4c32442d98e92206c3ba4161907e058216bc33b020a1d541ce8ace82c3058461242a5906a309214ec3f504cb05ec1ba425f82722e1a0b0c7631aa61d846c8875d1b5a1ddc3bc825f04ca35ec0b08377070a35b41f5842084cb1d8c6a9825f179a0cec3b08d9102121ddc3af8da30eba36b416b839126aa22bc45a8851229e242c18b85791b36172440f892c84bf1ddc3b18d530ec236443ae8dad0b2616046cd8d930632320c3d18915233a09946bd833707b60e4412f840c84cb1d846c887631aa60c64641875d1b5a1ddc2c98d9b0b9216046c98747053a4f2c0858c410f46243c4628b57122617d430f875f1b4609946a083e505b20a941928d1704660b9466342d985f60b6483243198eee1de43af8da30ec6354c3b08d910eba36b43a38319075235ec1f793e1084a0ddc1e183391a610f0e1528cc91a2e14f462043a98ec2364418c813f0eba36b43b18d530ebe368c19b839117da1d640fe810113f6331a18cc13f0b02364c28c875d1b5a164c6cd85c90ef21d7c6d187631aa61d1c45788b510a2230c485896f0a6214b462083a90632350468c8bf31b4e1a8c66343a98eee1d8c6a9875d1b5a0fbc1fa8d7b1ada097caee43198eee1d7c6d187631aa61d746d683191af60e4412f86630f690c669f0837705b30e946b441618ec6354c3af8da31b5a1d4c5e6810906760c0445788b510a2453c8b7890b12de0b6418b85791b3617240b087350cc61eda18bcbcd0ea614a45a78b531b26166428c813921ce15749f486270c9a13742d289230c010b663b18d9d1aa50b5e4418d5306760a740e483db05ae36443b085850ae6223c6cd8d930c3e) (q (ReplayFast.packedGroup 6 0x2de422d8d9f08a611f44be445b885e00740128431049202848c8425f8f023f1c4088dd30ea2116c2ca858f0b12269c2be888316ba2dd412f8ad288b73f1c40881e708b6177c31c8a1716b918e62c2843508621abc525884b0d422d922efcb3d0b0a2cd222dc7811f8e20446e9843908b62cf22acc4b50966007401785930ec62dcc3cf83eb07424d6409589c888b7374c21c87510b26220c2bc899b15922ce412fc5190cce19849d98c2083cf1f940858dd31f8e39242c28b1505ba163c59084391621042e6e98fc70802042c3f288131c9236dc2c7858505ba2d340adcb6d08722ea2085c10b02b62ef47e3840103ce346412f86b11a810fee11a82331a7e36fc1d4425f977a3f1c68c84350862212c117c6a51a7d079e085815b177a3f1c6d68401178a14446d18d3f0d4e35ec6a0415b85ba042c5e28da3176a220c571833702422d342c48b6d02b6223c2be85950e722e144db8d2f02722af45c383d9046e43fa0adcba90d46298a090cba91ba611ac21c8b6d0ec2223c6e2410b9f8e207c085815b0242079c6dc96330e72223c22d41e78242042c0ad8dd30b0a0b742c78dbf078615e41fd87092c663ba440487390efe1e642f88593111e079c15683db04be292c5b2899f045e2d6212fc43914ae2e844d58b79045f0cfc11a813908a626220f3ca47166a2d044cd8b3915de2d1419f82350ea604e428c83d7045d0486085815b1ba6079c090858504be15642c782dd078515666e98ee90b1e0b742ac8a4716821c0c5f945598e06156421c85ab94ae1aa45d045599b262d9212fcdd328d6163c1e1825f0e72223a1e1cb55175a10e45b841219f8e207c6e98435086236e4556812107b22dd41e1946b1106223c4258b8d15a61d845c8833716ba08dc21c8b3d0b2a269c09c921687873f1c22d8db883cf042c0ad8fc7103e079c6dc8aad143a0f0c22dc45b171a0b7617282dc88b7294c6d186a317210f0e1ec8fc7103e374c21a843128d6220c447884b171a2b4c3b08b91066e2d7411b8439167a165422d89a683cf042c0ad84011ba610d4218858f03ce09ac1ca82dd17a616141e188831096164c2ac86cf20ce0f2c2d58439217a2dc431e8aa88b572a8c5088b451592266c11b833703fe04dc622455996c22ac45108ba115ae26ac1ec8237066e116e9aa813722010f0e08581e704d6056c16e858f1ba6007401284310b26220c2c280a10786116c28b8e2e88b72d545238da317e50f0e5b08a211356295c56b813703f22f5a16ed46b1ad5079e085815b1ba600c400e8025005e163c0f389c713b60b945ea84390b0a277a0f3c10b02b6163c01284ab01a2079c16e946b0a2e22c417a80bd17a61cba0f3c1e714f10b9637183c285bb163c00e80250a2e1f1c217843118d90b5e5588439154d0ab651084391429069e21a84311b4d05ce44888a482b73f1c40e8401004a12ac4f88dad1b6e056c5138173160a1e6455483f72c66182440283a901a22e04381813b1a7e08dc0d38a8d03cf145c17780bd01d9069e2008db707ee1e646d6881d172e0dd41d581af15be0cdc62281f90a2e22c46a0417382b63f1c200881d0f0e0dfc0b98dab034e0cfc19b8d4115be0474a3e9513174a2f4c54686cf1f85069e7e381e7034e3f1c6d6851705c61cb20d3cdad144e0f6c20084ab0752145c0d38a8d058e116c46291a483cf36b451383db1b6e100425586f10e061c2469f83a9046e145c0d38a8d058e116c44f82aa834f0bbc05e8a4082e710047e3881d1b6e056c51383db068204dc0b988bb034e1c0c3848d3f046e0ea20d3c2311f8e10d4218869d1a7e08dc11a83a91a820fec16e41739f8e20740ad8a2706fe0f6c463915682b73f1c6db8dad0802207421883fd1b6a371c3078121269e1bc43848b05170234fc1d48d3b0f0e0dfc11b81a702b63f1c2008dad1b6e183c1fe934f1a7e08dc16b813f02e6079c1b280c5119227ec4518d4105920ab20d3cfc7103a371c5828db50e1234ec21881211702069c28b82e4834f3f1c40e823706fe056e4d983410272211446291588217042c0c6801d005e069c0ad88832945056e0d38101072e3f1c40e8401086a10cc6d68db71b4634fc2a585870ade45a44d98b81160a0d0409c83d702b621f446186830c7208dc51383a90e1236d216bc3fd2ce1097e1fe8b8a834f06347e38401003a00bc098812b110636b4217843102d6164468c851718d9042e0c68fc7103e20742008dd30966128c21484310216097c6d68db71302388c0d385ed16d2173c3a98da31eca34fc23786871a3214447b5857709aa16ac5c0944d0f0623da0d3c18d1f8e36b46db8e23103a10046e984311bc2069c56f85df0c82160c7c08d1908da3cb20d3cfc71b5a10047298397066e527445a888d1f8e20746d68de10b8606346db8e23034e10c431b856f05ae3e04798855917013786730856f15be161c5c089b302720b5a649c4391719097e731810b110606347258dd30862324c2c7825f08de11f423c8e551bc203847b14c93910606347128e4b072e3f1c40f84011b623d7464983cc9cc7042c441818d1c4a392c1cb8fc7103e10046e984311cc63d947ae83cd08de097c2c78c939ba63f1c21a84331b7245a43af8b8d0cc6199c7ba8c931e85097e1cb8fc7103e2cf45648b350b260cdca4e8579133622d459c916f04bd398e0c68dd30862) (ReplayFast.packedGroup 6 0xf7e23692488713129c96d433989aa460a117c4c72c4507fe26094fc82eb11e485f410584da4532049c22f05ee00c40ba801d045e3f1c04981051b821374522834b044a0ca41f8967f06721c0c0ff8a5f151a2ae42ac8ade86733f1c04981051b8208bc1f88a45065259fc1a5817509ba10d4218869d071607fe40d8a530d4e2e420bac22f1f8e024c082841b1b8104160ff8591045e0484018801d005e05d419c89bb05ee108c1c48a9507be0fac21083a5084a2b9c4fc812906a604145bf8a6687bf04841178175067207fc17b842306ee0724259802f161a062c1f091a913f20edc57389bb0c22160c0848b708713108c0e49469074620944fc91a916190ce6117841b045e024c17b8339148a0d2c26e83890717177c55c4389845e024c0ff82f7084600c419c838b148a0d2c00e84dd044a0ddc2c18da30366350c1c486a715690e2600e802f025e0e243538ada87130b140fc86a71e7626bc0848b648367262c51f8a371476292c1ef81090c2105d60ff8511045e05d42af82f707e2388c9ac84dd08460ce4a3481b307120ea22afc17503fe144411781211ba628bc17b83ef0846161c4a4822f084607fc288801d0abe57640764587929e075cad8864882eb07fc288822f0242374c00e802f02ea28bc1f782f71296108c21281df03c6253c2af834b2bb227e409486370221157e090822f084a0d4c533832901262f0425a84a3086251a437791990d4e2ee20bac22f02ea0bdc1f8935909ba252c19c94692cde0ea6018801d044a27f45008a030ab2281a0bac22f02ea0bdc52284230696106c1e8438b87e21e641ba83a51c4507fe049822f02423f1c21a843103fe13744258bc11aea1a945dc41ff812607fc6d1838b14be291c3528a5a8717368c6998da30d621aa45d843898c1e192219cca4506520fc4b3f41ff812604847e38bc11aea1ac45334093845e04846e983570126161416e858f119a0f0a0fdc1fb14ae28ec0ff8a3285db324c5ae4093845e048425984a3003a00bc04982ed05f234b45ce81610b2a16244dd85e516e204bc0848f4e85db08bc1ab83390242220c5734093845e0d5c23582ed119a0b7411781211ba612d425983c315ce1d8421080928673233411742ed88d608bc16e81211ba60bb42948439078613746d185aa85db08bc0908c2505f211ac16e83571ba600c400e84310e721d841e183f1148a137440282ed0e3608ac52581fb2b650c961198235156908be085822f07120e2c19c422f82162ca47e3812116620e2c5628755067a206c58e832515522bac1c283a9045e34621fdc1cb1ef50ea628885770c922c642e185910b06265c58a8109139a4fa448588b4864b042c7e38b2910362c741c58ac5067a1d540908b310be218243078b19141a04ec1928aeb0f0e0e142c38997075234642af90e707f5157e0858b29067a243c5ab89cd07f7160c58a43a982162ca419e832515d604ec7e383a9122a23041fd86a5198d0ea609d8dd308de157a192c13b02162ca47e38121166210d4219879922d24b5cb198703075234fc1f28237064a244c34f90e716421dac58a4587821604845988fc71652206c58e86091632183c506813b0be20e2c562833d0b0e2c54873890f122a24c44608da30d1234fa1cfc4311fe10e2e441810b1f8e0484598838b0eda368c6cc8d3e87172dcc5948da31a7e366421794ad04361a9c6a0422f9b4608ba1c4c2dd1642374c2c68b15087216545884339958a0b745908dd3132e0ce458a8439162215f458c86671b050ce616e8b210ec216244478b1105ff1abc52142f3885e10cc3b0855485730ae44e3838b14e10ae61cf838913a5068e3718219084d05d61f88a7a8243042c7e387e502423704179880f1652068c7e3880f05ee05d41f58adf006200740178423084a0e8c1d2835306aa2a344f88a5f044a26cc09481f9175d05d67e3880f15be1e042598435005e10c458283e305ee108c15c83bb13e2062417f8a5f06a6212c6a982e1084a2ec455c83ef0de6289c0ba8f9085ff252c1c283390c162ae411982ff084a0fbc8d48a2685ff0c9c1aa89b3020a527445780fd05fe1a0a305c339070a0fb46df82e117620d5411a89b3020a527445788c30d06027c17fc139144e2e0430581e285733f1c4078b0505ee252c56f838507c61d543c0843308622a3431c8ab907da36fc1708bb106520cd41a9835505fe0ae452f89b3115e1bc411a89710fde1a0c2f881390ada2e0231ccfc7101e0bdc21a84310bbe212c6a98bb10de63f122efca8d15be00c400e8a5f044a15661628a6e85ff0cd41a982ff03f2297a0d1c12102163f1c179880f16521f946e0898d069610847e3880f160a12cc01789f103120bdc212894b07de008451389b3026e068a210c34b07d60e8421041a38f020e2c04f81750e0e232c2fd888d1702068c2e7856f16d1116e25a84b307d6024a179c45b02162cb42ac825f05e5156622d8bb5024234da179c10b165a1f9425a84b308660d4c17982610fd2109421183eb1b51116e0858b2d086a10c434c825f865a0ca48d941e78d5a2ea2090c1e7024216542c78589136e15f45cc888316da2e1457185f30272042419d90e72b2e2452090c2dd03ce04845a641e785ba079c3f28fc71022097c5c685850ab2164c16e8ad70b1e161400e802f025e16145b089ab02120cec5a08dd30af2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf9c1f482d912c2467409f8a11269a0ddc1c88387159104fe1038b3d00422c4405f8b4910423f1c4138b4d07ce0fa41a1843105b2257c4958957124e1d244bf84b3094610a4018801d004a00bc09f85eb13b217341cb87b30c6a18c47f887830f0a135c99094c6827f047c09f89fb148e0b241c943e996922d345888343167a208459a85c91e0a257c4958b3d086610c431885f127e10f9e2d08b11167a2d244108fc7104e2d3421a843307ce0e441bf8ac915de1dbc8b443e7967a2d2458888211f8e209c5a69349189228441c9c53f154502fe5888b3d086a10bc5aa881907ba3f1c05f8b4910860d0c1c983e7133616843b3840d11aa25643dd88a30e9619e45a043e7967a2d5440c8fc7096610d421984ab07ce2cd42ba861b167217cc3df906487cf0d0c40c8f0512c246749a84393967a2d5405f8b49068620642598433095610c41048345166a3c144aa914f07263e64564837915de0ecc3108a1121aa14cc59c439386ee12cc2518031003a009401789d90bce0e3c1c9837d159229e457787690dce10221a2c37700620074012802f13b60e1c4ec838f1591082621a8031003a10cc012802f0b421d9c3a2879315de0de41be8ac91312276205fc8191f8e00c400e8025005e20cc5a6832106ee0e541cb839106fe29e44ec8ac915de27240928b35017e0824508432190323f1c4198b4d05b625ec8ce8975124e1e048758b3526a60d042c6899a85b7523404a85f10be628440a58b388043081c01082f705b60fc441491091b3a1d9c3ae85a085b700841038b3d16aa20e47e38815054a2d220d3c0c318b500865a68093105e2d3404982070042291c16d81a716890b6e16d8b4d012620fc5aa8b3d167217cc5a68781012620345a483471b7e0b64551895507ce562216dcb4d16aa1e04049880d167a0b6c5a2883f16920d1c6df82d9154625541f389710fda02542f8814b14210b6e5a68093034f20fc6c84021969a2d543c08093101a081c59e824906a620fc0d38b490e920b6c010895512e21fbc04a8aa30f722842010d49111462b244cd814300410b6e5a487490126203459c85f305b625dc4ac891105b25244451832104262b244cd93b128fa048c59a42db8f02024c40687ef068a50145518a110de20b6a1a2c3e90bf6522a103c57b148e0d145a48347040e20344208837105a2c445a68b5507ba1d243ba8961233a4ad45a08b870815081e2bd8a47068a2d240498b4d040e164a3f5cb49148e164e3568b40868b291c28b8435003a10cc012883d0b2615e4049899b01422ce45a6834502721d746ce874516aa1dfc3c98aef07c61fac5888b8b05c60bbc5518a79046653bc8744b8b81262d3421a84330eba1d143c98aef0e5e1b9c6468a7905960dec82647eb8a2e128c00e82f7084603c41df83bd018515ee2bd8b49107a470c0498b4c8af709240d387730af6024c5a68207042515ee12481a7086610c44068841106e20b431f8b11169a2d541a187490f020f743ba895512ae25844b88b57233a52343f587ef0de22a8c16d8a110bf62ce42bd856f0ada266c59a81352c8a4d541bb839523762b2453c81011acd2e1e1038b4d0126210458882c9154636fc698440b88160e541c88a7915921b8c45242078a2e128c41b87650dbe1a047e38d9d16aa205c58882f7040e316ca2b8422970b2da45bfcb4908722e92586c99b087226aa566cb291b322c843568cc6956b10d4b494ab18ed21d12553c1951ef52a161c68a7094f72da45b2869f16c129d659088191759229e5e7842f08623004a719587114e2eb45d08ab10de63a82537d4910eea1d345664a5d87ba0f5c5864a5b951a2a5453e8a0114fe295e1a1829a948b2fd45424681886a10bc36f8680931304944c44a4184ea3f0a51fc87b200928ce17d8a9693db2c642f98b30925324a453349db823e27363b38988931b1d9c6ce4989885e10cc2f1855493031d94b48497da04e3a824a4c3ef027e1432494c9290bee27f2498cba50d4e2e82494c5f10be6052c5274915955a210454f49138be217cc0a58b7c921f17c42fb85f31456052c5c248f7a1261a2c84f48a5844223da3a7c74f1149242e8148f8b205e54f479d469d8d3a298a47bc435085e373a471c4350866573a458c997158a2ca458c88b11629233653a839114d9232e3838c3a91933e5484f8efd213a072c50188c7a0a60a8c77a48c586564ffa458c109131d229619e8a5d2921052e2198431029615b2451c3490ee9227e1a4834116511d563aa874915bd2246049880d163a2c542e48323125218c2446c2131b3e2d143558bb0908b27c44f686a513b51fbe37993648fd31fa458c8b8111662bda3f4ca3d132e264c45989b28f8f2ca458283638f0e0f5c1bf83628ec7042c2198431029615b431f94fa8217042c0498b2c8243024c0908bc48beb17d45c4470787220dfc56046cf87ae0dfc205469d94760e4452146899cf21eb47384661886a10bc6b44639896e4cba19cc0a30671116e1f8845a8647204419146118526238a307c75b1991074621981d08a7f0b8c29f460b86762732304c3971869177e2688da48b0f0d24a50455f872a348a0ffc5af03fd025640880948ab313cc67b4127878e049a288c6372b3d137602994ec85b70b6cb1842079076081a152c75d0549123e2478cae884313cc63d40938f42024a20dc47f2b49) (ReplayFast.packedGroup 6 0x2dd2164c2a31a0d0ab61d280c285432af448a839115310996586899e84432ea45908ba5135627a41a18397062d082621a84331561081e06789b484070be41cd88cc827f0894213411d89660ab205fc021017e20bc04982d91b460c7c5da86a5177902fe01080bf105a042c4c6831f04122e1205fc411017e04741c8837f027e2b7c16d8b04827f008405f8411023a0e441bf8395040e0d147e38827086a10c409f870714da103c54c82c90d3a212c1cf413f80420824091c42f11c61e64a56822114e1047605f802108220d147e38827040e04743aa812305420d0c09f89e515a6080c6d882652bee12cc5ab892717da0c043d8866902022e34156c76b17ed09966d8843508661dfc205420386865244621895716ae249c132413f8822008410380bf023a048c1508343068a04fc4af892b0406273c2e684790c69080e0108411068a081c05f811d02460a841a1813f12ae2d5c2598fc7104e1d545f683010202080c2e685c913be0fa45fb420383ee04fc4ab89270eaa3f1c4138435085e10cc3d987b50efe1e0c3658745040614a4213877085430d143aa8b9513e22b7c2e6833705424d342068a2707b214fc55c42a1866e23544698899124e183c132cbed0f661ed43c18202824702fc08e8755004210441a28207058610d42198123055a2b7c19b82a1160a45a43b58ba504ca0e4c1e0840d11aa22645f690d10cd22a343da83af0b86434a132c3f70f3210441ed8265144d0a861eb878706422e941c983c10f6220c415086690b862a345f680bd115e230caed8364878325b44b78899233a2fb421481f703fa26cca2a8a5e87270cdc080811f0eb226cc5ab88d308510c861eb8435085e10cc3b58745295a07dc5f68b5710a2234c4b78429106226cc2e1811f0aa90ab605f811d0eaa0084208834506861dd409180bf023a1d540108411068a10d4217843312ae25845ab8927233a0e4c3b591690e8a1dfca5687b303ee170c5f685551582047c1eb84291321080e977893929c9048e05f811d0eaa008420883451f8e209c21a8433024610e4156877105da2dfc86c91690b9204fc10183c0855b081c20880bf023a048c3aa8021068a0b0c156896d11322564190833717da4d5418081f7020252444d98ddb28aa1b8c5348a5e86c702f462d432195a62b7c1a1813e855b00842088345017e04740918da306423f1c41387550f6a20c436582ad06c62b7c1cfc6a515b50d8e25184b30bca2fb45ab8957004210c4237847d214e38c4a4885a1160a02641d7830e864317241908b94855b07dc6ed412380422da46d186a516c9047605f802108220d14103811d02460e7c176845316d20d0c3a4877512aa2584461919d06c60f043cc82ac88a700845bf874d06861dd44aa895712c2230c493919d06c643ac1e0877f055b0eac660934d05590f06579843915fd0e7e7e3843508661dbc09291690e8a39843bf87f50fe2170c1cf834318710e7e0928e610b861dbc1618031003a2c145d283d70ea21ecc4b7919d085226cc54d93b7078254645468bc3058e2ae2091c11d017e008420883451f8e209c25984a30bd60e7c5ca89f105b62c145bf8ba50b9a0f5c5b487511062048c4b789b3233a10a644f840c873f0084104811d817e008420883451f8e209c25984a31b46238c3bf87f30f3204742f58429073d048e0918e608853114c2148afa88a71d241a1813f12ae249c3d985cd13a610a61eb91d4873f2e544f88b050b9a0f5c1cf89b3113e103446888c30f8d0e7e5d88433004a12ac6328b8108a60e7a08ec02108220d147e388e30fe21e643f9877f0eda02fc10384290a660474549947d0782297c1658a8c8a672c141eb8b95058610cc21889b3113e1034469892721d62da4092947d0b3e297c2b682c925c22ae2214c8e30efe00841a283430e921dd44ab89270f621b2c70f40bf804210441a28fc7104e02fc5de441188220082103c021040e10465948da30d4a2c92207c799172e522429f882488171d141f4c76b04110f9e05e81fa87270084104c6b104110d166d68d9d131a1d94702843916ba20845b442078042081c5ca8da306431a945c8431f8eca3672103c2071b5a20846ce87670eca2e12103cfc7104e081c19f8343113e0cdc52f8bbd13662b7c16d8b050f0e0dfc18f88d3124e43ac5b493b7042a086c54682a117490b6e21a84330f3245a4471876f1709081e7e38827040e0c7c86e841106ee0f641eb82db157a280c54e83970f3233044e542db80423f1c4138207063e10441eb82db027e257c49590dd15ca0c844058a090ec64d9c2cf43218be211e431942db86ee36ea103c20700410b660108da10413368c446420791aa256409f8da3176210c4354846f14be0bd47e5413f9f8e209c16c80bf8d4a368c5da4021840e2cf40108b11017e04fc5a4882106863f1c1048827169a0b6c46a895905b10b6e018801d004a00bc367831f21ba2bbc1bb839714221e6466089d884132c4459e813f169220847e3884316aa0f7459e8b4910423f1c1a18435085e10cc20888d512b23c1459a876704121eec3df904d05ea19e43f54209868a082209fcb11070e2d5440c83dd06423f1c1bb8833169a0b6c1ca839112f629e4564919d081e291c19f8410817f008410380bf027e0e1e4158e29021504fe1038021017e2c4459e8b4910420d0c7e38827169a)) (q (ReplayFast.packedGroup 6 0x8a418e83ad0312518c0884301878a1da418e9499035225ca178c837013e1da42f083c5056e164418f84b3085e00c400e802b004a12ac01784311f8e468432487e30f26163c2bb8625140a1b7c24a8d7b00fe08a4178831d2932040419483350cb22b3452e830113662e045d889c102720f1a180c8170d5a2eb2178ca6714be205c52141fd85960b1454f409f856e10bc2188495056e027403f809f0bc2164418f801d005e163c2c18577025e07f441d83bf0846037c0e341fd83fa2b14573830115bd07f61af802f003a04bc178895712be2d5c8b781fd060604244dd89b3132e0c0640b83008607164c180c8371f8d07f62f081fd113e0574180813916b107f64dd89b3132e262c40b942703fa3f1c29f89aa86031d6c44f860b13820ddc58c90d3071a29fa178c02f003a04bc2f08435085e0f243ad82f1113e042419b887f16ae0c0c18081f706ee434ca5281fa85e326ec4d982f1132d0f265b4859329210cde19b8b29132e2c6419e89c0866f2f2c19b89c113760bc44d9433797122e04178c8172921027e15b859105e20fcc04f87930b06277c4e789d7130a1d6c20883370c16042445a916f076201fc4e0857713c10ec621784310929027e04f82b7005e00740948583083e0fcc3c9873905e23c9417782f5079252d4340857a870714c41e49060813f0adc017801d0252160c20f8f2d058610bc15b802f003a04a42c1841f07e61e4c3bf83b105e2189c18f8431106e163c7e38593013e0e0c2148f271e561f141e48d1f1cbe3b321c1cacd0dbe1cba04fc59716522b1457589970e9a0e0c04f94970c15165e2148bcb0b2e205c5738c371375165e56f8b050eb60c04a4b809e87e70adc2178431092a0bc418f8453106e3f1c1b283f307620adc25984a3003a00ac255802f013604a42cb86e701860f243e088528b2f00bc00e82b7013604a404e82f1063e114c41b8fc706ca0fcc777841f07d20f24484857a8b272dc45b48817162915ee018801d045614c40fd8f3c8a7f1d9421a842f0062007433c867f0f9a1bb492b43f387620fcc7e3843508661efc1b943f388a60ec4178831f056e11ac3d084a3086a0074219802f06ca0fcc17782f5018652d41b98b73191a518c3b387652b0e04c40fd892d1d1a103c72743f3901a0ec415b84a3003a56b41f480c30a7e0fcc1b88c8d101a1cba29fc453004a12ac068837301d602745b98c8d296a1d9452243b1896600bc0c4853f076249fa29fc4b3005e10d4219853f0f7e49fa29fc2f1063e3f1c259802f03121e4c22983650946007406182b708d600c45b987670eca04c41168533191a316c17a859103f6107cac38e4e8a6712cc3f044538eba2dca178c83b077a0bc4646883b23590ef61de919285e30adc23584a3003a030c62d82f1296a114c0fd8c5b2b0e39aa298cb5315d62a145604453886a10bcaa844298822273c1be8ac088230e3c1bc89d2881f14ac915862f18250c7e3c68209056e11ac25984a3085e00740178431092a35ec04d8e2916e6263418f8c53025e209c6d183e903f6350c53d83f70fa232345cb840b081e030c0e0818b07fa05949a2440f857a14ac7a58e4e8817037c0e38a3287ef10c439780df2b0e3a3c7448e4f2a363a2a1f4c6e722e90f1e11a90fe82eb0bb40ba8c26824f02fc1e382dd024d0f1e1e385e30a61049e05f875d1b3a049c1cec1211f8e00841e182ed1032309c1df91ac86d700c400e802b004a00bc92b822510560afe1d5884e84070afc596820315890afe15f8ae3071a2a4215fc3951199084e25a84a3095604445c782fa83472cb4562839d13ad05d640c83c2817f10d42178213073e050c4c080be828710bc17782f50e3e109c70f94b4817f0e7c10980bf096610d42178031003a10cc012802f086205d415b85170e2e1c744218427227e1a5470f94b50b42165c1aa81431a160fbca8a8b6f066604c41d18247019e068a15bc0210862538a156c1af2bb10a861d182ac834710cc01784311082252408e8d1727e105d6109842f02ea238c10d94ac82eb00841098431073e0adc38e8e2f0132128c21781a30e2210d4425865f017e12d4259801d0866102c1fb929f0b3a1684313863f0ada0cac197833104c250c43cf82a102ea030c17d884485430d84218836b08f20fa20bac43102ea38bc0e380d3057e11e483088c705410fde25a84b3094610d421784330ed61554269874529ce190c12e879f07ee210a205c4311c5e0264406865f096a12cc21a801d086600bc080812f025214a43b5818d09a607dc12e87450f3e0fdc544840b147259346b6874f15c60e54562440b8862486474c43f7874a116c20e42b7885e084c21a8431004244fc15b85170b42026470942b7873e084c2178435227e109c218884b017e008425a8433095638bc394894f01320964387859d0b4218fc15b856c87d311bc7b190b906ce3e6a1edca95152229fc50089e314f904fe70f842f0062007409f43d787ae292a14dcb29162a2c64598829b14190f5e52f8a4f14ce27f414dcca505350f0650a89bf0b9e28aa103c4b3005e081c0c2439f842602fc09083938eca2ad21b2c9f913e2205c4eb43458546010c92d43218bba191409042f98c4215b216dc74b131d084e010843508623684109888d1b3e212c3558a5e85b30b645ce85f5145d0b6616c8a1d0be6286216cc5f70bf6) (q (ReplayFast.packedGroup 6 0x128c28a817505ee12d400e81a70eda0d2c14c83b7076a030c3778c5a85330bdc2598433095610c4123c41d065e0fbc0d9c6212c49069e39c809f024212cc25185e50a2a05d417b8d7b08d610bc21984ab005e10c43b8859b034e082406981b3084e52d41788bd903123454310856d065637920d9c09f0ee21ce417b8d7b101a10c43718711288a0aec5ec838b03662b6c3538a3a8367027c5a881b3209a52444b08851049e523a11ac43120c23cf45458f5a8413197c04f8c5b05f6071c371898513be27d44e789c724ba04241cd8e50834f027c259851502ea10c409087710b360bdc6bd8433095610640d38c5b01da1c44a228209019e1884970856c841300c401284ab01a2091c957814a834f106420b83770862027c3b8859b0cbe0bdc6bd846b101a12cc018801d004a12ac069815d034e576438886e30ce606bca2282bb048e0e2c19994ab026a18741d488cf03660d1c192820914de51ec4b08047009223043a78ac084130aec464824f041106ce0d98a62841310c4821903b23c23baa0d3c42f084e0a341874175813e20fc090415d894600741504127803a00bc587409f824e027c28a80be824f0a9471481a71f8e049c16d809f086a10cc28a851723860b74a31802102ea16342b982f3020205745d686af14cd05761048afb163a2dd44d38a5307c602041a0813902ba21f43418233046a2ab46df8b90841329d440c82fe82eb05d401041a7866e049e41981a70fc6082429682db013e12cc25186410a2a470c16e82e3024e0a6406b82f90bce16342b984b3005e0624255861b03c20b6483284291c7a275a17cc5e307390a66018801d04560a6417c4127813e069c3f18515096600c44e48bdf024e3432171c09f0a2a008416e91c314a61abc5c64209841220cc8c0429b92262e42104c09f01ba069c29682db003a00bc195832706a20d743bd87e305360c842f181290412143417785730a625a5a14dc09f034e14b43f1829b0a2a220416e839c8537069c3f18641013d069e3dd809f034e14541cf41a7813e00c400e843105b6145401086e70dbe470c1528883191a4dcc0fd853108de40d204fc7a10966128c2178031003a00ac255802f08620adc235831f013e0a6c0d38fc71c16470c16e858905b6125444183e90456026c0fd8531025e0fdc3e08c8d206e41842078f3c85b71e4c22941a7886a10cc3df82b7085e10c424a82b7034e1eec1c988331af60c7c17882e3056e35ec1c9801d0062069c04f87bb096612ac18f82db0c420bc411483b32bfa0a6c18082f98a6207ec7d242e3803a00c411484350862316c17187190d2a0c0a178c2ef06c50b6e3dd8833003a10cc0158025005e10c417882db0ada052c19583310cb20be21bec36512520dc649886ad0d462ec21b2cb8d1c3a2e5217cc2b7072635ec14d81a7013e0c7c2358031003a0be41b28c5b017a08a4a4c8acd1a860e345738ad30bee281a1b2c031003a0bbc17180df04520c0e4538d4285f357f4217843120ce0be406f849685f310bc3948bcf053e0f5216dc2b72bfa026c14d81a7013e0c7c21784310b360b644e682db03c206a4833849718b50bc63dd883320ca0adc04d83930536069c04f801d086600ac012802f08620b6c2cd856d06560cc432c95fd056e0c7c23584b509560bc414f870f0e52037cac38e9c85e30adc6bd81a708d600c400e82f1045252640fd90492082477c77642f1831a09ac05e82f11d62254486542f188620bc402183392ae23c22178cebb23be391a16dc767131236343c9853105de4faa14dc1a7077e5ab2104c4b3086612ac017843103121434310856d05b241947bd81911e61069e178831f056e12ac21881a70eba20cc229877d0e4a446c19482e31f09069e178809f063e128c00e82091f8e382c1de82f7034d0826178809f063e0adc2598435003a10cc255802f101a20e43df83b100fe026cafe829b0ed2082455a87930f7a062417c8101025615c430d82db03c236cc16c8663159a41941be8afe85f312cc21984ab08623984511859b065625cc17c429b813e10d414d88810f7a26e214dc02f003a0adc04d8129086610d43df809f063e11ac25984ab08620a6c197853306060fe4455856d05b20d92181c29b065a0adc04d831f1af620e41af802f003a04a421984350f7e0bc40158025086214fc32c8bcf08161ca214dc2b70136027c18f8d7b10720d7c017801d02520bc4afe8433086a1efc25984ab053614fc18186210ace49fc0ef43038062007411582b7013600bc09482f12bfa11ac259814b030a0c0c1b2d0651ef628fc7984303896600bc0c28f7b2b023b340e58a2085370adc04d809f063e00bc17895fd00fe10cc21a87bf107220346bd84b30956186c14d830305b10a6e25984ab0c3600bc832829b060707840c487932292166a14dc02f003a04a4259818505361d1c39c876711620dc4214429b885e10cc204855508520a6a178c7bb05e2027c18f8fc71c160bdc646842285e30adc6bd86e7003a00c436f8229094611ac3d084b3085e00ac255802f086220cc22987c1191a1254152858911063f1c3c9809b025607ec1c185310af6103c81b42db930a27c44f082db13d1027e41b83e9056e0c7c04f82f106050cde21a84330f7d0c0e0178591003a160c0958a590946030c3b484b3086a00c421988370b1e2ad47e383651af6) (ReplayFast.packedGroup 6 0xae0918121013e024c08584310a2a35ec0938165017a04fc3889445034e048428a8431013e024c0858d7b024e059405e813f0e225114339842f092a034c04d812308d6047421888cf0062007405e8225013e024c08581430966197c21a8433005e350c01588430b36052c8b485570ada062c97081a3200200c4218947b0a0a000402388fd11d2115c7b492f12151068e21888cf012600c40d1947b0a0a000402388fd154243e40fd92f11fb107ee2188f5722223b120d1c8c9118e07f451b402b813e024c08581430cbe00ac012802f0c4e20b415f9061209a52fc0008fe108622a843068efe82cb0484235865f024e063492e842f0862145424a809b1af6027c049810b0286048c08e84b3096a00c400e81a30e221b8c0b29445044a07ec416879f07563a4c0d3cd430126027c6b681a70d4e290c1ca8a6283f7027c049810b0866009425584311086166c0a5856d25c2034407641a38242145404f80930216050c62d4127824210bc2188515092a026c03f8d7b013e024c0858143024611ac08e84b309464a7c018801d005e04ac0938577034607ec62d86e3044a091c10988e2848f027c049810b101a277c22f89e113e22614295898e83f7048404d807f0246047404f8093021620342518435085e007406180d328ae49cc45286790e8e1ce445881fb03c20dcc1e08429116d07ee259802f2509068e04f809302160474090846b0246050c28a842f0862125404d81270c4e00bc00e812b0966128c94f865f086a07ec10480c328ae49cc45290630cf2068c39c842906de47041b942099d5e284c72c41fb8cbe02bc92e8c5b042605963398b72824f00bc00e812b013e024c08584b309464a7c32f884302ba052c0c2812702221932093c4b3005e061404f815d0126128c00e80c328ae49cc87288a520c6232c0934123824211ac04f80930216047425984a3253e197c25a8031003a12ac01784310eee37342ca857d0b1e048c6bd838705ca1c445b9861b044a233c0b2812b02ba49cc4e48b8f03f63abc72c8207808e51ea0fdc04324ba51ec7ce4165813e12d42598093070e042c3bb8b730f3e10c40908dcd0e225114018801d024635ec17282250b1e15f4255861b085e12542ca877b08d60474406836b0756059406984dd03c20b641ed9065034e403c34584311fe5069e049809f176a0e5459241658cbe063492e84b3013e024c08584a3253e00740178653013e12d4259879f0956186c0bd82d91d39048e28a8121813e024c0858435085e02fc15b87770e3a19e208ec42f086a44fc04f809302161c742178435227e1b2c3b585290cbe027c049810b101a00c400e843308620adc2c58d7b092a160c2c4857100fe210c6d191690e221b8c5b982250efe1fcc467811d024a15542e1812102ca048c5758993160a0e5461e4165813e024c085880d179a1ed44b68f4702c905d604f8093021620343a488a30eea0d0c4cb41658fd2227c4d988b3132d048604f8d38823b027c15b846b01260f3c21d88e11202141483082b9179a2c22049c09f086a10bc018801d024205940ba809305ee20fc05f85151af607ec3b5913f0cfe116c371822506962dac0d3811c83f705d4049883f017e14546bd846b105e05940908529096600c400e84ab0ae2186c103818d16d625ac115820903f63ac41f3904083f708240188175012620fc05f85151af60074090820716d608ac0b284b3105e12ac2b8861b1f5a0824090852902ea024c41f80bf08d6081c0c6896b16d60594259882f095614542b8861b1af607eca5382f1017a1c4475e420982ea024c41f80bf0a2a35ec0908571105e0594104420782ea024c41f80bf0a2a04842b881651af620bc103820985b20df40b284b302ea024c41784ab107e02fc09084310a2a15c430d82f7086a1a6434a83310e22253c209420782ca12cc04f84a30bd6081c0ba8093107e02fc0b284b3105e12ac09085710c364202103c16502ea024c41f80bf0a2a35ec018801d004a00bc1b285cd13e22f540d9c6ad138505d604f8175177a34840904175813e04843b980bf0a2a35ec531817503ce14546bd82f7086a10bc0188433086244fc371876b0cfe125422d855529e2069e978841c82eb04842598165013e128c2f58b6b0ee602fc28a8d7b14c610d421785430d5a2ea433c86e3296a19fa0b2c1210b0a160c05f414b8b3605940a5415d82ba2db44fa85cb173105766d88d8f13bd048617b8120824f12cc0178185094617945b689f516122e6451591d315c504860908d25017e366c0908d25013e20bc6d180931a71048604f81211082027c0908127107e02fa093c42f08621454093809b0929049e28a842f0862125404f84b30a2a05d409382f71af612d40d381b316e61e7c1d0809f096a128c018801d074605741128c5b09a61bba0d9c09f0966128c2f2851502ea049c0d3845b02420bdc6bd846b096a12ac218916b083a2dcc1958329066a1e7c12382990412034c0d982071f0a1ca437182a083670bdc2598433095610c468a81b28543007404f880d0056009401784310d9619641b28a7b06e22a5c2e58a3b14c6107c9d44209803a00ac012802f08620bec10489f10cb2213214cc09f096a128c00e80c318b608243774247896610cc2558431038205ec0d9412785ee12cc00e8433095600bc218812f024e0d2c12341a7813e)))) (q (q (ReplayFast.packedGroup 6 0x48408e8151013e024c085883d0966128c00e8025086206342e685eb0b120084050847d08de38c2017c121012602fc1c3802b013e042c406877716e61dfc0938135005e2dc45b08a4b16da2c544ef8751067e050a017c093023a049c09a802f02a20074095809f021602fc41e815d02460adc3bb8b730efe12cc1c384ab0afa186c25185e5101a05043a9813f16322e244f0834102870e5c5ff4141978a27d448781071ee504fe09a8127017e027c049810b02460adc21784310eee2dcc3bf849500fe15f408e883d070e203409f8b3113da224209fc341147a21f443f8323124e27e41cb90ea826b027c049810b017e20f4093815d085e10c409182b7092a01fc2be811d101a2c745ae8b9916ea27943a98519072e041c297898302ad049e04f8123056e10bc21880bf0afa024c085883d070e12cc25185e5092a12ac30d84b50eee2dcc3cf812705b2027c049810b017e20f4259838709560adc2be861b1f81049e015809f096a128c0bd81e101b2034c4a781c3075e1bba091c09f0126042c05f883d0966128c2f2802b086a10c428a871700421a540914121813e024c08580bf107a00ac25984a3086a10c442581210bca366c010812385da048c015809f0042056c218846f1b2617247f8412380562d9421c8ba0824310d4218884b023a027c049810b017e20f41c3802b0b1215cc010846f0242048c5da8b25172225e45be4123804211bc08e809f0126042c05f883d005636543508b8d164225e45bc4121975a1a845dc411d813e024c08580bf005610d4218811d0a2a1c5c0108695024216344d586a1135d04860918121086a10c404f80930216047438b86950a2a008439180bf107a0e1c01584b309560f0c13280991556160411d861b05ae11bc71a8e330de60a6c16c4123823a145423e8020824310d4218809f0126042c08e87170d2a145401080bf024216344c586a9135d048621a8431013e024c085811d0e2e1a5428a8021005616ac21c86af1495047604f8093021602fc41e83870056203415b85950afa16244db89a7137626ac4d1899f0ea61724191878112ce198c3d740bf805610bc21880bf0a2a35ec24a809b0246024c0158acd017e14546bd811d0126027c08588431b46049c05f802b024215c453d41218126227c05f842f0862125403f809b0242027c0858843026a00ac09f4135813e024c085880d02ea0c5c4af837706fe0e5c8b78a3d134a2bdc4f08a190f323302090c02b013e0482093c0bf085e10c424a809b0126027c08588430a52052c2cd807f00562034093889f026a257c258813f86e2297a09ac92b22de027c049810b101a10cc218815f02b204d409b852b0ada28742f88630824f02fc2178431092a026c0158122823b02fc21784310a2a125404d8d7b00560474091c9b313561ab44c5411d817e145404f8d7b00560474090ca6303ce2ef208ec0bf0a2a160c6bd802b023a2d845b486ad14950476049889f017e14546bd842f0862125403f809b013e042c41685830aee190c08e81c90c4e00ac40684b5094600c400e812116522e945e08b81024604fc4e081010a56042456f89ef0dde08a4afe8663024e430209fc78107ba10d4218887d10fe25c4493935705d21bc4546869505de02f45d881410fde2ae2091c01d005e04ac4f881070b9e3cba090c02b01262b3405f85151af615dc0158121149e1ab45bc4121817e10bc2188515092a026c2c1812312ae2d5c9aa8609124e25548a78753013e024c085807f1af600ac40685190272263c2ae81010a5604840d98220824302fc28a8d7b085e10c424a807f0136027c049810b105a160c2bb8643023a072431f862708d600ac40684b5094600c400e81210dde08a4afe8ccb03c2049c92e8ad7041206bc18a4127885e33fc3318e5f2189048617890d30d960ddc3da411d805604740908093113e027c085880d026e057c442896102462da45de8bc113c62e02091c09f0126042c40684b102ea2db2090ca21144e1ab44fe411d813e024c085880d133e26cc4cb89bb1346295c4c3408d807a0232015c02b0cc202fc2358435085e19fc3b6876b0e8e52b4213865f013e024c085880d003a00bc21881430a2a35ec38886e3092a5114101807f013604bc08e88cf02420f2c1e9880b108615dc458829d07ae296c09182cb28f6011c0248f3a8247027c049810b101a10c41eb8a5b059640b447b81f915b504868308207046904760178435085e00ac33f876b0eda007433080bf0862145424a809b025e027c049810b0966128c213929f0dc6050c235811d07a60a6208ec02b0cc202fc235865f031a497404f8093021610bc21384350cfe1dac2188515092a026c31f859b0ace1db46bd835f10861fec1998231029600bc00e812f00fe1b8c1018711288a12cc251929f02861d1c406811d07960d840908d43057a048c2958b69162a292c55b8a6904ad048e7278e57294e396a090c02f003a04bc03f84b3095610c406981af0246049ca0381210a0a012447e8ec327123d02093c4311d8e3d647b191e11edd048e21880470242048c09390c72172478484d4127813e024c085880d0a560d9c55b8f8e82473b241b38f0c824310c4a3d84d909aa136c785411da0c208d40e3804701a651ec26c84db1e0100ae04f8093021610cc090812302861454015863f10861fdc3f994310e51) (q (ReplayFast.packedGroup 6 0x18bc49b93d4813f027c7df8fbb1f7213547db8fc32a521eb4331953327ad027e11a80c31f7613fc0778fbf1d9a3dec123801d00d2135436084d101523edc7dc846d10f63c8c0128fc109ee12f42db85b92a3e5a04010933b1f42155c342829f052250c438787110c2a20043028fc700da5424317809e804b072c01242479ef609ac5ee81c1003a09ac5ee818d00d2135436084d101523edc7dc826d08da3e849eb968100424cec47e85570d0a0a7c16282c721f2286c9768fc1039213dc036870f0e22200430284231f8e54243178cb2847709d43d684910ab508d606182311f963f544f98ece8463030c7668fc51f7611cc8f041db83b63b347e28fb91f763ed451a8907299108be2948abe844b1e741b94221a3e21402109c04919bd06460098dee8273547c7d040c38026034c6f7408b8a4a50c2042c1910a15004e009803b24f63eea033c03b10ad004e00982c31f76135423a81391f42022c11280c3237e256c92188fd120223a442c937d0aae084c110896326224b340c6826b04fe3edc3518067010a3b3422180ab09f616d49af95a3176d08860458e6c818711d44ad890110b23efc7368963262206340d0826b1f6e0214250408b9f76004c1618fa10272132c06a805d0506030c11086f1031a3b34118822f1f76490c34689531202216447f808b00260b0c9fa852908ea02f4791815525b108c67dd80130272035476682c309962ddc117c65f00cd089600982210e2a3f0a033d39d0caa0f94921868d00ce2a844a9890110b224144248475017a0aac12a88a1011233ac35c42219f76084e0338aa11f8907ee3148a8682cb4abc30c41399f7611c47dc40139f6a3eec5d58fbb0442059400981fb09aa11d41098e7d1cd6254c921890511fa2404456884911d221649be82532bda1a34044803902a204e4726854f22fe4f3432f8e710d7209d42c38349059e0b54ade887c844311d401b81fc84273eec0b281fb08ea254c48088590426094caf680890072054479191e30a9e06dc982917e84273eec4a988ff14a2084c0b2801303f63ebc7d995ed00723c848f181b722fe09ac32f86430dae1e8468d42138026203427f872e8027004c7da420784a208120f3c40705a9004e0098bab1f75004e0b28fbb03ce3e8c00991b11f91004e0098e6f1f4600dc03384d508ea254ca20930f12c651ec47f890125760924135818d0cbe237c42c8b831e49004e7d1805505221d5c8f194651f92081c7928f7b014e03d400942038e22416a009c06709aa11d42168953288251ec47f82490cbe004a0f3c21302ca3eec0f38203006e00e4735927d1c99084e0b28fbb0426088401c820284431d5c0548f2115a2153c0db917f088a08ba109d5ed040f00f401c8fa718ea3ca20b2cfbb08ea05941098207175639bcb038fd2840f08847378fa31f9e3f4c01b847512a64c3c4b1890104d609fc0c68c4d10b2081a110cfc312a623fc43091391cd9084e7dd931f1f6a3eec0b282132bda00e47e18fa11f7e3eec4a988ff14a2132c7918c9d1f6e09d43d686d70cbe2dda109c4d503f63f24a908fd283f707ecaf642099df23f42103c0852099080eaf68fba82cb059403f95f083cf079caf641fd81624c3a0f3c037007a39ca0d9c1751ce505967dd931f03ce06cc7dd847500fe07f4101895b2bda094c47f890511fa240401c92431232212442c86870112081c36084ff052219d407781f902ca1c44a69420782a23eec23a84d511d24df437884d101521b2c2168f2116ee28e42a484dd0cbe32a47d28f7b0d723eb42d394cf0332161c31485d50f0623d443f4203815e1b2c7dd847500fe13fc7d188a915fa06340778529157e05947e841fd803a1b0426880a909fe3eac939867515fa03bc2ef84fb22260594388853726d217040d7920483cf3eec0f381fb807a3ee20f3d5ed08e23f220d9cfbb036600ec88581e683f34fd429484d10c461bbc0c685d8836706cc2688fbb00ce07e401c8aa11f6256fc79a41f99f76019c55081e7abda3f520d9cfbb00ce06cc01e8aa11fd906ce2388fed2aba3f220d3c1c903ae48047bd41a38e7a17020c5cc61080e2c2a0bdc81b198905d605894d682cb0074939829115fa19d43ab84cb00ba1b044ce85df0e22486c53081f10459057e06c93391bfd057600e80f900b600ca0adcd4b1ab6205c6ae4159a3ea47120abc1cb09ca065c941414b81624f120a1ce731fd245f47944141815a16fc5dd413fa2965124960848f25fa04d62ba965a825746ac80e4127968603b2092c01d21765964403412388fe1422010c4d50042256a090ca8f1ef502f632a9681267604ec05e411d8c2a42ea085c7cf2ac902fe27484bf09021194b0b8462817b0f948ca409f9a5634a43518c988127094c6fa4031806e2994b09402f84f6221a015c1c1037e02f41e5401d803a374a012c6291cbd008698b8458803b027c049810b086a10c405f883d024200bc2c48021056e1c5c34a8d3d003a294c3548b90803b009408e809f096a12cc04980bf070e00bc3b08b730f3e00ac00e83ab139100ae0178025023a049400ec121005610d4218809f0126042c05f802f0b120adc38b8695004216ac0188121003a00ac115809f0126042c38e9580823b02fc017876116e61dfc08e809f0126042c41e83871b92275c4fc857302020d044f081390be62f42012c0bf005e) (ReplayFast.packedGroup 6 0x4a647e78fd10a52488479241b58442011426a8013016208c48d582db08e607f462b8041007e563c0da8fde85b7011424891ab0442493494c82d983b63eac5408f20846337f423981fd008200fc6f68a0b1bb1087e1188fb4803b007410f42d7803a2672162c01d0db90afe00e8550829300740a4414d803a053211cc01d04710ae600e9112856f007494042a5803a57fa150c01d25450a7600e9368853700749a1428d803a4bea13fc01d252509f600e910c84cb007455d4257803a438211ac01d097900ce00e803281471af4051804104fa4d0456e885f10c21714a97423184423f142398aa1000207f20afc49124990116022815f044106ce13b8fb482bf55247dc4045844206cc02295e51fd501160d98013008a37d40af87151fd904ee91e8f7a808b11b4110804502761f5c11a413b83661c5409d4195a9a6402a09dc2210366011409d80d9067206340ca823104ca07a2118c28904b608c20cac04308da13549bd81950e3e27cc7708ed9284a3b02118c04d2b1507a67d889f31d9504ee38a813a83673f0c0098025008a0884118847309aa07a43eb82351f9206cc7e480b118ae535c0c68041007e3e9c794828f061a1c4418c87a307a508d611a826b285108d6a6e88ff298d07a626a82351f923f9c05881e91f4e315c63581972b1a3dea0d9c4d51fda325c0d94235808613540fe937b06723f3c294818d024206745cd8f24846337c41188df482eb39fc06c8174808b01147dc415f81b227cc7694045808a088411a95e50e2a064412d80d9009e0a1419c818d02be1334021846d09aa13fc9d1937b07be23fc294802903e25374a0b9129256213f20afd59913e64e1209dc01309fe057c09d8dfe846b3ed4118c04308da07f20cad0090a563cd20bac9f31c8501160128013032a05d41188e731bea3e9c7eb804501b209e476984732ae108c60ba8195004a004c73682651bda3e9479080d9033608c20bac02502ea39cc7e48fa703b749ac430825682eb065426a802508da076c79f826502ea3e8a0edca8b1cd506567dc823503b6004c11082651bda3e9406c8ecb159606540d68f7a846b076c0128013046a39cc6fa8fa71fae3f9c06c81a11da64f4443084732c3108d60ed8013044208d4132c667251108d66f68fa51f5603640d0823195963b2a110c0251cd9076e01281da83d339cc02094d683b739b47da8fb91f4211b492f41cb926648f2012c02501be064209dc9f31ba901b68d58fc8804b3ed401280c309fe03bc025806d28ce58748d58fbb1f863e84af78fb880db009406184ff01de46ac7dd8fb9018600940ed823500da3edc26780a9027611b426a94c711fa43e49768fc303922ccc9de8f2282773dec00e8a4100d2531c47f88fd1f86294487c92ed247a07247e093430c761aec36a8fc680db13fc077804b1f72007405495ff00da0a449399465031a3deca6388fd013f286c7e0406d95163e82012cfb5013e030c27f80ef044208c401282351f763efc26d80691f86132c1bb806d1ef606bcb0886231f4209ac239865512b65a0499d80210d1a199412783e511fe241409d81e9112622b4424800705aa1ae419e9145269901b62d38069085a136c05284ff08e619544ad933b0042072c47f829f0d0a3f0447986bb2c4100967dd8fbf046a01b401241b59e6656347d7406d835e3f0c7dc846d298e462447f88fd1f42237c87c945724564bb425292bf1e4500967df8f7b046a3f0c2d38069085a136c0528fb908da0094a63934723123f0447f88fd053e3e8427b88df11e643e4474828d24561aec97685ef27b23c8c0e486850aae06d4186806d0e1e0c64a1b91e884430ddc02580c3015228e414995d9031a06bc7bd827f04621b043888fbf04423b547fc84db0c5e141c47f88fd1232286c13281f88443169c37886cb04420a6c23984d512b610b42d380a711fe23f444488f311d2473c90085ef07c21e2c32791c90d7d0a6e26a85a701523cdc317847312b6140447e852914364fd46548f308443135477084730c5e088213fc04b2bb206bc7bd80a7031a0a4c51c84d10186076c3888fbf0b4e09fc7f18ed51e563fe426d81050c5e50fa13fc47309aa141426a85a7014e23fc7918fb9020b14ac215891911be23cc2eb91db0d764bfa04fcfb5018613fc077809f020a3efc11a8fc31f7611cc26d84cb0a0a23fc5288fb714821eb436b865f1765095e47f895a820b3efc11a8fbb1f6e11cc52084db0a0a23fc5288fb91f861eb4a87409f813e030c27f80ef04623eec00e84d12502095c3608fbf12b623fc48c889309a23edc7e086290922482c13f90df1e463e8432f810484ff0a4433a81f884af0074268928104ae09fc7dd42998a56174a13fc4731f7e256c7db801d09a24a0448288fd124243e4474871125da4f647e394d31f821ea420385fb104509ee4838ef884af030c76a8ed91da63b6c2368ef911fe237c9158ec1035249cc7658049087a14a411dc16b09b9076e06181da846b030c766409f818613fc0778235013e3ed412b8f7b01863efc2d3827b1fb208ec7fa427b9ef609ec7db84730332169c03484d5085a029c27f895b2676008447f88fd053e1a144798a1b0d7658847e0427b8b4e3b4476e823b833208ea12bc0c31f7e095c7dd426599523fca12bcf7b1d9a3edc0cc85a708e6091c3888fc6813f027c7da42478f52))) (q (ReplayFast.packedGroup 6 0x50c38880a909a249c42dd803b08f602f432f94bf28f6534c51240bd88f6050c05484d124e216ec38886490e2a108c02282630b7e00ec10394bd2342481405e83c91b020f5c3338cb5194e33341c695a687af1924adb8c912b4e0bf43db43c9a9a65922103c26b040d03ee2df85bb01f6014c9308c47258a551a1e3c715008a03ba03ec07d1fdd081e33382068783120ca0043bda48e49c21d6ccd310263352104c20924a10e7e203862d16450aae12986b4841313241a485bf2449080e2ab85fc82870114095c71501e1043e46d8483002a007c300406d8b4e06641cf404ba1fe2952022cfbd0096034c022810f009601b40958e6b0162008426b92e51f5904ae09580ab02863e9c7358fab09922b541558f790a520ea47d6414389f61b041e0901c821f0d8c022901e80db036480c40458096034c02240498092199c24d404580264b9402282090082043c036413588d63be2036c045009603647e884792466238448085030405011600992e50412004c022804b00da09bc03580d916260a7c73a81c91ef6122c89b84210ad2078c193826125f2050c264813515a901b61d6804b01b201b47e743ad8412004c022804b075a49ac43088ff10be43dc2e180d916260a7ca158e7503923dec1e4920109922b542a48f30875b170c02080d91ef60e0c1e481210e66169c43284c915aa44548e8420980264b9410442ab80a20f72104c013008a082402483bd1cf5082615585c31cf639cc2648ad5090a14a41d492990221043e1d6926a808b012c08784fb0d82004c1e092e501b20f241e3804908f2011447388e110d224040a582091f9d0f1e1e38e7887933f9c7e48e731fd2530c93541f583ea0d2a025c04b1f790ef6333847909ae51ea025c3bd09e60f2402583d701be3b2c76780490cce11e4127849b0d0a0eba1eac4d101520a4c1ea43db891644da1ebc04b0273136c09c43af8916511a025c3bd07920ebc02591ab1da5012e0258ed2875f0ebc8d58fb887ab1b048dc84f307a70d3c377829d06b90ebe1de83af0791012e36084d1015246e402583d307ba0f5a1d7d2e500960f6caec818d0e220f547bd83df1fd20ebc7f743df94721b0426880a92372012c2798071090a0ce689b842106710f6e97283da87bb121430043db87aa3dec1eb8fe71efe3fa450d845487af1b0426880a92372012c2798071090a44dc21095e9067315a419c43d58d82134405491b91f720f4e96892c8878701241e1434b809a0d2a1e4c71501d90f1e0248e7b078711e4a498044878313241a492c8877b0d8c1dac01320ed0eae80f83ab1d2d0d761ae85c10a424baa1d9d1db12360a621d8c8ad24450ebe26d862d14364f0a1d6c86311c20112007c2fd0336003a1d5c27920bd0ea631485a51bce50aa1d1c62b0b4a41a21cfc7a9126e4cca1cec23904c10c16147830487370a748d043978f861702087c4cd0b6a0ae2007c00f021d0e4e05480ea871721ac9e94387a242079a083c10728310e0ea408f7a86fb02bc06280e8867b1324360920d0dde1c4419e4371851e0c348b2436b8e821ce42aa436783a6075404785ad2a120c121a7d4ad069d0d9665682cb1b0a58b46c34363843e3ef21aec5c10cb614940194351818a039a1a7d6730b821cf433f40fb81f603e42e0434b815a03e401941a3853a068c3ee4349815a4b4411a43479c0e41321a1d0612a623f3219fc767067b0a743ee43398cb60cde01983358a4a03fa0c3c1871ff50c96129905286470ae416b8734862b4dfc6ee4281815a03e402e8281061a0c54aaa866f26c50c5e248854916060c5c559821b02e90c861b4879e863f14dc22443178a9205ac0964315aa0e154ca62430f895e30aa181d43106030a3cab942ff857203b217cc8551e290bde294859883fb1b140fe42f38d865492155ce95039f46ac74d4173855605cc0e742f187fa0ad2177d38f29710bb63d089190ba10ba607c812e85cb1eb4af58aec85c71694314893728550b760cf906685b71b1c4dc42d98dde1f3439641cb80d2072a118c0d91de508860d49272843f114400941bb89ee06ea0fec5b9046907a627c95c083b70a3c9df41bb8b721b2411a41b58b5e13e411a41918fae0a4cb0e81bb006a56720bac019261102f626e8f0f069e5262053c0a72619028e2a4816b0035011623c922c804b197c0b7401380263eea010c04308f2535a009c025008a004c0c880a31cda0b0c8d5817500d211cc4f9895b26765a0401088ff046e155c4308fbf26fe124479180bd0a9205ac19a8ab30b32167433b883d0ef905d606c8ecc8147009473680a308e63e84b038fc281470644022802500261c5406c817503d246ac0da80a308e627ccb0390128147028c76e41b5892246ac0ba80d9253206d44f98fc4836b3b645408ec081473b7c76580a31db1004e00984ff004a03b2009c21f09f608840228025002613fc0da81db1be201ac8d584911f9e11cc4ad960711fe3e8c430937f1e4a482c2a4915d1452129c559825904364664a1a82b306664acc59d41db844201140098def2356076c11881fd15023c8a0fecf2f08e600fc0fe4231892201ac05884d502d615248ae8ab3043604b40c68c8283b7011400982211bde46ac16c8221008a46ac058816b03b613542398c57031a2be4a6541b5843e02ac1108045002606d46f88fd300a246ac24886011a26) (q (ReplayFast.packedGroup 6 0x164388811f0fbe0fd41fe84230d9603b404e809903ba4f8c9cc812d0c9215cc016822d0dce053c098c1f920c1047e1fa80f90456152c098401b806a01640958071028a070c05680f90696236400d811f054a4be49099508854b00d409586c100b205140e180ad01f22364af991b90dd2089c12e848b00f908ae07c9247031108166a683811ac105a60b48d591ae505a60b48391070a357a0b4cd4506fe35220a2c16904b209741998071028905a602c822b005a07bc09481692519058e03882b501d9053e4918c1d1836307c4598c18828b03dc2b48163028a053a0fdceb321923dc493790b083f34194835862d061d05b602c88d906664a2c2b49291029d050eabb8e5d033e3ae2066c0cd19e6157c6a783811ac503fe07f925d216e42d47b084d703f5048e23f84791c5903fe75f8eab1d72374401e949a81f730fc60183951851006e00d943516b503362008d4719e502e63148fda80fb52ac945913680930c9c3be404587f63bd201acfbd00263e840228143006a012403e829319ea015c05482a5019a37d203ec0fb028602a401a804500920a9470780b90e2201f4127826d019a38ac1cf8e2c81f7011438a80491c190336a8f84d71c3101260a1803500920a4c67a80570e2202a41528fb929a2592a05cc1432bc600d2024c47f028600d4af18143015200d438a82a51f72094401d8667040a51ec26b906504da415a01ac013078e01240228ded00923eac0a1804901aa00d423f87110152134493884f3052628e436082ab0a1202e448282b7037605b42db88492a46242c342868f04a61ad43a2865f01771f4c37740b9828600d4388864900920aac23f80d5008a098c03b8fa304a603ec38882ab05261424482884911fe246405484d124e20ddc36086f10172015c0fc80bb0cbe1b7c3cb879d0d72334c66a8cab101e1e2205cc7110556246405484d124e2168c1498a390d820d3c1ea86ef01721e845f885d105ae033207dc50911fe237c51c82ad00ae3ce49158fa6806b0d8c0248035203d01ce3ce836e806b0f1c02480451c0603ec38881430152134493887150b6e06ec279804901fe01cc01a902080e702a402b92cf067900d602480fb02861c4415584d1015206ec93882b70e2a0114131822501fe11fc21181dd0b6e13cc37895230d261a3c3828703017a1d1473a86130c0e01cc3bc81c102462654129803506f60c2c06642ab8c5e3eca091d029209a3e2c43d8f3a81ff4084135847f2032094c7d2818b1f6503ee07d8049008a380a07dc14301f603fc31180a909e6015c19e84d10d820d2494b81c081ff01248108143051603fc13580fb009211fc1ee81232856141426d8eec8247241447e88ad21f2408c09193d31f11048e38882aa81ff01240a180fb075a0a2c23f80a909a249c407f835d04a6048a1d6c6291f59048e135812311fe241444488ad059e0a7c73a81c91e4248047bd92d124050d7682690311e76067c55f8529078103fe94b80fb80924084022871501de03fc02480fb203a11fc01e830b0c5218bc388904a8617530416bc52b1e7103ee03b81430152134493884f30d82014c07d83d281ff012407f8faa85573b9477380c31de103fe13580490e2a11fc38894d30a1224144568fa31f4a3ecc061c25303cd012600980450e2a03bc02281430092030c07f87150526134436080a909ee08d42db81bb0e2201dca9194bb1fee1a14347835d0e8a1f4ca5e865f0a122414424824f0d6903fe06180ff02db011438a8ba301dd03fe022871501de01140a1804901861c5413184d10d8202a427b82350b6e06ec3888293147201dc0ee95230d0a1a3c3a287d3297a1c14381865f23f61d7c73a86130c0e44dc23582510b3605448848089074e216c82d88490555030e0098045018637e4022814300921c5406180ff0e2238fc0b683c31c2105b6b258e2a8187004c0a18049008a1c5406180ff81de120c03b8057055a02a42689271147203fa061c0c31fce308c80240c39f721c44a69803b08f65922024c04500921c5407740498286030c0228715009203ba03ec4791c21012616b8ba3008a1c5403e82d71be6385c388804509e6548c342940d08d60d74136824f0316012471640738a9601cc1998779061605b42cd961506bd0d760228df086731c440d142d7808a1c54077814300ee02a4268927106720b5c02b8483252e03fa19cc4f30286134436083d705af011403e8df91bea0f0c6fd40fb835203ea0b2c3ad196503fe279833880fb01f41e340bd83ba13cc349870502c901f60a1807d017a03fc90186e30382188a103c48327c503fe94b807c817713cc1ae407d808a1c540a180a909a249c405e807704c613cc3788711040e01f40ee82d70b6e548c0e0842306da1a14349868f0e0a1c0c96281650e8a39d4195860701fe311c05d877904a20dec4978f7e86f72fa45f38bfb17c20dec2578788840f1c440228715028602a4268927104c613cc211807d03ba0b5c2db95230d261a3c38281650e8a0c2c0b6877906bd01f638887150286011405484d124e202f413184f30d820d3c03e81a3040d02f60a180bd07bb134427986c107af0d2490143c980a606a44ca40bd808a1c541318711028602a426892710b7602f403e4207840e1bba07dc07709e603ec9239423277215fc2b884dc80fb1924211825100fa32cc6d78fee817b) (ReplayFast.packedGroup 6 0x13cc07d411b806a006c0759643008e19cc0d18035051e013c038848b25f2108489b80a10ac6051c0b394310e2a1f0c3ff836922a6213c1e540fb8916026a075c035008e006c07580710dd6129427986c10916108404d91370ac650c43ff832081d7011c01a8327065212a4245822a808f006c023871501d603ec3608035051e1bbc3e187d32c861d142db811a81ff1f4c62c40eb8e2a011c07d8035064603ba05ec5b70e6102ee1a98304808f1c443248046812f13cca2e404781f61c5405d8097006a006c38883770d821bc409580a924e6015451c80ef24e206341d283bf129630442ef81fb0cbe19d43398d1d041a03ac2358047054a02f40ee81a504a6024e83888111036339a023c0932006011c66a87891955024e049816281d758149f187050a4239d42aa8d0f272d024e02383250349011e0758093297e00f40238dd881d737c49b08fc8812f1c4432480fb0e2a02ec01a801b051e1c4436080970dde1f4c3e1817f0246046a04bc6df01f61c5405d8145097200d400d828f01de01dc04b87410a4a0a840fc83ca812f006c01a828f01f61c4438a80bb0ce6051404b80ef040a01dc51c84b90cea17042aa879d07960a840e28147027a166a04bc03500360a3c07d8715017603fc0a287110cea197c0758097061a0f2c3ce81f9829e0dd20a2c0fb0e2a046e36091b905720e4a05dc03500360a3cb2186c1015a49c42de85bf248e50c405d40ff8e2a00d400d828f01f61c4436080ff0dde1f4c3e1817f023649c4091c5c10a424bac0a2913b044e0f1493980f08237005c0148513045222e49a240ff8dbe1c5400d81f901f600d400d828f0e22048c93886730e2a03bc08d820501fe087410688c503f50816441877d07960c9c3ce837483f328e40784123802e00a43ed89b0812f048c04b41dda9a653620d2ce271c7238dc1d18de282ff220c4478226829f0fd485640ff995a047c1d380bd06ca0b2cb15881b1b1103ee38a84d101e102f605e862b0c5e427205ed0a10c5a426a04bc0ff012e2fbc0d28e6924de3c7a04dd28b25d20cca00dc0352c8613cc360801b01521344939829124e202f407d82b70e2216dc0dd81c128621d142ef83130ece026c04c916481f7006c01a80bd24e61344054964309e61b0407d8711038219240d186730bbe026c3b3875d0132227207dc03501a613440549271052213cc1e4822503c203ec388814f235a122c2798071288e1084514870507fe4a3410740fb89a202a436083390bbd02f601a80bd0ce6006c26880a924e20a44939964309e61c5407780770646068c0e082250e221b7c8d6811b03f2192406680fb20c241ac7ee811e82371c24ae690ba81f74e34a35877d03ba2d8a05ec01b09a202a4938803500aa0a4493984f30d82177c38a87a1053a1c4404d9205234222e405e9363045a2dec08d81ef2276459407d415b902a35e207dc6c10e2246b438a818d01de07040be827d1cea1924382817f040a03ec1058fc702b60e346be4205840a0a9441088151a1235441c08d64854b06548014205854a3f1c10284070e650a966828cfd06f233c2105c0fb04161a7c6b783811aa9082e6b883811aad05fe830906505c63f6a098c48b08c9006e38a89dd0035022e038804f0066022c938401b841604ac0388035009e006c098821b2af605fa0e2c2a1066a49c2098c20b025600d4027801b0ce61c54b2184f30e221b840d181c5026251ac9ba422b82ce083e038804f014244dc106814d2a11082e105871513b9082e105812b006a006c10d92f8841700d4095820b00e2006c0e1834b041a4be2105c12b006a006c33987150e221b8c18c877d026300d4b2186730dc2068c371871101da1f7c15c8323029e08943248399026107ee0558077066e0ae207fc0ff03f507e608b82a083bb0064a7c41a3815a0ef20a4cc0f1816205460340bd95564bac2be842081371b9c372839b044d01f6210807c803702f400d812b00e2026c89b85810132071c17d8bda81f733e467783791a0502f636080fb0dca1b9c01a81dd0256013c00d825d144608b401491b9013a13cca2387110e2a05240d180bd01d90526279803503ba04ac12e809d288e1c1412c87152ab603b20a2c5210a3a166a07dc01b038e03ea0a1c1470065007601a820f01da049c0558149003903ee38887150846006c0fc89c90e2213cc095871503ba359c04e94470e0a1c0c07d8cad05f605140a1904d072a318c40b8c66828b30cc618880f185d050e1638c15103a305a07dd06b028a050c6048c0b0d5603ea0fcc03502561c4400d871509e6108c17d80ed041607e412e809d288e1c1438180bd024e192453b816d20c241ac59f95a8841703b4279803503f2097404e82590b5a5984a2341f980e200d4027817e83bb00d4095804f00e205fe24580a0803b02ac374801d066a0ae2091c1231c7642c20b6c9231832307c1bf8c1a82c741c46e18cd0829f13cc38183ae828b1c04751412d98aa0b04b508c62823713cc381817f08d103de0ea82b4803703dc01a812b0e22006c38a831300b24be4105807101da026405581dd0066192408d9574823f335cb158dbd102635fa07bc12b003600d41848715023e13cc076812701560acc07b816c823f00d418492f904b2027403e401b82561c5400d816300361c5408f81c303aa03b208fc01b0e2a04ac97c80352c86))))) (q (q (q (ReplayFast.packedGroup 6 0xbac1af419f899219c40cf41a989064f8c2b4960517461bc402d8549089a19440d4932503c60cb434b41a989065814378805b0a921134328936f1ce901ce1b7879b00e5030676680132b421bc406082870c46063424190df280214a41d48fc1090606a446d40c18026568424194010a5257a426585c3045e4cd40c681c1075203047e04281920a23ea119c0f50a763f02117caaf1f41080e241831e833f49641a4409d9f8a3ee404e801317463f0424193e30aae0ac473a81c902e6249448193dc826b18a426b885f10c223e447f8135040505ce26b862927cd02767dc809d2b41031e1408382813b027426581730026067c06392c71e69031e00984db08fe141447e90f927a6132c96380c71e61067e009819301ea14ec0cf900f0906236c86f81a9a3da01ec895419f8326136c2d3847f0a0a23fc48c80130906500429480c70ba61c64a6941739dbe132c0b98013258e3b020b9c0130326120c23f94010a52031c55f8eda818f120ca0090df099602a48f681bb2c3d02760638f7b013a004c27f8173202631fc79a4173899613fc00d92c71e6502760098c71099605cc8098fe1033e0274241900f280211fc117417398e2132c27f801b20ce067c24190df280214a43b5853708fe2afc13f900c818f3dec06384cb1d9a2abc7918fa103524cd2063cc711f6e1eb40cf8ecd00c2136c01c847f273a1414625944305c608cc47e815321f2031c1f281728183132c24184f10aca437ca0086770a6e030215cc4db2bcd0ade3ce82348567068413980b510ce21945619115034254ecaea82e48457135c11542ab84e64492152c27714590a6613b816f016509f6397801b0e5909be32f9218842711bc109425d84e600fc0cd946e84af0a8c83d422d8cca47e20a1c4652896050a0d1c663034505be0b78866841710b4105422b89b63c42114c26f049e032210fc21f00ae2a0c828422580e20f6a111c21f20a105be4a2816e8237542408d421d9ce6564c7eb421b807a088a10ac3fb018d083e29494f2803b168400e859e811f10ac04791ea841b43d47bd401d8a360072105c08f146908163668b5e801318a48414003800600241774203a7c654fc73a413382a204ca01ac02d006907ee24181f9a1be5004b02865123e507760388575028e095cb2d41c591de44b4b0241a5835203e4996416f8d7a0a8c273816f0a7a1a8c37b408f90ea023a0d1c04304ee545ca094187807a11eca3d416990c223fca01416785c20fb478b415dacea200c3cb823482b7006c750414589ea01dc3f384d70c5a23f40a2942d11f20a7c3428e750c0611a20a6c01b1f89051627a80770c5a138c3f3890511fa50b44a288f90d0a46bc234849d040504c617e890d112a001a095c75d02fd01ce039836d015a08d2093c80910060c9c39c877c8247137c37a4121815e048201ac019006904660b58316821f13345df40ff815a057207dc66d05e503ae2a29562818302b49ca40b980b2194a04ec10f246d026623b8b4e811f029428f408ba0ca02e4830407d8e761cfc3ee40478182056c6cb8d77102e030200dc36300363eea022c73b0ef900d6291801d829a15b200dc01b25ca011200dc01d0e2a1c4401a801b099a590c36080470845007638a91530d8200d42799643003620d4022871500fa13340389129237216cc2d894310e22022c377822504d6177c86685a3245e122c4dc9447226e1c142ab8e750392007412482150ee215e4047816929a20d0c73b905320da0b5489093c4811f418483281f320d50076360801b099a13cc022848b288e1c1437780350bbe01c4027883526ea457400e8770811716cc2d894310bbe03b203ec715006a006c26696430d82011e18094670ce6433417f40458e2a006c26680352c8613cc360804522a644a2022c03500361c5436080450bbe03c2022c035099a590c33990cd2bc20ae48a8401b808e4b94360803500360114045809901761c440958649008e13cc170808f04b601f41f78126813349cc1df85de811f1c4414786c1044e076c927888314b20e841db85df297a062408896ae8117006c02280470116023c01a825b00e213cc04e8099288e44dc07d852101d61b9493882b901524a3a075c70501d503ee01a96430e0a03fc075c035051e13cc36085df01da049c1b3814f079651fc1e7408f89e6006c0458045008e01c40988035051e013c27986c10916511c2b1941d0e061f0c1b494bd0f3d022e01a801b008a011c147808f09e6048c12e80fa80fb00d427980712a12097412d86c1013a511c89b807d0ad61c1409380a909a258442ef839724e1011602392e5006a590c023867301d6068c00d828f0e2219240458c25008a096c10d825d041a252c21283eb07e21b7c1e8867300e2013c360848b226e158ca18879f188e226c08981192ae90116279808b02461b7c1f790ad07da0fc41f5801b082a00d40758711025619cc61286492c86011c0d1865f245e0ddc37892f9024e454c9399271031a168c022412b854a07740c34045808a322c63e812b0f11011609e8145008a059a0a2c14502cf3cc41d99004828b135c1fd850711fe246476082991db104f67f483fb1da504ae6458c89101e321a091c035008e013c08dc071091610848e3408b806a006c14780eb008e046c12d821b041a048c0959153011504ae3e183690795048e01a825904ba) (ReplayFast.packedGroup 6 0x13fc394405380a63ed202dc12126ed014e02d80d500b6014c0048067002613fc00d8fc500da1c7c23d8fc703be4cf2036c01309fe006c0a0406780123f0caeb8e6c80b73b3402d95a100a60024045828b23c6133c0338055266a51940c68f7b04663c8a033c28b23c611ec791806700da0644ad588e10c4e24049ea406789b611ec03393ab0321019e7bd80671f5a021480d408bab42002404582830119022e00480532b42016c26d84cf007a478c045818500aa4cd4a32818d1ef603d429d941f20190616004808dac82086a045c4db007a507c799406d899e16d40d894650032061493f81c90bd6189c991405b80a6568426780a900b6062400986370b5e46d43858e210269016e0cc801280a7016c06a8ecd03f213fc046801b00b60024104805309b600f423d81a91e65014e27f801b00da014c030847b201a022c77c8f7b11fe0694480406d83aa13fc00d821b007a136c23d80131ef6159420d917303924c6c80a862f18c201b4480937b20ce2164107421b80ce3eba104d641001107e604680091dee13fc00d9641200d075626d803d08f64c9c0e4864b22e6054443692e709b902360468ecc814f24642d38e45014d04dea538eca811b002402d8fbf2c8202348098137007a136c23d8f35035314ac9bd413789fe31fc0298bfd031a28e423d8fe11ef6169c123871f202d02360048fbf00c2136c23d9403083623fc10d808d22e642ac46f8255049604dc153804a82d3159445e405b89fe002402d816908f6006cac341698012016c27f801b1cfa39e401e847b0cc652fc31787191d01016ead0805b001239b47df81a91f8a004c0b4940303aa077e0a28fc083ab1c7c7e34169802600f40b481d72ba505a60b483828353422c7df847b247e00f426c8f332806529c47f8faf26f621842949377070653147ef405b8012575ca8140098012016c827400980b600240d441c5833e050a0d4c05b2be1002610f800900b641520ccc1a90331016e02d8dee8313133c054829b037618dc36389b914e5004602b84cb0906080c00890de80b7004c02d800903123ee20d4c1b12a02133c27885650c6e450c67692df0711066626780a909e215942d78511026a08d44b983fd15ea077c19886568313015c5418fbe80b73ee402d81891cda002400984fb015613fc00d8077090644cc0cc81a9200e16d437e935e835313fc00d8483284613ec0558fbf098e150447791770b6a197c95e935f0bda489c35d818d22f62b1c8c3419989064f8c2b48557056239d40e484fb00ee44cc5d184ff0036078c1938199200e150447791b722ee05c48ec85a10c4e40347bd8f3309ae47f20ccc2b11cea120c9f185691746078c0a783272d46508c27f801b1f7e23bc8db91770cbe375c95e819904d60f2c8bd41899f7239b402d800900263efc27f801b090623bc8bb865f03123b747718199964e219c561933f2bcd06260cc847f0311066647282b88313018427f801b18ba313c9254141899a13d405585af03fa08d436186370aca26e4a04863880b7016c7dc41358c6e4fe202dc0132b4202ac00484f51f7e04d45d18189028200dc2638199236e2a0c24188ef0a82016c02e960527c647643288e75225615a495e8329065a560c0f185a1244e189c9fd94b683331364867418989ea02ac73e81419506120c47785410a4e19c492a41359f7e39b4ae881350d96458c477865f048104d623f96071f61016e24181c480130024111805b0012413a02dc0090b8613fc02d80ab00ee13d409a801b09062e8cb0293e30ad2158c0c495f10996015c86f940103f2477433b938d0ade0a740a08bbb11361e7401982a10422188c01596a32cc1062624184ff2bd203c209ac4ff026a06220cac1991ef5062627a80770156120c07880572bd2050a09ac4ff0e5257c402b84cb09ea120c101819f21bd030639d8f44813b1c3489682d8811709ec9e9405b966e00260048dee8023477433b814080133ee404e80c101aa3ee404e80c10026004402d800909064f8c2ab9605174606a40e4808b026a05ce3148fc0826b1364a10942f11fa3cc447c817281174a1c73d942100e727540b9400997461bc42e180730222022c73e81350012403209ac03709b252da07fc79b056d022e24193e30ad258145d184f501560624ae940739746170c039862f0c52065438f900c80e7022c26c80ab09ea120c9f1856300e61364a178f328117120c9f18563174613d405584d9250e39f4039c4c90512067c2238529243a141c92886ef11fe168c176405b8a92120cb0286f100b611349f18569174601cc07f81a880e71524241805b089a4a5cb028ba30de24c943788e7d201a00dc1c1912d0269004626c85c309fe01cc35e8483174658140d481d505f60044a109287011600dc3fc401191fe23f4430801083ab120c9f185692c0a2e8c378805b0a92113407fc0ff03c60cb489540ff890613d403b86f1289603fa0d4c6851cea0a7caa68945050100460e485c3230e00443448f7b05c653fa039c6f10b86120c5d193e30aae06a417d81c72ba6072403988fb11fe23f443088f9230e05cc75d407389064f8c2b49605174613d405585c300e606260f1832d0d2e195cb39925080e7120c92684f509924f8c2b1960500ee02ac2e181d500e6067c22584470032151c9c68575243a062418e82090b7e1a442d6920705ce)) (q (ReplayFast.packedGroup 6 0x400d80131faa02c401084d725ca403a001c06509b2000c03980108007002400180d91f69000e03280af09fe2c04001804b00ce004c76780090916019402180010e3e5214036404b8096019e001806680cb39b400480d300a3000c766404b826e000e0628003015e13fc580804b0012004c972848b00a2019427f800100363f52032c0010006010c025806509b613fc00d871f00da535423c93c880a3012c0284003800201940429273031a0a4426884ff0012012c02784db014a006c0018fed00264f5c97288ff11fa403c50d8f7b28ca0f248048f350b4a0412042c04b09fe056c000406d80020a14004825b09fe006c995806d044d012e0088479010a012c008804309b6535c0588fb4810b000403282850012096c00984ff0096122c00880430036505432f932b044e1c7c036c67d110632fa025c08500020194062806d09fe03b4148808907923dec02582c91f69012e004804b0025022600884790022021499e88ff11be56ba042c01108f23efc99e800909fe01b40098065009e23f400080c501da49cc0c6829125ca519404f8f7a80a3000427f801b00a101ce058802080cb04e400840019f860004008800909fe57f4032807318f23b3a039c0012b960042033c003001208c47e44065800255b4008405180063fb2000c065002239b47e084ff001257f4766866308f2135c004941f2a224f5c00088ff11fa237c87c843b042a14a411d8f22808308dc45d4039a7020e72008cfb90007000c27f801b1f86002400180510026121403891370aae00440338065008209dc01c80850566022403981c90ad242b408d4089815601c4242913700a241942b4811b056a03dc0e48f7b0b4e283c4b280f31e6200cc18680a2810b000c004801100ca004c069803900ce010413b91ab09e62c5c3478071090a44dc2ab8051200a15a42b1811b056a053c07b83ef03923dec8be85a91e5e07cc97c816b0a9204648058ab30172070c08b82192ab100e6020806500ce00e47d0926b10c223fca158fc080e701cca15404180823ed2033c0092a1a0042032c00925ca004a008c0090082004c0328071090a000c89b95f90152004486f94012bd20772032c003001213cc58b868f090a13fc020801b00a2056426580ec80a7006c7e140418012036476680390082002412d806d09b6000c009848500e24b948ae871929a650bc791404180720024009806d00a63e840208cfb0c52012a029c00909fe000c00d806680974b947e04039801246ac7df4003801246ac0098fbf0012014400180850012000c02584ff01da121426491c50072063437186228073000c0049663007214a41d48fc080973efc036803900060024b3185291f8248841d4819703423dec7db8f232a0e317a001cfc300963efc7e28053007208ac032806d02e65a1435e9421285e23fc4308fb71f823c8c00180c680db002406f8e6c80cb00e4365800900ce05cc032406781be458a032c00900e21214ada865f00ca0bd43e4406580e212148f740538d96002406c806680971b2c0334039a5ca00260048012805716ec11a400b84a600e2004c04b00ca014c02b8a8300ca014c02b84cb011201dc27a80ab00160024036808b011a120c00895e90406437cb0293e30cee47742b4814717760a7401982a10f3a0844311802b2d461c14871408d8586019a045c08900ca07ec029408980ca13fc00d805300ae021624193e30ac64a5c264807709ea02ac0e2844a80db2e8c032404b8016012c004406580163ee2029c00b1696002201cc0391275002e6f7800b09fe014c16196b28017002c6f74055880e0972005c0130116019402984d9030e197c005847b007a4dec29480550c222d2a02ac053001601b404284d9030e197c23d933d05220154a3288fd09fe006c2158f7b02823f040a295451f8e1aec3e585de810b021426c847b267a240442c88ff112600f49bd808d1f420934b238089001a08040848f22811b11ec99e84d9007a4dec47f890110b2224c29481b71f420934b2381330111002e032808b1f7e11ec26c803d26f60234005808b89fe0532005cfbf001611ec01e84d926f614ac791400b80da022c939818d09b2061c32f800b08f6134403b80ab04d60f2414681f100ee07bc27f801b25ba4cf447f84d904d610ac7bd8fc10c52029a045c053001602167db826d1f41019602580528017014c005804b85862cda005c4ff0036002c842804b001613d402982c308f613fc00d806509ae01b41498a3909a2501c807922b11ba43dca9181a7013a39d2032c03d0016012c23d84ff00364dec295806d14723d4a025c00b09fe006c80484ff0036014c00580851cfe012c26b8253007a01dc27a80ab08f63f84807818b2a46159480b86850cfa18fc497849b262a3ec432f808a8097094c01e847b0a0a2b8447f89051202237c456885905aa2d1c89883d900ca018c1a0804a80173efc26c847b007a4dec005808d8a5601b451c8f2280173edc23d805309b200f49bd84ff165e002c0468fbf0a563e841108f22811b11ec99e890110b2241445688ff11be0934b23808905aa01940318fbf0682295420190fe8017014c7df847b267a240442c8905115a23fc46f888909b200f40ca8253010e022416a8ae100160194031834114aa3dec43e85a701fa05da045d27305220a340e04085815e01b65a5805280cf) (q (ReplayFast.packedGroup 6 0x142c799409781b237f203cd0f921ee48049e98dd880b74014797850b1bf100be0098011091a50042a3853721be29240548717097e13b47df802f1fa240445db819f046a40342d185bf0f4a03f42ad82711f5900be00887171f8e004401780d91f8500be009848d1492500429b85471f7e169486f865f2cf62474561805b035e00bca9491f8805f1e9405484bf09da2edc11a85bf01fa3e8c017855a80b7004c2468a491f7e437c32f862304d62caa029c01101c639b2025d627022200f68d580e68073004c8d5804a8027004c04c80af018a039c38d8099015e031407480139f7202640218079007a00e40098053012e0e0c42f92e501b2563c7bd8a1b2019014e02980e5008608942b1855925ca016c06c8fd320ce0aacab08f7b029a403204bc0d9200d016e32081348073004c0298717013201e401e801300b6052c43388ad02d64be402980e50072092497280b1012e40440f39064812f026403c803d25f2004c02d816b00a6039401c80970296219488a81ad01b23f7c83395952029025e02981ad012e1c74803409782d64be402980e50072016c0d6824920163f6c0a580b1070d00e607c80ad009a00e202dc05301ca03647e9401380f213cc24594470d0a08942ab803d25f209240b592e5013202bc062801301da016c13b8d0110ce217c56188ad109223e404b8663223a068c16a82a50d66126424e881d0a521dcc2d086270c8e053c8084097818a02bc076848b084213cca23855925f205ac37e850f0a2e055a02dc03d013201e40098097018a02bc07684f30916511c34292f9049210842ac816b0dfa143c28b815700b6048443386631092486435985290ee64fca0abc0ad01f208d492395692a86098204bc0c5015e03b4112856325f213cc24594470ab205ac02692e50a8a06b4320871727e61c1438181e1026a220c8e1835b0846456cb00812f1e32025c9e2818d01e6168c1ff885f06c243dc0bc8f7a80271b2c03c848b08421564038803d25f24b9404c825b05ce109c33181f501ca03140f0801311ca31da03cc0791f7100160cb806902ae00140e5407982e21c6c0628099015e00f403c80e701b23fd406280d90e2e066438d81a8833306e40db4171876a01e60d2807901321c6c0d84079834a026401e8199018a00f406c8717037218f4249816b0e3602640b8846f00f106e631e84930a8a06b495481ff2a4e46043ae897312b9066638b81b701b21c6c237849302e2145c0b580798296217c43188e911c24f6403c941882e33f4c237816b129a066493b8171024106de249816b009a1514320952728da220c01a812e834b036404c96510349041e0dc8106836302bc1a841a99f963fc40db8ff88333456c4234171a9d6406201cc1ab29d600e20b3c4e100d227aa0acc85f26ee4f140588120828b42547c9959b212d016e021941300b504d6a3180ea820f05ac02686370a8a1f54a93409f831a14a490c40999f7203640cc8e6d0022038c0d48fc280f3155c17b4073820e026201ec0d91f7201e47a8814500e601e404f803d026a11f491f9006826b04d423e89431fe900f60a2807300f2027c01e807f018a39f426280e3003e11f40ac80e31fa63fd472082f8828b01e47a8807300f2027c0a28e7d00fe031423e958701cd0516071814502b30564295921f1fa5056603f8166828b1314276864108fa3f4c0a281591ef501ce0398079813e01fc06281b1015e5724073401f890e502c03c801f23da1a3c2b2863d03761c0c37e861f228607444b9874502e216643b0859e8363004404f8e6d01c606a6b338fb4828b051453986c905b5027e6f78fb90022062c04f8fbb1f860394aab8fb483171184008409f832206640d4809f1c22386c70681b1026a1c5c70b818b1bd206de3d281a28363377470681b11c323404432911510be10ac70b819d0a5649bc1028bea836334044338ac304ee13cc260911d0d7638640a292691bd504d6243940b003e130409a85af04c9027e7dc81a9033206447e18fb51e4609dc4ff8fbf04ee4b94a2484c10dfa04e404f8fc0835306640d3c191034b02bcafa4199802211846f741918e3600420c5c66324dd062628b8cd0830f14a432f8736830b06145c99646830b09c41164173816249020b7cfcf173e3fc20b3cfcf1bf2599c803415b8f4a1b420acc25300c200f450f93a1071640320a7c3fb0bfd05369fb9228828f3f2c7f98f2b016249a20a2c0ad0b6a08d209ecf7b1e523fa409e917c82831c84073401b8d82006c27680d5258104e60569678826f0144039802102de052a099cfcb1f46483c7e4412d9e5239cc01f80a2823713a424480712651046628b812c822f58fc80f402b89d600aa082c2a30162119a07ed1dd220d024625f84eb03a20242007c279001d037e16f8166806b009c01a40d98e26006a007c03f001d0356264834880db0a743ec406580da0a6403240d39bea32047e440c7a00e0a647e740a79f46442c7e540a39fd60a647e4401387f6004a04fcf7b07f645f204ec6bd04ea463a046c03d08fa29aa045c3310d2e4e7a044c2a3146a4b2cb1b40859bea3fac43b8fa680030004319407380023ffa036c0011ed9019e0008f6e80cb00047ac40518002414a025c00120f90086000906c8027000483f401180023ef2004c0011dad000e15191ca8003000c004806500a2036400884ff0012) (ReplayFast.packedGroup 6 0x19f4647809b0e7e108c1b9880307fd00a60148025001a014c7a684370026003423791e11ea500a601480251f6a016c7db8273068a3eea014c0af018a03b401e804f051e009421b8013061a571407d816b015e124c01a85610c7a1c7404b85290a96028401487fd1d4e0634137409782d63854a75837101721684339888f02e900d604b8493007a00940b58e1529d60a3c05780b50a520dc405c867302ea00d42ce85990c8e223a05ac30d016a3a9c32f80b1145902d60b5802d273206344b5846f1f75025e01e804f051e009421b80132b8a03ec0b58e1529d6048404b8c8f06e200a429485390a9625ac9bb885f014211bc0a240a1898613ac0fe8744812f05aca758e15004a197c09091e520a100f67da80b1012e124c032803d004a02841a293c510be43e488880cb00be4574124853d1fea124c8ae82490a7a10dc00992e502360fec80640a1a0b2019449e8024812f01940128437026d019e0588fd480cb009402dc43700b500f60128437002600347a984e7004a10dc009804300ca00f4a248685001a014c1518f331a02251caa04065801a0194033403d804a00347a48043001a00f404b8043001a01a466c8f50807b10dc009803c812f0a647b34025815e0314076800d012e00940508005001a3ca47998f3502be0266b1f8f2080971904025402580e6009404c40a3a5f24bf4a244025800a00340508f291e6a009496040a1ac4e3ee204cc00d012f3c94b138fc880e706c41be80552c4e3ee46f7965506fa02bc062814080ab00347914053801a3d22025c7d701d500f60068f528067121ca05801523da1594274802f2ade503c56c93ec801b0014006402fa5a61192006c00d1f8a012c0088487006600bc01e8fa1007e3f0c35e8fbf1f724dfc88388670cbe2b0c0ad87231f8d00fe2a68fb8807b00447d096571f7100be019802f002258f423e8dee806706c4017c033002200bc0728fc51f6a0044260804b28921a148a584e70546052c433885f128a43e437b80cb0d7604e41fd805280670044025802f01ca1904972813f020203140398fc90e3a31bc0588fef00aa02d409e402f8096004409f8fb90022012ca2486852296155c9728fc5001a00bc7d58fad0b4a47dc7d7871d01ca3ecc7d187e70c560a8c4a0402f809600442438033002203947bd80f5005d00ce027804b0022039403884e9090e512c056803301e600be7da804f009601c47e280b10546052c4338863115a21e41678249014205447df803f033a48d2006c04b0022003401e813f1bdd00367dc803d00960044333802f1bfe4b94072800d1fa900beb1f803d002237bc0728fb4801b0044058824f029600bc937963f21de217c7f09009201e003487c84c10c82042c09d4073807e0262029c5651f8100f67e2803d126a00447e187211f69012e03c804b1f76279c47588df007e11dc478885d24f201cc34581672216014c00880a5012e3ee405196571f7d028e7d58faf002e1af424f8fad0bf2048a04bcfb9012e15347d54097acae3e82039c47700e5014e025937f10be23a44f38fba8073123401c404b9bde014c02580112582016e0098fc48097014c025801125823eec02d8fb880a73eec002804b1f8a197c00280530146025c02d8011007e04040578fe71f92190451a80b110da218405b8d35033602d6ad58fd6814749bc9bf8fed24623f2204cc0a31fd9025e0298101015e01e4096805b9f6a02c41a24053800a00fc8d5805300b6031c804405ba6fe217c87c805b00f300147e24053800a01a4008854d00a64dfc42f90f91f8a016e51a8fb480a740247d582291f9d005e246801680970394008403d89ce0412007d13910c621e4433889704ee093417e800e8073017407e853722a9005e2d784c10a82595c9e791552472005c3b2867b057d003e0078187000d00be33382790261007e1c7839117f1006e8388ce919a6285c40c8cb8800b004c06280050322006c057801f097e1234b138717007a039c8e280d9091e197c29485370a8e09fc0258fc31ef63efc2d3802f016202d44338ac323f23f1a017cf2520b64dfc3d28a30803f069c00dc191000a004c062801b002212fc24696270e2e03640c580e7003e02a4a0090df037614dc8ee8fb51f763f0c0348fa11bde3f1c23b81848037064400980c5003600bc0738a491f7d00be07081ce803703140c8803901dd001600980112c4e00bc002845d00f100167e0802f00260044b1380790036014c062801b03c2004c0089627005e02bc0c8803d037e0fec4de8f7b00f2016c0028146803700bc06280af0322039c03c8013002200bc0c887172c4e4b04247801b0cbe14a42d28097202a467c7994097812e3cdc79280b103d5025e2d293930c563f1a03cc191005e031400980af007a3efa02dc48f0a8e4b04b13848d09da0894a23842103ba25a2029cf7b09ca0fec50d91ff10be0c52017c01300221c5cb13848d005e06347368a4900ae500486f86230a5214dc32f826b00a63dec7df819503263cc479b8f2703d6576479940538026500429490df00ae13b47df819f00a6016c03c4053831a004c311826b0cbe014c7e0407985ba3cca02dc2ad1f85014e0f58fc6805f014c7368fc100260044b13802f01c23dec38b805b1c02142c79b405b80260044b13802f1ef6123452480e100b60fec03c8917280214a4642809701b2)))) (q (q (ReplayFast.packedGroup 6 0x33c00f89c517b500ee04d871d20b6113c8448e8102e6013200fc09b00f600345f2905b01a22f8c1638be10dce007c83583cd01fe060401d4019823e006440d88151042362200cc0191032207c6e540199b0a20446c3400181360064960848d2c4e145c39b8541220e2e9c5fa829704c61c9c05f8be1038e06fc00080c70189000604d8517091a441c96082631932589c064883f138a20ac41994a9194632840008c688193026c24691072582098c062409f81364b8404f40c7907e15cc4e2882b106652a463940bf891a441c9608def0173026c02a40818136416c1268fb280d32f846018081178d006604d92c1091a441c131800d0136123439b85412c4e12fc5d382fb0222063496085370a8e112c00a8019220e37bc2778727017201a406880ad17ea0a5c05f883300aa031664f8c950d56326a05fc3cf07a2106418d40b9813632fc41f89c5106654da05ac09b079e50e41e840ad80f603fc0c0939b0e8901a6006809b019e090c03440ab81360a5a054c09b091a1cdc88392c11bde30a40548c2f0b1a2f24040826317d102a62468c290d5630b2052c47d1fc5028e04d8fc9016239ca04dc09b0021027e006832b065e074c30c409b81ba003204cc3291359025e33a8262812b0a5c5fa8be081233f0c0d98e6c811f003406d8dee811b593c006408b801a593c7fa408981ae39b2042c07f05860a5c213826304a659ac64d407b8156003203cc277048101ce89a800280e3036c006406f80c64fbc8c64069a8be060a032c5150156508cb0293e326e21bf473a8613057d018607f8374805702b4015405b815613bc11a4057815600ac38681e880ab09441298fa280a70044026c00d2c9e3eea000c811012a4ebc0004043a6ee44bc89840298052207c40c8ce8807f19ac896808b0d2e39d419680d503c500f6277800c801313e42758008807752241ba83f501a100d600680d7002100ce06b800c805f058c6128164805332ec4088cb8804f1d9c03640258e865042011c423067e033200ec46f12d5004e05581b48007000c157400d80063b32004c0030011002e25b86c30d8a1b6cab34003801a000c0088a491f7200f403c8027011a37ba001c0031f7d00162dc87950469000e01286cb000a00ec008800d098a000c01f800b00ae112405f856f0e4e15cc225865f00f201347da86bd0546094c8f5801d10da21cc3f28a51115a55e457882d28017000c01f803b004a01e401380050022170c0058df11bea198c0118dfb00263dec2d3802e804737d421586bd0d96139c008800d098a02942d28beb006a00a446e8c9d0065002e7dc80610022000c274803b00f2009435e84e7014a10acb338023223e1e9446e905b13ee191c0b48fd08007000c01d8027001637c423b8fca80173eec03c80890049000e0138079004a00ec00180112c4e3ed415191cb1bee002c795403f8076009403c8027002211ac2468487000700fc7e480031fc500fe27380a50b8e23ac0f28fcb2cce37da012c025007b3ed401dc01101c60032012c04d00f20094008808d007e3f0a012c0790546009c008800d098a02a40128ded1f5e47ac046886f1f4e23b402b9627091a112c224853713ce3c8490e8fa9012213a40cf820d1f59009603c8027002200942358c810085009603c803d009a47ac438892510e6251401d80112aba3f0c7dd871d004a3f1a027c7e70c56145c66a404d804e37ba01ec027007a37ba021c2c308d6123424380d3042637da01ecfc100f200ec535846b0022003426284eb1f8600f40468fb8807b02a402b8b1e806b139c05280852586023c6f64033a3b63762017c42b0546139c052808f041622fc6fd95851bed00a66fe93311be5009e00680e10021004e2dd863d09d6121c2b2965f005e186c0ec80128047008c49c911e804b169400884e909ce1f9c37d862b0d0a10fc2fe400d801a39b2011c6632af1007603082a30df1004e39f8033090e502c03d84eb0aca18f44e8861b07fa2014ab79291160d0036039801101ca004c00680651e92004c014800d0131004e05780c501da009402d80270052004c03481171f69004e0098249004a016c7da80b10191004e0578025086e004c01e8029004e00d4249816b009a45748af81750046017c021801d07564f1442f90f9009e426481f82571625013e8888fb4803b124c0b58175005200940268027015e10dc009803522be4574011801d020e0a54237804f23c23ed2027c0af12fa4e1464a8acf1a210076057801d28e604a4097804f031a14a4333896b08de40ac02d86af075650f200ec5170039010e037804300a614a429c854b00aa04a40c681ab26ee25ac42f90f90276028423786672079015618380a10e3a145c3be801c80a704bc183831100a5010e0278043060e0c4402a406f8e76583432f804f060e010c02ac52900a71c7428b95fa8087010c21b8013088228b44738869029604cc033404f8252027c0974035892609a434d806f22b9009e038802928924b141a5914b25f208fc2748025086e004c051803d0e3a4b94261816b009a02bc130926721ae195c1ad834d1bbe1cec39f8035009659cc0ac8235004e04bc2b785131ef6402cacd9010806b130c24982950dde145ca9387dc805300f40128437002602bc062802900e2122c972805502d64be4514928f0576096408d871d2892028c274869703c2) (q (ReplayFast.packedGroup 6 0x741da40cd899a002c02d804e80271334009863700150206047801080ab00d4030401f80aa007c9b18efb069a009a02fc039017e2c6c14f805f00b9002601e808100120cb434c40cb807200a2029c0531cd9026e01d814b10c6216423e80ca80a700ec0a5886310b2026c02940cb9d0a026c7fa4057802200cc02b40c986b22d8caa19302818f11f408a407f847e0d6c013c07f004d005e03f8016803f007c6f7402f901a00ba00dc80d0035002e253800a814f003c0534043808600ea062d08d007502fe574803a813b027401d40b7a48200ea05ad1310075012e0258010815b0aa401d40a9801e512a04dd10300750026028870e800b0024002403984a600ea015c039000200aa030c07f00c102460e381c300b20ba2014c02902c9015e04d8090801b015c006406580ca003203dc2450019016e02d800c8027004c006400580f60012036c07b00d9029e03d8142814301ec0ae4099a15a003204bc2f10019025603d81248117026c6d740898136252a041c07b0589020630c800c80f301ec11c40778136416a03ac2b5001901ceb02800c80e34f8c006406b9cea0032034d4870019019e03d829c80c3026c078405d81a2003202ac0750019014627d800c809f026c13e404d80f608d2024c09b0e5500fe04d82948073026c827402b81360142013c09b04cd007e035800c802f026c131401583ae0032007c4f50019001e03b800c8007026c3934001801a01c46f780890002197cb138027000e005c01d80b1164e219c561800f00063ccc797893523f200fa007c00d00f600ec25f80b1000e2c9c4338ac3091a2e8c000865f001e1b4c35d805b03a216e407e81731f51003e0138007007605cc0454003804e3f0c006803b049a02c42468007002e2e8c01380010cbe44e403c800f224e219c56188ad0dae518400187a5003d001e04d8fb50072009cb1380010cbe02c400a8b2710ce2b0c456800700f247e4a9d802b007e0934893800328c100feb13804c8057000432f9627004e00e400a800700f2170c058802b0e2e3ec2001c3d9010643bc0aa81ed081a235c001400781622c9c4338897115a3ccc8068faf033a1694126808321de449ca30800702aa054c0f683d905fa042445d939111aa18ac2064015801a12fc0588039004e589c246803709de00fc7999007201a3ebcb1c8541049a3dec0c7844922fa02dc00a81c910ce0ec4068403f816200e4b1380010cbe44e403c8867115a00fc7d88f35049a020c8779461224e05540a981ed07b201ca01fc09b001a01ec000865f097e02c489c886715861b5c3d088ad00fe00e4131851709de1c5c05c82d5080200fc40f881d02ca3344092875f009100fe38b8fc6807301ec006848d097e145c01380010cbe13bc02e96570072455414e803b016200fc00f900700ee58149c68079211a402420087170e060064843403f807602c4246805d22aa14a401396270002197c01f8f331e6201e40f5804d9e6a1c5c79b403f9f8200ec02e803903ee009c7e1800d097e02c45938865222a12348aa8529033a2d7c431887910be43dc4338ac3006e000432f82b30da61eac35d805b0b7e3dec900888b01ea51dc0e69157021a0cec6c5402780fe02bc2a680b9004e02c404d800d000219c433580972c4e12fc27786e30db2016c06a90cd037e04445f04027801a1534000867109de12340139605040e593c2b1925901b200fa013c0d9004d00ee04d8fb480573ebc7d98f211f563eb40ce8b2a804f026c0538fd4804701ec013401f813605bc803400180f6003404d92c1097e13bc2469627174e441c2258737002a151c29b854100021c5c00f806d005609fca7a81bf02220a5c03d809b04c637bc5fa8061012a01a405a8347276e008a015c51700f6026c006848d220e4b0400084bf2c4e2e9c39b844b002a151c29b85410e2e007c5fa829704c613bc03690f31bde2edc02d802b037e04442e08c0700d230345f087970b1a3144040402b801a01ec04d8bb704c603dc92394230cba462c06880ad02fa02d462082fb00460d1c5f0401f81b2000603d800d097e123422580150e6e13bc000871d243a016c00f953902b9007e006809b097e123439b8001243a016c277871d0a6e151c225801521e6007c01588db0b721d1406f960d01a2026434d402b813612fc000848d0e3a1cdc9608517243a007c0158547184a441c13185411bde00ec37380b91f8e058c8388aa5023100ee04d8001091a1c7439b92c1003e151c612910704c615045d38def1cda02e47e08fc700760312015c09b084651a41df86ee803f003404d84bf091a1cdc00092c12c4e145c90e805b220e13bc38e85410a8e112c00a90f3174e007c0df802b02fa491c068960d053e462c9c6804d20b63a045898fb2809b026c0df817d04c637bc00c86e71cda02e47e096530077026c15e804f00cd007e006807b097e123439b80012582589c28b921d00b613bc38e85410a6e151c225801521e6441c5d3801f007602a42578573138a4e343be832b06520c9c34d960d2436491c05080ff053a078c0b683cd2d2d00ee04d82631bde0444015809b1cda01547df819d1e6206740278f34803f123439b80012c4e1c742a08ba7003e3d54740819d2015007e04d800d0002123488392c11bde13bc38e905b04a612fc39b96270a2e487402d8263089600545d380a90076) (ReplayFast.packedGroup 6 0x2c9c43291150126001c3d0800d00062d9c7e0400d80163efa001c00b001a000c01a8e6d000e203400987d90ece56440ce94c51e45004e008803d000e143c0334009800e004c3b480150012004200ac00b001a001c40680130ed21f643c78791001a2034024850f00b5004e00885150022023c0198e6d001a000c009822700023ee400a823f00e6026a00ac00b0022023c003800d101a00f40018013044e04ac01383590a1e008c28b85a0802700440068007005600044d4400d800e00341dc8003051e004c05d936300320042009c6df000d003600880070dbe002c001828f01b200140478001000e1f4c01a880d02fe145c28a8047001a089c0ed83c5018e12ea006c003051e036400280070fa620340bf80130a2e023c3e1800d04d203ec00a8c8f005a007602c80790192009a00ad247005d003600580130986000c14785150a2e001c3e9880d02fe007c06c8005011e000401e80a900e601c464790d7047e1484012802f004e027c0068359272d004e26180070db6016a002c4c3011e00f4003880d1332382400280131df602f404140038076000c06c8081002200040198057010900260058051000e203428780d900d9000e0408011007600e4003800300120054010801d007e00cc0008e6d1f821f9c7d88fed27b6052a01fc6e719450076019801c800720340014019807a0062017c00b006606fc08884ba804301540468033000239b40108053015a3f8a00cc80d003100ae0058007101a030200cca4d05c2017200ac80d000e266404980548013005c04040078012001c1a9880d2366004c04040078022023c003803b0066000400482491cda02c4593886310b200547f184772209005604780331cda001c01d80b10012092411e8fba800f143c047803d001220340038019002a001404b80650129001605080690009006603f807a80270cb419380268013020400980090072015400c802b19ca208428b8cd28057207440f81888033002465b8cb91036145c65940158032145c02a40138026024c008401380220204004880d002654ac28b802e802703640058011006600ac74d800b0056005402b84010102004401d8001002642cc9e28867115a02dc860806b053e0b42009c401002500ae7e0800f101a46b400a805708020204008803b000200f401b80b310ce22b401f802b059a017201fc0370166219488a8867115a2b0c31585a50f4a1b5c642967b28c2446432f8529031a3e846028f228057001c04d8fea802b020440680150a2e013a00ac039001200ac00a803f006a1454030403f8012330c0bd8cbc802b002c40683ef023a29341aa8089235a11ac02a8001007e0054554880724760dac2d0403f88d6078c30b859e8013004402280090066023c000803d101a0364384850f0dfe015c02d8883007600fc026804b252a0212026c03d101a0c9c0498094807f025c08e805c80130024026808e8013011440683571a5a00fc52682e100be02641ab8c250e76002202fc0450d8e34b40228357101a036402b808f007e293404c803b00ea097c0198c2511061a643af92950a2e145405582531932028c65040458a1e145c02f832d101a011406f83f107de01ac047803b101a309434d875f04a6145405280a319b633843508cc4814b333c66686a11979028e4068c250ebe20440b08ce30d423372022c04500bd024e019808f0002014c7dc4045811e1454406804500e600ec049812704a6028c6628cb1103e32f2051c08f0066000473680a5015a0082049c0cb011d0116193832d008a1a5a02fc08f101a00fc01e8005009b145c065404b8ebe1df2002c095000a201201fc357236500be01c802b8126058a014c00b1a4e4192010c00100a63fb200ec0b11cd9006e0008fb88017002c000801080173ee401a800b1f86020401d8e6d254a052a009c2772119003e01a8e6c8017002c3208643009d002e00980351cda0364266800f095a004438e808f0142006c0c685db003a00ec058937710ce218c45688e10016005c05c82d5080200a49088fb2801700d4736801b031a0074008808f00764ddc43388ad0162003c38e85b10b66002c1818fb70076030c7e3401d8022000438e84cd011e006c0c6801d001e176c06c8013095a02842da85b10b66002c01a81bd01463fb47f78fe906061f9c01c801719460eec014401d806a39b4015804b01463fbc7eb961300720e1a00dc0d90026133400784ad00221c740508001006a006c00e802101463fb47f78f291fd21f9c2a28c0f0dce17a2010c011006a006c000800f0b6a34d401a804b043900762668011011e036401a8e6d0026003c2da871d095a028400d8101031e00040518fed1fde3fa405687e700723f8c6078bfb000e121c00b8217014d006e008808f001e16d42d184ad006a39b400d818f00764ddc42f886321ee216423e80b512d6040c0588f7b02ee072402f401b80761334008808f003a0364009800f095a1c7405085b10b66002c7db87d701d614d418185e91eaa1cec00b8253003600a4017881b184a5a2200ec377002200d4736808f001e16d401d8273003a094c00b803f154e2f8200ec0351cda09cc92280d90026133400784ad00221c7405085b51e4615142f486e702563e1c0a48fc6801f1334005805b001e4c64027400f899a002c026800f0a8214a402d80351cda0334087818d0042))) (q (ReplayFast.packedGroup 3 0x148038fe7013a4022002cfb7000e11f40024007948200047f58fed0f4e24fc4348b27001d00165208039006639b491f81a1006201bc02140038022000c28a80048007002c001880d000e00f43f184c300ce48148d0808f0076003c01b8001015e1e84045840708fa014c83280291fb6497c2d2891f00123e92002c00b000e000c406803d0fc6130c03387dd0eba268404791ad007200340058003001e02bc4068007007a1f8c261806723424814047801700121f743ae91ad00fa03643738517000a12ec0e3809102260072006ccb5196e1aac6584009801606343ef82fb00b23c1a001c00904d6004404780351cda) (q (ReplayFast.packedGroup 2 0x12001c00300ed002638e80108003000400780570189001e00080c4800b000c75140018022003c00d808f000600ec05893c510c621644338849006e00041bb847d007202fc05a93a5010e0f641a08063081a23544ac80410d6d000601d80110002000c7e3400181023edc2018405001600047db871d0e2e) (ReplayFast.packedGroup 0 0x10200040048003000a02c40034005806a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38937 : (runProg 6 (evenMask 217) (s38937,get4 s38937 0) p38937).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [4, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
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
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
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
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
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
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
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
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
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
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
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
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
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
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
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
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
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
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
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
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h38 h52 h72 h80 h85 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6297 u16 16) u21 21) u80 80) u85 85)
  have u89 := (R (R (R (R Z6298 u16 16) u21 21) u80 80) u85 85)
  have u59 := (R (R (R (R Z6299 u16 16) u21 21) u80 80) u85 85)
  have u123 := (R (R (R (R Z6300 u16 16) u21 21) u80 80) u85 85)
  have good : Claims4 f s38937 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3257,(R (R Z7466 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z904,Z4196,Z904,Z904⟩,⟨Z1606,Z5091,Z1606,Z1606⟩,⟨Z2406,(R (R Z6792 u16 16) u80 80),Z2406,Z2406⟩⟩,⟨⟨Z161,Z3434,(R (R Z7618 u21 21) u85 85),Z161⟩,⟨Z1132,Z4342,Z1132,Z1132⟩,⟨Z1845,Z5274,Z1845,Z1845⟩,⟨Z2592,(R (R Z6945 u16 16) u80 80),Z2592,Z2592⟩⟩,⟨⟨Z459,Z3691,Z459,Z459⟩,⟨(R Z1330 u25 25),Z4494,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R (R Z2032 u38 38) u56 56),Z5453,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u120 Z2836 120),Z7126,(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨Z660,Z3962,Z660,Z660⟩,⟨Z1505,Z4640,Z1505,Z1505⟩,⟨(R u108 Z2259 108),Z5736,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z3106 57),(R (R Z7298 u16 16) u80 80),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3283,(R (R Z7495 u21 21) u85 85),(R u65 Z25 65)⟩,⟨Z927,Z4232,Z927,Z927⟩,⟨(R Z1655 u80 80),Z5127,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2432,Z6823,Z2432,Z2432⟩⟩,⟨⟨Z191,Z3539,Z7673,Z191⟩,⟨Z1155,Z4382,Z1155,Z1155⟩,⟨(R u101 Z1889 101),Z5325,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u52 Z2650 52),(R (R Z6969 u21 21) u85 85),(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨Z499,Z3750,Z499,Z499⟩,⟨(R u27 Z1365 27),Z4532,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u121 Z2102 121),Z5480,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u120 Z2901 120),(R (R Z7188 u16 16) u80 80),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z691,Z4090,Z691,Z691⟩,⟨Z1527,Z4676,Z1527,Z1527⟩,⟨(R u108 Z2275 108),Z5777,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3158,(R (R (R (R Z7398 u16 16) u21 21) u80 80) u85 85),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u120 Z3310 120),Z7541,(R u1 Z41 1)⟩,⟨(R u91 Z977 91),Z4270,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1737 u38 38),Z5156,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u108 Z2472 108),Z6877,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R u72 Z289 72),Z3579,Z7784,(R u72 Z289 72)⟩,⟨(R Z1200 u85 85),Z4424,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1933 101),Z5377,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u101 Z2729 101),(R (R Z7038 u16 16) u80 80),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z546 91),Z3822,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1400 27),Z4568,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2154 108),Z5550,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2940 121),Z7206,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z720 u80 80),Z4126,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1543,Z4728,Z1543,Z1543⟩,⟨Z2325,Z5852,Z2325,Z2325⟩,⟨Z3192,(R (R (R (R Z7418 u16 16) u21 21) u80 80) u85 85),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3373,(R (R Z7580 u21 21) u85 85),(R u1 Z89 1)⟩,⟨(R Z1037 u116 116),Z4306,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1811,Z5184,Z1811,Z1811⟩,⟨(R u52 Z2544 52),Z6921,(R u52 Z2544 52),(R u52 Z2544 52)⟩⟩,⟨⟨(R u72 Z392 72),Z3635,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u120 Z1236 120),Z4462,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u37 Z1971 37),Z5410,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u120 Z2791 120),(R (R Z7081 u16 16) u80 80),(R u120 Z2791 120),(R u120 Z2791 120)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z3864,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1447,Z4600,Z1447,Z1447⟩,⟨(R u108 Z2197 108),Z5660,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2975 121),Z7256,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z772 u80 80),Z4160,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u27 Z1565 27),Z5073,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2371,Z6755,Z2371,Z2371⟩,⟨Z3209,(R (R Z7442 u16 16) u80 80),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z3262 u123 123),(R (R Z7477 u16 16) u80 80),(R u1 Z7 1)⟩,⟨Z910,Z4208,Z910,Z910⟩,⟨(R Z1627 u16 16),Z5096,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2414,Z6796,Z2414,Z2414⟩⟩,⟨⟨(R Z166 u8 8),Z3443,(R (R Z7626 u21 21) u85 85),(R Z166 u8 8)⟩,⟨Z1136,Z4352,Z1136,Z1136⟩,⟨Z1851,Z5296,Z1851,Z1851⟩,⟨(R u52 Z2598 52),Z6950,(R u52 Z2598 52),(R u52 Z2598 52)⟩⟩,⟨⟨Z475,Z3708,Z475,Z475⟩,⟨Z1347,Z4508,Z1347,Z1347⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z5463,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u120 Z2841 120),Z7140,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z669,Z4058,Z669,Z669⟩,⟨Z1509,Z4648,Z1509,Z1509⟩,⟨(R u108 Z2263 108),Z5752,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z3118 57),(R (R Z7307 u21 21) u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3294,Z7502,(R u65 Z29 65)⟩,⟨Z932,Z4246,Z932,Z932⟩,⟨Z1659,Z5138,Z1659,Z1659⟩,⟨Z2437,Z6842,Z2437,Z2437⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3546,Z7703,(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1169 u21 21),Z4390,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1893 101),Z5353,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u52 Z2657 52),Z6995,(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨Z506,Z3758,Z506,Z506⟩,⟨(R u91 Z1380 91),Z4544,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2117,Z5488,Z2117,Z2117⟩,⟨(R u120 (R Z2908 u116 116) 120),(R (R Z7192 u16 16) u80 80),(R u120 (R Z2908 u116 116) 120),(R u120 (R Z2908 u116 116) 120)⟩⟩,⟨⟨Z702,Z4098,Z702,Z702⟩,⟨Z1531,Z4688,Z1531,Z1531⟩,⟨(R u37 Z2291 37),Z5786,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3174,(R (R Z7402 u16 16) u80 80),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3326,Z7558,(R u1 Z45 1)⟩,⟨Z989,Z4278,Z989,Z989⟩,⟨Z1760,Z5165,Z1760,Z1760⟩,⟨(R Z2485 u80 80),Z6899,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z323 u8 8),Z3594,Z7807,(R Z323 u8 8)⟩,⟨Z1206,Z4432,Z1206,Z1206⟩,⟨(R u101 Z1937 101),Z5383,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u101 Z2740 101),Z7060,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z555 91),Z3830,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1404 27),Z4580,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2158 108),Z5601,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 Z2947 57),(R (R Z7215 u21 21) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z724,Z4134,Z724,Z724⟩,⟨Z1547,Z4910,Z1547,Z1547⟩,⟨Z2341,Z5862,Z2341,Z2341⟩,⟨Z3197,(R (R Z7424 u16 16) u80 80),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3380,(R (R Z7586 u21 21) u85 85),(R u1 Z101 1)⟩,⟨(R Z1041 u116 116),Z4316,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1817,Z5193,Z1817,Z1817⟩,⟨Z2560,Z6931,Z2560,Z2560⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3642,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u120 Z1240 120),Z4470,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u101 Z1985 101),Z5417,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u120 Z2795 120),Z7085,(R u120 Z2795 120),(R u120 Z2795 120)⟩⟩,⟨⟨Z605,Z3874,Z605,Z605⟩,⟨Z1477,Z4612,Z1477,Z1477⟩,⟨(R u108 Z2205 108),Z5666,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2979 121),Z7263,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z776,Z4168,Z776,Z776⟩,⟨(R u27 Z1572 27),Z5077,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2378,Z6763,Z2378,Z2378⟩,⟨(R Z3232 u59 59),(R (R Z7448 u16 16) u80 80),(R Z3232 u59 59),(R Z3232 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3267,(R (R Z7482 u16 16) u80 80),(R u1 Z16 1)⟩,⟨Z916,Z4216,Z916,Z916⟩,⟨(R Z1631 u16 16),Z5105,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2420,(R (R Z6808 u21 21) u85 85),Z2420,Z2420⟩⟩,⟨⟨Z176,Z3465,Z7649,Z176⟩,⟨Z1140,Z4364,Z1140,Z1140⟩,⟨(R u108 Z1859 108),Z5314,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2636,(R (R Z6959 u21 21) u85 85),Z2636,Z2636⟩⟩,⟨⟨Z485,Z3719,Z485,Z485⟩,⟨Z1352,Z4516,Z1352,Z1352⟩,⟨(R u120 Z2054 120),Z5468,(R u120 Z2054 120),(R u120 Z2054 120)⟩,⟨(R u120 Z2887 120),Z7165,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z677,Z4072,Z677,Z677⟩,⟨Z1513,Z4656,Z1513,Z1513⟩,⟨(R u108 Z2267 108),Z5760,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z3137 121),(R (R Z7330 u21 21) u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3300,Z7507,(R u65 Z33 65)⟩,⟨Z936,Z4254,Z936,Z936⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5146,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R Z2458 u16 16) u44 44),Z6850,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3564,Z7747,(R (R Z269 u8 8) u38 38)⟩,⟨Z1184,Z4400,Z1184,Z1184⟩,⟨(R u101 Z1897 101),Z5363,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u52 Z2667 52),Z7011,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z510,Z3803,Z510,Z510⟩,⟨(R u91 Z1390 91),Z4552,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2141 u44 44),Z5496,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z2915 57),(R (R Z7197 u16 16) u80 80),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z706,Z4110,Z706,Z706⟩,⟨Z1535,Z4700,Z1535,Z1535⟩,⟨(R u101 Z2307 101),Z5797,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3180,(R (R Z7409 u16 16) u80 80),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3339,(R (R Z7569 u21 21) u85 85),(R u65 Z65 65)⟩,⟨(R u52 Z1005 52),Z4286,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1765,Z5172,Z1765,Z1765⟩,⟨(R u121 Z2516 121),Z6906,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z352,Z3614,Z352,Z352⟩,⟨(R (R Z1225 u8 8) u56 56),Z4442,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u101 Z1941 101),Z5400,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z7071 u16 16) u80 80),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z565,Z3841,Z565,Z565⟩,⟨(R u91 Z1424 91),Z4586,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2162,Z5607,Z2162,Z2162⟩,⟨(R u57 Z2951 57),(R (R Z7224 u21 21) u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z749 u16 16),Z4142,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1551,Z5058,Z1551,Z1551⟩,⟨(R Z2350 u38 38),Z6730,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3201,(R (R Z7429 u16 16) u80 80),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3386,(R (R Z7592 u21 21) u85 85),(R u65 Z118 65)⟩,⟨Z1108,Z4324,Z1108,Z1108⟩,⟨Z1822,Z5213,Z1822,Z1822⟩,⟨Z2584,(R (R Z6935 u16 16) u80 80),Z2584,Z2584⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z3651,(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨(R u72 Z1244 72),Z4478,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u101 Z1995 101),Z5440,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2806,Z7094,Z2806,Z2806⟩⟩,⟨⟨(R Z612 u80 80),Z3880,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1496 u89 89),Z4620,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R u108 Z2251 108),Z5690,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z2998,Z7271,Z2998,Z2998⟩⟩,⟨⟨(R u65 Z866 65),Z4180,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1586 91),Z5081,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2382,(R (R Z6781 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3239,(R (R Z7455 u16 16) u80 80),Z3239,Z3239⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3274,(R (R Z7489 u21 21) u85 85),(R u65 Z21 65)⟩,⟨Z922,Z4224,Z922,Z922⟩,⟨Z1645,Z5115,Z1645,Z1645⟩,⟨Z2428,(R (R Z6813 u21 21) u85 85),Z2428,Z2428⟩⟩,⟨⟨(R u72 Z184 72),Z3508,Z7658,(R u72 Z184 72)⟩,⟨(R Z1145 u85 85),Z4372,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1880 37),Z5320,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2644 u116 116) u123 123),(R (R Z6963 u21 21) u85 85),(R (R Z2644 u116 116) u123 123),(R (R Z2644 u116 116) u123 123)⟩⟩,⟨⟨Z492,Z3743,Z492,Z492⟩,⟨(R Z1356 u89 89),Z4524,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u57 Z2067 57),Z5473,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u120 Z2894 120),Z7178,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z681,Z4082,Z681,Z681⟩,⟨Z1517,Z4668,Z1517,Z1517⟩,⟨(R u108 Z2271 108),Z5772,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z3144 121),Z7348,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u120 Z3305 120),Z7525,(R u1 Z37 1)⟩,⟨(R u91 Z964 91),Z4262,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1726,Z5151,Z1726,Z1726⟩,⟨Z2463,Z6858,Z2463,Z2463⟩⟩,⟨⟨(R u72 Z284 72),Z3572,Z7770,(R u72 Z284 72)⟩,⟨(R Z1196 u85 85),Z4412,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1902 101),Z5371,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R (R u52 Z2673 52) u56 56),Z7026,(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩⟩,⟨⟨(R u27 Z522 27),Z3813,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1396 27),Z4560,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2147 108),Z5508,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2931 121),(R (R Z7202 u21 21) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z716,Z4118,Z716,Z716⟩,⟨Z1539,Z4708,Z1539,Z1539⟩,⟨(R u101 Z2316 101),Z5840,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3184,(R (R (R (R Z7413 u16 16) u21 21) u80 80) u85 85),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3353,(R (R Z7575 u21 21) u85 85),(R u65 Z69 65)⟩,⟨Z1018,Z4294,Z1018,Z1018⟩,⟨Z1788,Z5178,Z1788,Z1788⟩,⟨(R u121 Z2529 121),Z6911,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u72 Z385 72),Z3619,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1232,Z4450,Z1232,Z1232⟩,⟨(R u37 Z1961 37),Z5405,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u120 Z2780 120),(R (R Z7076 u16 16) u80 80),(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z3860,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u91 Z1428 91),Z4592,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2188,Z5636,Z2188,Z2188⟩,⟨(R u57 Z2955 57),Z7230,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z766,Z4150,Z766,Z766⟩,⟨(R u27 Z1558 27),Z5066,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2355 u38 38),(R (R Z6749 u16 16) u80 80),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3205,(R (R Z7435 u16 16) u80 80),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3415,(R (R Z7599 u21 21) u85 85),(R u65 Z129 65)⟩,⟨Z1112,Z4332,Z1112,Z1112⟩,⟨(R u52 Z1830 52),Z5219,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R Z2588 u116 116),(R (R Z6940 u16 16) u80 80),(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨(R u65 Z437 65),Z3668,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1307,Z4486,Z1307,Z1307⟩,⟨(R u101 Z1999 101),Z5447,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2830 u56 56),(R (R Z7104 u21 21) u85 85),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z643,Z3885,Z643,Z643⟩,⟨Z1501,Z4628,Z1501,Z1501⟩,⟨(R u108 Z2255 108),Z5714,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u108 Z3094 108),(R (R Z7293 u16 16) u80 80),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z894,Z4188,Z894,Z894⟩,⟨(R u91 Z1596 91),Z5086,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2398,(R (R Z6787 u16 16) u80 80),Z2398,Z2398⟩,⟨Z3246,(R (R Z7460 u16 16) u80 80),Z3246,Z3246⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3258 u123 123),(R (R Z7467 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z905,Z4200,Z905,Z905⟩,⟨Z1608,Z5092,Z1608,Z1608⟩,⟨Z2407,(R (R Z6793 u21 21) u85 85),Z2407,Z2407⟩⟩,⟨⟨(R Z162 u8 8),Z3437,(R (R Z7620 u21 21) u85 85),(R Z162 u8 8)⟩,⟨Z1133,Z4346,Z1133,Z1133⟩,⟨(R u108 Z1846 108),Z5276,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2593 u116 116),(R (R Z6946 u21 21) u85 85),(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨Z463,Z3692,Z463,Z463⟩,⟨(R Z1331 u25 25),Z4502,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R (R Z2033 u8 8) u38 38),Z5457,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u120 Z2837 120),Z7131,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z665,Z4050,Z665,Z665⟩,⟨Z1506,Z4642,Z1506,Z1506⟩,⟨(R u108 Z2260 108),Z5737,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z3110 57),(R (R Z7301 u16 16) u80 80),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3288 u56 56),(R (R Z7496 u21 21) u85 85),(R u65 Z26 65)⟩,⟨Z929,Z4234,Z929,Z929⟩,⟨(R Z1656 u80 80),Z5128,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2433,Z6826,Z2433,Z2433⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3540,Z7675,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1158,Z4384,Z1158,Z1158⟩,⟨(R u101 Z1890 101),Z5326,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u52 Z2651 52),(R (R Z6970 u21 21) u85 85),(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨Z501,Z3752,Z501,Z501⟩,⟨(R u27 Z1372 27),Z4534,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u121 Z2106 121),Z5481,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u120 Z2905 120),(R (R (R (R Z7189 u16 16) u21 21) u80 80) u85 85),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R Z694 u16 16),Z4092,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1528,Z4682,Z1528,Z1528⟩,⟨Z2276,Z5778,Z2276,Z2276⟩,⟨Z3161,(R (R Z7399 u16 16) u80 80),Z3161,Z3161⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3313,Z7544,(R u1 Z42 1)⟩,⟨(R u91 Z980 91),Z4272,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1750,Z5159,Z1750,Z1750⟩,⟨(R u108 Z2473 108),(R (R Z6886 u16 16) u80 80),(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨Z298,Z3589,Z7789,Z298⟩,⟨Z1201,Z4426,Z1201,Z1201⟩,⟨(R u101 Z1934 101),Z5379,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u101 Z2732 101),Z7039,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z548 91),Z3823,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1401 27),Z4570,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2155 108),Z5587,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2942 121),Z7209,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z721 u80 80),Z4128,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1544,Z4730,Z1544,Z1544⟩,⟨Z2329,Z5854,Z2329,Z2329⟩,⟨Z3193,(R (R (R (R Z7420 u16 16) u21 21) u80 80) u85 85),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3375,(R (R Z7582 u21 21) u85 85),(R u1 Z90 1)⟩,⟨(R Z1038 u116 116),Z4308,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1812,Z5190,Z1812,Z1812⟩,⟨(R u52 Z2553 52),Z6922,(R u52 Z2553 52),(R u52 Z2553 52)⟩⟩,⟨⟨(R u72 Z395 72),Z3637,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u120 (R u72 Z1237 72) 120),Z4464,(R u120 (R u72 Z1237 72) 120),(R u120 (R u72 Z1237 72) 120)⟩,⟨(R u37 Z1972 37),Z5411,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 Z2792 120),(R (R Z7082 u21 21) u85 85),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z593,Z3866,Z593,Z593⟩,⟨(R (R Z1469 u21 21) u25 25),Z4602,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨(R u108 Z2198 108),Z5661,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2976 121),Z7257,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z773 u80 80),Z4162,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u27 Z1566 27),Z5074,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2374,Z6756,Z2374,Z2374⟩,⟨Z3210,(R (R Z7444 u16 16) u80 80),Z3210,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3263 u123 123),(R (R Z7478 u16 16) u80 80),(R u1 Z9 1)⟩,⟨Z911,Z4210,Z911,Z911⟩,⟨Z1628,Z5099,Z1628,Z1628⟩,⟨Z2415,Z6800,Z2415,Z2415⟩⟩,⟨⟨(R Z167 u8 8),Z3446,(R (R Z7630 u21 21) u85 85),(R Z167 u8 8)⟩,⟨Z1137,Z4358,Z1137,Z1137⟩,⟨(R u108 Z1853 108),Z5297,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u52 Z2600 52),Z6951,(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨Z478,Z3713,Z478,Z478⟩,⟨Z1349,Z4510,Z1349,Z1349⟩,⟨(R u120 Z2043 120),Z5465,(R u120 Z2043 120),(R u120 Z2043 120)⟩,⟨Z2843,Z7143,Z2843,Z2843⟩⟩,⟨⟨Z670,Z4060,Z670,Z670⟩,⟨Z1510,Z4650,Z1510,Z1510⟩,⟨(R u108 Z2264 108),Z5754,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 Z3123 57),Z7308,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u120 Z3295 120),Z7503,(R u65 Z30 65)⟩,⟨Z933,Z4248,Z933,Z933⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5141,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2438,Z6843,Z2438,Z2438⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3547,Z7733,(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1170 u21 21),Z4394,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1894 101),Z5356,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u52 Z2661 52),Z7000,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨Z507,Z3762,Z507,Z507⟩,⟨(R u91 Z1381 91),Z4546,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2135,Z5489,Z2135,Z2135⟩,⟨(R u120 Z2909 120),(R (R Z7193 u16 16) u80 80),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z703,Z4100,Z703,Z703⟩,⟨Z1532,Z4690,Z1532,Z1532⟩,⟨(R u37 Z2294 37),Z5787,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3175,(R (R Z7405 u16 16) u80 80),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3331,Z7560,(R u65 Z62 65)⟩,⟨(R u52 Z999 52),Z4280,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1761,Z5166,Z1761,Z1761⟩,⟨(R u57 Z2490 57),Z6901,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R Z324 u8 8),Z3595,Z7809,(R Z324 u8 8)⟩,⟨Z1212,Z4434,Z1212,Z1212⟩,⟨(R u101 Z1938 101),Z5388,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2753,(R (R Z7068 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨(R u91 Z557 91),Z3833,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1421 91),Z4582,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2159 108),Z5602,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z2948 57),(R (R Z7216 u21 21) u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z739,Z4136,Z739,Z739⟩,⟨Z1548,Z4988,Z1548,Z1548⟩,⟨Z2342,Z5872,Z2342,Z2342⟩,⟨Z3198,(R (R Z7425 u16 16) u80 80),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3382,(R (R Z7587 u21 21) u85 85),(R u65 Z115 65)⟩,⟨Z1095,Z4318,Z1095,Z1095⟩,⟨Z1818,Z5198,Z1818,Z1818⟩,⟨Z2573,(R (R Z6932 u16 16) u80 80),Z2573,Z2573⟩⟩,⟨⟨(R u72 Z402 72),Z3644,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R u72 Z1241 72),Z4472,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u101 Z1986 101),Z5431,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2796,Z7087,Z2796,Z2796⟩⟩,⟨⟨(R u108 Z606 108),Z3875,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1483,Z4614,Z1483,Z1483⟩,⟨Z2211,Z5669,Z2211,Z2211⟩,⟨(R u121 Z2980 121),Z7266,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z830,Z4170,Z830,Z830⟩,⟨(R u91 Z1580 91),Z5078,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2379,(R (R Z6766 u21 21) u85 85),Z2379,Z2379⟩,⟨(R Z3233 u59 59),(R (R Z7450 u16 16) u80 80),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3268,(R (R Z7486 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z918,Z4218,Z918,Z918⟩,⟨(R Z1632 u16 16),Z5106,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2421,(R (R Z6809 u21 21) u85 85),Z2421,Z2421⟩⟩,⟨⟨(R u72 Z178 72),Z3489,Z7652,(R u72 Z178 72)⟩,⟨Z1141,Z4366,Z1141,Z1141⟩,⟨(R u108 Z1862 108),Z5315,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2639,(R (R Z6960 u21 21) u85 85),Z2639,Z2639⟩⟩,⟨⟨Z486,Z3722,Z486,Z486⟩,⟨Z1353,Z4518,Z1353,Z1353⟩,⟨(R u72 Z2055 72),Z5470,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R u120 Z2888 120),(R (R Z7173 u16 16) u80 80),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z678,Z4076,Z678,Z678⟩,⟨Z1514,Z4662,Z1514,Z1514⟩,⟨(R u108 Z2268 108),Z5767,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z3138 121),Z7334,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u120 Z3301 120),Z7509,(R u65 Z34 65)⟩,⟨(R u27 Z941 27),Z4256,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5147,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2460 u16 16) u44 44),Z6851,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3566,Z7756,(R (R Z270 u8 8) u38 38)⟩,⟨Z1193,Z4402,Z1193,Z1193⟩,⟨(R u101 Z1898 101),Z5366,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R u52 Z2669 52) u56 56),Z7015,(R (R u52 Z2669 52) u56 56),(R (R u52 Z2669 52) u56 56)⟩⟩,⟨⟨Z511,Z3809,Z511,Z511⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z4554,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R Z2143 u44 44),Z5498,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u57 Z2917 57),(R (R Z7199 u16 16) u80 80),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z707,Z4112,Z707,Z707⟩,⟨Z1536,Z4702,Z1536,Z1536⟩,⟨(R u101 Z2310 101),Z5805,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3181,(R (R Z7410 u16 16) u80 80),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3341,(R (R Z7570 u21 21) u85 85),(R u65 Z66 65)⟩,⟨(R u52 Z1008 52),Z4288,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1773,Z5175,Z1773,Z1773⟩,⟨(R u121 Z2519 121),Z6907,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R u72 Z380 72),Z3615,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R (R Z1226 u8 8) u56 56),Z4444,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z1957,Z5401,Z1957,Z1957⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z7072 u16 16) u80 80),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z567,Z3854,Z567,Z567⟩,⟨(R u91 Z1425 91),Z4587,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2163,Z5616,Z2163,Z2163⟩,⟨(R u57 Z2952 57),(R (R Z7225 u21 21) u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z761,Z4144,Z761,Z761⟩,⟨Z1552,Z5059,Z1552,Z1552⟩,⟨(R Z2351 u38 38),Z6731,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3202,(R (R Z7431 u16 16) u80 80),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3388,(R (R Z7594 u21 21) u85 85),(R u65 Z125 65)⟩,⟨Z1109,Z4326,Z1109,Z1109⟩,⟨(R u52 Z1824 52),Z5214,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2585,(R (R Z6936 u16 16) u80 80),Z2585,Z2585⟩⟩,⟨⟨Z406,Z3661,Z406,Z406⟩,⟨(R u120 Z1245 120),Z4480,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u101 Z1996 101),Z5441,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2824,(R (R Z7097 u21 21) u85 85),Z2824,Z2824⟩⟩,⟨⟨Z618,Z3881,Z618,Z618⟩,⟨(R (R Z1498 u85 85) u89 89),Z4622,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨(R u108 Z2252 108),Z5691,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3052,Z7278,Z3052,Z3052⟩⟩,⟨⟨(R u65 Z872 65),Z4182,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1590 91),Z5082,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2388,(R (R Z6782 u16 16) u80 80),Z2388,Z2388⟩,⟨Z3240,(R (R Z7456 u16 16) u80 80),Z3240,Z3240⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3276,(R (R Z7490 u21 21) u85 85),(R u65 Z22 65)⟩,⟨Z924,Z4226,Z924,Z924⟩,⟨Z1647,Z5116,Z1647,Z1647⟩,⟨Z2429,(R (R Z6815 u21 21) u85 85),Z2429,Z2429⟩⟩,⟨⟨(R u72 Z185 72),Z3512,Z7661,(R u72 Z185 72)⟩,⟨(R Z1146 u85 85),Z4374,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1881 37),Z5321,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R (R Z2645 u116 116) u123 123),(R (R Z6965 u21 21) u85 85),(R (R Z2645 u116 116) u123 123),(R (R Z2645 u116 116) u123 123)⟩⟩,⟨⟨Z495,Z3746,Z495,Z495⟩,⟨(R Z1357 u89 89),Z4526,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u121 Z2093 121),Z5474,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u120 Z2895 120),Z7179,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z688,Z4084,Z688,Z688⟩,⟨Z1518,Z4670,Z1518,Z1518⟩,⟨(R u108 Z2272 108),Z5773,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z3149 121),Z7362,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3306,Z7531,(R u1 Z38 1)⟩,⟨(R u91 Z967 91),Z4264,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1733 u38 38),Z5152,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2464,Z6862,Z2464,Z2464⟩⟩,⟨⟨(R u72 Z285 72),Z3574,Z7771,(R u72 Z285 72)⟩,⟨(R Z1197 u85 85),Z4414,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1903 101),Z5372,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2700,Z7028,Z2700,Z2700⟩⟩,⟨⟨(R u27 Z531 27),Z3814,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1397 27),Z4562,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2148,Z5529,Z2148,Z2148⟩,⟨(R u121 Z2932 121),Z7203,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z717,Z4120,Z717,Z717⟩,⟨Z1540,Z4722,Z1540,Z1540⟩,⟨(R u101 Z2317 101),Z5841,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3186,(R (R (R (R Z7414 u16 16) u21 21) u80 80) u85 85),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3357,(R (R Z7577 u21 21) u85 85),(R u65 Z70 65)⟩,⟨Z1027,Z4296,Z1027,Z1027⟩,⟨Z1799,Z5180,Z1799,Z1799⟩,⟨(R u121 Z2532 121),Z6915,(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R u72 Z386 72),Z3620,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u72 Z1233 72),Z4452,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u37 Z1962 37),Z5406,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u120 Z2781 120),(R (R Z7077 u16 16) u80 80),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3861,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1429 91),Z4594,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2193 u44 44) u59 59),Z5640,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨(R u57 Z2956 57),Z7239,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z768,Z4152,Z768,Z768⟩,⟨(R u27 Z1559 27),Z5067,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2365,Z6750,Z2365,Z2365⟩,⟨Z3206,(R (R Z7438 u16 16) u80 80),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3417,(R (R Z7603 u21 21) u85 85),(R u65 Z130 65)⟩,⟨Z1113,Z4334,Z1113,Z1113⟩,⟨Z1831,Z5221,Z1831,Z1831⟩,⟨(R Z2589 u116 116),(R (R Z6941 u16 16) u80 80),(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨(R u65 Z441 65),Z3670,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1319,Z4488,Z1319,Z1319⟩,⟨(R u101 Z2000 101),Z5448,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2831 u56 56),(R (R Z7106 u21 21) u85 85),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z647,Z3886,Z647,Z647⟩,⟨Z1502,Z4630,Z1502,Z1502⟩,⟨(R u108 Z2256 108),Z5716,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u108 Z3097 108),(R (R (R (R Z7294 u16 16) u21 21) u80 80) u85 85),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z896,Z4190,Z896,Z896⟩,⟨(R u91 Z1597 91),Z5087,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2401,(R (R Z6788 u16 16) u80 80),Z2401,Z2401⟩,⟨Z3247,(R (R Z7462 u16 16) u80 80),Z3247,Z3247⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3259 u123 123),(R (R Z7474 u16 16) u80 80),(R u1 Z5 1)⟩,⟨Z906,Z4202,Z906,Z906⟩,⟨Z1617,Z5093,Z1617,Z1617⟩,⟨Z2411,Z6794,Z2411,Z2411⟩⟩,⟨⟨(R Z163 u8 8),Z3439,(R (R Z7621 u21 21) u85 85),(R Z163 u8 8)⟩,⟨Z1134,Z4348,Z1134,Z1134⟩,⟨Z1848,Z5282,Z1848,Z1848⟩,⟨Z2594,Z6948,Z2594,Z2594⟩⟩,⟨⟨Z471,Z3694,Z471,Z471⟩,⟨Z1344,Z4504,Z1344,Z1344⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z5461,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u120 Z2839 120),Z7134,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z666,Z4052,Z666,Z666⟩,⟨Z1507,Z4644,Z1507,Z1507⟩,⟨(R u108 Z2261 108),Z5750,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z3111 57),(R (R Z7302 u16 16) u80 80),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3291,(R (R Z7498 u21 21) u85 85),(R u65 Z27 65)⟩,⟨Z930,Z4242,Z930,Z930⟩,⟨(R Z1657 u80 80),Z5135,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2434,Z6839,Z2434,Z2434⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3542,Z7688,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1167,Z4386,Z1167,Z1167⟩,⟨(R u101 Z1891 101),Z5341,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u52 Z2655 52),Z6976,(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨Z504,Z3754,Z504,Z504⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z4536,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u121 Z2109 121),Z5485,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u120 (R Z2906 u116 116) 120),(R (R Z7190 u16 16) u80 80),(R u120 (R Z2906 u116 116) 120),(R u120 (R Z2906 u116 116) 120)⟩⟩,⟨⟨(R Z695 u16 16),Z4094,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1529,Z4684,Z1529,Z1529⟩,⟨(R u37 Z2278 37),Z5780,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3172,(R (R Z7400 u16 16) u80 80),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3319,Z7552,(R u1 Z43 1)⟩,⟨(R u91 Z982 91),Z4274,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1752,Z5162,Z1752,Z1752⟩,⟨Z2475,(R (R Z6888 u21 21) u85 85),Z2475,Z2475⟩⟩,⟨⟨Z300,Z3591,Z7805,Z300⟩,⟨Z1202,Z4428,Z1202,Z1202⟩,⟨(R u101 Z1935 101),Z5380,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u101 Z2734 101),Z7044,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u91 Z550 91),Z3824,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1402 27),Z4572,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2156 108),Z5591,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),Z7210,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z722,Z4130,Z722,Z722⟩,⟨Z1545,Z4732,Z1545,Z1545⟩,⟨Z2332,Z5860,Z2332,Z2332⟩,⟨Z3194,(R (R (R (R Z7421 u16 16) u21 21) u80 80) u85 85),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3376,(R (R Z7583 u21 21) u85 85),(R u1 Z91 1)⟩,⟨(R Z1039 u116 116),Z4310,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1813,Z5191,Z1813,Z1813⟩,⟨(R u52 Z2554 52),Z6924,(R u52 Z2554 52),(R u52 Z2554 52)⟩⟩,⟨⟨(R u72 Z398 72),Z3639,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1238,Z4466,Z1238,Z1238⟩,⟨(R u37 Z1973 37),Z5415,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u120 Z2793 120),Z7083,(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨(R u108 Z595 108),Z3868,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1470 u25 25),Z4604,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R u108 Z2201 108),Z5662,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2977 121),Z7259,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z774 u80 80),Z4164,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u27 Z1570 27),Z5075,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2376,Z6758,Z2376,Z2376⟩,⟨Z3211,(R (R Z7445 u16 16) u80 80),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3264,(R (R Z7480 u16 16) u80 80),(R u1 Z10 1)⟩,⟨Z913,Z4212,Z913,Z913⟩,⟨(R Z1629 u16 16),Z5100,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2416,(R (R Z6806 u21 21) u85 85),Z2416,Z2416⟩⟩,⟨⟨(R u72 Z172 72),Z3456,(R (R Z7632 u21 21) u85 85),(R u72 Z172 72)⟩,⟨Z1138,Z4360,Z1138,Z1138⟩,⟨(R u108 Z1855 108),Z5300,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u52 Z2604 52),Z6953,(R u52 Z2604 52),(R u52 Z2604 52)⟩⟩,⟨⟨Z481,Z3716,Z481,Z481⟩,⟨Z1350,Z4512,Z1350,Z1350⟩,⟨(R u120 Z2049 120),Z5466,(R u120 Z2049 120),(R u120 Z2049 120)⟩,⟨Z2845,Z7146,Z2845,Z2845⟩⟩,⟨⟨Z671,Z4062,Z671,Z671⟩,⟨Z1511,Z4652,Z1511,Z1511⟩,⟨(R u108 Z2265 108),Z5755,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3132 121),Z7309,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u120 Z3298 120),Z7504,(R u65 Z31 65)⟩,⟨Z934,Z4250,Z934,Z934⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5142,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2443,Z6847,Z2443,Z2443⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3550,Z7739,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1173,Z4396,Z1173,Z1173⟩,⟨(R u101 Z1895 101),Z5357,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u52 Z2662 52),Z7001,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨Z508,Z3763,Z508,Z508⟩,⟨(R u91 Z1387 91),Z4548,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2138 u44 44),Z5492,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u120 (R Z2910 u116 116) 120),(R (R Z7194 u16 16) u80 80),(R u120 (R Z2910 u116 116) 120),(R u120 (R Z2910 u116 116) 120)⟩⟩,⟨⟨Z704,Z4102,Z704,Z704⟩,⟨Z1533,Z4692,Z1533,Z1533⟩,⟨(R u37 Z2296 37),Z5788,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3178,(R (R Z7406 u16 16) u80 80),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3333,(R (R Z7567 u21 21) u85 85),(R u65 Z63 65)⟩,⟨Z1001,Z4282,Z1001,Z1001⟩,⟨Z1762,Z5169,Z1762,Z1762⟩,⟨(R u57 Z2493 57),(R (R Z6902 u16 16) u80 80),(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R u72 Z331 72),Z3596,Z7810,(R u72 Z331 72)⟩,⟨(R Z1222 u8 8),Z4436,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z1939 101),Z5397,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2758,(R (R (R (R Z7069 u16 16) u21 21) u80 80) u85 85),Z2758,Z2758⟩⟩,⟨⟨(R u91 Z558 91),Z3835,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1422 91),Z4584,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2160,Z5605,Z2160,Z2160⟩,⟨(R u57 Z2949 57),(R (R Z7218 u21 21) u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z740,Z4138,Z740,Z740⟩,⟨Z1549,Z5020,Z1549,Z1549⟩,⟨Z2345,Z6719,Z2345,Z2345⟩,⟨Z3199,(R (R Z7426 u16 16) u80 80),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3384,(R (R Z7589 u21 21) u85 85),(R u65 Z116 65)⟩,⟨Z1106,Z4320,Z1106,Z1106⟩,⟨Z1819,Z5202,Z1819,Z1819⟩,⟨Z2574,(R (R (R (R Z6933 u16 16) u21 21) u80 80) u85 85),Z2574,Z2574⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z3645,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨(R u120 Z1242 120),Z4474,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u101 Z1987 101),Z5432,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2797,Z7090,Z2797,Z2797⟩⟩,⟨⟨(R u108 Z607 108),Z3876,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R (R Z1494 u85 85) u89 89),Z4616,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R Z2222 u123 123),Z5671,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u121 Z2981 121),Z7269,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u1 Z833 1),Z4172,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u91 Z1584 91),Z5079,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2380,(R (R Z6779 u16 16) u80 80),Z2380,Z2380⟩,⟨(R Z3234 u59 59),(R (R Z7451 u16 16) u80 80),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3270,(R (R Z7487 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z920,Z4220,Z920,Z920⟩,⟨Z1634,Z5112,Z1634,Z1634⟩,⟨Z2424,(R (R Z6810 u21 21) u85 85),Z2424,Z2424⟩⟩,⟨⟨Z181,Z3491,Z7654,Z181⟩,⟨(R Z1142 u85 85),Z4368,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z1867 u116 116),Z5317,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R Z2641 u116 116) u123 123),(R (R Z6961 u21 21) u85 85),(R (R Z2641 u116 116) u123 123),(R (R Z2641 u116 116) u123 123)⟩⟩,⟨⟨Z488,Z3724,Z488,Z488⟩,⟨(R Z1354 u89 89),Z4520,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u120 (R u72 Z2056 72) 120),Z5471,(R u120 (R u72 Z2056 72) 120),(R u120 (R u72 Z2056 72) 120)⟩,⟨(R u120 Z2889 120),Z7174,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z679,Z4078,Z679,Z679⟩,⟨Z1515,Z4664,Z1515,Z1515⟩,⟨(R u108 Z2269 108),Z5768,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3142 121),Z7335,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨Z35,Z3303,Z7513,Z35⟩,⟨(R u27 Z945 27),Z4258,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5148,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R Z2461 u16 16) u44 44),Z6854,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3569,Z7758,(R (R Z271 u8 8) u38 38)⟩,⟨Z1194,Z4404,Z1194,Z1194⟩,⟨(R u101 Z1899 101),Z5367,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R u52 Z2670 52) u56 56),Z7022,(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩⟩,⟨⟨Z512,Z3810,Z512,Z512⟩,⟨Z1394,Z4556,Z1394,Z1394⟩,⟨(R u108 Z2144 108),Z5506,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2924 57),(R (R Z7200 u16 16) u80 80),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z714,Z4114,Z714,Z714⟩,⟨Z1537,Z4704,Z1537,Z1537⟩,⟨(R u101 Z2311 101),Z5814,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3182,(R (R (R (R Z7411 u16 16) u21 21) u80 80) u85 85),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3351,(R (R Z7572 u21 21) u85 85),(R u65 Z67 65)⟩,⟨(R u52 Z1009 52),Z4290,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨Z1786,Z5176,Z1786,Z1786⟩,⟨(R u121 Z2523 121),Z6908,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R u72 Z382 72),Z3616,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R (R Z1227 u8 8) u56 56),Z4446,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u37 Z1959 37),Z5402,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z7073 u16 16) u80 80),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z579,Z3858,Z579,Z579⟩,⟨(R u91 Z1426 91),Z4588,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2168,Z5633,Z2168,Z2168⟩,⟨(R u57 Z2953 57),(R (R Z7226 u21 21) u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z764,Z4146,Z764,Z764⟩,⟨Z1553,Z5063,Z1553,Z1553⟩,⟨(R Z2353 u38 38),(R (R Z6733 u16 16) u80 80),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3203,(R (R Z7432 u16 16) u80 80),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3390,(R (R Z7595 u21 21) u85 85),(R u65 Z126 65)⟩,⟨Z1110,Z4328,Z1110,Z1110⟩,⟨Z1825,Z5215,Z1825,Z1825⟩,⟨Z2586,(R (R Z6937 u16 16) u80 80),Z2586,Z2586⟩⟩,⟨⟨(R u1 Z411 1),Z3663,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u120 (R u72 Z1246 72) 120),Z4482,(R u120 (R u72 Z1246 72) 120),(R u120 (R u72 Z1246 72) 120)⟩,⟨(R u101 Z1997 101),Z5443,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2827 u56 56),(R (R Z7099 u21 21) u85 85),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z621,Z3882,Z621,Z621⟩,⟨(R (R Z1499 u85 85) u89 89),Z4624,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨(R u108 Z2253 108),Z5695,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R (R Z3075 u44 44) u59 59),Z7280,(R (R Z3075 u44 44) u59 59),(R (R Z3075 u44 44) u59 59)⟩⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z4184,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u91 Z1591 91),Z5083,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2389,(R (R Z6783 u16 16) u80 80),Z2389,Z2389⟩,⟨Z3241,(R (R Z7458 u16 16) u80 80),Z3241,Z3241⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3277,(R (R Z7491 u21 21) u85 85),(R u65 Z23 65)⟩,⟨Z925,Z4228,Z925,Z925⟩,⟨(R Z1653 u80 80),Z5124,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2430,Z6819,Z2430,Z2430⟩⟩,⟨⟨(R u72 Z186 72),Z3536,Z7662,(R u72 Z186 72)⟩,⟨Z1147,Z4376,Z1147,Z1147⟩,⟨(R u37 Z1885 37),Z5322,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2646 u123 123),(R (R Z6966 u21 21) u85 85),(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨Z497,Z3747,Z497,Z497⟩,⟨(R Z1358 u89 89),Z4528,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u121 Z2096 121),Z5478,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u120 Z2899 120),Z7182,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z689,Z4086,Z689,Z689⟩,⟨Z1519,Z4672,Z1519,Z1519⟩,⟨(R u108 Z2273 108),Z5774,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z3150 121),Z7371,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u120 Z3307 120),Z7534,(R u1 Z39 1)⟩,⟨(R u91 Z970 91),Z4266,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1734 u38 38),Z5154,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u108 Z2466 108),Z6869,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R u72 Z287 72),Z3575,Z7773,(R u72 Z287 72)⟩,⟨(R Z1198 u85 85),Z4416,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1904 101),Z5375,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u37 Z2703 37),Z7029,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u91 Z541 91),Z3816,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1398 27),Z4564,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2150,Z5544,Z2150,Z2150⟩,⟨(R u121 Z2933 121),Z7204,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z718 u80 80),Z4122,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1541,Z4724,Z1541,Z1541⟩,⟨(R u101 Z2320 101),Z5850,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3187,(R (R (R (R Z7415 u16 16) u21 21) u80 80) u85 85),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3359,(R (R Z7578 u21 21) u85 85),(R u65 Z71 65)⟩,⟨Z1029,Z4302,Z1029,Z1029⟩,⟨Z1801,Z5181,Z1801,Z1801⟩,⟨Z2537,Z6916,Z2537,Z2537⟩⟩,⟨⟨(R u72 Z389 72),Z3632,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R u120 Z1234 120),Z4458,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u37 Z1969 37),Z5407,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2784,(R (R Z7079 u16 16) u80 80),Z2784,Z2784⟩⟩,⟨⟨(R Z589 u44 44),Z3862,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1430 91),Z4596,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2194 u44 44) u59 59),Z5642,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨(R u121 Z2973 121),Z7242,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z770,Z4154,Z770,Z770⟩,⟨(R u27 Z1560 27),Z5070,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2367,(R (R Z6751 u21 21) u85 85),Z2367,Z2367⟩,⟨Z3207,(R (R Z7439 u16 16) u80 80),Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z139,Z3432,(R (R Z7606 u21 21) u85 85),Z139⟩,⟨Z1114,Z4336,Z1114,Z1114⟩,⟨(R u52 Z1834 52),Z5251,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R Z2590 u116 116),(R (R Z6943 u16 16) u80 80),(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3689,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1324,Z4490,Z1324,Z1324⟩,⟨Z2009,Z5451,Z2009,Z2009⟩,⟨(R u120 Z2833 120),Z7110,(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z648,Z3891,Z648,Z648⟩,⟨Z1503,Z4632,Z1503,Z1503⟩,⟨(R u108 Z2257 108),Z5732,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R (R Z3100 u116 116) u123 123),(R (R Z7296 u16 16) u80 80),(R (R Z3100 u116 116) u123 123),(R (R Z3100 u116 116) u123 123)⟩⟩,⟨⟨Z898,Z4192,Z898,Z898⟩,⟨(R u91 Z1598 91),Z5089,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2403,(R (R Z6790 u16 16) u80 80),Z2403,Z2403⟩,⟨Z3251,(R (R Z7463 u16 16) u80 80),Z3251,Z3251⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3260 u123 123),(R (R Z7476 u16 16) u80 80),(R u1 Z6 1)⟩,⟨Z909,Z4204,Z909,Z909⟩,⟨Z1621,Z5095,Z1621,Z1621⟩,⟨Z2412,Z6795,Z2412,Z2412⟩⟩,⟨⟨(R Z164 u8 8),Z3441,(R (R Z7622 u21 21) u85 85),(R Z164 u8 8)⟩,⟨Z1135,Z4350,Z1135,Z1135⟩,⟨(R u108 Z1849 108),Z5295,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u52 Z2597 52),Z6949,(R u52 Z2597 52),(R u52 Z2597 52)⟩⟩,⟨⟨Z472,Z3696,Z472,Z472⟩,⟨Z1345,Z4506,Z1345,Z1345⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5462,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u120 Z2840 120),Z7135,(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨Z668,Z4056,Z668,Z668⟩,⟨Z1508,Z4646,Z1508,Z1508⟩,⟨(R u108 Z2262 108),Z5751,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z3112 57),(R (R Z7304 u16 16) u80 80),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u120 Z3292 120),(R (R Z7499 u21 21) u85 85),(R u65 Z28 65)⟩,⟨Z931,Z4244,Z931,Z931⟩,⟨(R Z1658 u80 80),Z5136,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2435,Z6840,Z2435,Z2435⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3545,Z7699,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1168,Z4388,Z1168,Z1168⟩,⟨(R u101 Z1892 101),Z5346,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u52 Z2656 52),Z6986,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨Z505,Z3756,Z505,Z505⟩,⟨(R u91 Z1379 91),Z4542,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2112,Z5487,Z2112,Z2112⟩,⟨(R u120 (R Z2907 u116 116) 120),(R (R Z7191 u16 16) u80 80),(R u120 (R Z2907 u116 116) 120),(R u120 (R Z2907 u116 116) 120)⟩⟩,⟨⟨(R Z697 u16 16),Z4096,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1530,Z4686,Z1530,Z1530⟩,⟨(R u37 Z2285 37),Z5782,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3173,(R (R Z7401 u16 16) u80 80),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3322,Z7554,(R u1 Z44 1)⟩,⟨Z985,Z4276,Z985,Z985⟩,⟨Z1759,Z5163,Z1759,Z1759⟩,⟨(R u108 Z2478 108),Z6896,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨(R Z322 u8 8),Z3593,Z7806,(R Z322 u8 8)⟩,⟨Z1203,Z4430,Z1203,Z1203⟩,⟨(R u101 Z1936 101),Z5381,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u101 Z2738 101),Z7045,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z554 91),Z3825,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1403 27),Z4578,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2157 108),Z5596,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z2946,Z7212,Z2946,Z2946⟩⟩,⟨⟨(R Z723 u80 80),Z4132,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1546,Z4906,Z1546,Z1546⟩,⟨Z2335,Z5861,Z2335,Z2335⟩,⟨Z3195,(R (R (R (R Z7422 u16 16) u21 21) u80 80) u85 85),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3378,(R (R Z7585 u21 21) u85 85),(R u1 Z92 1)⟩,⟨(R Z1040 u116 116),Z4312,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1814,Z5192,Z1814,Z1814⟩,⟨(R u52 Z2557 52),Z6926,(R u52 Z2557 52),(R u52 Z2557 52)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z3641,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨(R u72 Z1239 72),Z4468,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u37 Z1974 37),Z5416,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u120 Z2794 120),Z7084,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R u108 Z600 108),Z3873,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1476,Z4610,Z1476,Z1476⟩,⟨(R u108 Z2203 108),Z5665,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2978 121),Z7262,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z775 u80 80),Z4166,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u27 Z1571 27),Z5076,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2377,Z6759,Z2377,Z2377⟩,⟨Z3219,(R (R Z7447 u16 16) u80 80),Z3219,Z3219⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3265,(R (R Z7481 u16 16) u80 80),(R u1 Z15 1)⟩,⟨Z914,Z4214,Z914,Z914⟩,⟨(R Z1630 u16 16),Z5101,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2418,(R (R Z6807 u21 21) u85 85),Z2418,Z2418⟩⟩,⟨⟨Z175,Z3460,Z7646,Z175⟩,⟨Z1139,Z4362,Z1139,Z1139⟩,⟨Z1857,Z5310,Z1857,Z1857⟩,⟨Z2632,Z6956,Z2632,Z2632⟩⟩,⟨⟨Z484,Z3718,Z484,Z484⟩,⟨Z1351,Z4514,Z1351,Z1351⟩,⟨(R u120 (R u72 Z2053 72) 120),Z5467,(R u120 (R u72 Z2053 72) 120),(R u120 (R u72 Z2053 72) 120)⟩,⟨Z2858,Z7161,Z2858,Z2858⟩⟩,⟨⟨Z676,Z4070,Z676,Z676⟩,⟨Z1512,Z4654,Z1512,Z1512⟩,⟨(R u108 Z2266 108),Z5759,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z3136 121),Z7312,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u120 Z3299 120),Z7506,(R u65 Z32 65)⟩,⟨Z935,Z4252,Z935,Z935⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5145,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2449,Z6848,Z2449,Z2449⟩⟩,⟨⟨Z247,Z3563,Z7742,Z247⟩,⟨(R Z1174 u21 21),Z4398,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z1896 101),Z5360,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u52 Z2663 52),Z7010,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨Z509,Z3799,Z509,Z509⟩,⟨(R u91 Z1388 91),Z4550,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2140 u44 44),Z5493,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u120 (R Z2911 u116 116) 120),(R (R Z7196 u16 16) u80 80),(R u120 (R Z2911 u116 116) 120),(R u120 (R Z2911 u116 116) 120)⟩⟩,⟨⟨Z705,Z4104,Z705,Z705⟩,⟨Z1534,Z4698,Z1534,Z1534⟩,⟨(R u101 Z2304 101),Z5796,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3179,(R (R Z7408 u16 16) u80 80),Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3337,(R (R Z7568 u21 21) u85 85),(R u65 Z64 65)⟩,⟨(R u52 Z1002 52),Z4284,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1763,Z5171,Z1763,Z1763⟩,⟨(R u57 Z2499 57),Z6903,(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨(R u72 Z334 72),Z3613,Z7846,(R u72 Z334 72)⟩,⟨(R (R Z1224 u8 8) u56 56),Z4438,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z1940 101),Z5398,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2771,(R (R Z7070 u16 16) u80 80),Z2771,Z2771⟩⟩,⟨⟨Z560,Z3840,Z560,Z560⟩,⟨(R u91 Z1423 91),Z4585,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2161,Z5606,Z2161,Z2161⟩,⟨(R u57 Z2950 57),(R (R Z7221 u21 21) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z747 u16 16),Z4140,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1550,Z5057,Z1550,Z1550⟩,⟨Z2348,Z6721,Z2348,Z2348⟩,⟨Z3200,(R (R Z7428 u16 16) u80 80),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3385,(R (R Z7591 u21 21) u85 85),(R u65 Z117 65)⟩,⟨Z1107,Z4322,Z1107,Z1107⟩,⟨(R u52 Z1821 52),Z5212,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2577,(R (R Z6934 u16 16) u80 80),Z2577,Z2577⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z3649,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨(R u120 (R u72 Z1243 72) 120),Z4476,(R u120 (R u72 Z1243 72) 120),(R u120 (R u72 Z1243 72) 120)⟩,⟨(R u101 Z1988 101),Z5436,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2804,Z7092,Z2804,Z2804⟩⟩,⟨⟨(R u108 Z611 108),Z3879,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R (R Z1495 u85 85) u89 89),Z4618,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R u108 Z2250 108),Z5688,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2982 121),Z7270,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4178,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1585 91),Z5080,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2381,(R (R (R (R Z6780 u16 16) u21 21) u80 80) u85 85),Z2381,Z2381⟩,⟨(R Z3237 u59 59),(R (R Z7452 u16 16) u80 80),(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3271,(R (R Z7488 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z921,Z4222,Z921,Z921⟩,⟨Z1636,Z5113,Z1636,Z1636⟩,⟨Z2427,(R (R Z6812 u21 21) u85 85),Z2427,Z2427⟩⟩,⟨⟨Z182,Z3495,Z7655,Z182⟩,⟨(R Z1144 u85 85),Z4370,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z1879 37),Z5318,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2642 u116 116) u123 123),(R (R Z6962 u21 21) u85 85),(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩⟩,⟨⟨Z491,Z3742,Z491,Z491⟩,⟨(R Z1355 u89 89),Z4522,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u120 (R u72 Z2057 72) 120),Z5472,(R u120 (R u72 Z2057 72) 120),(R u120 (R u72 Z2057 72) 120)⟩,⟨(R u120 Z2893 120),Z7177,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z680,Z4080,Z680,Z680⟩,⟨Z1516,Z4666,Z1516,Z1516⟩,⟨(R u108 Z2270 108),Z5771,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z3143 121),Z7347,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u120 Z3304 120),Z7516,(R u1 Z36 1)⟩,⟨(R u27 Z954 27),Z4260,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1712,Z5150,Z1712,Z1712⟩,⟨(R u108 Z2462 108),Z6857,(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨(R Z272 u38 38),Z3570,Z7762,(R Z272 u38 38)⟩,⟨(R Z1195 u85 85),Z4410,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1901 101),Z5370,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R u52 Z2672 52) u56 56),Z7024,(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩⟩,⟨⟨(R u27 Z518 27),Z3811,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1395 27),Z4558,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2145 108),Z5507,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z7201 u16 16) u80 80),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z715,Z4116,Z715,Z715⟩,⟨Z1538,Z4706,Z1538,Z1538⟩,⟨(R u101 Z2313 101),Z5815,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3183,(R (R (R (R Z7412 u16 16) u21 21) u80 80) u85 85),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3352,(R (R Z7573 u21 21) u85 85),(R u65 Z68 65)⟩,⟨Z1010,Z4292,Z1010,Z1010⟩,⟨Z1787,Z5177,Z1787,Z1787⟩,⟨(R u121 Z2525 121),Z6909,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R u72 Z383 72),Z3617,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u72 Z1230 72),Z4448,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u37 Z1960 37),Z5403,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z7074 u16 16) u80 80),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R Z586 u16 16),Z3859,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u91 Z1427 91),Z4590,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2170,Z5635,Z2170,Z2170⟩,⟨(R u57 Z2954 57),Z7229,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z765,Z4148,Z765,Z765⟩,⟨(R u27 Z1554 27),Z5065,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2354 u38 38),Z6748,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3204,(R (R Z7434 u16 16) u80 80),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3413,(R (R Z7597 u21 21) u85 85),(R u65 Z127 65)⟩,⟨Z1111,Z4330,Z1111,Z1111⟩,⟨(R u52 Z1828 52),Z5216,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2587,(R (R Z6938 u16 16) u80 80),Z2587,Z2587⟩⟩,⟨⟨(R u65 Z434 65),Z3665,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u120 (R u72 Z1247 72) 120),Z4484,(R u120 (R u72 Z1247 72) 120),(R u120 (R u72 Z1247 72) 120)⟩,⟨(R u101 Z1998 101),Z5445,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2829 u56 56),(R (R Z7101 u21 21) u85 85),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z640,Z3883,Z640,Z640⟩,⟨Z1500,Z4626,Z1500,Z1500⟩,⟨(R u108 Z2254 108),Z5710,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u108 Z3090 108),Z7282,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z883,Z4186,Z883,Z883⟩,⟨(R u91 Z1592 91),Z5085,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2392,(R (R Z6784 u16 16) u80 80),Z2392,Z2392⟩,⟨Z3245,(R (R Z7459 u16 16) u80 80),Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3280,(R (R Z7492 u21 21) u85 85),(R u65 Z24 65)⟩,⟨Z926,Z4230,Z926,Z926⟩,⟨Z1654,Z5125,Z1654,Z1654⟩,⟨Z2431,Z6821,Z2431,Z2431⟩⟩,⟨⟨Z187,Z3538,Z7665,Z187⟩,⟨Z1148,Z4380,Z1148,Z1148⟩,⟨(R (R u37 Z1888 37) u38 38),Z5324,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u52 Z2649 52),(R (R Z6968 u21 21) u85 85),(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨Z498,Z3749,Z498,Z498⟩,⟨(R u27 Z1363 27),Z4530,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u121 Z2100 121),Z5479,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u120 Z2900 120),Z7187,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z690,Z4088,Z690,Z690⟩,⟨Z1520,Z4674,Z1520,Z1520⟩,⟨(R u108 Z2274 108),Z5776,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3155,Z7387,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u120 Z3308 120),Z7537,(R u1 Z40 1)⟩,⟨(R u91 Z971 91),Z4268,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1735 u38 38),Z5155,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u108 Z2467 108),Z6873,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R u72 Z288 72),Z3578,Z7774,(R u72 Z288 72)⟩,⟨Z1199,Z4422,Z1199,Z1199⟩,⟨(R u101 Z1932 101),Z5376,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R Z2722 u21 21),Z7030,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R u91 Z544 91),Z3817,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1399 27),Z4566,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2152,Z5549,Z2152,Z2152⟩,⟨(R u121 Z2939 121),Z7205,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z719 u80 80),Z4124,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1542,Z4726,Z1542,Z1542⟩,⟨(R u101 Z2322 101),Z5851,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3188,(R (R (R (R Z7417 u16 16) u21 21) u80 80) u85 85),Z3188,Z3188⟩⟩⟩,⟨⟨⟨Z88,Z3372,(R (R Z7579 u21 21) u85 85),Z88⟩,⟨Z1036,Z4304,Z1036,Z1036⟩,⟨Z1808,Z5182,Z1808,Z1808⟩,⟨Z2541,(R (R Z6917 u16 16) u80 80),Z2541,Z2541⟩⟩,⟨⟨(R u72 Z391 72),Z3633,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u72 Z1235 72),Z4460,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u37 Z1970 37),Z5409,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u120 Z2790 120),(R (R Z7080 u16 16) u80 80),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z3863,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1446,Z4598,Z1446,Z1446⟩,⟨(R (R Z2195 u44 44) u59 59),Z5656,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,⟨(R u121 Z2974 121),Z7251,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z771 u80 80),Z4156,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u27 Z1564 27),Z5072,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2368,Z6754,Z2368,Z2368⟩,⟨Z3208,(R (R Z7441 u16 16) u80 80),Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z141,Z3433,(R (R Z7607 u21 21) u85 85),Z141⟩,⟨Z1115,Z4340,Z1115,Z1115⟩,⟨(R u52 Z1837 52),Z5271,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R Z2591 u116 116),(R (R Z6944 u16 16) u80 80),(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨(R Z455 u89 89),Z3690,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R Z1329 u25 25),Z4492,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2011,Z5452,Z2011,Z2011⟩,⟨(R u120 Z2834 120),Z7119,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z657,Z3934,Z657,Z657⟩,⟨Z1504,Z4638,Z1504,Z1504⟩,⟨(R u108 Z2258 108),Z5735,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3105,(R (R Z7297 u16 16) u80 80),Z3105,Z3105⟩⟩,⟨⟨Z901,Z4194,Z901,Z901⟩,⟨Z1603,Z5090,Z1603,Z1603⟩,⟨Z2404,(R (R Z6791 u16 16) u80 80),Z2404,Z2404⟩,⟨Z3252,(R (R Z7465 u16 16) u80 80),Z3252,Z3252⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38937 ok38937)
