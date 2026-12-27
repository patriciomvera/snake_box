import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s29472 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277117) (lf 7674728336952530599984) (lf 57349)) (node (lf 125905692565667) (lf 1026943873429831776) (lf 125905692565667) (lf 125905692565667)) (node (lf 12819325103) (lf 1080990365681238056) (lf 12819325103) (lf 12819325103)) (node (lf 131407277777095) (lf 107761535320076) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1171595) (lf 3539321) (lf 8560226107782356140102) (lf 1171595)) (node (lf 33538393350181) (lf 9150341748868272947224) (lf 33538393350181) (lf 33538393350181)) (node (lf 1794243) (lf 9298167918430513791028) (lf 1794243) (lf 1794243)) (node (lf 1135039063399366828) (lf 127552879132686) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 5838675991) (lf 1135014318951071772) (lf 5838675991) (lf 5838675991)) (node (lf 12953460905) (lf 7895990175650529263644) (lf 12953460905) (lf 12953460905)) (node (lf 1540282755446259734) (lf 7231754255613330292744) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 9298276040562678857908) (lf 8191291198819703324692) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12684861581) (lf 1026927929101942830) (lf 12684861581) (lf 12684861581)) (node (lf 137451705696443) (lf 9297915704756752678942) (lf 137451705696443) (lf 137451705696443)) (node (lf 122610245099679) (lf 8117459179931387346952) (lf 122610245099679) (lf 122610245099679)) (node (lf 8389402689) (lf 103365099356196) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 1335435) (lf 3342667) (lf 130853695766576) (lf 1335435)) (node (lf 8412526040113757855876) (lf 1117018065000661092) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115557171377) (lf 9297996777246626889772) (lf 106115557171377) (lf 106115557171377)) (node (lf 66527500754985) (lf 103363488743436) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1171597) (lf 711652313336627224) (lf 122059750096976) (lf 1171597)) (node (lf 130304812884109) (lf 9297996766251510611992) (lf 130304812884109) (lf 130304812884109)) (node (lf 7449731087) (lf 9150620990736868098106) (lf 7449731087) (lf 7449731087)) (node (lf 9372022478413690945710) (lf 120955809267726) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1261038683667218440) (lf 1116979578335592478) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 134702859460773) (lf 7084387479601361141788) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967087323) (lf 7674512142180183867400) (lf 14967087323) (lf 14967087323)) (node (lf 16980599003) (lf 90170288537626) (lf 16980599003) (lf 16980599003))) (node (node (lf 10671579279) (lf 131954483036212) (lf 10671579279) (lf 10671579279)) (node (lf 35738221977629) (lf 1080969474288910366) (lf 35738221977629) (lf 35738221977629)) (node (lf 15101321437) (lf 8560280116893024223240) (lf 15101321437) (lf 15101321437)) (node (lf 3326221) (lf 129753378816036) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10000375941) (lf 3342685) (lf 120958896275516) (lf 10000375941)) (node (lf 8486285992611741450374) (lf 1135043458626453624) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 116561454579844) (lf 8264952088618760306734) (lf 116561454579844) (lf 116561454579844)) (node (lf 9150666052579048063144) (lf 8707754992490189996044) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1812127763) (lf 1116976279800709144) (lf 130856648556636) (lf 1812127763)) (node (lf 131403519221903) (lf 6346391615862070296604) (lf 131403519221903) (lf 131403519221903)) (node (lf 16175079633) (lf 9372081002112122585152) (lf 16175079633) (lf 16175079633)) (node (lf 1007715) (lf 8781343814799604269076) (lf 1007715) (lf 1007715))) (node (node (lf 120409073885339) (lf 1026927928699289640) (lf 120409073885339) (lf 120409073885339)) (node (lf 1368215) (lf 8265096193911231774748) (lf 1368215) (lf 1368215)) (node (lf 12839492374438441861204) (lf 6936714436824497684488) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139105067180221) (lf 107762474844186) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1581215) (lf 963877535526600768) (lf 1581215) (lf 1581215)) (node (lf 103916399665309) (lf 1144046257351671838) (lf 103916399665309) (lf 103916399665309)) (node (lf 57731139018789) (lf 5682263784414951669772) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490077) (lf 127555966140476) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208351879) (lf 3195245) (lf 8560226106682844512324) (lf 11208351879)) (node (lf 128104984289447) (lf 1080949682676662296) (lf 128104984289447) (lf 128104984289447)) (node (lf 7047094343) (lf 1144046258425413678) (lf 7047094343) (lf 7047094343)) (node (lf 68726792429613) (lf 8781650055176219508748) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 99516071190675) (lf 878304192388087836) (lf 99516071190675) (lf 99516071190675)) (node (lf 1369129474381430824) (lf 8486258964412544385052) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 121510330785989) (lf 9298276029010826690656) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389566565) (lf 8560081965106489327636) (lf 8389566565) (lf 8389566565))) (node (node (lf 51131384569877) (lf 1008913530458210348) (lf 51131384569877) (lf 51131384569877)) (node (lf 16711622837) (lf 1080990364875931676) (lf 16711622837) (lf 16711622837)) (node (lf 1135028616763703452) (lf 96766150443016) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 14093884496544365527102) (lf 107763145932836) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 15235063971) (lf 1026937272601968724) (lf 15235063971) (lf 15235063971)) (node (lf 9298023808194401632412) (lf 8486340035802906968104) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 134706081079493) (lf 8117261023746805940236) (lf 134706081079493) (lf 134706081079493)) (node (lf 3375413) (lf 122059750096976) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 286739) (lf 3408193) (lf 7674737344151785357360) (lf 286739)) (node (lf 125905692598437) (lf 1117015862219309152) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325167) (lf 1144046258022760488) (lf 17114325167) (lf 17114325167)) (node (lf 127008828350631) (lf 120955675049996) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1206988890263601156) (lf 3416479) (lf 122059079008326) (lf 1206988890263601156)) (node (lf 59927477755949) (lf 7896017195049270280216) (lf 59927477755949) (lf 59927477755949)) (node (lf 1925259) (lf 9298276004821570879540) (lf 1925259) (lf 1925259)) (node (lf 13503584176538449985582) (lf 7231970431693979353102) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10671562903) (lf 810734803673841694) (lf 10671562903) (lf 10671562903)) (node (lf 8855301943827497320616) (lf 9297942725255005323292) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 122609976533143) (lf 8559919828922833928200) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712106216) (lf 120956211920916) (lf 16712106216) (lf 16712106216))) (node (node (lf 121508719730837) (lf 1135002772938129454) (lf 121508719730837) (lf 121508719730837)) (node (lf 1548349) (lf 1080959578684112926) (lf 1548349) (lf 1548349)) (node (lf 9371954918371161194702) (lf 114358336749576) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 1729451534465105984) (lf 8117450188125295378468) (lf 1729451534465105984) (lf 1729451534465105984)))) (node (node (node (lf 7158066364012550996100) (lf 3293521) (lf 8781650074967428808752) (lf 7158066364012550996100)) (node (lf 6912548903) (lf 1144039662764933220) (lf 6912548903) (lf 6912548903)) (node (lf 869299194305118384) (lf 9298023798844391161900) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047258153) (lf 8781496932788888633356) (lf 7047258153) (lf 7047258153))) (node (node (lf 1712271) (lf 878300893584719896) (lf 8191345275000580702288) (lf 1712271)) (node (lf 1062952877965025420) (lf 8486511163792654336024) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14027448463) (lf 9298276008120105762874) (lf 14027448463) (lf 14027448463)) (node (lf 132507192074449) (lf 8191345238716696985614) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10268893321) (lf 1144001176099864606) (lf 10268893321) (lf 10268893321)) (node (lf 1098981675520925860) (lf 8486340029205837201436) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14967070931) (lf 8781316786604770230280) (lf 14967070931) (lf 14967070931)) (node (lf 17114816699) (lf 108861986488346) (lf 17114816699) (lf 17114816699))) (node (node (lf 14966579351) (lf 864793392365174842) (lf 14966579351) (lf 14966579351)) (node (lf 68723839311901) (lf 9298122870339612098590) (lf 68723839311901) (lf 68723839311901)) (node (lf 6913040483) (lf 8781695088973470040072) (lf 6913040483) (lf 6913040483)) (node (lf 3260687) (lf 107763951239216) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13221666949) (lf 3342687) (lf 130854501072956) (lf 13221666949)) (node (lf 31339370061861) (lf 1144052856904466556) (lf 31339370061861) (lf 31339370061861)) (node (lf 6912925767) (lf 9150422825756193669166) (lf 6912925767) (lf 6912925767)) (node (lf 1925227) (lf 8560226075896518934540) (lf 1925227) (lf 1925227))) (node (node (lf 10403111059) (lf 711654512359882780) (lf 129757942218856) (lf 10403111059)) (node (lf 1071961176731410598) (lf 7895918118056491204636) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14430150867) (lf 9298276022413756923988) (lf 14430150867) (lf 14430150867)) (node (lf 2056437) (lf 7674584206371291693076) (lf 2056437) (lf 2056437))) (node (node (lf 8043618172539944263818) (lf 1116999921246863400) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 3825639465) (lf 9298122869240100470812) (lf 3825639465) (lf 3825639465)) (node (lf 12839492374438441811996) (lf 8117306057544056471560) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139104664395965) (lf 8191291202118238208026) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12953297049) (lf 1026927930309902400) (lf 12953297049) (lf 12953297049)) (node (lf 106115557138589) (lf 6641611585233067819048) (lf 106115557138589) (lf 106115557138589)) (node (lf 130307766132963) (lf 7305577262904345001996) (lf 130307766132963) (lf 130307766132963)) (node (lf 3309861) (lf 114362363281476) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122313) (lf 3162479) (lf 127556503011396) (lf 1122313)) (node (lf 101716168319113) (lf 6420178589958019465240) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436383241) (lf 8412553066105004310580) (lf 5436383241) (lf 5436383241)) (node (lf 1639378441399468076) (lf 81373390077966) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 99516339658901) (lf 954870333855924252) (lf 99516339658901) (lf 99516339658901)) (node (lf 132503030849709) (lf 6641602571436743295004) (lf 132503030849709) (lf 132503030849709)) (node (lf 121510330671253) (lf 9150621013826612281444) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852564533) (lf 8560136008302017871892) (lf 7852564533) (lf 7852564533))) (node (node (lf 10478164998020038557708) (lf 131954482970668) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 16711622825) (lf 1135039057962696732) (lf 16711622825) (lf 16711622825)) (node (lf 53332690034719) (lf 103363220307976) (lf 53332690034719) (lf 53332690034719)) (node (lf 140204511707326) (lf 120957285662756) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 29140078370853) (lf 131955624009812) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592303) (lf 1080969474959999016) (lf 4362592303) (lf 4362592303)) (node (lf 9003074085041039229124) (lf 90169349013516) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3506485) (lf 1802332) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 114361021104176) (lf 1204357)) (node (lf 125906229502117) (lf 1135030259721961539) (lf 125906229502117) (lf 125906229502117)) (node (lf 35738356260913) (lf 6862999537914772619308) (lf 35738356260913) (lf 35738356260913)) (node (lf 1044962122311188646) (lf 7231916387398939181068) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 11611119757) (lf 3441023) (lf 8191345269503022563398) (lf 11611119757)) (node (lf 59927477723149) (lf 1080962876816392216) (lf 59927477723149) (lf 59927477723149)) (node (lf 6376005711) (lf 8412670162993851039802) (lf 6376005711) (lf 6376005711)) (node (lf 132507192058031) (lf 7674728318260832927758) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14429708439) (lf 954870333990141982) (lf 14429708439) (lf 14429708439)) (node (lf 11363716799950966136868) (lf 7896017197248293535772) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 122060220711062) (lf 8190993954647226564616) (lf 122060220711062) (lf 122060220711062)) (node (lf 16712007864) (lf 130851816718356) (lf 16712007864) (lf 16712007864))) (node (node (lf 34636696870927) (lf 878307492533633076) (lf 34636696870927) (lf 34636696870927)) (node (lf 68723839311931) (lf 8486313008707584557086) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371954918370892693662) (lf 8707800026287440527368) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3383707) (lf 8707755005684329529380) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409392645) (lf 3359063) (lf 8117450201319434911804) (lf 1409392645)) (node (lf 6912532487) (lf 1135033563021803622) (lf 6912532487) (lf 6912532487)) (node (lf 1614019) (lf 9371954890327439704108) (lf 1614019) (lf 1614019)) (node (lf 128108608659625) (lf 8117450174931155845132) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1450125) (lf 954870333587488792) (lf 8560289163674697580624) (lf 1450125)) (node (lf 26941189316623) (lf 8486529178191163850776) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040845519) (lf 9298167925027583557696) (lf 16040845519) (lf 16040845519)) (node (lf 1085498367919587504) (lf 6493947549655459119124) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12416393353) (lf 783718703467708456) (lf 12416393353) (lf 12416393353)) (node (lf 466967) (lf 9371783744745506291740) (lf 466967) (lf 466967)) (node (lf 16846119067) (lf 7231817306008113594376) (lf 16846119067) (lf 16846119067)) (node (lf 2072701) (lf 96767358402586) (lf 2072701) (lf 2072701))) (node (node (lf 105014032031887) (lf 1026922978950807610) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570745373) (lf 9150593953745941037086) (lf 68723570745373) (lf 68723570745373)) (node (lf 15772475619) (lf 7231763265011608305676) (lf 15772475619) (lf 15772475619)) (node (lf 3375385) (lf 120958090969136) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4764803079) (lf 3539301) (lf 108864805060676) (lf 4764803079)) (node (lf 31339370061833) (lf 6420169582758764707864) (lf 31339370061833) (lf 31339370061833)) (node (lf 1035945575865442498) (lf 1080987067548958766) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040960235) (lf 122055186694156) (lf 16040960235) (lf 16040960235))) (node (node (lf 1220629) (lf 878296495806578716) (lf 8781650099156684619868) (lf 1220629)) (node (lf 1071961176664227982) (lf 9150296715071022415900) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134419) (lf 1080989269927690336) (lf 14430134419) (lf 14430134419)) (node (lf 2056403) (lf 107762072190996) (lf 2056403) (lf 2056403))) (node (node (lf 15944730714125) (lf 878300894926897196) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362543129) (lf 1080987066340999196) (lf 4362543129) (lf 4362543129)) (node (lf 121510733455517) (lf 107761266884616) (lf 121510733455517) (lf 121510733455517)) (node (lf 1139548161054572732) (lf 122056126218266) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 15101075613) (lf 1116998270033264704) (lf 15101075613) (lf 15101075613)) (node (lf 139101174472861) (lf 6862999535715749363752) (lf 139101174472861) (lf 139101174472861)) (node (lf 130307497681061) (lf 8559955859918876213260) (lf 130307497681061) (lf 130307497681061)) (node (lf 3457321) (lf 127556503011396) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11342520455) (lf 3342703) (lf 8560280149878373056580) (lf 11342520455)) (node (lf 128105521160329) (lf 8412426949922274918424) (lf 128105521160329) (lf 128105521160329)) (node (lf 876623) (lf 9297996781644673400884) (lf 876623) (lf 876623)) (node (lf 139104396091621) (lf 8117306060842591354894) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7822122132367603810436) (lf 1026927927893983260) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132504104607919) (lf 8412490002516081475612) (lf 132504104607919) (lf 132504104607919)) (node (lf 990909030104334484) (lf 1144046262183510118) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712114389) (lf 7674737328758622568468) (lf 16712114389) (lf 16712114389))) (node (node (lf 14832345243) (lf 1135014320024813612) (lf 14832345243) (lf 14832345243)) (node (lf 1414197357364871227) (lf 9372080982320913285148) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 69825364418591) (lf 7305793433487435923464) (lf 69825364418591) (lf 69825364418591)) (node (lf 8523849849) (lf 7305703376888051138596) (lf 8523849849) (lf 8523849849))) (node (node (lf 88253503491431971867082756) (lf 1144030866671910996) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228341791) (lf 1080987067146305576) (lf 4228341791) (lf 4228341791)) (node (lf 9003074083391570215076) (lf 7674584201973245181964) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3424567) (lf 1949806) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 120958090969136) (lf 1204359)) (node (lf 8412526040113757855906) (lf 1035953271707844708) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362543153) (lf 9297969755648862617644) (lf 4362543153) (lf 4362543153)) (node (lf 66527500755045) (lf 8560081960708442816524) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9961593105863866925062) (lf 3342721) (lf 8781650087062056714310) (lf 9961593105863866925062)) (node (lf 130304007577741) (lf 8264979098121896673304) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 9150593969139103825978) (lf 7449731143) (lf 7449731143)) (node (lf 140203773452463) (lf 8191246159524894654478) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10330428896601853558792) (lf 1026907585788018718) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 103916265447589) (lf 1080962877084827676) (lf 103916265447589) (lf 103916265447589)) (node (lf 6241869851) (lf 81372987424776) (lf 6241869851) (lf 6241869851)) (node (lf 8523833403) (lf 90170288537626) (lf 8523833403) (lf 8523833403))) (node (node (lf 10551816850382935736334) (lf 1008913530995081268) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 33539064438813) (lf 8412553054010376405022) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510338141) (lf 127552476479496) (lf 6510338141) (lf 6510338141)) (node (lf 3195149) (lf 8781587017975575740452) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630814725) (lf 3539287) (lf 8117459208518689669180) (lf 4630814725)) (node (lf 15503515811) (lf 138554572824700) (lf 15503515811) (lf 15503515811)) (node (lf 1613893) (lf 1144046258291195948) (lf 1613893) (lf 1613893)) (node (lf 136905372803301) (lf 7674737324360576057356) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1712305) (lf 1026927927625547800) (lf 8781713142954398154832) (lf 1712305)) (node (lf 61026049777679) (lf 9298194924635115274264) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712209) (lf 1135039060378615872) (lf 1712209) (lf 1712209)) (node (lf 1085497268139327664) (lf 7674539170375017906196) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 85232590831888008332066826) (lf 878307491728326696) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1515687) (lf 1080969474154692636) (lf 1515687) (lf 1515687)) (node (lf 68725987057749) (lf 8117261021547782684680) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389369917) (lf 8117414153830718210074) (lf 8389369917) (lf 8389369917))) (node (node (lf 15100797085) (lf 1116999922454822970) (lf 15100797085) (lf 15100797085)) (node (lf 106115557187765) (lf 9150611968144450551838) (lf 106115557187765) (lf 106115557187765)) (node (lf 1876069) (lf 8117206980551277395980) (lf 1876069) (lf 1876069)) (node (lf 3162395) (lf 107764756545596) (lf 3162395) (lf 3162395)))) (node (node (node (lf 10134560903) (lf 3457383) (lf 8781541999571487998020) (lf 10134560903)) (node (lf 89464347826477860678582280) (lf 7895909108658213191704) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8486466157489704943750) (lf 8486529190285791756334) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846282987) (lf 8191345237617185357836) (lf 16846282987) (lf 16846282987))) (node (node (lf 46732801155093) (lf 878297595318222876) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737416622121) (lf 6641584557038233780252) (lf 35737416622121) (lf 35737416622121)) (node (lf 51132995510293) (lf 9150621011627589025888) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389599349) (lf 120956211920916) (lf 8389599349) (lf 8389599349))) (node (node (lf 51129237069837) (lf 878307491996762156) (lf 51129237069837) (lf 51129237069837)) (node (lf 8120639513) (lf 8486529180390187106332) (lf 8120639513) (lf 8120639513)) (node (lf 139103053717661) (lf 120955406614536) (lf 139103053717661) (lf 139103053717661)) (node (lf 2089087) (lf 8191345245313766752282) (lf 2089087) (lf 2089087))) (node (node (lf 1843393) (lf 1144019867797536832) (lf 1843393) (lf 1843393)) (node (lf 139100905906333) (lf 9150395800859894513704) (lf 139100905906333) (lf 139100905906333)) (node (lf 130307766132901) (lf 7231817308207136849932) (lf 130307766132901) (lf 130307766132901)) (node (lf 3211569) (lf 120959567364166) (lf 3211569) (lf 3211569)))) (node (node (node (lf 106507) (lf 3375481) (lf 8781695121958818873412) (lf 106507)) (node (lf 8560118005452542083208) (lf 6641584554839210524696) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1695939) (lf 9298122882434240004148) (lf 1695939) (lf 1695939)) (node (lf 1135039063399416036) (lf 114358739402766) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 7822230220957885309060) (lf 131954482839580) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132503030833321) (lf 6641611578635998052380) (lf 132503030833321) (lf 132503030833321)) (node (lf 1098999269653250196) (lf 1144052859924365436) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16980549813) (lf 8560181044298291658772) (lf 16980549813) (lf 16980549813))) (node (node (lf 121508719730843) (lf 878307492130979886) (lf 121508719730843) (lf 121508719730843)) (node (lf 138001528627387) (lf 8412471989217083588638) (lf 138001528627387) (lf 138001528627387)) (node (lf 140202833862871) (lf 8560172030501967134728) (lf 140202833862871) (lf 140202833862871)) (node (lf 8523817025) (lf 8191147092427720228900) (lf 8523817025) (lf 8523817025))) (node (node (lf 95119098552483) (lf 1117010368419266646) (lf 95119098552483) (lf 95119098552483)) (node (lf 12953575611) (lf 8486529186987256873000) (lf 12953575611) (lf 12953575611)) (node (lf 13208337187768711561254) (lf 8707601870102859120652) (lf 13208337187768711561254) (lf 13208337187768711561254)) (node (lf 3359035) (lf 130857453863016) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 286725) (lf 3309885) (lf 107763951239216) (lf 286725)) (node (lf 125906229436579) (lf 1035951072684589152) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819325087) (lf 9150620980841263448104) (lf 12819325087) (lf 12819325087)) (node (lf 131407277777063) (lf 108861046964236) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1269899) (lf 3187075) (lf 8707800060372300988486) (lf 1269899)) (node (lf 26941055082509) (lf 6862972505321892069400) (lf 26941055082509) (lf 26941055082509)) (node (lf 1925315) (lf 9150620987438333214772) (lf 1925315) (lf 1925315)) (node (lf 1957999) (lf 8191147080333092323342) (lf 1957999) (lf 1957999))) (node (node (lf 2080563219) (lf 1144000076588236828) (lf 2080563219) (lf 2080563219)) (node (lf 132504104607913) (lf 8486285986010308657180) (lf 132504104607913) (lf 132504104607913)) (node (lf 122609976631495) (lf 7674476113383164837896) (lf 122609976631495) (lf 122609976631495)) (node (lf 2039929) (lf 8560226080294565445652) (lf 2039929) (lf 2039929))) (node (node (lf 14832345229) (lf 131953073414190) (lf 14832345229) (lf 14832345229)) (node (lf 1126004373065261210) (lf 1080958479172468766) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 140202699612319) (lf 8191246156226359771144) (lf 140202699612319) (lf 140202699612319)) (node (lf 8120967233) (lf 8707709969688055742500) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 1335443) (lf 3178833) (lf 8191345257408394657840) (lf 1335443)) (node (lf 1368103) (lf 1135032459752079460) (lf 1368103) (lf 1368103)) (node (lf 12953559225) (lf 8265006130714777223212) (lf 12953559225) (lf 12953559225)) (node (lf 7047274537) (lf 8117414146134136815628) (lf 7047274537) (lf 7047274537))) (node (node (lf 1171593) (lf 756688309610414104) (lf 127557308317776) (lf 1171593)) (node (lf 846773498580074636) (lf 1080969473886257176) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027448519) (lf 9298194943326812946490) (lf 14027448519) (lf 14027448519)) (node (lf 132507192107241) (lf 122055320911886) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1261038683667202056) (lf 1116999920575774750) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 134702859460757) (lf 7822257242551085383708) (lf 134702859460757) (lf 134702859460757)) (node (lf 14832853203) (lf 81372987424776) (lf 14832853203) (lf 14832853203)) (node (lf 16980598971) (lf 96767358402586) (lf 16980598971) (lf 16980598971))) (node (node (lf 12819095707) (lf 1116999922052169780) (lf 12819095707) (lf 12819095707)) (node (lf 68723839311925) (lf 8265096195010743402526) (lf 68723839311925) (lf 68723839311925)) (node (lf 15101321425) (lf 8781641045777941495816) (lf 15101321425) (lf 15101321425)) (node (lf 3162383) (lf 130852890460196) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074117765) (lf 3162463) (lf 122058407919676) (lf 11074117765)) (node (lf 1384489) (lf 1144050654123114616) (lf 1384489) (lf 1384489)) (node (lf 125357547602052) (lf 8486313017503677579310) (lf 125357547602052) (lf 125357547602052)) (node (lf 1080992019110461608) (lf 114358605185036) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10134659219) (lf 1116999920173121560) (lf 127558247841886) (lf 10134659219)) (node (lf 131403384938639) (lf 6420178592157042720796) (lf 131403384938639) (lf 131403384938639)) (node (lf 131956429430990) (lf 1080987070099095636) (lf 131956429430990) (lf 131956429430990)) (node (lf 1007699) (lf 90169885884436) (lf 1007699) (lf 1007699))) (node (node (lf 120409073868947) (lf 1035935127954047016) (lf 120409073868947) (lf 120409073868947)) (node (lf 104465954029718) (lf 8265105201110486532124) (lf 104465954029718) (lf 104465954029718)) (node (lf 12839366271999406669852) (lf 7231862342004387381256) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139105067049149) (lf 108861986488346) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1843359) (lf 1008911878976176192) (lf 1843359) (lf 1843359)) (node (lf 139100906021045) (lf 9298275992726942973982) (lf 139100906021045) (lf 139100906021045)) (node (lf 64328745918533) (lf 6493920523659648335884) (lf 64328745918533) (lf 64328745918533)) (node (lf 3359007) (lf 129754989428796) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355835527) (lf 3260781) (lf 8707800059272789360708) (lf 13355835527)) (node (lf 128104447402121) (lf 9150287705672744402968) (lf 128104447402121) (lf 128104447402121)) (node (lf 5436399625) (lf 7084387492795500675124) (lf 5436399625) (lf 5436399625)) (node (lf 1639370194860933164) (lf 8781695091172493295628) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 99516339626131) (lf 864776899690758172) (lf 99516339626131) (lf 99516339626131)) (node (lf 1369129474381414440) (lf 1080956280014962716) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 121510330785941) (lf 9372063005305799114848) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389566549) (lf 7231970434992514236436) (lf 8389566549) (lf 8389566549))) (node (node (lf 51131384569869) (lf 1026915282369413164) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953526441) (lf 9150620974244193681436) (lf 12953526441) (lf 12953526441)) (node (lf 1135030266232471708) (lf 8117360100739585015816) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 140204578824415) (lf 108862657576996) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 15235080355) (lf 1026937276360065108) (lf 15235080355) (lf 15235080355)) (node (lf 9298010295745849426076) (lf 9150422822457658785832) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 134706081079461) (lf 8191048000041778364428) (lf 134706081079461) (lf 134706081079461)) (node (lf 3391797) (lf 127557308317776) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 108863462883376) (lf 77978150488493595035746308)) (node (lf 125906229469349) (lf 1117015865977405536) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325151) (lf 9298275998224501112872) (lf 17114325151) (lf 17114325151)) (node (lf 131407143297191) (lf 122055186694156) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1206988891270258698) (lf 3539325) (lf 127556637229126) (lf 1206988891270258698)) (node (lf 59926672416781) (lf 8264952076524132401176) (lf 59926672416781) (lf 59926672416781)) (node (lf 1053962173398139018) (lf 8265006138411358617658) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 13503584176538181550126) (lf 7305757407988951777294) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14429659287) (lf 837756401438113822) (lf 14429659287) (lf 14429659287)) (node (lf 1482805) (lf 6862999529118679597084) (lf 1482805) (lf 1482805)) (node (lf 122060220809414) (lf 78074452492296) (lf 122060220809414) (lf 122060220809414)) (node (lf 136905574121656) (lf 122055723565076) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 121508719730829) (lf 1135014320159031342) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738222026805) (lf 6862999530218191224862) (lf 35738222026805) (lf 35738222026805)) (node (lf 8265145767599913156766) (lf 8117504215927661133832) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3227907) (lf 8191237164420267802660) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1089541) (lf 3342673) (lf 8781695110963702595632) (lf 1089541)) (node (lf 3154436131) (lf 131956831969382) (lf 3154436131) (lf 3154436131)) (node (lf 565315) (lf 9371810775139363586092) (lf 565315) (lf 565315)) (node (lf 8121032745) (lf 7305793435686459179020) (lf 8121032745) (lf 8121032745))) (node (node (lf 14027202703) (lf 878304192119652376) (lf 8560280156475442823248) (lf 14027202703)) (node (lf 1062952877763625100) (lf 1080987066072563736) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14966972615) (lf 1080980471687053376) (lf 14966972615) (lf 14966972615)) (node (lf 132507192074417) (lf 8560289127390813863950) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10268876937) (lf 1144021518340046878) (lf 10268876937) (lf 10268876937)) (node (lf 1098981675520925844) (lf 1080966175619760156) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 16846151899) (lf 6051225685288554807304) (lf 16846151899) (lf 16846151899)) (node (lf 16846250171) (lf 114359544709146) (lf 16846250171) (lf 16846250171))) (node (node (lf 12819095695) (lf 878307492936286266) (lf 12819095695) (lf 12819095695)) (node (lf 33538661785629) (lf 8412724190796216795166) (lf 33538661785629) (lf 33538661785629)) (node (lf 7181492323) (lf 6051171644292049518604) (lf 7181492323) (lf 7181492323)) (node (lf 3326223) (lf 108863462883376) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 8560280145480326545468) (lf 13221798021)) (node (lf 26940786647049) (lf 5829873772398985314328) (lf 26940786647049) (lf 26940786647049)) (node (lf 98531217821735768159698950) (lf 8265006131814288850990) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449976939) (lf 8707800028486463782924) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161207443) (lf 878288799225069596) (lf 130857453863016) (lf 14161207443)) (node (lf 1071953480082833550) (lf 8264852999531353325596) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14698586323) (lf 1080987070233313366) (lf 14698586323) (lf 14698586323)) (node (lf 2007267) (lf 90169885884436) (lf 2007267) (lf 2007267))) (node (node (lf 8043618171440365453450) (lf 1135014319756378152) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 3825639449) (lf 9371909845535072895004) (lf 3825639449) (lf 3825639449)) (node (lf 123709890978005) (lf 8781388844198808289288) (lf 123709890978005) (lf 123709890978005)) (node (lf 139104127525053) (lf 8707800036183045177370) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 15100780697) (lf 1035935129564659776) (lf 15100780697) (lf 15100780697)) (node (lf 139101174472885) (lf 6862972514117985091624) (lf 139101174472885) (lf 139101174472885)) (node (lf 128108474425541) (lf 7674512144379207122956) (lf 128108474425541) (lf 128108474425541)) (node (lf 3375401) (lf 1605700) (lf 3375401) (lf 3375401)))) (node (node (node (lf 22541666164741) (lf 3211631) (lf 129755526299716) (lf 22541666164741)) (node (lf 128105521160357) (lf 6641539518842936737816) (lf 128105521160357) (lf 128105521160357)) (node (lf 7046995977) (lf 8486340042399976734772) (lf 7046995977) (lf 7046995977)) (node (lf 132507057873125) (lf 90169483231246) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 117110136316053) (lf 1008892087766876188) (lf 117110136316053) (lf 117110136316053)) (node (lf 106114751783081) (lf 6862963500321660567580) (lf 106114751783081) (lf 106114751783081)) (node (lf 134705007206549) (lf 1117024664285020260) (lf 134705007206549) (lf 134705007206549)) (node (lf 7852433461) (lf 7305793440084505690132) (lf 7852433461) (lf 7852433461))) (node (node (lf 10537361557) (lf 1116987274916986924) (lf 10537361557) (lf 10537361557)) (node (lf 16711622809) (lf 1144046257217454108) (lf 16711622809) (lf 16711622809)) (node (lf 69825498701911) (lf 8117414143935113560072) (lf 69825498701911) (lf 69825498701911)) (node (lf 140204511576254) (lf 122056797306916) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 55528357437477) (lf 1117009268907638868) (lf 55528357437477) (lf 55528357437477)) (node (lf 4362592287) (lf 9150449844055423057960) (lf 4362592287) (lf 4362592287)) (node (lf 9003074085041039229092) (lf 6936714439023520940044) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522869) (lf 1818718) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 8117504237917893689392) (lf 1335429)) (node (lf 125905692565637) (lf 1135030264486920288) (lf 125905692565637) (lf 125905692565637)) (node (lf 4362592305) (lf 7084360466799689891884) (lf 4362592305) (lf 4362592305)) (node (lf 1071984270166769830) (lf 7305703363693911605260) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 774704907278172292) (lf 3473791) (lf 8560280150977884684358) (lf 774704907278172292)) (node (lf 103915728511141) (lf 9297969744653746339864) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449747535) (lf 8486457139288823463994) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735759) (lf 8191237152325639897102) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14429642887) (lf 963877533244899358) (lf 14429642887) (lf 14429642887)) (node (lf 11363716799950966136852) (lf 8264952078723155656732) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 999917328870719638) (lf 8559928836122088685576) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056315) (lf 8191345242015231868948) (lf 2056315) (lf 2056315))) (node (node (lf 52228882915343) (lf 954870335466537012) (lf 52228882915343) (lf 52228882915343)) (node (lf 33539064504365) (lf 9150395795362336374814) (lf 33539064504365) (lf 33539064504365)) (node (lf 9371950412022486253726) (lf 8781587002582412951560) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3211529) (lf 114360215797796) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483134469) (lf 3408215) (lf 8560172059089269456956) (lf 2483134469)) (node (lf 11342766243) (lf 136355549110392) (lf 11342766243) (lf 11342766243)) (node (lf 1630403) (lf 1080989266438029356) (lf 1630403) (lf 1630403)) (node (lf 136905372803303) (lf 8191237151226128269324) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1712269) (lf 1008889888743620632) (lf 8707863116264642429008) (lf 1712269)) (node (lf 61026184060967) (lf 9150611964845915668504) (lf 61026184060967) (lf 61026184060967)) (node (lf 14966972559) (lf 9371954901322555981888) (lf 14966972559) (lf 14966972559)) (node (lf 8892402629997261095088) (lf 6936669407425293664276) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 32437673631771) (lf 878300894658461736) (lf 32437673631771) (lf 32437673631771)) (node (lf 319511) (lf 7822284264148849655836) (lf 319511) (lf 319511)) (node (lf 9224371956933029675162) (lf 7305604282303086018568) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389566557) (lf 8560081968405024210970) (lf 8389566557) (lf 8389566557))) (node (node (lf 122608365592719) (lf 1026927929907249210) (lf 122608365592719) (lf 122608365592719)) (node (lf 95509714830349899919687724) (lf 9298167906335885885470) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 15504007331) (lf 7305550241306580729868) (lf 15504007331) (lf 15504007331)) (node (lf 3408153) (lf 122057602613296) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1543626759) (lf 3359079) (lf 8117459212916736180292) (lf 1543626759)) (node (lf 57727649128457) (lf 6641530511643681980440) (lf 57727649128457) (lf 57727649128457)) (node (lf 963883583311200390) (lf 9150593962542034059310) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906726115) (lf 127552744914956) (lf 15906726115) (lf 15906726115))) (node (node (lf 29139004497941) (lf 783712100156669963) (lf 8781695135152958406748) (lf 29139004497941)) (node (lf 1450033) (lf 9297870667660967264284) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 9150612004428334268512) (lf 14698569875) (lf 14698569875)) (node (lf 1859795) (lf 108861583835156) (lf 1859795) (lf 1859795))) (node (node (lf 33537051025429) (lf 837764098019508268) (lf 33537051025429) (lf 33537051025429)) (node (lf 8120705081) (lf 9150593952646429409308) (lf 8120705081) (lf 8120705081)) (node (lf 139103322218709) (lf 108860778528776) (lf 139103322218709) (lf 139103322218709)) (node (lf 1139548160517701820) (lf 127553684439066) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1581209) (lf 1116999922857476160) (lf 1581209) (lf 1581209)) (node (lf 103915996946589) (lf 7084360464600666636328) (lf 103915996946589) (lf 103915996946589)) (node (lf 125909316706469) (lf 6051225687487578062860) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522857) (lf 130855037943876) (lf 3522857) (lf 3522857)))) (node (node (node (lf 11342651529) (lf 3482023) (lf 8781641078763290329156) (lf 11342651529)) (node (lf 6789194545579406164104) (lf 8486213926217247342616) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 647179) (lf 8265006135112823734324) (lf 647179) (lf 647179)) (node (lf 132507057823917) (lf 96766553096206) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7822230220957885309074) (lf 1035913685531148316) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16174686383) (lf 1080958479038251036) (lf 16174686383) (lf 16174686383)) (node (lf 1098999269653364884) (lf 9298276032309361573990) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712114357) (lf 108861583835156) (lf 16712114357) (lf 16712114357))) (node (node (lf 86322065875085) (lf 1144021519279570988) (lf 86322065875085) (lf 86322065875085)) (node (lf 11585104751533025091610) (lf 6641584558137745408030) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 105785658228184424664186958) (lf 7674728314962298044424) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8523849825) (lf 7674638258362913259556) (lf 8523849825) (lf 8523849825))) (node (node (lf 88255274414894044227608610) (lf 1008923977362178134) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4228243487) (lf 9150593959243499175976) (lf 4228243487) (lf 4228243487)) (node (lf 9003074085041038983332) (lf 90169349013516) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3473719) (lf 122060555403356) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1335431) (lf 3162439) (lf 122057602613296) (lf 1335431)) (node (lf 8412490009117514285188) (lf 131956697292900) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11806208975238779568176) (lf 7084387488397454164012) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047274597) (lf 8707655913298387664908) (lf 7047274597) (lf 7047274597))) (node (node (lf 9961593105864873598986) (lf 94567328669740) (lf 8707908146763358076998) (lf 9961593105864873598986)) (node (lf 103915460010125) (lf 8412553050711841521688) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302181903) (lf 9298167921729048674362) (lf 5302181903) (lf 5302181903)) (node (lf 9372026984762366017742) (lf 8781541969884674048014) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1261021641035644936) (lf 1026927928028200990) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 101716973625493) (lf 9150395794262824747036) (lf 101716973625493) (lf 101716973625493)) (node (lf 6376087635) (lf 6936642379230459625480) (lf 6376087635) (lf 6376087635)) (node (lf 8255266875) (lf 6936714446720102334490) (lf 8255266875) (lf 8255266875))) (node (node (lf 10551960982613777399830) (lf 1026919680415924276) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 68723570860077) (lf 8486340030305348829214) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510338129) (lf 129751499767816) (lf 6510338129) (lf 6510338129)) (node (lf 3244301) (lf 120957285662756) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000343173) (lf 3178845) (lf 8560181066288524214332) (lf 10000343173)) (node (lf 11745419399) (lf 139654083993726) (lf 11745419399) (lf 11745419399)) (node (lf 6778691653) (lf 9298276000423524368428) (lf 6778691653) (lf 6778691653)) (node (lf 132506789388457) (lf 108861046964236) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 936845489046913160) (lf 1035935126880305176) (lf 122060555403356) (lf 936845489046913160)) (node (lf 11142328850567594819598) (lf 1135039057694261272) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6510223439) (lf 1144046259633373248) (lf 6510223439) (lf 6510223439)) (node (lf 1007733) (lf 84672327663636) (lf 1007733) (lf 1007733))) (node (node (lf 85232590957989897477251082) (lf 954870334661230632) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1515671) (lf 9150449837458353291292) (lf 1515671) (lf 1515671)) (node (lf 53332555767837) (lf 8191047997842755108872) (lf 53332555767837) (lf 53332555767837)) (node (lf 68726792364093) (lf 8560136011600552755226) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1302681) (lf 1135014320964337722) (lf 1302681) (lf 1302681)) (node (lf 106115557187757) (lf 9150620975343705309214) (lf 106115557187757) (lf 106115557187757)) (node (lf 59930162520133) (lf 8190993956846249820172) (lf 59930162520133) (lf 59930162520133)) (node (lf 3195163) (lf 108864268189756) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11208302727) (lf 3506535) (lf 114362363281476) (lf 11208302727)) (node (lf 97318121824421) (lf 8264843990133075312664) (lf 97318121824421) (lf 97318121824421)) (node (lf 5436399685) (lf 9150620984139798331438) (lf 5436399685) (lf 5436399685)) (node (lf 1126030764565946594) (lf 8560280119092047478796) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 46732801187861) (lf 810733704162213916) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737416605737) (lf 7084306414808068325404) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544200348022960848916) (lf 1117024664016584800) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8121131109) (lf 127553281785876) (lf 8121131109) (lf 8121131109))) (node (node (lf 51131384569883) (lf 954857688331354156) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953526453) (lf 1080989265364287516) (lf 12953526453) (lf 12953526453)) (node (lf 1135030266232520916) (lf 122054918258696) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8523833439) (lf 8560280126788628873242) (lf 8523833439) (lf 8523833439))) (node (node (lf 1008911880251736216) (lf 1144021520621748288) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 7084401006900703232156) (lf 7084387486198430908456) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 134705812644037) (lf 7305604284502109274124) (lf 134705812644037) (lf 134705812644037)) (node (lf 3260721) (lf 127556637229126) (lf 3260721) (lf 3260721)))) (node (node (node (lf 122891) (lf 3408249) (lf 114362497499206) (lf 122891)) (node (lf 8560118009301034123400) (lf 6862945483724127797272) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1794255) (lf 8486511179185817124916) (lf 1794255) (lf 1794255)) (node (lf 1080994218402152620) (lf 1163278) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1237015) (lf 1116978478823964700) (lf 1237015) (lf 1237015)) (node (lf 12953460909) (lf 6862972507520915324956) (lf 12953460909) (lf 12953460909)) (node (lf 1761367) (lf 5460866824533992112136) (lf 1761367) (lf 1761367)) (node (lf 16443547861) (lf 8707754996888236507156) (lf 16443547861) (lf 16443547861))) (node (node (lf 10537312397) (lf 954870335063883822) (lf 10537312397) (lf 10537312397)) (node (lf 138001394393243) (lf 8486258965512056012830) (lf 138001394393243) (lf 138001394393243)) (node (lf 123710025162911) (lf 8781532959386884407304) (lf 123710025162911) (lf 123710025162911)) (node (lf 8523620417) (lf 8707655926492527198244) (lf 8523620417) (lf 8523620417))) (node (node (lf 99517145063587) (lf 1135024766928781398) (lf 99517145063587) (lf 99517145063587)) (node (lf 12953575599) (lf 1080989266169593896) (lf 12953575599) (lf 12953575599)) (node (lf 13208364209916567142438) (lf 8781388846397831544844) (lf 13208364209916567142438) (lf 13208364209916567142438)) (node (lf 3391803) (lf 103365904662576) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155655) (lf 3350935) (lf 8117450194722365145136) (lf 155655)) (node (lf 99517413531813) (lf 131956428857440) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325179) (lf 1117024660258488360) (lf 17114325179) (lf 17114325179)) (node (lf 128108608413863) (lf 114358605185036) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1155085) (lf 3219847) (lf 8781587036667273412678) (lf 1155085)) (node (lf 59926672416805) (lf 9297942723055982067736) (lf 59926672416805) (lf 59926672416805)) (node (lf 1925339) (lf 1135039059573309492) (lf 1925339) (lf 1925339)) (node (lf 13503584176538450182222) (lf 8560081961807954444302) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 5838725143) (lf 756691608145297438) (lf 5838725143) (lf 5838725143)) (node (lf 16174686377) (lf 1080959578549895196) (lf 16174686377) (lf 16174686377)) (node (lf 122609976631447) (lf 76974940848136) (lf 122609976631447) (lf 122609976631447)) (node (lf 1693419988130267192) (lf 8707800032884510294036) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 14832607389) (lf 131954482987054) (lf 14832607389) (lf 14832607389)) (node (lf 137451571470490) (lf 7895990176750040891422) (lf 137451571470490) (lf 137451571470490)) (node (lf 140202699579599) (lf 8560181037701221892104) (lf 140202699579599) (lf 140202699579599)) (node (lf 1729451534465302624) (lf 7305793448880598712356) (lf 1729451534465302624) (lf 1729451534465302624)))) (node (node (node (lf 1597587) (lf 3211601) (lf 8560280138883256778800) (lf 1597587)) (node (lf 2751782947) (lf 1135032463510175844) (lf 2751782947) (lf 2751782947)) (node (lf 12953559217) (lf 1080969475228434476) (lf 12953559217) (lf 12953559217)) (node (lf 8121032805) (lf 8560136003903971360780) (lf 8121032805) (lf 8121032805))) (node (node (lf 11879440521) (lf 774702708119928856) (lf 129756331606096) (lf 11879440521)) (node (lf 1062952877965025444) (lf 8265105198911463276568) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14966989007) (lf 1135039059975962682) (lf 14966989007) (lf 14966989007)) (node (lf 132507192107217) (lf 127552879132686) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10268893333) (lf 1134993976845107230) (lf 10268893333) (lf 10268893333)) (node (lf 134702322458773) (lf 8264979100320919928860) (lf 134702322458773) (lf 134702322458773)) (node (lf 16846135515) (lf 8117233999950018412552) (lf 16846135515) (lf 16846135515)) (node (lf 17114816747) (lf 103364428267546) (lf 17114816747) (lf 17114816747))) (node (node (lf 14966579355) (lf 1135014320561684532) (lf 14966579355) (lf 14966579355)) (node (lf 35738221912093) (lf 8265105202209998159902) (lf 35738221912093) (lf 35738221912093)) (node (lf 15101305041) (lf 8560289124092278980616) (lf 15101305041) (lf 15101305041)) (node (lf 3211535) (lf 8781650068370359042084) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221601413) (lf 3277151) (lf 127555966140476) (lf 13221601413)) (node (lf 26940786663461) (lf 1144050657881211000) (lf 26940786663461) (lf 26940786663461)) (node (lf 1026937276495052932) (lf 7822257252446690033710) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1117020816129425576) (lf 8117504218126684389388) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 10403094675) (lf 1134990678310223896) (lf 129757271130206) (lf 10403094675)) (node (lf 131404458745999) (lf 6641539521041959993372) (lf 131404458745999) (lf 131404458745999)) (node (lf 5839167571) (lf 9150593983432754987092) (lf 5839167571) (lf 5839167571)) (node (lf 811091) (lf 7231862348601457147924) (lf 811091) (lf 811091))) (node (node (lf 6862900449933387776138) (lf 131952670761000) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1515577) (lf 8412679153700431380508) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441861148) (lf 7305649318299359805448) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139104664527069) (lf 114359544709146) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15101075615) (lf 1008913531800387648) (lf 15101075615) (lf 15101075615)) (node (lf 139100906021037) (lf 8264916056523206393896) (lf 139100906021037) (lf 139100906021037)) (node (lf 59930162274341) (lf 6936642381429482881036) (lf 59930162274341) (lf 59930162274341)) (node (lf 3440927) (lf 130854501072956) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355901063) (lf 3309933) (lf 120959433146436) (lf 13355901063)) (node (lf 101716705222821) (lf 9297861658262689251352) (lf 101716705222821) (lf 101716705222821)) (node (lf 7047012361) (lf 7822257255745224917044) (lf 7047012361) (lf 7047012361)) (node (lf 1639378441399517228) (lf 6051198666989325418510) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 117108525670547) (lf 878307490923020316) (lf 117108525670547) (lf 117108525670547)) (node (lf 106114751783085) (lf 9150341751067296202780) (lf 106114751783085) (lf 106114751783085)) (node (lf 117112149942421) (lf 9372081019704308629600) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389566517) (lf 103364025614356) (lf 8389566517) (lf 8389566517))) (node (node (lf 10478164998020038606868) (lf 1026927928967725100) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 16711688377) (lf 9298194926834138529820) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 8191147077034557440008) (lf 1826911) (lf 1826911)) (node (lf 140203773386943) (lf 114360215797796) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 124255955353763) (lf 1035944475614822484) (lf 124255955353763) (lf 124255955353763)) (node (lf 9298023808193998979228) (lf 9297996775047603634216) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 130307497435301) (lf 8559982881516640485388) (lf 130307497435301) (lf 130307497435301)) (node (lf 3424565) (lf 129756331606096) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1106053) (lf 3506497) (lf 8117459201921619902512) (lf 1106053)) (node (lf 125905424130181) (lf 1135030259721961483) (lf 125905424130181) (lf 125905424130181)) (node (lf 9371810785588751483038) (lf 9372080988917983051816) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1071984270166999238) (lf 129751768203276) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 9887652997285959254020) (lf 3383707) (lf 129755660517446) (lf 9887652997285959254020)) (node (lf 33538124849165) (lf 8412526029114077249560) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695823) (lf 1080969476167958586) (lf 1695823) (lf 1695823)) (node (lf 140203907735787) (lf 103363622961166) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10671546515) (lf 864777999202385950) (lf 10671546515) (lf 10671546515)) (node (lf 33538661720085) (lf 7084360458003596869660) (lf 33538661720085) (lf 33538661720085)) (node (lf 122060220809366) (lf 7231763262812585050120) (lf 122060220809366) (lf 122060220809366)) (node (lf 16712106168) (lf 127553281785876) (lf 16712106168) (lf 16712106168))) (node (node (lf 8117414155484147122316) (lf 878304193998700596) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 35738222026797) (lf 8264952079822667284510) (lf 35738222026797) (lf 35738222026797)) (node (lf 9371954918371161194654) (lf 8191291192222633558024) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3514795) (lf 8781532974780047196196) (lf 3514795) (lf 3514795)))) (node (node (node (lf 872488965) (lf 3277139) (lf 7305793462074738245692) (lf 872488965)) (node (lf 6912532515) (lf 1117019164512288870) (lf 6912532515) (lf 6912532515)) (node (lf 581699) (lf 1080987067414741036) (lf 581699) (lf 581699)) (node (lf 132506789404901) (lf 7674728317161321299980) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1155209) (lf 864774700667502616) (lf 8707854109065387671632) (lf 1155209)) (node (lf 8707709976289488437388) (lf 9150593950447406153752) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040714439) (lf 1080987068756918336) (lf 16040714439) (lf 16040714439)) (node (lf 132507057856721) (lf 8781650056275731136526) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12416393365) (lf 774711504212951080) (lf 12416393365) (lf 12416393365)) (node (lf 1098979476296204436) (lf 9150422815860589019164) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14967070875) (lf 84671522357256) (lf 14967070875) (lf 14967070875)) (node (lf 16846119099) (lf 1261594) (lf 16846119099) (lf 16846119099))) (node (node (lf 14966579343) (lf 954870335869190202) (lf 14966579343) (lf 14966579343)) (node (lf 68723570810925) (lf 8486511167091189219358) (lf 68723570810925) (lf 68723570810925)) (node (lf 15504023779) (lf 78074720927756) (lf 15504023779) (lf 15504023779)) (node (lf 3227925) (lf 114361021104176) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1105927) (lf 3391845) (lf 8781695117560772362300) (lf 1105927)) (node (lf 57727649128485) (lf 6198808653873847435288) (lf 57727649128485) (lf 57727649128485)) (node (lf 127008023109831) (lf 1080969475362652206) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742819) (lf 8781587004781436207116) (lf 7315742819) (lf 7315742819))) (node (node (lf 14161240211) (lf 756690508633669660) (lf 130857722298476) (lf 14161240211)) (node (lf 1071961176731410574) (lf 8412426952121298173980) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14295916691) (lf 9150621006130030886998) (lf 14295916691) (lf 14295916691)) (node (lf 2007251) (lf 8781388850795878055956) (lf 2007251) (lf 2007251))) (node (node (lf 8043618172539877081226) (lf 783720902490964012) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8120639541) (lf 8412724189696705167388) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218715) (lf 96766150443016) (lf 139103322218715) (lf 139103322218715)) (node (lf 1139548161054703836) (lf 8781587012478017601562) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1581213) (lf 131954281373760) (lf 1581213) (lf 1581213)) (node (lf 106115557073053) (lf 8264925063722461151272) (lf 106115557073053) (lf 106115557073053)) (node (lf 128108474425509) (lf 81373255860236) (lf 128108474425509) (lf 128108474425509)) (node (lf 3408169) (lf 120959433146436) (lf 3408169) (lf 3408169)))) (node (node (node (lf 2751668233) (lf 3285391) (lf 130855037943876) (lf 2751668233)) (node (lf 128104447385737) (lf 6862900447727854010392) (lf 128104447385737) (lf 128104447385737)) (node (lf 7047094281) (lf 1080966177230372916) (lf 7047094281) (lf 7047094281)) (node (lf 139104127639781) (lf 7231862345302922264590) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 117110136348821) (lf 1008913529384468508) (lf 117110136348821) (lf 117110136348821)) (node (lf 132503030849705) (lf 7084324429206577840156) (lf 132503030849705) (lf 132503030849705)) (node (lf 134704470204565) (lf 9298276031209849946212) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980582645) (lf 7674728321559367811092) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537361549) (lf 1116999921515298860) (lf 10537361549) (lf 10537361549)) (node (lf 9150449853405299277976) (lf 9298275991627431346204) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332690001951) (lf 8560136001704948105224) (lf 53332690001951) (lf 53332690001951)) (node (lf 140203706269886) (lf 127554355527716) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 55528894308389) (lf 1135023663659057236) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523358271) (lf 9371810772940340330536) (lf 8523358271) (lf 8523358271)) (node (lf 8707908163813707907236) (lf 7231862344203410636812) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3359031) (lf 1900648) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 8191291214212866113584) (lf 1597573)) (node (lf 125906229436549) (lf 1144037459983581280) (lf 125906229436549) (lf 125906229436549)) (node (lf 35738222010417) (lf 8264952087519248678956) (lf 35738222010417) (lf 35738222010417)) (node (lf 1071983720075411622) (lf 7674638245168773726220) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1171471) (lf 3277185) (lf 8707854103567829532742) (lf 1171471)) (node (lf 130304007577765) (lf 7822257240352062128152) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465167) (lf 8486511182484352008250) (lf 5436465167) (lf 5436465167)) (node (lf 140203907735727) (lf 8560172033800502018062) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7895918115861830975622) (lf 1008893187278503966) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11363716797751741415444) (lf 8412526031313100505116) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1794139) (lf 5682263782215928414216) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 8560280123490093989908) (lf 8389615707) (lf 8389615707))) (node (node (lf 52228882882575) (lf 963877534721294388) (lf 52228882882575) (lf 52228882882575)) (node (lf 33539064504349) (lf 9297969747952281223198) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843297) (lf 120955406614536) (lf 1843297) (lf 1843297)) (node (lf 3227913) (lf 8117504231320823922724) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630618117) (lf 3424599) (lf 8781532987974186729532) (lf 4630618117)) (node (lf 11745435815) (lf 136355549569144) (lf 11745435815) (lf 11745435815)) (node (lf 1728707) (lf 1117024660526923820) (lf 1728707) (lf 1728707)) (node (lf 132506789404841) (lf 8560172032700990390284) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1450121) (lf 1008913529116033048) (lf 8781650092559614853200) (lf 1450121)) (node (lf 34637904994319) (lf 9298185917435860516888) (lf 34637904994319) (lf 34637904994319)) (node (lf 16040714383) (lf 1080989267780206656) (lf 16040714383) (lf 16040714383)) (node (lf 1085498367919390896) (lf 7231817312605183361044) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 32437539397651) (lf 837761898996252712) (lf 32437539397651) (lf 32437539397651)) (node (lf 1396149973103722518) (lf 8265006121918684200988) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 1810525) (lf 7674539163777948139528) (lf 1810525) (lf 1810525)) (node (lf 8389501021) (lf 7231970438291049119770) (lf 8389501021) (lf 8389501021))) (node (node (lf 1302685) (lf 131954483085370) (lf 1302685) (lf 1302685)) (node (lf 95509714816837451367415836) (lf 9371954882630858309662) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15772442787) (lf 7674485122781442850828) (lf 15772442787) (lf 15772442787)) (node (lf 3424537) (lf 127555160834096) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617368583) (lf 3408231) (lf 8191246189211708604484) (lf 2617368583)) (node (lf 89464347826477860678582308) (lf 6862891440528599253016) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1035941177349128326) (lf 9298167915131978907694) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846266603) (lf 129751768203276) (lf 16846266603) (lf 16846266603))) (node (node (lf 46731190542357) (lf 783712106397941788) (lf 46731190542357) (lf 46731190542357)) (node (lf 26941189365801) (lf 9371657643955939688476) (lf 26941189365801) (lf 26941189365801)) (node (lf 8043744303020015894674) (lf 9298185957018279116896) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 137455329886418) (lf 114359142055956) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 51129237069845) (lf 878304193461829676) (lf 51129237069845) (lf 51129237069845)) (node (lf 3825541145) (lf 9298167905236374257692) (lf 3825541145) (lf 3825541145)) (node (lf 123709890928797) (lf 114358336749576) (lf 123709890928797) (lf 123709890928797)) (node (lf 9335178535360133824700) (lf 129752707727386) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1843353) (lf 1135012668542779456) (lf 1843353) (lf 1843353)) (node (lf 139100905971885) (lf 8264952085320225423400) (lf 139100905971885) (lf 139100905971885)) (node (lf 134706081112293) (lf 84671790792716) (lf 134706081112293) (lf 134706081112293)) (node (lf 3457327) (lf 114362497499206) (lf 3457327) (lf 3457327)))) (node (node (node (lf 756688309476966532) (lf 3391859) (lf 8560289157077627813956) (lf 756688309476966532)) (node (lf 8560118009301034123428) (lf 9150296712871999160344) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 876635) (lf 1080969475765305396) (lf 876635) (lf 876635)) (node (lf 139104396091565) (lf 103363622961166) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7822230218758660702340) (lf 1035935127148740636) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106114751766697) (lf 9150359765465805717532) (lf 106114751766697) (lf 106114751766697)) (node (lf 1098995421161226388) (lf 1135043461646352504) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980549861) (lf 8117459186528457113620) (lf 16980549861) (lf 16980549861))) (node (node (lf 103914386186389) (lf 837765197531136046) (lf 103914386186389) (lf 103914386186389)) (node (lf 1414197357364863002) (lf 6862945487022662680606) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 105785658228184424664121374) (lf 107761266884616) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8523849793) (lf 96768029491236) (lf 8523849793) (lf 8523849793))) (node (node (lf 88255274414894044026257412) (lf 1026938375871692886) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341871) (lf 9298167911833444024360) (lf 8523341871) (lf 8523341871)) (node (lf 1892455) (lf 8117306059743079727116) (lf 1892455) (lf 1892455)) (node (lf 3506487) (lf 127558247841886) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597575) (lf 3162443) (lf 127555160834096) (lf 1597575)) (node (lf 8412526037914533249156) (lf 131956697751652) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575613) (lf 8264979109117012951084) (lf 12953575613) (lf 12953575613)) (node (lf 57731273498665) (lf 7231970430594467725324) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11745353871) (lf 702645114081869848) (lf 8781695123058330501190) (lf 11745353871)) (node (lf 130304812884133) (lf 8486340027006813945880) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449862223) (lf 8486529196882861523002) (lf 7449862223) (lf 7449862223)) (node (lf 8855513644349823500462) (lf 114358739402766) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1261038683667218452) (lf 1035935127282958366) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 134702591025317) (lf 9297969746852769595420) (lf 134702591025317) (lf 134702591025317)) (node (lf 6376087579) (lf 7231790284410349322248) (lf 6376087579) (lf 6376087579)) (node (lf 17114833147) (lf 7231862351899992031258) (lf 17114833147) (lf 17114833147))) (node (node (lf 10551960982613777367054) (lf 1026927929504596020) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 68723570860061) (lf 9150422816960100646942) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510321745) (lf 130851011411976) (lf 6510321745) (lf 6510321745)) (node (lf 3260685) (lf 122056797306916) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11074084997) (lf 3195229) (lf 8781541995173441486908) (lf 11074084997)) (node (lf 15503581351) (lf 139654084452478) (lf 15503581351) (lf 15503581351)) (node (lf 11953940565910645915652) (lf 9372062976718496792620) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136904835899561) (lf 8117459182130410602508) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1204243) (lf 131951597019160) (lf 127558113624156) (lf 1204243)) (node (lf 131403519221927) (lf 1144046256949018648) (lf 131403519221927) (lf 131403519221927)) (node (lf 184724396580942) (lf 9298276011418640646208) (lf 184724396580942) (lf 184724396580942)) (node (lf 958563) (lf 8117261028144852451348) (lf 958563) (lf 958563))) (node (node (lf 85232590957988797898440714) (lf 1008913530189774888) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564839) (lf 9298023790048298139676) (lf 1564839) (lf 1564839)) (node (lf 68725987057693) (lf 8559982879317617229832) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852565098911132447113276) (lf 7305793443383040573466) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12953313433) (lf 1144021520219095098) (lf 12953313433) (lf 12953313433)) (node (lf 139101174472891) (lf 9298194927933650157598) (lf 139101174472891) (lf 139101174472891)) (node (lf 59930430971973) (lf 8559928838321111941132) (lf 59930430971973) (lf 59930430971973)) (node (lf 3391773) (lf 1540156) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355786375) (lf 3539303) (lf 8117504248913009967172) (lf 13355786375)) (node (lf 92919941079177) (lf 8412417942723020161048) (lf 92919941079177) (lf 92919941079177)) (node (lf 7047012421) (lf 9298194936729743179822) (lf 7047012421) (lf 7047012421)) (node (lf 1941613) (lf 8781641047976964751372) (lf 1941613) (lf 1941613))) (node (node (lf 83417800140907063963435012) (lf 878300893853155356) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1369121227842879528) (lf 8264898035527627112476) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 12544308438262509879316) (lf 1135039062526099552) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8121131093) (lf 7305703368091958116372) (lf 8121131093) (lf 8121131093))) (node (node (lf 33537050976269) (lf 954870334929666092) (lf 33537050976269) (lf 33537050976269)) (node (lf 12416622761) (lf 9150611967044938924060) (lf 12416622761) (lf 12416622761)) (node (lf 1008927827197329564) (lf 127552476479496) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8523735135) (lf 96768029491236) (lf 8523735135) (lf 8523735135))) (node (node (lf 2617548835) (lf 963886881576763476) (lf 2617548835) (lf 2617548835)) (node (lf 9298023808194401697964) (lf 8264979106917989695528) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 134705812644005) (lf 7674539165976971395084) (lf 134705812644005) (lf 134705812644005)) (node (lf 3309873) (lf 1704016) (lf 3309873) (lf 3309873)))) (node (node (node (lf 221195) (lf 3449251) (lf 8117504250012521594950) (lf 221195)) (node (lf 8560118009301034107016) (lf 8264898033328603856920) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1925327) (lf 1080987067951611956) (lf 1925327) (lf 1925327)) (node (lf 1135039063399415980) (lf 120955809267726) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 2080579607) (lf 1116999920441557020) (lf 2080579607) (lf 2080579607)) (node (lf 132504104607917) (lf 7084333436405832597532) (lf 132504104607917) (lf 132504104607917)) (node (lf 1540282755446358038) (lf 5682227753418909384712) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 16443547829) (lf 114359142055956) (lf 16443547829) (lf 16443547829))) (node (node (lf 12684861589) (lf 1008913530592428078) (lf 12684861589) (lf 12684861589)) (node (lf 138001528610971) (lf 1080956280149180446) (lf 138001528610971) (lf 138001528610971)) (node (lf 140202833862815) (lf 7674737322161552801800) (lf 140202833862815) (lf 140202833862815)) (node (lf 8389599329) (lf 7231970443788607258660) (lf 8389599329) (lf 8389599329))) (node (node (lf 125905424130211) (lf 1144031966183538774) (lf 125905424130211) (lf 125905424130211)) (node (lf 12953575583) (lf 9150611973642008690728) (lf 12953575583) (lf 12953575583)) (node (lf 131407277777123) (lf 96766418878476) (lf 131407277777123) (lf 131407277777123)) (node (lf 3440955) (lf 8707709976285125509168) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 286727) (lf 3375425) (lf 8560172052492199690288) (lf 286727)) (node (lf 95119098552453) (lf 131956429316192) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819226783) (lf 1135039058768003112) (lf 12819226783) (lf 12819226783)) (node (lf 131407143526599) (lf 1146892) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1206980094170578948) (lf 3375485) (lf 120959567364166) (lf 1206980094170578948)) (node (lf 33538393350157) (lf 6862999526919656341528) (lf 33538393350157) (lf 33538393350157)) (node (lf 1794187) (lf 1144046258828066868) (lf 1794187) (lf 1794187)) (node (lf 13503516619794991923246) (lf 8781442890692871716878) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10268893331) (lf 774706006654812190) (lf 10268893331) (lf 10268893331)) (node (lf 16174817457) (lf 9150368772665060474908) (lf 16174817457) (lf 16174817457)) (node (lf 118211661586583) (lf 8117197971152999383048) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641238713) (lf 8781587009179482718228) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 103914386137229) (lf 1116999921649516590) (lf 103914386137229) (lf 103914386137229)) (node (lf 137451705688218) (lf 8264925058224903012382) (lf 137451705688218) (lf 137451705688218)) (node (lf 140202699579551) (lf 8781541966586139164680) (lf 140202699579551) (lf 140202699579551)) (node (lf 1729451534465302592) (lf 107763145932836) (lf 1729451534465302592) (lf 1729451534465302592)))) (node (node (node (lf 1597603) (lf 3260753) (lf 8560289146082511536176) (lf 1597603)) (node (lf 3154452519) (lf 1144039659006836836) (lf 3154452519) (lf 3154452519)) (node (lf 12953526449) (lf 9150449846254446313516) (lf 12953526449) (lf 12953526449)) (node (lf 66527500738601) (lf 8707709956493916209164) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1450127) (lf 783709907374686232) (lf 130855843250256) (lf 1450127)) (node (lf 1062946280693858444) (lf 8412724187497681911832) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040730831) (lf 1144046259230720058) (lf 16040730831) (lf 16040730831)) (node (lf 132507192107185) (lf 130851414065166) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 84122774184073) (lf 1135014319085289502) (lf 84122774184073) (lf 84122774184073)) (node (lf 846777897163456660) (lf 8412553052910864777244) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14832853147) (lf 8559955857719852957704) (lf 14832853147) (lf 14832853147)) (node (lf 17114816731) (lf 107762474844186) (lf 17114816731) (lf 17114816731))) (node (node (lf 10671546511) (lf 1144021519816441908) (lf 10671546511) (lf 10671546511)) (node (lf 68723839311917) (lf 9150548917749667250206) (lf 68723839311917) (lf 68723839311917)) (node (lf 123709958095056) (lf 8781650052977196253192) (lf 123709958095056) (lf 123709958095056)) (node (lf 3244303) (lf 103365904662576) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074183301) (lf 3318163) (lf 129754989428796) (lf 11074183301)) (node (lf 26940786663433) (lf 1144052853146370172) (lf 26940786663433) (lf 26940786663433)) (node (lf 1026937276495052932) (lf 8412553062806469427246) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1117024664621449384) (lf 8191291194421656813580) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 14161191059) (lf 1135014318682636312) (lf 130856782774366) (lf 14161191059)) (node (lf 855780697969049742) (lf 6862900449926877265948) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 102157552558725185994768402) (lf 1144046260975550548) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1666398940121808978) (lf 7305649324896429572116) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 8043492070650799079562) (lf 131954482937896) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362543157) (lf 8486466129995403804700) (lf 4362543157) (lf 4362543157)) (node (lf 12839492372788973043740) (lf 90169080578056) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139104664527037) (lf 8117504225823265783834) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1286297) (lf 1026926277485690944) (lf 1286297) (lf 1286297)) (node (lf 106115557138605) (lf 1080958479843557416) (lf 106115557138605) (lf 106115557138605)) (node (lf 107598678076773038304280612) (lf 7231790286609372577804) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3490079) (lf 108864805060676) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13356032135) (lf 3342701) (lf 122058944790596) (lf 13356032135)) (node (lf 128104984289445) (lf 6198817661073102192664) (lf 128104984289445) (lf 128104984289445)) (node (lf 7047094341) (lf 8264979113515059462196) (lf 7047094341) (lf 7047094341)) (node (lf 13429788191944845590572) (lf 7305577264003856629774) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 117110136283283) (lf 954848892238331932) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702701) (lf 9297915703657241051164) (lf 11879702701) (lf 11879702701)) (node (lf 134705007206597) (lf 1080990369707769956) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852564565) (lf 8117414150532183326740) (lf 7852564565) (lf 7852564565))) (node (node (lf 10478164998020038606860) (lf 131952939196460) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12416524441) (lf 1117024659453181980) (lf 12416524441) (lf 12416524441)) (node (lf 69825498701915) (lf 7231970428395444469768) (lf 69825498701915) (lf 69825498701915)) (node (lf 140204511707358) (lf 1343524) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 1351717) (lf 131955623551060) (lf 1351717) (lf 1351717)) (node (lf 4362592315) (lf 8265006128515753967656) (lf 4362592315) (lf 4362592315)) (node (lf 134705543946405) (lf 8781343810401557757964) (lf 134705543946405) (lf 134705543946405)) (node (lf 3473717) (lf 130855843250256) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 8191246178216592326704) (lf 1138821)) (node (lf 99517413499013) (lf 1135030260728823904) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581121) (lf 8264925065921484406828) (lf 1581121) (lf 1581121)) (node (lf 1071984270166999206) (lf 130851279847436) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 11610988677) (lf 3408255) (lf 130855172161606) (lf 11610988677)) (node (lf 59926403915789) (lf 8486313005409049673752) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465223) (lf 9298023806540972556346) (lf 5436465223) (lf 5436465223)) (node (lf 140203907735783) (lf 8560136005003482988558) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14429642899) (lf 878307491057238046) (lf 14429642899) (lf 14429642899)) (node (lf 11363464596172608667668) (lf 7822230220953321111580) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 118211594469526) (lf 78074452492296) (lf 118211594469526) (lf 118211594469526)) (node (lf 136905574121656) (lf 129752305074196) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 1302559) (lf 864790093830291508) (lf 1302559) (lf 1302559)) (node (lf 35738222026781) (lf 8412526032412612132894) (lf 35738222026781) (lf 35738222026781)) (node (lf 9371954918371161129118) (lf 8560226073697495678984) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3547567) (lf 108862657576996) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483101701) (lf 3391829) (lf 107764756545596) (lf 2483101701)) (node (lf 6912598055) (lf 1135033559263707238) (lf 6912598055) (lf 6912598055)) (node (lf 680003) (lf 9298167914032467279916) (lf 680003) (lf 680003)) (node (lf 136904835916005) (lf 107761535320076) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14026907785) (lf 878307490654584856) (lf 8781641085360360095824) (lf 14026907785)) (node (lf 1433647) (lf 9298167903037351002136) (lf 1433647) (lf 1433647)) (node (lf 13893165199) (lf 9150593972437638709312) (lf 13893165199) (lf 13893165199)) (node (lf 132507057856689) (lf 84672327663636) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 101715094446217) (lf 878296496611885096) (lf 101715094446217) (lf 101715094446217)) (node (lf 1098981675319459988) (lf 9297996768450533867548) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14698569883) (lf 6936669400828223897608) (lf 14698569883) (lf 14698569883)) (node (lf 9372081034554964132026) (lf 120956614574106) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 14966841503) (lf 1008913531397734458) (lf 14966841503) (lf 14966841503)) (node (lf 68723570810909) (lf 1080987066475216926) (lf 68723570810909) (lf 68723570810909)) (node (lf 15369789603) (lf 6936615359831718608908) (lf 15369789603) (lf 15369789603)) (node (lf 3277077) (lf 1441840) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1006706695) (lf 3457381) (lf 7674737355146901635140) (lf 1006706695)) (node (lf 57727112224777) (lf 6346382606463792283672) (lf 57727112224777) (lf 57727112224777)) (node (lf 127008023044231) (lf 8486511175887282241582) (lf 127008023044231) (lf 127008023044231)) (node (lf 8255283307) (lf 120955675049996) (lf 8255283307) (lf 8255283307))) (node (node (lf 945840594210685075) (lf 774704907143184412) (lf 8560289170271767347292) (lf 945840594210685075)) (node (lf 8781505959783715618958) (lf 8486213928416270598172) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698602707) (lf 1135039061855010902) (lf 14698602707) (lf 14698602707)) (node (lf 2056419) (lf 103364025614356) (lf 2056419) (lf 2056419))) (node (node (lf 1286173) (lf 810742500255236140) (lf 1286173) (lf 1286173)) (node (lf 4362543145) (lf 8486511165991677591580) (lf 4362543145) (lf 4362543145)) (node (lf 139103053766869) (lf 103363220307976) (lf 139103053766869) (lf 139103053766869)) (node (lf 1139548161054703804) (lf 120956614574106) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1843357) (lf 131954483134528) (lf 1843357) (lf 1843357)) (node (lf 139101174472877) (lf 9150368779262130241576) (lf 139101174472877) (lf 139101174472877)) (node (lf 130307497681093) (lf 8117234002149041668108) (lf 130307497681093) (lf 130307497681093)) (node (lf 3424553) (lf 122058944790596) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9740061028098481635332) (lf 3309935) (lf 8191345268403510935620) (lf 9740061028098481635332)) (node (lf 128105521225897) (lf 8264852997332330070040) (lf 128105521225897) (lf 128105521225897)) (node (lf 745551) (lf 9150422829054728552500) (lf 745551) (lf 745551)) (node (lf 139104127639725) (lf 90169483231246) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 6641530511650192507012) (lf 1026906486276390940) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953460911) (lf 7822194192156302082076) (lf 12953460911) (lf 12953460911)) (node (lf 1098999269653364932) (lf 1117024664419237990) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712114405) (lf 8560172037099036901396) (lf 16712114405) (lf 16712114405))) (node (node (lf 12684861595) (lf 1135001673426501676) (lf 12684861595) (lf 12684861595)) (node (lf 34638710399003) (lf 9372062967922403770396) (lf 34638710399003) (lf 34638710399003)) (node (lf 69825498701855) (lf 8781496930589865377800) (lf 69825498701855) (lf 69825498701855)) (node (lf 1148555359906676926) (lf 130852890460196) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 55528894341157) (lf 1135023667417153620) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228341807) (lf 8486511172588747358248) (lf 4228341807) (lf 4228341807)) (node (lf 9003056068993060733092) (lf 7305649320498383061004) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3408183) (lf 1933420) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138823) (lf 3260741) (lf 8560226095687728234544) (lf 1138823)) (node (lf 6641602578041397330052) (lf 1144037463741677664) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362575921) (lf 1080962878158569516) (lf 4362575921) (lf 4362575921)) (node (lf 1908841) (lf 96766418878476) (lf 1908841) (lf 1908841))) (node (node (lf 9961593097067773902854) (lf 3309953) (lf 8560289158177139441734) (lf 9961593097067773902854)) (node (lf 130304812916909) (lf 7896044216647034552344) (lf 130304812916909) (lf 130304812916909)) (node (lf 6375989319) (lf 1080987068354265146) (lf 6375989319) (lf 6375989319)) (node (lf 131407411994799) (lf 108861181181966) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1253401) (lf 1008913529518686238) (lf 1253401) (lf 1253401)) (node (lf 11363716799950764670996) (lf 8486313007608072929308) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 6376104027) (lf 6051198663690790535176) (lf 6376104027) (lf 6376104027)) (node (lf 8389615675) (lf 8781695095570539806740) (lf 8389615675) (lf 8389615675))) (node (node (lf 52231030431759) (lf 1008905281906409524) (lf 52231030431759) (lf 52231030431759)) (node (lf 68723570860085) (lf 8264979101420431556638) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690051153) (lf 122054918258696) (lf 53332690051153) (lf 53332690051153)) (node (lf 3178765) (lf 8707800041680603316260) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630683653) (lf 3490135) (lf 108864268189756) (lf 4630683653)) (node (lf 15503532199) (lf 138554572365948) (lf 15503532199) (lf 15503532199)) (node (lf 1859779) (lf 1135039059036438572) (lf 1859779) (lf 1859779)) (node (lf 136904835915945) (lf 8781532961585907662860) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1712265) (lf 1026904287253135384) (lf 8707908152260916215888) (lf 1712265)) (node (lf 61026184060943) (lf 9150620972045170425880) (lf 61026184060943) (lf 61026184060943)) (node (lf 8781650092566125265038) (lf 1117024661869101120) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1085498367650955440) (lf 7305604288900155785236) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 32437673615379) (lf 864783496760524840) (lf 32437673615379) (lf 32437673615379)) (node (lf 1564857) (lf 8412580074508629049372) (lf 1564857) (lf 1564857)) (node (lf 68725987057755) (lf 84671522357256) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389500989) (lf 103364428267546) (lf 8389500989) (lf 8389500989))) (node (node (lf 12953313437) (lf 1116994971498381370) (lf 12953313437) (lf 12953313437)) (node (lf 95509714830349899516968988) (lf 8486529181489698734110) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8634112179769926238370) (lf 78074720927756) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3490073) (lf 129754184122416) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4764852231) (lf 3424615) (lf 8560181070686570725444) (lf 4764852231)) (node (lf 89464347826474012186542088) (lf 7822122132363240767512) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1035945575395639430) (lf 9371954891426951331886) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943843) (lf 130851279847436) (lf 16040943843) (lf 16040943843))) (node (node (lf 29138736029701) (lf 783712101566103580) (lf 29138736029701) (lf 29138736029701)) (node (lf 35737416622125) (lf 6420223628153316507676) (lf 35737416622125) (lf 35737416622125)) (node (lf 1744981) (lf 1080990369439334496) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 1212436) (lf 2007157) (lf 2007157))) (node (node (lf 33537051025421) (lf 864785695783780396) (lf 33537051025421) (lf 33537051025421)) (node (lf 8120639529) (lf 9371954881531346681884) (lf 8120639529) (lf 8120639529)) (node (lf 139103322218653) (lf 1114120) (lf 139103322218653) (lf 139103322218653)) (node (lf 1139544861982818492) (lf 130852219371546) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 15101075609) (lf 1135014321366990912) (lf 15101075609) (lf 15101075609)) (node (lf 139100905971869) (lf 8486313014205142695976) (lf 139100905971869) (lf 139100905971869)) (node (lf 130307766132933) (lf 6936669403027247153164) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178801) (lf 1622086) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1138699) (lf 3252619) (lf 8781650085962545086532) (lf 1138699)) (node (lf 8560081976655523119240) (lf 9297870665461944008728) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12175328519692063621130) (lf 9298023803242437673012) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 139104127590573) (lf 107761669537806) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7822230220957683957892) (lf 131951865454620) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879686313) (lf 9297933718055750565916) (lf 11879686313) (lf 11879686313)) (node (lf 9003002017000365523092) (lf 1144050660901109880) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980549845) (lf 8191246162823429537812) (lf 16980549845) (lf 16980549845))) (node (node (lf 121506572230805) (lf 864786795295408174) (lf 121506572230805) (lf 121506572230805)) (node (lf 105016045559963) (lf 8264898036627138740254) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025195735) (lf 8191237149027105013768) (lf 123710025195735) (lf 123710025195735)) (node (lf 8523817057) (lf 8117360116132747804708) (lf 8523817057) (lf 8523817057))) (node (node (lf 88255274414894044227608580) (lf 131955758227542) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8523341855) (lf 9371954888128416448552) (lf 8523341855) (lf 8523341855)) (node (lf 13208364209916567371814) (lf 8191093036038052151308) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3522871) (lf 130856782774366) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204363) (lf 3260747) (lf 129754184122416) (lf 1204363)) (node (lf 8412526040113556504708) (lf 1117018061242564708) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575601) (lf 1080966176693501996) (lf 12953575601) (lf 12953575601)) (node (lf 8121032807) (lf 7305757406889440149516) (lf 8121032807) (lf 8121032807))) (node (node (lf 7600842271574514024582) (lf 878287699444989976) (lf 120960238452816) (lf 7600842271574514024582)) (node (lf 130303739076749) (lf 9150422813661565763608) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989263) (lf 9150611983537613340730) (lf 6375989263) (lf 6375989263)) (node (lf 9372026984762365821102) (lf 8117504219226196017166) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10330428896601853558792) (lf 131954482855966) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 103915996881045) (lf 9371756723147742019612) (lf 103915996881045) (lf 103915996881045)) (node (lf 6107586587) (lf 7305577260705321746440) (lf 6107586587) (lf 6107586587)) (node (lf 16980599019) (lf 7305649328194964455450) (lf 16980599019) (lf 16980599019))) (node (node (lf 10671579287) (lf 1035935128759353396) (lf 10671579287) (lf 10671579287)) (node (lf 35738221977645) (lf 9297996769550045495326) (lf 35738221977645) (lf 35738221977645)) (node (lf 123710025212113) (lf 8191345235418162102280) (lf 123710025212113) (lf 123710025212113)) (node (lf 3293453) (lf 127554355527716) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221568645) (lf 3277149) (lf 114361826410556) (lf 13221568645)) (node (lf 15503515783) (lf 1135043454868357240) (lf 15503515783) (lf 15503515783)) (node (lf 125358554259650) (lf 9372080991117006307372) (lf 125358554259650) (lf 125358554259650)) (node (lf 136905372803241) (lf 8560181039900245147660) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1812111379) (lf 131954482806808) (lf 129757136912476) (lf 1812111379)) (node (lf 131404458762415) (lf 6198817663272125448220) (lf 131404458762415) (lf 131404458762415)) (node (lf 16174948559) (lf 9372062987713613070400) (lf 16174948559) (lf 16174948559)) (node (lf 958547) (lf 8559982885914686996500) (lf 958547) (lf 958547))) (node (node (lf 120407060603027) (lf 1026913083346157608) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564823) (lf 9371810766343270563868) (lf 1564823) (lf 1564823)) (node (lf 68725718556701) (lf 90169080578056) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067180253) (lf 7674728324857902694426) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 15100797081) (lf 954870336271843392) (lf 15100797081) (lf 15100797081)) (node (lf 103916399665325) (lf 1135039058096914462) (lf 103916399665325) (lf 103916399665325)) (node (lf 59930430971941) (lf 8781289767206029213708) (lf 59930430971941) (lf 59930430971941)) (node (lf 3440925) (lf 120958896275516) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10134610055) (lf 3178861) (lf 8191291225207982391364) (lf 10134610055)) (node (lf 128104447402149) (lf 8486204919017992585240) (lf 128104447402149) (lf 128104447402149)) (node (lf 4765294601) (lf 1135039059170656302) (lf 4765294601) (lf 4765294601)) (node (lf 68726792478821) (lf 8560289126291302236172) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 83418980840616371454885892) (lf 837755301926486044) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1369129474381430828) (lf 8412471988117571960860) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 12544308438262509764628) (lf 1144046261780856928) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8121131061) (lf 8117360107336654782484) (lf 8121131061) (lf 8121131061))) (node (node (lf 51129237020685) (lf 1008900883859898412) (lf 51129237020685) (lf 51129237020685)) (node (lf 12416622745) (lf 9298185919634883772444) (lf 12416622745) (lf 12416622745)) (node (lf 1135030266232520860) (lf 7231916385199915925512) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8523604031) (lf 103365099356196) (lf 8523604031) (lf 8523604031))) (node (node (lf 11208532131) (lf 1008922877850550356) (lf 11208532131) (lf 11208532131)) (node (lf 9298023808194401697948) (lf 8412553059507934543912) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 128108474179749) (lf 84671790792716) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326257) (lf 120960238452816) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1155211) (lf 3506553) (lf 8191291226307494019142) (lf 1155211)) (node (lf 1417261) (lf 8486258962213521129496) (lf 1417261) (lf 1417261)) (node (lf 1695883) (lf 9150593965840568942644) (lf 1695883) (lf 1695883)) (node (lf 1135037413930598572) (lf 122055320911886) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1677910023) (lf 1134992877333479452) (lf 1677910023) (lf 1677910023)) (node (lf 16174686381) (lf 7822203199355556839452) (lf 16174686381) (lf 16174686381)) (node (lf 1540278906820018198) (lf 76974940848136) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 16443416757) (lf 8117504222524730900500) (lf 16443416757) (lf 16443416757))) (node (node (lf 14832345237) (lf 1026916381881040942) (lf 14832345237) (lf 14832345237)) (node (lf 104466222637210) (lf 9150341752166807830558) (lf 104466222637210) (lf 104466222637210)) (node (lf 140202699612375) (lf 108860778528776) (lf 140202699612375) (lf 140202699612375)) (node (lf 8389599297) (lf 7305757420083579682852) (lf 8389599297) (lf 8389599297))) (node (node (lf 99517413499043) (lf 1026943869671735392) (lf 99517413499043) (lf 99517413499043)) (node (lf 17114341567) (lf 9298185926231953539112) (lf 17114341567) (lf 17114341567)) (node (lf 128108608643271) (lf 103363488743436) (lf 128108608643271) (lf 128108608643271)) (node (lf 3506491) (lf 7305793455477668479024) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p29472 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b52920c5990a8948fe18581f6a47b0d8c214523b89ae151a91cc289050e39023d0c8050f4148de09580f0907b221441e47f18fe20cd291ac00d00364892919c5210b1d48c62d081830a42163c2ae855f0ec648be37b874ea45b10c402285df088548ae0419229818a1d5a913c02d0e0d48961db830b0552085a911c0c50a5a051a910c02d011144c690488288e0f11c490a413b8e0e1b52081c13b027a040c898819ca43f00fc03a521d80ba115290dc24d222548660f382a6a42f08f41645215a41e0222909c73b0522058c908c66521da022a907d0ed0cc9483690090e2a417180422a5209908e1f72903c01f0022024a119c43321ca0d0c22a8457046611fc255802909a21432902c271025e01d2901c04909d21102900c1a703560d0a8ffc22921a947f642388648b23012c222458d8b2211ec2c651fb88fa12142c551e38d261a34245519d821e14328b1c40522c5291e1b4827a94870d7c19549d9810647d24eaca43148e27543b889d8948f1de43bf8a46a28b46745194ee7a3c63b9c8a28a08921b2434492877f124147e62d0855e9043208423b51f78f42201441551f588060dfa8f9c3610e1947c61ff8428a33704cc798479590ee1e5247dd19b11f547be35282caa3db0b1c11e869aa3d7221443051e986d643fa8f3c8eb0ee6240a8f2c6f1125318fc892490b82660dca1f6c3e707da242c3f58928a3c73b9c4e851e18a3a064c09c51df903202228eec1c3039e2322409c8851025476e03a80baa3b304e48788796a3af132428748198f42201440c518d810246323f2c87d0fc9475606c83128ff322343fc497587ce0fa44ba51d3846a0b1c19b8274a3a3101c16351cf84160f6a8e6c6352391472e1e19142a36b101c8da51c9846e18428e3d16706254716105867aa387202420d42eb85d60b2a8e0c5c90da946fe08284c509fd45f68be8312a37b0da48af51bb81a646e68b88312a3270fc40999192a36f1b7c30f917ea3270d6407e9192a36b08d4163517f869a45fa8d9c3690dda18fc38551b18da21d428d7c4090d39461e5028a330f0627328c2c6f5230944b603f918686070d8c1ff83030851270e4e1912c947728143bb8a3aa35b1be41965193833644c619a91310f89270e4e19192a357058c77451a982c237828cdc8eb0efa23fa3f5c40523351e3e3c787eaa34f1c743b351a5911220ba8d1c87f023d46861e5835b233f1be419547ed866a1c143f6888d10f1467651b877f13991f4643987d085d30204174918ca337020c8ccc729070d0bf603f82fd055201fc010800f05fa19cc10e82a2a32f19d43a9519581b614ec0998ebca32727643c18a1485e30204178918ca3231bd43a8518f824221fe3c6887e93871ddc3bc89c2a31b1a54165518b810645da8c4c35b0655461e33a82a8a30b19c43a7518387960f544ab878312bd46061ab86df03d245fe382831122fb1f8c43d4ee79dce283c3bf89c29dcf1df43c189d49d673acc0ac8ee6a2f71be43a8517982a239623dac87d0f6945de1fc837e90b321cc42c51758dde459419c870aa2e71bcc1b0870aa2e3459c08e516f91121eca8b6c7b1023945ae41887b0a2d3121c0c2855ca2cf1f8c3d951658b5a18423f1c8890fc5458e394876a8f231e443f683348f9f21f43e74853911a214a8b0c11d21f70cd487d87b0a2bf1bb4385515d8e3a1b528adc6fd0659201e403841aa2b310243b682bd06851ede08a83428f1b1e343db515780ea45560368d3ea2a71ca436a494f929e07ac0f4899a929f258c0f6894ea2a301fc010800f043a086c1ea82a8a29f22cc46287811159453603f8f5d9eba3edc1478dfc948728fc521877513a1452e1488fa6a2930fbc8a3c71706e145163c08a3e9063223441842cd8e3a1da2165c2cb067a0b32120c1df04811ebe43687ae97b7132427a47578a4e051a3a9c7570d921d4a5e9cadb17a60e545ed51438e460e125f6c10b152313242864a6195462a441d08a608b671bbc8924239847216cc30745f38d921b4427945ed8bda1b2c2f94beb97da2f9c3bb8beaa28332dc67a877519ed44fe0bf84e90ab944f637d85e8a2770ffc3b5436786ce09ea40ac877102944e61b1827b226f0cf4214513586ca1c42899c045088544c643e87f088ab10cc22a512f86d21c42896ca4314121dec4e8427d84fa44ae19f876ca2531a3424584cf0afe1c9c27cc50d067e1daa278c4f10d9a13e2449c6c90da213ba3eac89310e61f52893c10d21c909f628686d10ecd09de13b833904f944961b4870ea24703ac27a512186d61c4288fc36b0e1d447611e911b8b5a183a88cc6ef0e11445e08885870816445628686d10ed5444e01982830112444616e910f8f3222143ec510d8f3a442e436883ea213194424547c9908e1f22883c5290da944163a286d4a2070adc04c51018a5a122a044c079011143fe376870c813301ec04c481b9106206a87ec3350fc243ee44687eca1f3015c04c50f788161c7487350f58f2e1e8e44187a2a1e704a41a150f191061ee2877c7bb110a1e92876c865108e1e7a875c3e7071a0dc2874c4c509f9439e2be876aa1cb08dc1a14383880a1ca41c150e3896a027a870c1fd041a00a286fc69921bb08f430a50db99de187460250d9846e183a86bc34703de0e7c188426f82161432130c26f04c20d0a86ac5a90bed081e0fc82070051) (q (ReplayFast.packedGroup 6 0x470242cc47d0cf51fbe42c87eea4f31a9c33d52118942484293bc6510d4619ea879c13121e549d62848114a4e71e8404352718d5e176433d526f8bc219fc37b8444a4db1bdc3a8526b8d5e175c33d52678346052c1c092450da21b24930c4f50ac1492637d84f6a46b1cd4334465f8cbe151a918c60108a144062589100a45311042f5c6fb0bd5489e39a8664a44b03c437e821106be0ca2911c4b12461484602791028b9b07842e6520d82d645d22c6c6a10b1a17d427d844aa417077c014520589ca1b528f0c15f006202328ecc049088942ce0b590b2a33b174c2f386d4a2ff136421e4f4d808e3d328bac0c5028d44ce0168086a25301242748444a247180434e50f9809e025a871c28b244104b6092812d0685435e25684528b9b17342fe85b6a173013c04c50b5895e018c04f50b3818a03c284cc5230a4a174c36a4f598112000404c4c0b8e5210141c04897856e42b2002c19300fa001404b4895804603ba446c64b056e1a22444c5a10a4212c42c7488380c6201243ec04f0f2e1e8c04c487781024832439c693225121b60188f5890d30a24605484f8dbe45fa426c03b2409212e258924880fb01f48f0480f8dfe448a21ec42b0879112e216844a827b01f409e413980fa04e204dc07b0135025e03d8096810f01e4043408b80f2022a046c0790119125e24b848f21312016256920a8fa7203c3e947f190fa1fc23d5c8050f5520de42588368f83212c3e0484790e6213a363c8890d8d210e444884c8ff722243fd47bd91121ef23e1c88d0f8520b642388969007211c40144c790da131a40fc86d1129002e43b800a8fe7220c3f9481d910621a23fac8831085131e41684c688ef207c23b47f3903a11da19ac7f506691fbe3f983348f171fbc19a400b8f16002a856c49b00f643e2854c03f08854216268919c8b2310c42c8462f8c5e45d23abc0830ead05260418148828b020c0a2414b8106052a0a6c08302991166219845888a310cc228507f8102438a04fc081013d051e041814689ab10d426a409380fe024a220c4310881418e37490d688af10cc22b44538866114a2dbc4370b6d10fe218843e888b10c422244438862110a223c431088d0fb61f583ec8b6718f42d94f99886244ca422c86d10893d6603c8151017e47640464f4d868604b418d80ee9e9717fc36a44478096139c2f384469e9312b424548858a4a2212783c47b0ab921be423886e9cb3172c2ed86d49c9b1d743444de3808e086a02dc05900b60d0a6c9c64b0d11364625885210b42162a69ac73b0a89088613583428433088400982189a43132c29948858a461b5224bd07f092e126485a47f7866a203c3fb47bb910a1eea606c03d04da0882605c28b1bfd1e66442879890eb082413b4865886a122a431c28b1f852186218804b0885215e4e289db0eee274a41fc83f10da205a400c5210ab91f7e3ef8e5902b6378a3efc15702c63d623eec7270ed51ee601682530112443c17147ad98162fd43bb8c0c8f27443c16f4415855230da208c3650e1d01467eb848f207e3f5c24d848f1d3a0284028410390fa215a028cfd7092e123c02881ad1fc101467eb80510102125c24780a30822053c20a81031a06055c0ae8d352452348220ac4152152058c7234415829e1054722815b02c237749118dca882b053c0ab815d02c6499a081c417029e02040818e4702ae05747a492291e01040e0408415091a16842909249020510560a78e4b02ae05747a592291e09040e081848d08e21cdc332922710ce1054239c8050fbd10560a7810301020b4c16f82e3055e090c125809f1be20064006801b00c2017c0a383431bba0aa40a982170636372a208c0a31fae123c08184111a06364423984710e6e4842208cfd7082e1054247810301020b4c2468473082242b4725808b0f3e211c3ee880305be0b8c15782430496027c7cb800d00361ce491244119fae105c2084415891e040c24b84151c8e42cc39b9226882b123c028810301020b4c24684730b4214842088e4b01161e7c42387dd10060b7c17182af0486092c04f8f97001a006c912873124ae117c8314411891e040c04082d3091a11c439b92270cca2184431888510da1f6440082df05c60abc121824b013e48d46f8410385123f92028c0810932125c247847308e242e472690b5035a484c8578051029e055c0ae926080a311c4247849921720a24726848d092e42d40d680a31b2600b4044879f108e219433185b90f3621dc3d68799110a1e4c3cb88830f721f749138473242642bc04082d300a20b7c17182af0486092c04f90851f3102f626486d480a3125c24c848f216a1684028849b08e611bc2078415072210441d180bd020604f412380bf00de3c1c08b817f03b502f67a681710eae076c93080bd022e0372363c8750d8d49a60208173018a03da933cf4724463bfa932c01b0435498e00d82168f8f212c3e352619e9a48a478352038862480a92fc54324bb20f4412525b90c2221441252578862495c2ad525989ce13848b7525789ce138492752558d52130a929c8770f5920d643e8834a4a308d416451f98a4247e2927c48b22df196432b86d4a10b003400d82a9043541fe84c9085093a41fa84cc49309224262417d16f105d49361548c24a497009424552498eca163a465c8cb03822392923c403248b1c8c1c05243886e) (ReplayFast.packedGroup 6 0x208c43787f50aea15cc0c784fb013e116415785f50d154f760e1809ea7b7165c24884bca7b3109435b53d78926124483b53d5869a0c529e9c73b0c96483a9e8c3f10fed4f3e11493caa79b008c0ef8f4ca79716a42fc53c9879e1d4a9e3c4b500c6181c22a53c5892612f29e1c1cf255d492e041853106f6492a9e0c651264e1f7424553bf851602229dec471051e198a383c28b0e0d20fe41f8540a7770444286532f8bb21a02939c54524e6210235fc0cd09a9137e37b84f28843108418444db89be1afc26d50e986964cba091c10521d1046e091833102354b0603292c0a77300143cb53b7a42243329dac30d05022ba291ec30124794ece0ab8004a7632c9459a838b16254ebe0228444905720ac25e53ad81220aa226ec57109b94eae3128704a7531f4418a4f498702052a59bd0a5166e41aa3f6c4331e91091e31382470fd94e9e03184af08a548c62569230966f11a46cd4b33966610ec59b53a58216143a925d24b02954e8e00692c8a57f052c95f8146a743011c07a939f804608729cec03f08894e6e0c990f8a73305740435397851a02329cac57d08161db29c9c18b01254c1628793050a194e161ac80fd0fe13ede1d283ab0732318a608cc11071e2ba41c58aec871f30441c783951825306e14a932c98232bac60883a11835389e143914b1f6d386e70d8df9a70a37e270dce1b229637f270dce271c3530860c283e098334e4c6148c19071630829c9d39318360e5c609539387220e8c6085391a72241ec828c46920a14e4622f846320b54e3e835908d08be366a9c6c395109d4e2e224908aa71305fc274804901ed4e1e01a8088a09f125404c4d719ae2413c6b953858516389a9c1c8230979001687887a3093e00127fec5c911093e0e08780289ef7181c22c4e279c4e3ff41468f7a9c4f0a1c1418f829bf34df471382811bf14e0604782ad007a02ea827c46b08ca413a6b8c46708c211b46b84b2796be2c541cb8b26a6ff0e5c5aa537d85160a141448deaa6f71e3c4454b618c422d829bcc06508a94dde02380eea6eb030c07752fd808e4bf40785373a6e630143148ceaa6e718ac3128bfaa6e3016c03a536f84da02ea9b6c64b09261fca9b5c28b0cc94da60af935d0a8744342a14549a21615229b3c75d0ae9483e907808ca6cb05c43ab53638a5a06942c55361907e151a9afd1f70979499e9338146a6bb00c40af8086a6b705649acc035010d197e215803509b2057c04387970f361e743f988152216197c21e5357842e086c31c9172a6ab1db43b3833726a71b24386535188b6117c6c4534f847a183a9a6c3410c214d2e080834b023a1ec43d988310fc613f435f8312a69307841ff876908520bbc18383010d3a16b410d53478a5a05229a2c0fd02414d0e38f872109154d0630c90d4a67f003400d821ea67b028c6b0533b80ba201299cc6df0e091b8e37183510746475299bc4090d2a0b3227cc6c90d9a15e427c53358d1e1db2999d1e30ed14cc607e932f81b20472996c6510cf94cae38e876aa6531ab426152418a2e490297fc07b0326147497f8096a64f1484992c4b109154c8e0199321851e022298fc4d5253147ee23e91fb0b12102c3b447d18fa21f9a3e6c2550f9a171a98ec4850cf5210e0b885270ab91f3642187cca63712142ae531989da481223bc4772216150298bc16b034a45d294cc6810cf61c7c94c53158bae44a2989c28f1f854c462eb9276a61f195432984e7261b138436a482b8f5620aa985d24502994c268768088a60f00c4044409b85ba026c3ebc7a30fad16be21985af0b5a00a422b845509564212979c43325e54c162558454a607006403a53018ca21a7a97fc7ab104148960229224a5eb1bf497a52fd81860d0a97dc52b0a524b8a97cc7f711014bde01c85c50879126e02b849b012d48960629269244a024a97ac21106514bce256924ea5e30adc04d52ef8296491c0a351038942440a976c34105914bae2af855d0dee1c7c36a52e98e524b9e2028768a5cb14c429792e38b9e178436a52e18b8a4b7e3258662a5bb17d434252db8876272296cc2c3058a0d0a96bc4e325354b56268850ea5a70b645e252d182ee03140a552cf8966122a966c5210ab54b2e28184d4a34b080c01440618fc20c4202fc05f00c20d0a419d29b0915137626284fd09ba469441952c980360872963c7910f960962962c7f710714ab621992aca587049c1a152c180ce0d0a95fc40307014af604b90f5010d4aee32891018106440295cc5e524f14ade2f29128a56b16642a052b38bae3e62958c6010c854abe14f804301254ab63288f48a55720648bf47af810e1ebc3ce52a985060222953c6f323e521b60c9886ca54b175c854529da53a42b2951c49f0326026a950c083018a03bc0fd8028a53f03bc37f80f0a53b1e943cc8088a537195494cc6530da94a5e07780f10dfe0ca203ec0bf02a201f294ac7310a8148fe26b843b247e03ca949c53122e94416245855f0caa4412948c8850daa1954245528f8862122a946c6b70cf5448e32884ad0d46448a945c0230435378e2f2886081f3378c19540f381f2004407952898342027a943c66d09154a1629786d4a50719e4432c7450e7e221443286d4a503011c10d802301e149e6328829524f149fe2f290a8a4fb012c2f28444a4f706d404f476f880a1ca43b751c18baa))) (q (q (ReplayFast.packedGroup 6 0xa0c7968fdd06de44b424a93e10b423fa20fac0b503e207340fa848905ce0f5c0be83b50cfe504a1dac35d0dfa082c19642e79f5e0a1c7de41f181ba12240ed88cf1f5e0a1c14582831f7a3fbc7b383cb283d030609e81b50386030446688eb05ce02d41da81f1119d0f06233901c876b09fc17c94210f0223fa173c13d036a23340e1807f08fe0204173820505ee0a9c13b932901750b9e0da813d119a030446781f104570c1447b41f181023ebc16b91b511a904f606e8243001e005c03a813d05ce227209ec243001e005c06e8075039e04f420782e711661e0c8a781f1118104f609e807f0102090c007801701ba01d405d822b115a0b9e0368d568457073418388f6844b070c0e783ed11c507d64af81f512ad04f609e819181723eba09ec243282a0204169813d016e0774112819105b60a2c00491ef1fdd089615b8d571fe2094c3548fec8323090c09e81dd016e0b4c06e808103220b2c4a688a711aa00241e9806d082e35a20c8c07f03221a940e688cf078e0aa20eec47f11ee073c261419180fe130435286a922e606444a688d507a60aa20c8c695138504f616980dd00fe003c00b808123b503060da81c111c501de1fd8428801325dc0e688d4800f505404687970f4643c403b8007001203fc0c78005090e02041e080c104460774112822b1ece02647f58205094223344988ff1039e0b9c42582c6818301dca0a808d0f2e1e8c8788007001203fc060819106160f0409e83510fe21e443fe87b102420ed444dcfbd06e250841e9871711fd0ed61c4841705f23ebc17f806d128904f61a8808d0f2e03043d190f1000e002407f8191000a1e6c929879f1006121c09e846f0a32026411587910f62047406f84d71fd63fa42d0855b22d21cc41da8fbc8783233c0e7895f03eb1e043c1896f12d607c637c91f281ff507409c4077811a1e6c3cb941501ba07c40fa88a5119e03fc1e483c112ae0f9ca078077009e0154060835113a11d563d8812080ef226c03b800b017e0dbe7b3831f1dad030687887a3018103fe0fa88cf11360374452808d0f361e5ca0a808300ee3cb47de80051fd607344ab835101fe254c1b781b5120e03f409b800b009e273207fc48708fe1fac4ec80fe83eb02343cf8803282a0c2c244807f03ea1d5420782fb078e0a8c1088fbd1f5e0edc4ad8731056e19e47f886a3039a45cc0ec88fa8eab07d40f88755053a3d9a4e8d0fb02411d563aa88e303ea07c47de8f67052a105c7d7475583ea07c40468f6707a60be43cf8211052a3ef47d78755082e256a4e6c12100aa43ea4add20905bd1d56a0a82b71fe2105c49b89c7139a1a8c8b98fed0c4e27420fac08d00fe07d415482fb05fe23dc3cb941501063cb47de8fef000a3fac3aa895b1fd21cec51b495b890e256c37f85a10ab5256e8f9914492070d8419547558f2e50540418f2d000a3fac37c87550e9e155c243847f0e3a06d42c74755890e11fc3aa871d05d306d407fc1cf0b1d030607f80c083eb07c4046941500fe02041c49421078e0f4c1df88e303ea0a9c10288cd2856238c47f88f711be0f9c38b868305d20b647d742e98f2e020c46a8f2d06e20ba400287fb1206223c3b041f585263d9a0f8c08d0f3e1f24185807f03ce07c40fa85b912b65084a1183c707a6238ca14942d284e122414b86791fe23ebc351824d1fd950b604086831fde0a5ca15cfaf05960b6446a542980fe1974a13c2a705fe23daa11c95b119e50844b794230792255c3bf91f312d5508e1e489570de61dfc4b5495b811a0c2c3cf87c903ea508c0f388cf0b72003ca13832f01da11144ad843b1f95509e2dc8489001e1bfc37c84450cfe3f2c2e28feea84b0d843798328a847079c244807f055602343cf87c9061607d42dc82a305fe19e437c832f06520d840f88243001e23dc07684451f9617043238feca8430f5c1ea88ce87830f4c1e08952a83f082c33f40c181fa0304a0ec46f012d0be6244807f06ba081415182ab06520be437e86f90cf1506e37f80ed231150661dc918a8f5f054479640dd81ba03ac07487af00fe381c7ee80831e5a121c0ea855d1fd205642ce88eaa82f07542ae5415810239ea896c0811cf6064c7f547af810239ec05c8faf022e037409580b9090e03a407581d50aba503c0e9807f1c0e355c7f4802d009e05643d7808711c61e6c16d879500dd27b6200837e8f5f056447587af13da0f5489688f6a8273ebc1458fee81bb01fc703808301ba3cb2a08c74b0cf9503e0418f2c81bb0c2c08b80dd1dad1ebe0e388ce81bb00c405f81510f5e03726efc1551bbd27b6a07853b0a7a27b2a07c8e70a7223fa9d2c433086a4e928f8c36523e1503619f850c90931eac424540b882e1ce43c454098b2a163aa03c2dd069e0b7aa02c18b27f5500e143816301154aa601992a88e931d2436a540184960a0c17153ff8b3a4f82060c0c101fa04e29fed211056e1f5a9cdc49f27351f5e3eb82dca7f7010c14d8092a7f3079401453f78486444a9efc06310524f7c43784750d094b7696e8454a4bb49742a253f587fe12cc3b64757818a4834297875727e74a7c27780f0a4cb003493253f1803608e422a53ef8b5a18329f6c2b72222022a9f5c0c9033e051a193c35d064d4fa618f8216a7cf030c09380f4a7cb443404553e38bc6174436a53e1a6be4d729efc4af1052) (ReplayFast.packedGroup 6 0x3d7e7af8074a25b149c0b8855e9ebf47a43234edf87f60b3a4e6c6cd0e191e9e3a589cc8017002c3d34a1f808e287a70dc10b0a0e4fca6ffc12d01dd370e01d812b216535a68d7869a983716b431890d8948716842ae4a3b808e4fa2513c03525564d72511c59d0979287e18f890d025a4dda2c8c5df0b21286e022809293ff05dc91549ed8a4a4b8a4f0c28525c1273629381790ac1271e0b78377034605124d8c1a50a5a05bc0a3499b8a2e4da24bfc2b7222525de1b5870c92eb12ac245496f8a9a122a4b1c4352485256e253925492af0a7c33f49538de21c224a7c43109c2152c927494d8bbe218249fc52d262d24de2eb8442926b00fc2204097893e025a498c041012524b625584b10c1924660628144921b10cc033920a920f1db48b183ff07c123363748312916f1bfc0758a4290170ef48a146679062221a1b7c48908fe02048f682ca86af199c876808a860b040408e42f38ff21f82112c36f044a24fc1828a1a844b233450f835706de08944b18a1b060e0bcc4e3897f0efe1e0c3bc83e9044e288c4ff8a2721ee1fac48c89b1071a233450f836f05a6075420d88b7270a202a466ca1b254e266c1b782d3044a258c182830705e624fc4e3897f069e253c1cf83e9119a288c477c6e50622238e3f191c2919b08941b792a7060a24fc4a78021001e087c00b91e922ae22da1b7c225091201fc007801701020dbc33d867f119a287c46086ed23d21c2435691da919b001c4cd8489044a0dbc33d8963119a27fc0e788e3075623ba466c0070f061ddc4e38a270fd626c40e688cc91c70d3436f807f010213040e181d5039e02ec48c88b711de01a407e86e381a6471c08c436f844a0084007836f000e087a1b7c00700fe08944b18e1b06de271c37183bd07a226c4466c8ef1336020c007801f03a6070445b80ef1232034c0998eae8dc70dbc4e386e3121a287a451c1cd07c51b8e1b789c7044a258c03f8021001e22941b292a71f5e1c3410f86c91c361b8c4bf82d511451b8e04183fb039a0e1c1f1436f844a258c010800f0dc6287c953821f06de0b6c451c93f1182286a371c22512c6020c3c18779143627fc51381c30fd646340e78919136225fc47782d72335089645189c7044a287c48388e300fe1b8c46682a68dc71b8c466c67514351b8e50d88e31146271c1128a1f0dc601fc040878313fe13049b786b88dc701fc50d867522a20a9a112c8a3138e238c041807f0042003c00f8081254e266c466822521fe47a41ec8339066e0da445b88ef01de0b1c49f821d01a625fc15382d90e963b7c75881591b85089645189c7254e266c1a3822511c6020c03f8021001e02045118a1b118224fc10e82a7125a1c2489087110d921bc445b8339066e27841c382c70dc625d44bf87e305b2470a496c07f001e005c04086ad017601d40ea878113fd2336953848900fe008400782a90546087411583690c7e43fc33c48a391c6122403f8021001e228c4668a1f114a0d9489a870d0de224b415482a30cf218fc10e492d93c2288c4cd84870106003c00f83bb079a26c447780f70ac214fc06d8ebd038204cc48c48cd919a0f3c486c1d914461df44ff48cd9146238c03f8021001e0a8c8c5821d03b226c491e83ff1199228e471941906b60f1c4d8842907fe07644664225871208944e381cd231623bc4d8839511450896471822513364a9c4868a1e844b0e2c112490d80fe0e241548a1b0cea241e3bf8a22920b01b412c48e385fe286a46fc22704a9233e3728312919b289c4ff8487010611fc0e681c111de24642c781330ade3d42460c63f225d22b61ad88a78df20ca2452c36521fd228e003899a844b0e8c4d882251445226e7af93131bfd20663768708901b020c4f643ed8e2e0dca1e2c4090ed90efe200838686df01fc8a682a712c50be6200869e8457008400792a7225e0872112c083078a450a003c07f000e381a0fac0352642206497b40dd82ae057475d400783ea0374003814f254e503c0a88157045608947de874b06de0a3c7f7422b890e157c0e181d912190896003940f02ae4a9c06e8fbd07aa241c4b581c3230507d60418f2d000e05647f440dd800e503c0ac8157031e053c06e8fbd225a3fa48fc83d508fe121c244800f003e16848fc81db0b1e162c2ae86f906b60f2c8d0871d09924a5c9a486d483e316840ed41dd8ff2451a09eca3b1465037e37f8bda81831a9c60d4007800e07d41858083001e3cb46ab802d018206140be8fe91dae4d7405f879b24a6037c26b84d908823f2a060c1f501063cb40ee80c1027a01fc04088cd119244b411580bb0b4607c2003c1dd03ea122400388cf1aae0b9c05c8fbd1fba0a34148846d1ece3fbc9388fec800f07740fa80c1027a122404181cd044a3cb46ab8fbd005a001c173828d05220c147b391c51fdd001e06e88a5000e255a112c1cd039e24b449b8905090e020c23f8f2d1f7a44b41c6858f0fd624d20eec1f5027a0374041827f03ba0be446688a3039a24dc7968d57005a001a0eec1f5027a01fc04083d3119a081417b82a704ee02ec35681dc83eb030406e800f002e01a403a81f504fe0be41c483bf078e0f4c46f88e3113a23241f3835101fa04843d887f9113507d605b80b500d2505406e808303ea16540ec81cf23ba0894471889d119e03f41a882e702420e243c6880d0836)) (q (ReplayFast.packedGroup 6 0x119c6d254a58b72135c222542d852250b2a51c011029916c62d8860ea9431bf436a549fa5d2163aa4ec40b2169526e23690689ffb17547fe4895912a28ea413c81f104d22de1af88b693db148c4f65499814a355aa4bc5d7087d4a8614b85d72541525694d9476a72f00cc9cb549388c23e3a5adcb5b15c607b458c50b792a207b44b24fb99f720a347b0509ba4b64b7a841d09b216e1174841509b88b6119c84d549189261244730548d82a23ce27b6d48d1ed946c636691b09d673acc0ab81631d79523e0a6814702de0e02a22c53b1e111d260f68f9e82f31d2c0bc47438e861d22917cb3516aa1dd45ab4d8fa6be0222697c47b1e0e48bc2af4d1b9b1e119ca224d1589c6031c07842659a2a34bc0a88d1a84b7099412d8342a91b0a347e04ec39d9e0a34761548b9a9e0a3469f54898046051aa43c309290b0ce419b82d0a90716742cd8d9ea9030a5c34087472531290e290817f14854cc601a81632662490639c9240a8ff12142b0547d89263ab2417c82f023920062cf8800a8f703140b580eea8f314a42c9531fa63a4c7aa3bc74b0cfd1416282858aa8eb1abc42c4f1982b23c629b3c4a10a3a064c9b352a18d5e4a82a39d2a70e1a1bbc10e547187fe1a7a8bad049267640da15ec2bd28e105d60ba9174a8e30afc1a1546f92a60db2923c9ff25a2491c0bb4d8588ce116c2348d849e8f058c0ab8f46a8db14cc245545382d6514aa16c7372859365e6cb845f211151ae6ca845f210d51a6850845b2111367685384691b394d469a88439272235faa33d46728d211746bf54699b32519e235845f21154c269848668a22b180491893790d3635a488a51ad87c246b41ed47f3893e1fca149c29306114b3605c92cd27a951968858546a8c7017422b5461851e3d9aa2fd2c10a121162a2ec5a50abd516e0ae904aa35746ac78a45418a2e1502a2cc5c50b7a3e7aa2bc023002603daa2ac4750a81514e0628f4c9b1f363c851944588ba41eaa20c46b1fc54c2601a9308a6430a4c990543fa4aa0532a1cc50906854f5605a8d56a7570ce416851dd82c64772687c0b51a1d4db62ee86f904314b362348fdca557018c22941798a4e05e42af4603863e4eaa0bbc1770c05483e2cf92cc85670acc7d74b37a87e1432159c2b31fb9146e141828b1f410ace6c98617288a00d421c842b08d2116c9078b3705164aac0518d9d0566365c2498063095e11542fa851aa55700d49df87990f2e01e421584b3014606b46ce82b3216a124c9b682af0a2a4f5259bc0a3166d483e30b80a32881364e2338fec9b0305c49754d3387f20ef4922471582fe158a2b3c15f0e6a483a29bc43703c200a228fc62716b5146e325807901121e7c3cb879910de4db441286850ace12f2159c035277e1e64412879f10de47f43cb828b00f210ac9558d87097a192c9b692df0b2a199438a85c30b7614dc6c0851f1b06159c28d8d930d0a1b1c15988552795147e28a864b096606b49ea858f055e0acc3ac94470d0a00649e5943910aa34cc28f86c6a22344449df54438926510aa28c1850ac5513e1418f90a89b18d4359544b818e13baa24c5a10a42212aa23c4b3035a027aa22c0a11c0d510e3258686a88336644418d7ea87f1324078543d863603caa1dc2890e7619a243bc2c510ed211e42385c6a87306849b248b7916e0cac37c8562a86f1cc42b15435899209bc077543380464dda24cc64b09321fca40bc3ff0ed915262a488168e571cac1c254318c161162a17c1e10b6d50b63258664a8571d8c39754298046087aa13c853284721e438254198eb21a82097c12f28310f4e1e9821ca5db0cfc9765421819200a2a0fccd717e2188466d541d84d209741a143b3882e1cdc1d9541b85b60b5c5e6541986364ddaa0ac12701860452a09c1890ab9503e20082c8a813008c10b53f3858a42d29f4d0850051088612f8220a7ab192c412886b278a4f5434453e788b638ea9eac7592811180e29385608483180c12053d38ff61e2a9e7c0c502e603c29d5c0c502ea4dda975c52702914206975848a9b1f116c8454d7d9b1e11742358d7c9b1f420422f8d8ea73300f4153536fa16211a49a4c4671b314ce62338e52a5a3149c96851a5842a4692945c01125154cc6886808ca6430c7c0be9317884a0f92989c4850cf94bfe0d08148a5c313242774d1582ae057468a4fc59f8a3dba955c493091e361a7e2c28d1f894a863a58680a50b0a5ca0850b1a14611ac6c44d8d9b1a11ac85852758d5e4cba084c10d02124dda938c0c502ea011c18f80f6a4ab14c4942524f8f32493a929c4850cfd493e41293daa4874d7c043522b802a009c10b522588fa19fa909c6fd0651482e1ee816f070d47fe36486cf0bdd47ce0888342a3df1d2c0c291f89c9b127472651ed863e086270dc10f1c351d5e0b58756a3bb0a449e951db893e4bfa7dbc0472541241e8d389069eb312547ac438f9f6e0e3a436c51d10d9471e1a59330a38b48949d751c380f2484a115d119045500de01b9398a36b1b6c9d54e278712389a8a5c28b2295131e0329274885f10bc263517f806e45fa8d7c03b27cd466e30e93cea31b1b7c9ea4f7b895a3dea8c5c34d2671460e30e91fe836712cc0d98409013d45a61e4941a915b0f2c4565157808a11028a8c10b23ad173632b85cca29f11f433e40f981f208628a6c5270fd9) (ReplayFast.packedGroup 6 0x9747594f4f9e9e3aec0af8dcc9bbf122433f4dcd9b9a377c7275561890619fa912d22524a6163a485c3f11215557e4788225005133aeaaf8ceb16b9557eaaf8adf0c322b82aafc6210c4e2d62aabd55f2352555c5a9555f96e22d543bb8b6ca3531df43b98b6e9b9f46a46e7555d96a62d343138adc9a7334e468381571ad5537e3ef9042a1b7410c2cd903e81c30d7c07090daa9bb537ca6e555b8eee2dc2aaccb5316aa555e3b88b56a863019c2569430aaab1df45b4548d820617da333c5390cce1cf2712cde51c4a056c72d4eb383be086a6e2c4810ab937066e08dc51d66057ca464dc59b8237127adc15702c63d6aaa9d03308d235b2825cee91c4a057c8255551aaa20ec41ce8c1eaaa330dc1cc8ca4aa9f361483090b19b0a42c2aa6d46308a612b411c4cef8bb2191a5a5cd7d1696415c2319060980333bc30f862b1801552e486860e96c32d9c5b08ae2a353187c3158ae099df33bc3118c049b9f2b943118b629b83552c8d48dc102b6373a8d4c1532351552e0ae8eb2a1b70cac36680ce97fb2ff430d86290c4a300a5fed0db0c3e188c5fe50db97f218ac67450418b3a4102675cb630c3a2b92598cb25165a1ddc5984bfb97f6436c67555498a7e14f44ef4b4b9afa35e25a1c3f907012b5656a8b4b168615c45ab4b4b8ade15b45a54ad595962b242b58ad4a9ef04aca7b55478cde1d4aaa2c6590915550e34890b4aa8335a4995553f8e1244643768678aa630814a9848cd872a034c46654fb8e4a1d9a884c6a509853dde11a82ce83ef020425a910883e700bc037400383ee000c0f94d639ac63ddca7d8d489ac7358c812824b1b41358e126824f1ac551b627693ae996332041c58cb08b6b1b4c367853283cb009c0f286d30d9e16d4a364ce7886654fa5fdcce717f618646004ce78c4e1884673553f8946122aa9ed46720d1113e8428029089e044c28849318c521d220c3c187126120ce21892fb106554ee0d481af283954e632884b1251d54de0a78a1aaa6b01249718442a1df012449b407d80fa43bc9cd509ba1364f125edc4a50985197e37b8bda80f301e428b849f0cbd41fe162907e92630a844985533a99e05649dc553186ba229aa97c35d068554b61f89146aa5754ac1c983ad07562cbaa95d52b16160ec4638552b87360e6458e4c63875a0e6c63144a98952130aa94c5a5098553fe3bc8c04928b259c4a282d513054fc61c683a7073e31c28a0d3f1228253fc65d45eb807e17aaa93c183255d54960319446aa4700fca90c05d00e93f0e7e19501849653ee1298f9e9f8735b41268d409c4f389c7e153f18eb25402958c77929f5388e1418e229b0b526c9f8425f8d524ac2120c25f048135f66c28d7ca29b020c8a651c582e64712446c4a11119546e2e8951aa9cb0d94a7254db8dd6536aa24c1af2891505602c9414a5ab1bc49705275852a49d22bdc1110af5043e08792d48b1b12c42c64a1f82fa287a91fc039247d08ce9608232a7bf12749ef551f8e4a122aa69d4d30f4942ce293804909d227fc89f81bf216554762b69042893310b424c4fc3a2963f0aa55c5c92955546e0f095198c0e5362a8bc805001a24daa8acd69058d544e30092ad2a231a6c6b487dca6d7192c9b5447d88fa19e2a87c6d30d9613caa6ac28f0c965352a86d11912a64762a85c04908814bc625092f0aa131144a83d379152115ee2bd8a90a89f0a2ca275505a54e03baa81c799277d0f4e1e9821aa4a31a54204876885db0bb49285501a2825404a7fc77929fd54063b88cb8a9ff1dfc67c54fd8ee632baa7dc7710eee32c2a7ccc25186e1dd461c51ad866e107420091ac8faf1f5c04c54f780761d5a34bc697047a16c22f5d0a900ba16bc2f5529589ae4a52a7ad2e31f3153ce25886b90d390ace15980baa9e3132422954ef8a5a020c4bac43312e953b6987928ea827167ca094a4389d2290aa75c00d00ce446c22154e9834a4d92a69c799299d496692c94d28bd742a42f589348313167c290874b0312157a046c02d0119539e18981650f821fa2a72c6390e154636069918ca9c70d94377870ca9c30c443e88256a9b70d2c06c83149e9318e488c460389e203140978083112600f402d860301d6049c1a1941d03be087401486fb12c5180e27880c511264a7c30184ef09963d22608ca5b15320e545454b2196d62d9c3bb8b50871f30441c78b2116160e345864b21873e0e4c5904fa7a9b62c4a711c28d1f4d375e023831f043d37167118dc502aa375aa6fc5990b36427aa6ed0a10b3a42eaa6dc39307562c92a6cc6530b6d535e97190a8a9ab1cd490a54d388624c9a964c03d259201d2a68c03d04360d74a0e805b2841533e0ac8086a99b055c143808ca997134408780ce812f013c04b54c98de21c323ddc063095e115209cc7bb0271531e0c092aea98b125485c54c3852a099c2ec8218a9831d2ca2854bf8496444aa5ec651264d52ee1a589d0814b029415954b989e64eba4cdc597133552de14e83dca96b175c33c4c0d853a176460654b387460e4463654b188ea151aa57c2c1096a1944353869ca95b2cf41cb8b20a7f30a8404952aba5321d14340460580c612bc219808125561154842860527f152ae2ea9290a1db43b496f54a988da394aa4dc4692935529e23690bca7e34d246ba53e980c612bc219808125564fc49f44da59aee)))) (q (q (q (ReplayFast.packedGroup 6 0xa8a152c6a30d1e1a0c6b186c52ae60a92362c229103e1b14675862119da14f466946c587e22a0407e87f7066a217441c87c70bee066c362813309fa2d1253cc701096229e42bf92c917fa11446f18b4a94f312c42c582a5a55a475a047c40f060e1d641ff83c723e20c0c0e681d903a610a41a292510ed21dac2b282fd0382302c9a3868f0d0629c43ed82a9054a02cc04792230d724f242e68a7923c6009c4b185dd2b9d29e630b81e704520fc42b2857f2aca207c36b85dd14f22a0407e87910fc20c5418880d3164d2a0655a8aa70efa2aca53cca8d07e203f43fb833510ba20e43e385f703361b1409984fd1621207e114918310ba4f4407e81051512460c429887910aa1f8c30e81ed0dd20c441ca918b14c51f6e1f8881f0fb629e45728bcf150208bc64a4a798b720fc430c8a79149a2b5c07e822f165129e61ca81330c8a3cea40fcad914f22f645668bc88fb709fc55f8ffb05c61f6c56f881f15ca2fcc5408787026614f4afb4adf95622b7453e8bcd159b08bc8c94abf872a0e5c573918515bd2ac613f8ffb0efa0b8c3ec91eb0cd2411c33a867317fd29c65388abf16fe2dcc5bb8a67072a2e3c3be8619170246145bc4a7195622dec5388bb114ea2ee456880d30ce646141ca8bc30a7a2b344674a718dbe18845388acb175629bc1ca8673230a034c8238bb306261cd4566c7e90f8205a404282a894e329c456691850efa2b4a538c3950efa2e3c538918514ed2e3e36f80d322fa462a5bdcb93171a2e3c8c28b598efa2e52558c61d2306215442987e310f22ac47c18b9295631ba40f68311072a462c5684a7f8ed21a3c3b5856524a21ecc53f8bbb16f62e445678bb70c4e07b49c64a7f95622b845eb8a7f17f2034c46680fd22e12ac65478c4319d22ac462c8a9d16b1310e1f88c4318b62d8c55b8227192b233407e90fc988707b43138be1271a297a5f0c3f101fa4e34581822716534be48c54a8f9886320c58b8a8f153b089c8c947b3abf231ac54e8ca116522f8464a80fd0dbe034c08e877d0f66328c3f1871d230a0c540f68c9cabf3302c5cd43c786b60f1c21455f781a61b941d794e6abeb1a6c11e869eabe7179433d55f180660a3404452c787d2089c1a792c6abcf1cd42ce95e6abdf1944351869aabdb0adc7e94c2b872e2ba2613cc271855496e2ce925b246957aea5581f6a27f0a743405099a25244fc2239098a77f00d49df55e98a4a4d0c2b04d8f892a363aaf3c7072bb1579666d8cdd0efe32b2af1c1d500e957869af92a8abbf24d427084e72152017401f84870a4a16bc36a55dd8922166caec55dba232254c22255d9a6be4efaaebc03f215211042e585db09c222143a1855eabab054479855d3a4a6157a791c0b91e454206442908093db27b49295261a77e43d48814ce5a61e52d2671c5230a4a396421f84e708f6121444285ff0b6e006c22a4cb399c633943bf8cb2987f1a9c9964c3d8da21b24396926098772214270916f251d30a678481591d75309e61d8c290ee2309a61dc7790eea30ea615cc3f18561dfc61e55d1849a0b8aa55c523090e11eca555539a5f654e2ae7c35b06c60872ae6c29d1bad572ea1390d4ab931d043a38962a56b145c39a92b4a9b70cf419b827aa77716049dd411f81b204041ac8227066a1fdc3c8878d11021f8408f918b049e536a1b9c3f106e6066c3e387fe84ab089c16c8254ab8f105c14082deab8b1d74726868b08ea17d42b984fb28c5570e32886a52a7d570614592df10be219c3d187a1220600049df55bf899e15fc29955bd9c424aa47c055bb8e2e242aadcc4a5091514762f993ae82734e6c0c9851d017e04e43d255b789a211622d8c90d0b6156d6281845896df1294294848a96af133c9f14b5396ae2dbc3bd8b5296af1de43c18b56ab67094c9fe55b1893e0adc3ae868aab5f019c3058454ab5b1bdcad5c4cb09e5207615b885f10ce47f440e84731052223416f877b2789000e1248003068e0b8a92bc5550aa2156492b55a98ca21a9c94255a7851e48824a7c4e7129d5696220800d08a51fce03d87f2ab470d4c36e95a1a38e459c8ea559f86ca5322acec3ff0fb9566e37283a3062156663788976a1d3536c8b390e8ab2f14ac2c4559587ae45eaac9c10102415646036811892071bcc4814f838db61c12089c1131f05047e080811ea7531ba40f693a904ad563e2649304ab1b53ec8d3867cab17124c51155898022051a678c6170d061d748d38cf10c3e188c67b91251811561e24a84931b7d56162a984ee9043192c2508820ab07145c2cb9272ab0343d404b4a918aee2a425f5c5b925bd1d2630e874890fb21f491047ad97d61eb43ba877f0f02338aabfc22929c155f632d8ce6aaf70adc25087d698a71dc43b98c52aaf347f496f55778f464842a1bc61f1441496e92d84bca3bf1e7c8ef91fd09ae50dc33441118b0e102c088876b0da2144aabac805001a48c432c84410886132472c4cc987e603f43c848338bc220ca662d571199214fc66255738afe1f72ab8ccdd2adf1dc466f556d993204cc5d8556b96ce18ac57151df806a477c21e5569886a10c42af84f6aaab2d44aaa8b66aacf1cbc4b1451b8a36381a7d8ce091f620a0c7b455658e4e441a759c03d1d6535c65a58d7d1ae13326670853b1991558e243848100513d762938523019d146e28d8f5c9d67) (ReplayFast.packedGroup 6 0x237446c822f07e203f41a590fb238d14ee29d8ed910a3036c06a88a88f8f171c00a802501de1f1c49389112ad21df437889228f8f005401280ef0db223d444f88dd11b223a4117834b2ad21ecc37886fb10ba23f49a088f08db3157c00a802501de04cc75786d9118e14f479746d981a626944c995690efa1bc44d145c7916a280c48b899911da284c4be80fd045e0fc41a580d3068b43f446742a5844e2b8211fc6e903da5382047c1c100d60f3c1e683bb07120c1c1ff83c7011e0d141528c6f13722e745968ca9136e0d2c07e80d3119e1f843f4878d023201a42e386cf0e4e1c9430c8c49059e328434793350f8e56e411f86b5288e0a8405d4619860e1a5440b92cf0595171e928876918921a3c1678ca0854b0d1418383ff03a601ac1e783cd07760e241e381d90b8e186436b86c90de21bbc92887690ac603cc34186d9054a2c2c6388c6718ca14f43edc0d51e110a9603583cd07760e2415287db10a21f843f488530f1a435411791c7188921461a5831323aa034c59147db8c2e44d2152c34b1922311c8ea822f05491b66378856317162e5c5638b9f0c8b14f40698f088c330d9438645c786ca0ffc38686d70d921bc43b4868f18d62e6c649834b2b410d1603583bb060e0ffc0e983c7011e2a7c1e683cf03b2567c5508a55153214f4543856301e62a5406d8f08811f074c04742cf845e332208fc2271991023e03583bb060e0ffc1e3808f069a0d64543408f83b201ac1c483bb079a0f3c18383ff078e047c6338b25172e023c54c42a599921f8208fc3890c321f6c3be8b9f18e2023e07e86df237501ae18383ff078e09fc207842923e20c0c0e681d903a607041a28c0b011e1c4c38e82a5023e01ac2e382cf18ce2c945ee8a9901a6188407e86c4859f0b3c30cc77d165d0b3e16787da8b8f18645ba42cf81fa0b3c3be8c70859f034c362877d0c422f92035cc6f153e2f8c64c8b9d165a32a4069822901fa1b9429e83af119e3fec3f087e90f1e33243c687c111160b7c08c81690e7a1f640359502823f0a94047871d0e4a1c9c18383ff078e0c0c0e682fd03a607046058429068a07648f8811f059e205c349848b0abe282c36c94dc859f1c9c0a4871d0e4a1c4c2b28763059e517405995b9004a005447e80ef1b810b3e0a486b50d6e197433986170abe0b3c5728ad116ba2c6c531822903da16a437487b310a2171a167c645059e2ec4ab68aad10ff03f41b94645873a0e5464442cfa07e21fc2ce813317722e4c53a8bc30dd223349bd873c823f0c1c1ff8303078e0bf42148339011e1b3c39387250f8e1b440e681d303820cec0ec91f1023e205c16784bf0d6a1adc339864490ff40fc2ce8f38903f08a41178ad68f6703f49e842cf8b16122c219850e823f1c7439287270d921b4434a86930ec6122c3f6855f004a005428980ef2ad20b3c36c94dd1332245c45a897d13e6277c1f8811e8db31a9405982a8859f252c3be893c854b0c1c1ff8303078e0bf42148339011e1b3c39387250f8e1c740e681d30382302c1a281d923e20a943d982cf0d2621fc24542cf860e0ffc1e391f1060607340ec81d3038210a41a282fd18160ce404786cf0e4e1c943e387b3054a1c7440b856511561adc30b881f0916161425982cf123a1b6445d8b63156e3334069934a923b2e445478bd6917722ec554877d157122ee36c88bb0efa2e3c5b248bb975a2fbc6278a9d169d22aeadc887f97fa207e47a8a2d146222ec4cf839d171d1f1e347933512ea1852152c30707fe0f1c18181cd03a607046058429068a0ce40ec91f1054a1ecc347862d22350a96339808f0e3a1c94393830707fe0f1c18181cd05fa074c0e08c0b08520d1419c81d923e20a9440b86b10d6a185c31680a9016656e416782ad145a24744a188bb133e079c5f042a582921a3c8f1855f11ea28b4518839d103d023e18383ff078e0c0c0e681d30382302c214834503b247c4207876b24a21da42b293470d1e023c3d98a7f0b7219cc8c291f9054a1f1c66c8c8316c62adc5dd8cf30a7a1b64372813301a6539a3e3c7c7103e0e741cb8b16903f411c39a877d1e722eb40998b4e8f8f2d945de8c5d153a2ae236cc395072e2d92152cbef17ae300c55f8ab0811f0c1c1ff83c70606073417e81d30382302c92887690ed610a41a281d923e2023c15291850db22dd453d8be317a22f2c30f822f0f8d1b6611486190db22a7c624806d01fa0fcc4e846d98452188440f8a8718e201b407e86d91073463c382481f8f8e2a643edc77d15411f1e07e918b0d8a21e40698cc915f51b168c5887f023918665c58b9d158e29b45cf8621075e2e3a152c6830c320a945c58b9d17322b1c536918303da21543f1918c854b0a9411486830d8a327c54f8c49230603f43ed46c58d061b1463491830db6509a362c6830d8a1f1a3edc3f30fdd1f1e114868315362a0c455918307e6478c42e857f0fee041454b46c58452462c43c88531992460c623461996ea29ec5f18bdf17a22f2c36f8619045e3324a1142a58c42187464f408f860e0ffc1e38303039a0bf40e981c1181649443b4868d0d1e1a0c3b593470aca10a41a2833b03b247c43ac840f14e21f6c04786a30cea19cc8fc82a512c6478c2bf95650d8a50bc3e38d62854b1dac3b4867523f219cc35186a50d0629c434785650e0229e415287c7815a)) (q (ReplayFast.packedGroup 6 0x1ee475f42f199f637242328dd084831ebc0aa8ddb19fa11946f2411b82361ebc6838e3d08ca396a08dcf151a4a119477a400980120bc42394009860e01ac1ff83c707120eec1e683cf011e070429d86190012046c21181d304821a4c05d84bf107251743aa86eb1212249432288a09073547c9994755803e003c077469387fe017c34993f48c330a8405986190d691bae00481c100d60f341dd8149011e04cc7a742418012046c18383ff078e01ac1c483bb079a0f3c04781c10a7605240ec81d3016e02b412093d90d1e157c8f1801f001e03bc89a875502660d5429e8599145e262411786ea8eab24843be89248dd704cc1aa853d147e464c46243559d7a1ebc6f04241815a01ac05b800902360c1c04781c103b2074c1ff83c707120f3c211835504811b8e3e0858582ca1ebc0b34241879a0eec0a48423079e0ffc1e382410d464a942af8769112603cc282cdcd0f5e30a2120c05b0d6a1a4c99d85850a0a0d0c12082a68a0b1414368876329ba142ca289415033114163b585050da90d5630b80690d9a1b5c364876b0ed21594341868f0d261a8c99d858b2732143c07d83550dc61bac18b835910710c5e535831715251bae644831717251b8e460937086ab0d541a586e286ab0d5437583ef00c208bc1a683490eaa04cc090819b0d8252343e2475594ea230453346eb94d20c5c542468d8e2e0dca1aacab914e60c5e38b812182660dca030c3ef045e1e4418b4009860e0ffc1e3806b07120eec1e683cf011e070429d842303a6103c09080610d921dac1aa8009113a478a004c6950d26017c36b86190d1a1a3c1a5875501761a94adc800911921bac47947558d2a1a3c03491e300122324479871b81fa027e167875480bf017c04f435591b6478a091c35906aa2c6c4608ad880c30c1c1ff83c700d60e241dd83cd079e023c0e0853b0242186434a868f03b2048c03091e2823f0fc4382811f10f1199e5328a511496298ca9683ef045e0d349e9406183820c1c1ff81d300d60f3c1e68389078e103c44e88db0012232447982a706961c6c0f382cf00c1186603f91e28b0b173415341238d46478c20888fa8243046c18383ff078e01ac1c483bb079a0f3c04781c10a76074c40b87690aca1b4436487130e4a048444e8a6514a6292cadc86e50d6a1adc32e82a123de122c2c284b314b202ec95284ef0246295a090c3ff0ed21c9438986c90da2205c2b2811b060e0f1c035838907760f341e7808f038214ec0908ac5163a236cadc86b50d6e197433982a123de2c5424586e10b0a12cc58880bb254a048c2778b0e8247199c0914121860e0ffc1e3806b079a0e241dd83cf011e070429d88170ed21b4436487250c3204842b2838915f22354adc86b50d6e0a848f7848b0b0a12cc58080bb26964a9406880d909ee2bfa30cc30707fe0f1c035838907760f341e7808f038214ec17886188f7f07b4036957e8e371ba437286df16be53945b6412187fe1da43928713102e0c1c1e3806b07120eec1e683cf011e070429d81d903a6048400f800f119203bc18287b1238e0664473412186960e24adc86b50542122c2c284b3017601a438d8121268a0404564471b8f620c161f7811f8ff20dc208dc30707fe0f1c035838907760f341e7808f038214ec0ec81d30236296c5658b551626047c06880d9060a2d02375c2cf062f1f8490c8310860b23ac99981998abe17ca08fc5c70fc21fe4a96411b80d6108c0ec81c1060e0ffc0e983cf079a0e241e3811f01a203cc0cc8a6f171a2ecc1a585c70fd21e341828ba50992047407d83430a1a143c2c2806708aa439408d806d16ed066618383ff03a60f1c03583cd023e03cc26b80d103b2023c1e7838907e204cc18b8aaf1902284450680fd0dd61efc3e287fd02ca06640cd890b093e145c38d84768dd70d2c3f28313119a1b7c66a8f4919c10c5e0478133060e0ffc0e983c700d60f3408f80f301a207641c495bb0ffa1f9443f8a8b0dca233c18b834d0dd62ab243fc7e5011e1c5c1f8830707fe0f1c03580d10712108c0ec80fd06e6159489d9335102e1b2434a85c718f6310411793850e1a31fa2e3c34b119d047e2e3808f023e04cc18383ff078e01ac1c483bb079a0f3c0e0853b03b2074c557871711660ffc8f19333102e1c942b2848b06e616140828aa48dd71bc4a728929154e07b453e45c7811e047c099806b07760f340e081491d5e0c1c1ff83c700d60e241e683cf011e07640e083bb023e03f4099853b01a632044cb871706e615948f18816823f047c18383ff078e01ac1c483bb079a0f3c04781c10a7607645d1855f122a17cc9994473860e0ffc1e3806b07120eec1e683cf011e070429d8472823f09fc18383ff078e01ac1c483bb079a0f3c04781c10a7605240ec81d30eb2103c26b8563023e24545378b8d176603541a588cf0fc21fe48a48b8708e749443928618823f04cc08f8a8b155e036c29f8ebc823f035475e8eb10a7e32043c4834b0dd6226418984730fc20b8c08f82de8a7705240ec83ff03a6103c012801501de157c2e387690d9255a429d88b5122e23b450989df01aa04ccaa48ebc8a7714ec3e346d9826621fa29dc55f002a009407781490a761b6448847c7913e232c46e890111d20d2c8e380d922ce233a2e3c55f002a009407781490d061a3c34a85c70f8e14ec47a889f1196) (ReplayFast.packedGroup 6 0x130c25184a70a2241c422f90928a23144477790791d2a415c9ae87970f4602e444b90068a23289c1b944fda1563c0c513906089ab0f3c25fc2cd008e00f402185e50bb216e4239846920d111ce6d08d091af2289c693444da6c245fa1f7cd8d20bd0f3e2ec866d0ce254fc2f2803d041a176433883ce87db005400785d10bb219b4496848b26860dc629493e2862f0c5c22943458a564f8a166c03d041a17942ec867106e20b341a283cf98020f3c1eacd852162416a1e7c4c30946129c9f74345807a17442f285d90cda1bd41e783d5002a003c1a243d58946553a1e7c03d0bca1764a9e43739a4e117c77c43718bb219b4338953f0ce217642e8820d002a003c336896f06e20dcc2a9854d0e7e300400885d10bb20f3c26a93e2879f11349a6851086e724b488c8c0086e3169401e85e50bb2553a1a2c88509150c9e61a8c390eee30b2166c5d90cda19c4a9f41b383661c7410685d10bb219b433b86f50ce20d149f141b38e3a174433686f503661d9419341b38cda0054007871d007a0834021800d0cee19c416683ff081206cc9f1830916de02ea1a2d1a7007a010c1a283710e3a0034193913b0816102483f830901750dc600a800f094e122c3ee833d0c2235a21a2c00f001a12b4199c453099e4ab2193d32b002a003c3b4956526490c5e3908b56862b54e422143118472446c10e4225844a18945194305851655ec15b800122210a968f5883d0b3a1cd4a2a922684e7262c3bf898680b3020c02c942084630d648d181dc845b0d2c37481ed0c520c549d487e906661e34ac841dd8dba1c120cdc0fd07d61e42035c6e503d20c443e8806a82d31c8c8e589ff22f505961a580d30dca0ebc8dc41378aae465a091c09d058d047e08090e8823b0f54a984103840a0c9a06bc36305ea10a204fc4c10d69023e2d9868080d70b5446f40618dde5392005c5210abd002618383ff078e01ac1c483cd03a60704004959d0afe159400580d100c2023c5648a4b26962b12047c06b079a0024ace857f07fe1c9c3b4868f00c20c1c0e983c7001603cc06892510aca108c04783cf07120fc404f8a6514a6294452f8a59023e08bc0828344813f027c38b80d715f2040c1ac94c91635040e07e830522d9035e38b85c70fc20c149a58b00813f2c749a58b4880c30c1c1ff81d3078e01ac1e6800b01e60344004959d0aca0f3c2bf842303b20704047838900c2027c1f8813301fa04840cd86c30e2e1f143da883509fa04741a58c78813f56742b2857f07fe0f1c04f8b9526962ea204fc3ff2b3a1c9c3b4868f24a215941e3809f01ae2d64a648b92813f1c5cace85650afe0d2c04f85c707de1f840818bad174a08bc08087908207171c3c7888b0fd21f0437283ff0e4e1da4ace85650afe4d2c29e877d02d21cf45d380850cba1bc415395650b9a1042030c30707fe074c1e3806b079a002c07980d100121c9c928959d0aca15fc0e0808f079e0e24081806114d229dc1f78123119e07743f04123869a0d2453a91e514cd046e1f681650f821ffa030c08f02660024ace852d1e59002e03580092b3a0f341e791f90a5a018403480ad0a0a002a081ca8914d6041418b40d7971a320409980fd0d19027e9a58b8480170ffc00487270ed21a3c928959d0aca15fc0e0808f060e074c03583cf079a0e241e3809f15f229445618b0911ae234c5818b01069603f41f8871706e64d2c9a2813701ae1ec43e188310f220674280822d0462002c856409f87fe002439387690d1e0704047830703a601ac1e783cd07120f1c04f8acf162e2d9452f834b0e2e0c1408d409f811e0fbc03583cd001256742bf83ff03820c1c0e983cf07120f1c1178103013e299452c8105023e18643c5411f860e0ffc0e9806b079a0f1c529834d023e14ea04fc09f02461c6a08dc7b12689027e07e834b013d040e5648a4b158a0404a5d406180c20ffc0358423001211ecace857f0e4e1da434784730d0607049288693079a0f3c8fc852d090a023c18381d307120f1c05d82a1053653cc08d84bf0205047e1a6834914c618fc52641038c8a0fc40818af914a22c24581834b01fa54b43fe87f1044609cc40f41038c8a185c08f8a6514a6297c52c952d045e04143fe8667020618e486a8a5c823f185c08f8b1702460dc208fc34b01fa0fc430b837116ca1c5c372811f2a5a2d8c3fe863f054a1fc21b8c0fd07e208bc3d9878b10ba1fec2fb86c106e119165648a4b159e2b145618ad302020d2c11783ef27a6451a25fc4bf1daa05547ef44bf897e19142318d588c8b05542318d18897f3b4c0aa8fd888e74b0422c411b9e563ca42318d2c80c30ffc00487270ed21a3c0e0806b08464944ace8565079a0f3c8fc852d0afe11ec047830703a60e241e3827f081e02cc05b86a90d4a114408d8505097e11cc322806114be112452c4645962e11245884473960611245804061869603f42398061069603f41f884490f162d9430cc7fb2a5912fe1f884bf14a6294452c8473020a09041a6853ba26a298a25fc3f101fa12fc57c8b1108e609041ac9135163512fe1a580fd07e212fc5818b010482088c13d881e897f0d2c07e83f108e60904030cb49168e1b940304473844608bc113827b15c1046e08d8ac914962b3c5628ac3020208bc1a583ef05e31124120c335106e140208dc11b04820bc40ac8d371d62))) (q (q (ReplayFast.packedGroup 6 0x14fc4c989e51276278c1a388cf0b5207b442387e68c3310cc4f4853f0c323bd2443c14f12b226243c08015003a1b9403a81d50f8b23544a889df0c721cf621d8a008dcb23542d9863f06e7287421d89e8815f1b9406d814f12b20ea446a801508661cf478a8ee91ba20dcc39a93f9015e420a39ec45d08d6119c6e48d1f015e3bc2372c0db029e25644c488d508661b9439e8ef508ba3c5239ec14f11aa10ccaa4853f02b227c44a48eb708ba3afa372c0db029e25644c484330dca552429f815913d227c43198949123a279475b844913b91b960a789591e11186622f8d2481b7036c953877f081e170430c89eb01aa20e40ea883e8c3310c421a86ff09ed17060a78481086210d430c40db8752053c3bf840f11aa120421b8431086a10cc06d85350abe15844ac86c3112a268c1a386e501a620e48a889f909ea1b2437d9251144209cc1f4836b0dd64734374822f11de1e443fb87e1110e21743e285c50b821cf486a87170d064b9c4dc48ef820a21460df892286d70fa41a381ed05b223ba06dc3a9029e1e040138015086624b44cb8989131621441b580db129224744bb9121122a1bbc46094730c6614fc0aa89dd13c6264c49d89e503da112478f40db9332036c4ef491590a22354219897722421b5c37788c10c2e18cc4cf80db122a421a4cfc43313c6264c49d89e5068e51ac0f6822900d253824cbc77f0862268c06d899589e227aa428c8511326034c458498b93d2036c4d04989886213c2496c43109e224b24c3c8a113b6275c3b989c492f325e43d78e1d02a637624bccee31d6a055c6e3497581ee56640774959890210c421a85610de213d24a8ca390f02281a490c6f70fa1215e4908856864710dc21a83830646454a4a4c481004a052c4668146912b22543bf87791491186630c856092871bdc218843509dd24c64d89162925b27c406d89a6924b10dc21886ef0c7217a238dc027002a1c6c10f49219242285c3bc8a0a92431e0c3bd8a4487a7009c00a86390c7e0f4a48ec4350866142a48ac435086626644d3899f0892142c4ca490988121a5417641e9886e10c40f481eb134a289437e85f091f71bc427748f5886e10c437785f08c7b10dc21885e90be218f491548f3890210c400a8435004a24042b0877f11fa566495386f111911b1606c86c491d71ddc51a48e789021bc4ab448df83b2157a46ec015004a03bc07b81d72b321b0246dc027002a0d94a3948d987f651c2177c2ef0d3d1da69a9876891af074c03a48bb802a22ea46ac4311f95234e07e90e8919b15f48b1460d886e10cc30648cb9296289449889a4919303bc27a48c5918a232450b8771142523263bb877d149123165208a450ee6282a36cc91711da26bc36c88b49177073404948b38dee13da455c43708661a4486e48a9a16e07a40f5899c91432284524877b142522863c08775142d227e95389a4907f20fc5208783142522761ac8f8291331bdcac24895948a1dd4520488b907e1dfc3ba9395148921fe73b95ed1f5120fe3bf8781141520e6461877f115d1836347860c903f0ce489b4811886e10cc50c91c91281142e2bc850a8fe3076436047d18e3a258a3e2c3472b35186e30d94368f6b186c4f1478f91460c0a139c27312f11bae375894a8f1710dc2188027002a4d5c37785ee8e3716cc10b46e98dd228c2375c9390efe2522374ca2d0efe272a36eca3d146a1de44e746c3947228d43bf89ce8d83281c51c877d14691a4e51e877514711a363b193e28cdb1fbc2fb4667a5b626fa1c6c667071a0e444b8466792b20e6c4eb46458c8a25641c989908c8b0e341c589508c5318a44aa83ad137518a61c9839712e1186637f84f48c23484414590f52441173647289ab073a275a259c4b3010214acaa2420f824e131a0ffc1ff041e00a22bfc0fd0231152602e84528a7737746e581551c891446a56850f87160e8c59744fd82ba4e5a26ac0830a4e4ab21e7c3cf257d12a62ad80ed0abd11ce079944b01dd1136023831f053a05f444a43ef8bb2394a1f6c5b326ad0f3e06693e2862f1434a77850e859b166478041b38b363c4a015c671041a11cc01585d90cda0fb4288402b88e6011c01e802b0a7606cc235845d062e347a0d9c473008e00f42f28d1d08ca0c5c775402b805611cc0d9803d0ba217643368671059a11ac22e83171b061bd427e860d19e2361a166c02b08e606cc01e85d10bca176433686f50ce20c5c27e860d059a11946bb8cf11af50b3682a86f509fa18346789058805712a423983cf0b2a0b34023803d008600ac2f285d90e6216e41f7854909aa11ac2268d8a8a93340c2358e2c8a770f3c16685a689ab417477684d520bd1446a9f8c0089fb129c25fd5f522ca1a6a254c3cf059a12e42d34473897e0f3c0238043002a003c2f285d90cda1cc42dc8473095213f47248b6f094a4d0c9f144fd8b2a168c781906102be13642a4917e89530b342ec90bc88e70f3c1668047008600ac2f285d90e6216e423990bc862f003c006866d19ce128c18b44738b2a11cc25490751dde135628b815f24e512a65138f0c88e7396c6e88e351cbe145c26c883f22fd0f3e1668047007a010c2f285d90ce216e41e784d508e511360af84d90a2e1132239c47309fa396c6e88e351c9245fc25484c3102236f425184a70f4638fc73180b9112e386227ec4fd0952) (ReplayFast.packedGroup 6 0x9445c80f501b244d431f8075128201b469140db8ee6027c1b2834701b653244ef40db813e4a9c0eb811b06ca264c4588027002a00744609473127601d40f69154813f1d6403588d5130e046c4e789bf05da4b6a035c8d5081e01ac3ac8775130e2254349811b05da27bc21d8a2480d701ac52480db107e103c5208353013e28945208435086618948da88791102214c4188111272a249c97489bb037e142c4fd41bf820a4f4421b843304461854374822f089209cc28085650789044636186830d2a1a3c13986e9045e435204fc06b01b629041a9883f081e1b0c52488d508660444375862b037e077437481e904e6027c16c81eb0d0608fc12c8069098235f20f5c435086607ac22489fb0af244ac28941eb88663f6a0f4c40f01b601ac52486c303ba1ba441f8a4106a6044437581bf08121a543b693950aca15e449389fb07d611240828240813f103c06d806b14921b0c0ee86e9107e29041a981110dd606fc31588d504e60b640f4897103d6096411f8683013d08fe3e988810f96214c2fb86bd0e0907ae219846908be130417f900883d30b643158353086607ac12c825508d2117c0f381e90d5e1ab480441eb8c560d4c3e587d30ff222043828437086a1aec36b90eb22a626ea04fc67305fe027a0eec62d0c1906fe3618229044e1ba4455827282231b0c21b8433239a1ba4088822f121209ca088ca410d8610dc21991cd0dd218ec088861f08664e940f5411194821b0c21b8433239a1ba430f863b118e06fc4f781dd110204440f5d38b13f5044621985790222458c49387b3137506fe31d8437086210d437d913d22a617bc33989bb03ce082c1c6884f1349036e03580db05da28e206dc06b01b628e208dc431002a10d401295990de253240df83611191036e0358a4901da28c451288d5086e10d408d863f129610ec4f786f122a6036c4dd411b80d645cc51288d5004e005421d89ef0de224a410e88ca81db18cc30640dbab32231c1a8806d113e1874114838b047d02be37880ed22e501ae21b84330f0202bc08d806b01b623b4450895121be49441768a030d921ca45008929135e24f40f58391069e08a430e87c52b3222d4036823f133203b61b080ed06560f4c19640db80d602bc08d88d50836036c19188ab06d62474204869524a24e543b686c90aca25dc494819d07d60cd449d89e511620bc44ee43358876250450c88b913ea0bc61a7822902020bc2191c0db06e6235206dc437086a10cc2d986ef0c5e25dc176869313d2251c45f8a2b123a454c1a7822913ee26d4262810107ce0cd441b844909fd01ae057811b11aa01ac191841b0752036c34982ed06d5036e46a848308f210cc48e939501b61b244bb83e90c5e0bb434e43e986e61a3c27c843b1302250450c88b913ea0b6431183e889f325ec49d89e511621ed44ee82d907d301b408092c6875323542d9836b01b61b24372912486d728a421d89f086471e0421988a112a225f408889f311822544450893d03d60d3c11382d90c2e18cc31c8a0314021f142249599279622d442e87d3120901ae057811b0f0201ac450895112fa245c460893d064607ae0f58a0105db0bb41d4432385b2185c3e29599116a03f403692c683d716e449e8027002a45cc306821d13321d24501406b815e046c1b588c1015e046c20d836b064609fc1d483a711aa0fa430b863303d626044a0834f00d64a9c4ce41eb8dc2198421d81ea883710c421a86f1037e23cc27741eb92f624ec4f282d7069e089c0f585a90f990fa6057811b11aa005400e8433224201d4a3343a98b6618e43c5436b823610dc21a88f90d26261448f81bf07d227a41a38a1d0b661bbc4a3897722a60d3c11382d9117e26d41c8819b100d0d1e21d88d4864702bc08d88d50862009c00a8435003a00940e788f311a20bb4aaf843b11f623a2176c673124906fe21884350aaa23ea0cec91b0876244208dc77f11fa073c41f40eb81d61a3c34a86e9045e09ca075c2230d8610dc21986150dd208bc11482730dd6102417640af8efe103c00a8025029e0ea405780d10b821b0c41f8895129203ac077929f01e20c8c4dc83e70236248c205857d266a0daa08dc431086a04cc08d853509dd03ae0a785c1107e22544a4840f0d8603441d4877f086606fc491861907d603ac8a889a309f227e41a388cf137204143f087e30e52458c3c887c3101249442b2819d08360ac4139461981a20ea40a78015004a03dc4f583230a7e26e41f38133023517060a78015004a1704acc92a701ed17060a78015004a54121b5c6e906d620fc44a840f0d8603441d4877f086e10d429a84eb22a626e41f384f901d6230c1a8811b0266248c445857b0d2a27e41398101045e458227cc0d10752053c00a8025134603bc1a388cf0fc21fe4add885086d7225441f840f0d861dfc218843509de224c37f84f924a2268c4fc8273068e233c1f4822f0fc21e44082892301b7102c87340af81b602bc30c877f13120dac2e089a286d720fc44a840f0d860ea43bf8437086210d42198347119e1f84399883922a227e427a86c90df64944510827307d20dac37591cd0dd223bc11787908e671dfc41f8895086210d427a84f913f204040b24619829e1dfc240856113d614fc76c40af81b602bc30b92a7029e25644c483a911aa221c30c86330c7e18e476c87350e66)) (q (ReplayFast.packedGroup 6 0x1ddc0ee40d9820e036409b410781b2076403540d9820e0364490837283bb076406d41078792041a0cec3a31f7904de06c86c0820f01ac3f880d9890611e408383ff060e074c05780d903ba0f2451888c71482187c09b89a506b6075c17a842913761c4c0ec81c1039a0e249258a13124e240407e8133121604843ff85990dc504de0e980af0792231c21b84350dbe462c43d87e3026e454c37d89ef18160e2412341378616002405789710c521e3c8c0894a81b3041c05781d30012120c06c867f12e2231c5208a25026e10ec43d89ef0fc606744d281ef231a0734480419d801202bc4b8830707fe120400a835b22d21bfc214809303b2146c18f956881b3041c0e980090fa2248436b86f9078e34cc15583f1033a10ec1dd83b912ca462c1ac80d9072645f20cec99313c625740f78393109d041e1e684c100d64cdc3e88921079243dc36b86f9033a0f1c155866706a60fac083839f1326278c4bd83a112ba0bfc33a86b50d061a3c4f2822f2b950e8616b88e320c50e7e083843b0772568c0ea83ba820f1be41f4843b13260e7c1d0810712b90fa61dc839f07422594083c10707d10fc64d6843b13650fa6474843b11e10f9e03a9350879b0f341e4806a879b0f344e4843b137e248403543d38866346a155c6170c560aaa1e6c3cd07a60f2441f43d3940210ec4ef8921107d0f3641f87830fa21bdc37a83c68557183415543c98dea1f421e3c9eb087628821ddc43b11710ee637a86f913390ea637c86d487370e7c4aa438d8dda1d421c1c437086219c42f8434f87b2465a1a3c8eb140d0cd6218843511310c8e7e28e0e85eb10dc21a94a085e33eb415b8e7885cb0cec1a0827a8557186c4088625145901ae03580af13ad027e057809f149109ce2b689fc84b312148fd42558dde18f2107c0c3041d09461d0850e848f0d2c8ea424180ba553211fc3a718c508b62909412826f189444e410787b204da070c10701c1088e253910883d701049e741e98dda10420e4c4cf277506fe25695ae815f1cc405741bd80fe146a0dbc251048d04462569114820b00c42b340ed8676517a075c8a9128224cc0f7892e81b71cf44ef40af80d6120406d80eb020a27144e781bd015e157c9538110815f01ac07580db139e0bb44e488d501da02bc0db40ed80d6036c0758105138a273c0de899101da04420dec2ed13922354acc81b7887626fa088c991139e005401288af022226fc07a853901b23c22088c2ed139210c421a86f109ee24a4068893900da08b2076c06b01d6036c08289cf05da2724370809f13b603b44e584810ab606140b895990de20e0c457892913560d2c49c8623072e1efa082c1cf01d601ac06d811b137e120447285610a7e075447289bf002a009445780f10fb503ae0ec80db013e120421a8479086603ac19f83ff07fa0fe4088841d142e26f4495858f0de6144c4d389fd072e5472075c0eb01b60d942148015004a04140db83cd078e25d41e680db11ce0bb404f88d500120daa0dbc1cd013e036c07582ed2ac206dc95383e2836f22ec01281d70e36146c4b98931037d041607580db036e22ec4b484830cfa041428d41b781d6036c1b28429079a0f1c46e88e70902157c1dd809f147a0e2403581c103a61c34364913b0aca06dc4d787170db106de012848102961f1c4d089b513d2465448f40eb8162027c1838a3d083e036c1b28769060e036c2418479086603ac172869d0c5e19e406d80eb05ea109446d82aa81d703ac06d8105a54e1c6a075c483060e19f421280db06ca027c2408025284a041460580eb039206dc0a694c90902005401281bc81d7109404f8483060e19f406d9425020a302c240855f11ba03aa0dec0f50ab60632082c973134e0eb444d40eb890200940a580eb1136370446840eb81d623441ce895481d70ec41cd88e081b706f43be809f00d607a436189db138a036c394916325d2233492885790b461a3c487827313821ba41f98105045e03ac0f581d5115d07ae1ac89d081d710c4219939081b706f43be806b03d227140e1806b03d206f43be89c5039e0094240814d00d6243c4d58717086223942e6890b02661ff43ff87e50f82161429a853f137e03ac45780db132213c41a680d1119d03ae1f8809f00d6276c36180eb270907a60de877d090200940f4814f03b2231436083ff001207040e98961122e051c45a83b1037e26bc38b83f12b761b643fe8565270a205c99a8695140608bc4be41e983b2073447641d787f20d6c1dc8428837b027c03589d3148a0ffc0de835b03ae0f1c214896d11760f2447e802509020ee40a589b903b20704505855f124614f47d88133063e0d520ebc06b13a60c1c3f841bd934601ac4e981bd075e07a20dec06b13a6268c0de81d71186171c06981e9839a23f20ebc06b03a6274a0dfc3ff233106f603589d3013e29141ff8481004a1f843fc81bf118606f40e48923028e23f4add9199137106fe08b87e90f1a01ac4e989a303b212042188015004a07040e689230abe03bc8e38994813f01ac3ac809f118a06fc3b881d913a506fe04f8759118a01ac0ec89d68223120c24083f92acd036e2188435101d027e06d81110236027c46a94e306e5044651c8773140d036e17680db144a027c1b288d5087653244f740db85da027c3b980db14024a9c0eb82ed133a046c4f18015003a) (ReplayFast.packedGroup 6 0x15b629392ef0aa600442224555a1e61eda289c0b51a8d118e2cb85170aa9116e1468fbc8007000c23193d48897166c86341ffa182165c863400388b616a40ff8e1703fe000c81081ff0896118c6b0444b889607fc7ba80330a260a3c7da92a5203d144e044879f203a47f495290a917d6407a225d00303ff07fc7e5442d90fe02620ffc56d1ece07fc7f6828325521e7c8fe8513254a42a42dc92df1fdd07fe0018ff080af1ceca5891c28007000c23180a31aad000e73d8fed0b8e112c2b68fcb254a3fbc85480031f5e123c14590a90b9616e401f84411ece4aa4019879f0f2e57648fe87a30b2a198c24d8649031e3fac29084b103fe162c3b180bc80073ebc2dc80570d06123c1458f67255200cc3cf87972bb248243e487a30132126c15882b5000610b2306d311296a1d2c15145c78b8e3fa22fec59b1b1d171e2e3901d0b8e15b42259003254a407c2478f75264617de3cc8825144517c60b192408b8f15b42e385e91f3d171e2b6844b1f964a942e38fee8bd30a0c01985cd8b3a363a2e3c48f05160a920ffc0570f46206c04c81ff09350a962ce84bd104a496c15282738b7209ca2b6c5a91c0d15a62948e59215115562eb94b5252a10fa225c4b90b52025405d442d9036015c21685690ada06543f985550895170629392668b5302b4289458d8ace070cac445858a2e165c92e93da8adf02b46a6456ba2de0f322b3c18127f11556326866c8a8b5404799453da87a4bf229cd17b01e5144e2318d5686e312c41b8450f8a560f32285c2d5189512ce14e91ec82eb0314a1f8c0b22a649c426581748907116c7e543718a5619641e6434f89060dc219ac6510d460cd40fb834f1ffa12ca27fd3af28da481227cc011260513de2588409098513162fe94d8898712c488383cc83d707ac934835f114d12d635b868089671d2c33c448b8d4e0a5c3a0932c83ff063c157858c802b00540ff4059802a0162241c0150965120600a928688f30054af4446f802a420222ec01512dd044e00a811283ef00540fb444f802a113a224c015257510de00a94d0886b0054a5e4433802a4692218c0152521106e00a93c0881300549a143f3802a4c9a1f8c01522090fae00a910087d300547db43e7802a478a1ecc01510e50f4e00a90e0879b00542454207802a081a014c01500510f262c180da878f0a74997434f802a1a8c0fb94ab069d0eee27385db275d0ee62cd95c7226212f21d0c28500390e7e39683848737145c2cb85448707134c9f14373aa8257ba19ac6af295e17f419a436b87fe4caa1b0c52309c21afa1a7c2a326390d1e0b18d34866b005432884b5010257ac94143138d9a14ca185c16b123108de11b863122c90c1e91490a885ff064c24f815925790bd602484f285db2e845be82d917110b46041853125e50aae26784d1255a552a05ec6fb01790a6e9f0846f26d109ce26b939c84ab149c06292ef13fe070c2af4177a48e1d2c0bb4247923248342988b4283df0d7410592128337207c76f411b8ab23042083c637224903ae270855c81b700543ee951f0ed502be1a8819b22d902ae2dc854709ae10fa04fcda9049a352a035c4a308a653ac2284027aa02409c129824f1ef10076325881d0cc5005646a801d00d602bc00a801d004e567c52040278e06027a012c2350d39005600e8481002a00940ec81d3039a156c07880af13de231c4808a1301aa511200ec09f114a1bb43e8801d03de10dc21a87431286009c26082ed01b5009e01292a723d2005421b801d086a1d0c4a180f5055602ac240837311ea095414d83d90296141447c401d8dda02ac0f784790ea61c2400e86392a51007621986ed0e1a0da495391e901561d4c08d81ef004e005400e821d04e6091c03a80eb020d09ce2188015086a009407784f51b8a13041b9411b817207ba055c1ef090611e421982f50982027c37682ab02361f44ae4830706720cdc1b0836506d20dcc31786770d360bfc1398ffb061202ac1684307a1fe027a17fc9cf128e0b6c4b442f5813e07bc013801508f210cc15584c3265219d433891b303d245ccae4935701d609cc7bf845d1f3d0aae39182aa85e70c4c179890a85571bb44b142738c8a26ac1cd898c848f0f649d6422f905a1e220f7c43326a2027c00a801d03de01d41b490fe83df47a404f40db81b6199c3bd836a826f40fc233822e820f351c22f8f8e81b30a1c71d409f81b2027c36e81d904e5027e08380d9013e1bd421b84310ce20e0c2f4863b048e04dc3a981ef10ae0aac9fd92cd002a0074af182b285570d3c1eb922a826f091c08380d9013e1bd421b84310ce217a431d8137002a007421981d507cd091e08380d9013e1bd421b84310ce217a431d83830982215c09b81ef8ea64f241e5922a83bb00d494e410783ba041c06c8479055607bc2618553013d07be15581dd098204de06c8857013e120423c82470b1207040f781368557041c06c8943013d077621981dd26a1091e1238273868e28f2123c481086e10d423c8433060e1d0c0e0858f0a260cec19f842883bb0364123885703a6041c0ee86f7086a10c427a81dd07a6005400e807504da22b401281cd01dd091e083833503b908be81f845b207507be0f78a1704e624aa0f7c1ef122e15ac48941ef8ade15c44f941dd81b2027a09bc43328d202dc6cb410781b20dac1e387790cce))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2243cb84c52406342c13280051a6d1836044860d0f2d0cd6ad486a7046e4d2419a8d5a8c1b344c69e93b31ad913166868d312766359a19ac651086a14843d48831002e20346a885e10b9e0af439f942a827704ec3e5813b066a545c2348e00866b52a409dc2f50ca204ec42986a3066a131442b860d2721215e37986a30ca256a49c894b50bae4c543df90371d2e037477981391e85131637982f50276214c23486a30ca2422421a800f00423f1ca5a85d70e8a1cfc22284c52619214e09d86f3108b11b4845413b85ea08dc09d80bb095a020417a8651066a4f1c3dd93a708da11a40fb85230a4a1d6494192e31fa11d6634881c9216904eead480a708d204ec3ac91232a2e0abc7dc92210f2e1e8ca628e768eb31354ad4846d1eda48843cb87a31d024e6c7a9413b814e1d6421a8017004204ec35d48318f5210d400b8521095a1944980869d0ec6181c15e87450df6156c2bc90d68f5310d401080170ca219e43a2873f2a320af636a850321ad04ee25686a72246180415f95ef01da11643b18261057a140c8e08641098a04ea3acc4692b52410caf887970f4611b43ac94c5055e448c7fa47599d26545c75545839e32490a17ac2f51ecd15d635384ad0ae90bd617a8fe88aeb0b040fb90b50b064c02210c36908410bd617a82371aad0bd62368e0710621cbc42982f50b2e145c89182af095a1804af7875900661a8c3288d692a2e12442b284691cee013c85c82ff0f4a1ea47938799108a4d7404485751da209fc0c7920d26564c4a17ac8531c0e20c43978237017612b432886a708d200cc752804f05fe41a47a980830dc24a3c33c843f088614bc37b82f490a720c411b80bb0e5e12b43538fed2246545c30082bf2bde11a4918937904c2190c83387630a064702418ce07046e214c42b94991062358242bc72f11061aea429c72f046e214c42b88831b31215e3978e07014e3faca9282af297e3eba2c3c58708b1214e703872f046e185c23680a704ee215c05388532a4a520a429c8532a4a215e157921b1a99214e6b2824d24360abc85a81c3036a068456e81591a75214627d8572909f1ce42c2484782b6001241fc2371a09108614b8420907300c47634237814608da418d24f255120763ac82af2601206e19d929690231bcc8054237815a08da377c6ef0a66133ca18480fa0264cc480a42379fba1cbc99d82371b263f2a404c1a9098d201e799902702b24ee49ad47ff88ce3a923fec16324851fe623390bc8fe7056c3f247f1850237f23f4c4951b6d1f9e7118f71050e3dfa3f2c4950b3600149c147e385461a023e6c0f1247e090c27c472f8de63f5a11bd2a5046e1f3402e84ad126a4874aef90d7037e135427092ad016a1f448f794d70e7e1944151932d0d1e1cbc4ec837f111250323e6c2370de602d47ea8e3b0fc647bc7b187c70f991f861418d8e8f9b00cc3e687e08fc700fc95295db1c761f8ca498f9e8fc700cc71180890f3e48243f184350b420a8c4af896b0f06422cae8900a8fc700cc71187c70fc302243cc8825097a0ba62cd9088846f02d417482368fa32fb4a9182750bef0cec28644bb8b2e145c92f93da85d342a449a805d21ae173c25680bd099206fc01f92a50be604aca91827506760d74286831525f61d8c1748754846f08dc14dc6f320f508de3798fd90de602d43e88f63007e4a9471d844109ae42a42e78651062a005c11b85f7092a12ec14d8e66846f12c401f812b263201d43b1823723a61a823e8c0b50fa21f2a3e9d00f13363b723e8c6f31f1e1bcc80592a90f3220949ed90888bef00cc3e685f701111f361418faa8f971bcc70147c78922125474c4125808e0c7c0be812526e91f1690593168197016c06580288b8305c42e047c3881245ea3e0c681263a4c2a3abc77916d5180e01e812b1b8605ac3ab81a30c050f3e2938171079d1ece29487b28f7f149c221843f0022156497747b7806600c476447b582b6377229cd26d0a711ece1b891c124ed1e4619786ff0e8a15823c6c0ad1c851e2e15094108ed31ebc0ab8eb88e9311ecace869e8e271c4c8ec473d8bb21cce14e84830046375a38dc0c502d64a5a38bc1af10951c4e204931889870dc4261470d9bba064c723470598164c02322c65124de191433f46f380063f722f7d1ff0bdd1bc661382db197a53f465f46ef8a66079426980288d5b1ab4936927c8bdf16d429986cd0bdd1bae06380c50a651ba604180c500511b96a8a869c8dc7024456e431388120c4c3a846e181064b941e646dd9f863fea36cd3af2b5a19e236bd3af0cf21bdc32246c380521b0626980ce8d7f1afc6aa41b188921dac0d8907f0032051235fd501202e093c7b9434f869e07da35ec33d22ca35a235dc46d1fd91ab6328829d2be51a4e2d381da8d07443402b46378bca18da336cd3702b234e2333c1591a6d120e18f817d26ed118644285608007120c001894d08c23fb2326c4830c9a3fba330c14f02c6056479292930da919668d5815f28b519366f180028c8b10243a8463f82fa573418f812b286518f65a98b348c730a1c7df46378e9644fa319c4eb25ad18c60108007042d18be14e94768c57073c64b462989c605fc91b45418b2e1502311c16f06f6052230ec4e124f9186e008939e8a1f195428746198ca650ba001c4610005171e7628f1d127e3e2a2d4d2a91f51) (ReplayFast.packedGroup 6 0x106002807f255a010404982a10669024e00280410aea01fc95680930dae018c11d409380fe4ab4296824e808308dc0138d89000a01040138567008a024a020c0271eca00140f1804500fe0c54002807f255a05cc0f180410dde147469093ae808300140f1804500fe0c54002807f255a05cc11b85d5049a01041cf81e3008a009c81f86bf04ee12b432881bf22ae3e640f284cb0cee19cc29986e50e4e113c34f8453058e006419b83fb242602440778bd303aa53741288bd482e7009c11b824d0d7e09dc0f1800503da01fc956852f0a6214b4013903f25c616dc0b993af0cea07aca6e85a709e62fd437f83af17a9078e0138093a8823f22013c237004e1bcc6bf80050126009c162413ba40e4d92049c027046e1bcc6a986f3108a009e002807f004e10d495681e3046e00140138299046e04ec6ae809308ce354214cc2a1272601146c2413b88da04ea049c00500fe4ab43288027012612b42918525086a0114971844509ce495c4a7854f110a19e430394d900363dec13781c90a1a0f640ed833b00ee1a8209dc005004e01fc95685230a4a11a4a7a8fd0812701fc95684ad086a19443538299187e21943039510804f001411b86f3004e024c150813b1a8a11b47cf931108d23e1209dc00501260a8403f92ad02760cd627681e283631d1c33f40938de6009c7b18005036211241d6813b012608ea09dc027046e04ec69f41b18362009c11b8d3e8363001403f92ad03c604ea049c07f255a018c04986d682e705cc2db413b866a009e013813b0736001415081b109db194403f84b10f660f321cdc0050ca201fc25883cd0a520dc41508187008a49bc97194b8827708dc6ab813b000a009c15086f307364c44828439b800a009c1cd813b046e35c209dc005004e04ec1cdc0450acd04ee002807f255a078ca4d4027804e0e6c09d43ad8ca201fc25883cd06e21a9c14c85c88737009c3798845000a0b1695986f320a109360588004804f0014013824d008a01fc18a424d846e15d400280270892175411d8d84804f08dc2ba80050baa0b1411d8277004e01fc95684ad073e353c6b082811aba0934a4183130b4e2f745e28bf5073a1b8a11dc07f255a12b432891230d4608ea162c005049e06c427685b6849f01fc95681e3895a194435186012a2106c611b8d8482b7302c17c8380812701fc956852f0a6212b489186a30c024704162931d2bde0e0404881b0804f001403f80270126011418a40938736056a020c04102f6024a0adc57503c61754002807f255a12b411b86510df23612033c0670dc9009e11b8575000a151495985ef02b6009c0f1807f095a4ab41898277073e169ca6e83ac804f093c01343ad97ea2f7427f85330d921474197867317aa2f141d68fbc89ff1b341978bd5072e3ef2262c4c517cd056e2f780050a8a4acca8694dd0b4e01fc25692ad03c60c4c11b8575008a1bf400c84ff08da09dc36c815b1ac513fe02285b500fe1c9c06d8533263213fc19b86cd0ce60ca450d81c701e91bf625681bf08aa435c0f2844e8db32fdc5fa877117e517be00285450bde194403f92ad0db21bbe2f095ab22ad17be25686510aea0014959807f255a078c2da85d505fe178425680450b6a01fc377806722ae4c6439384090bdd1bbe25686ef0e4e1024afa85ef8d3e0b1c19b83fb0e1e45022a2c39b0bdd056e2a286dd02b6009a2f7c5d503c615d4002807f255a12b432883130cf217bc37cd1230477180436b823b0dc91bbe25686ee8deb1a443dd40279ac6009c42786dc8daf12b430095ef08b21c9cadf45c98cf6464498941e383c6001436b84ed83da19cc7cc41ed82da286a0f5c673275e53742d384f30dfe024456e8b4d03da2c4a0b9c07f255a19440b991c503d613b433992550dea181c00d94d8849f540412785c88deb011429785310a5a13fc3758f7b04de206c18b46d783c60e6e351949a83d701040b9809283c700142db807f255a14bc298839b03c647040f586fd0df649a436b41eb8baa001403f92ad03c615d492a85ad00fe4ab429684ad0ca214bc37283410a1a50c20f1c0050aea16dc1cd84ad0ca201fc956852d0cf217540f192550dee07aca8986d788d211b4819907102c23bba2e4d0251ff6058477045b7895a194403f86e10dad0e6e2568651000a01fc95685310a5a16dc33d93130dea1cc492a93c708d20e6a2dbc00500fe15d411b85b70b9221d4234809115c6540412790068b6f175400284ad0ca201fc956852d0aea08dc33c81e324aa1be4a89827701222d6a0f1c4ad0c0e16dc0f186e48bab02840024575800a01fc25686510d4e0a6495693130812464433d439b8ca21b842979255238216b434e82af0aea125402780990f4a20f42369075073641c22bac46d1d290b0635384ad058215d485a930108164caa2e4c5d50b921c4e92a92ac8c1b13547a244c597ea1dd45fb42ff8e2619e217ac0632511099602782fe800b3f7437980051f1e0bd426284ad0c0257bc351865104c9131600282371a8e001419ac46d1f3d04ee37982371afd001611b86f3027635fc002813b107d001625682f50ca2001435186012bde09966b4841b002e2012002c237000a02ec04084ad05ea19449e3886503ee22143dd93a7046e09943ac867884cb17846c2400580660bd426a813b046e56a4053833529161834233948b0066)) (q (ReplayFast.packedGroup 6 0x77c2338e890fca3cd234ec0f1003e0dc234cc4ad0a0614a422c868f0b25035e0728005008e05cc25680bb0102018c06b927d0c8a039c00a40d782e602ec0318081000a039418d8047095a1a64073890d10ee035a34cc17301ca1a64002804701e24a0406194db037e54ba34cc0630102001418d84ad002a030c06392d908a65494286410980c612b437a93dc81d353741d140e581d2039419f8005008e0424095947b00ba027425681cd036a073c90e90d70d221a3c206839f070a163c368850c81d300140238109025651ec3288755013a4ddc011821f0fda0e7c33a80f301ca017493f84ad243a435c348868f25aa03a40ec9557066a0dbc2bd84671f9a058c717457b88ce40ba11bd1a92ab62db2107d37f162503a620681af0af603a2077d03f2082078a072c005021205cc93f809d01de0394134941d085246bc02e84ad036a073c90e90d7041e1a3c96a82370a39039609580e48c1b14aca1541098212183404e460b895a182a306c4ad02e6182e05d80630b0d17be256868f2ae611622eac4c70b4d161e37a927a85ff12b43478586821305cc08482ff021205cc0028047013a13b410e82e5227202ec256806303ee42d434882c308b204b40798a9103b513b602384ec821305cc08481ab01750426002810902e6011c04e857506fe4f3410f821d0cea44e44608005021215d425680bb038602040d680db01d3078c07483350b36537a2bac0470106031448694528a3b53740f1ccb3256233843ba8cae81d3049c0f1903e81cb011ca90409d81ca02740b984ad01d20cdc1ff800524fe15d428e8fdc8aeb073c097d0a30aea04bc8228417195915d62ce90bc83bf40fc8218e8f0fca3cea074c0e500ba001404e8651008e077c074832500e9077e2ba800501ca04ac04e81cd0baa083ca0e8047043a4e840ef946f068517560028047095a0394051812b00ba49fc0b985d504ba0b1c86b9301210a03d4449876a8bab001402380e50a3f04aca9043a3874632c464d43a38a3e0e8c1cb8c8a8a3f319c1c88c7281cb12b4328817301ca101c17fd3f301750a6e1be815a81cb00140b984ad0ca20bfc072831b004a45cc27f40e5800a05cc17f84ad0ca2011c11d85ef01ca291c28f93a081cb00140b98047013a0bfc11d85750baa039414d45ef8672077c012821c85370014256865102e602ec0e6808100c649ec014829b03f219ea14dc7bb0d32018c1b692d905361bdc8a045d5800a05cc17f823b0aea4e8432884ad02e600941b1800503ce361481f8fad082e2a8c2e4cba118ea234c65545b7abea0b1c34f43af875e40fa2bac1b501391516a598c85071632921d7c3af2085147e52393a3053114762338fca825f0f04803409d800a0274328812f00ba011c192812b00e9106e8128e19200e201c7424325840a19ea097c12f0ca212b420393f302e602ea097c005013a0c6c19284ad0ca2546c09780c3018e0d0c36a94312bea1d8c842412f813a001402384ad063605cc17f812f02564b04051832501e2224c97094310aaa3d3416381a90ed64c021b7ce251eb6411219ac335207d0bfe25686512a3649f417f867909ca0eb41b7869e825f05cc04e8005063602ec08ac4ad0ca2001406b80c306864b64305869c81af02040c5402585ca009413d409d800a011c0b9809d0836147402384ad29b6147a04ec173000a106c00284ad022a027481f80472a3608eca3d875526ee03cc19a80190046031c14c837f043e035c09386f708121b5208ac005008e087411d943281df49fc077941d00ba011c08a40ef808e087401181df01de04bc961451fa7460874a2b829909ff4dccaa7409d895a1944002804702e6106c04e840709fe14760959377004614721ffc07707fe4c0228ec12b01e61d5402e84ad0ca235a486b92d5046e113c3b2869f07f6450227fc337067a09ec9d1907f0175101e20584070d3d027600281730836011c04e821f09db008c0ef8dfe883712b432880472a3649f485482ff0cf213940108755075a0874afa8366813b0014256804702e608eca3d937701e6006401180c3018e0874a0e829901ae027405d90b508aa435c34c8237228102762568299013900968728024813b12b40b980052a3602ec0e081c3013a06b498083ad2aaa537c1d7c59b2bc90eb637b915c824f144458d8b0d0efe2c7208ac0c31c36049c084811487370e6c72281611b950e6e0b1815d1dfd0cd67a387b51c8905ce0b98fdc862b49540a342c5817a114a14dd2e102290a6696a8452804f554c01384671acd094601591910812093e0108216849b54ac57b8c2b15d508fe0898452847706fc09642378dee4b820f6ccdf19b61de465641e583ca2b8a0f5d0430b362d420f2c51f16cd078e821859b0c79062e023890d06864b0470d845282a7054c60c823f18ee0e4c6474173800a02d495c8d8481271a9c15f809282a7103c9f88c1881274c041ff8308808347cc96090d6804f11a42369032800b009c14d800500fe1944256804101261a8c30095ef1ad2106a049c005008201fc95685250ca2453404981870542062c3a59477027304e41c38139066e0fe48ad83e482730f8c1f0835b22b5024e01382371aaa01043288093229a480c013903f02a6024c2ea8027000a0104901807f086a04e430641539e56054c76a41399cf23b5409c8fe08127009c7e4823726dd) (ReplayFast.packedGroup 6 0x82408a823b0a7a0a641b681d92aaa0cd41b7846d08ce19b4680414da1b60e44ab78cda8297020c3894143849a302c1bf840107f2083c613414180ba12b434783d908b104be1cd903e8217056c394837d2bea0d0a081d08521ad03266468c75072e32e204ec407224d01060df80408013027400280090192048c03981030cea08641af919e8207002404e80c90246017486b912103aa12b490e868f0d2206fc002927f038e074c0dd813121e613c420681031b820e7caac884b29b9040e085865102060cac3668316824705cc05d81bb0de9032604e8009038e05cc00286f3019249fc01e8073024637048f481d503ca074c09740c98de6027400481c702e60014a8d80bb01ae06ec92290b505860d9c06491211b8207940a1413f8752412a004c09d02e612b432880090e62052c0a7818d039a073c041813f0cea11243f68409028256540fc94dd029a077c7d7414d983a30541c58c22827f02740a5818d0106073c0da81cd001205cc0028651035a00f402e80a305aa04fc134931d233e087c011814c85ab001401e927f013a063404184ad0f860274002818d010605cc328861b029a11240a094dd0af618ac656838b18f906b62568651013a052c0da818d001205cc00280bb05ea018c38782c3248a06b4172952f027e1f040089428827f020c328813f040d06b625680830f86001425680832a36186ca1f84090dda1ab427f414b80120274256800505aa052c33a91b3035a49fc01e8269233e487410f868f00460084204926d069a34cc0ec81c1028a370417e8b310af60e4c7d38b1b0eee2c7a1a6c6510012052c33a800505aa06b401e809d04d2467c10f80210fda017486b84ad069a0c4c2c0857703b50d360a58009000a0b540d6826904ba11243d9869285fb293c5788af515d22b0457780fd069a189436241f9a07e410c2c28fbe835b05cc25680bb2272020408481f703b606b40d0831282970b540048173095a001417e82690146052c1ff84288297017486b84fb000a0274134919f04ba49fc2568651048605cc0fc8dc10106052c3d98515263a1c8429681db04fe056c2ca838d07360ea423383c9082e32341ca8c74879340140b18e10875319646e881611cb50e3681f8ffb2086124425e8829104648243fa82dd103a15ca0fcc005007a12b490e805d0ca219ec00290d7013a07e4a6588f7040d07e600281f921ae020c224844e85fb002416a809d02e612b400286510176536c172913900c649141c682fd2be600941ae83a7871e009a1c6c17329b6491489c92ff034214b434943038dde3852013c027207d0bf60408759040d0b5600484ad000a0b5433a821922f61024007802104350b56002870505a9048e25680830f86020c25686510c364bbc486840902b6051420383c902461a7a16ac1730176020400484ad08120e34328809d000a546c3879245019237040f280050287378caa740c983424bfc0a2852f0e420ea430d4009813a12b400285870de600240c681cd036a073c3d48269243a1a4434780c9244a1c4428e413f827e1fb2081c0832a36194438092550fd900262c3805d000a00f404e8009028601d402e803d020607ec6ef90d7299600a20efc2871c0d075e0ef8afd05aa2b6a0a1c09d0012161c02e8173095a050c0e0835b2312075c21486cd268e0cfc11bc50d08a5083e10781df1ff60e9c5b6877916e1083e59f8b3d0ee22cea0efc2d7160e1dfc5844143813a002448186f30b0e050c0ed86d703c60694a6e41438ca20fac2d340098de6161c02e800524fe027405181431b8217540ec81c100120c0c8bb90d72996083c1039225049a077a107d1e711fd00262ea81d9013a050c6e080050de6194410c82fd00121fb489a839f166208dc107955d2089175604e81431b82161c00286f3095a017493f81730f5209a412e921d21ae1a4434794cb0fca076c27885d5283a10341c286c9020e2754103857b184e1afc7d747e5838647d402080e5035e436c91741438b0e001437984ad00ba1ea4134825d243a435c348868f0f66050c91e83f9028a4d1c84247b58b3a166c867846720dd1ece0d18040828700f406492532912087a064c08300ba081c956814301921034a0e47a9800a1c1601e9520829b12b4486814d1816056c34f837d058d0a6ea6e95e4829712b401e865127d6052c30d941d080e0a6c0a4414b895a051c0a5890d23a21c12387c4ad080e4fca17ccc0b05f20dfa2c3c17301761bcc03184ad0e1e1ecc2c387a88f670d6c0e0807721691ea604e890302e602ec379810903b606846e087a9046e48ba3d4c68f0f751d6636081f68eab2bdc57a877f15d91c3e0b980bb0de6018c256858702e602ec3798109013a12b437c86fd83821bd637a90b48df302040ed81ad035606846e091f501ca436c06d922e8de7194433c46ef901e4002288c70922810e4686d8cdc825b3704aaa40e58a222c2c58e8391161902760b9809d037e04b409580d7817606ec9f9409d81ca12b404e917b000e102204ec09d01ca0014023817301ae038c305805d0dde377c01481fb00e91bbe003801481af035c328867e8dcb31546298c568daf017436b46e3a3ea06bc0d4860d06861b54281943081af035c02e8005008e039410280748db353740e081e30daf12b4347911708b115ee81f857b20891afe20b8287166638020efd043207e))) (q (q (ReplayFast.packedGroup 6 0x122c89d82ee80c3169c0328060825b19443f681f7021301fc05d4065800a002414e951b0ca2020c956852f0a6249549f181b080c3050c0028009053a1944030867f0e8e1d040968109255a14cc26790d7001a4cfc03292650632536c1194109801e00844e1821b29b64caa030c143000a002403087410ce205cc9f192ad099e4e9c084411f9996330c63e811f15550426002802b0ace02ea074d32b0b6d01860028009053a056c0028009053a4cb40a392ad0bc6050c0c68061034203a410681fd05ca04220d0d1730e160f7419b872d070d063600294c7017505ce115918682b70c7c0be83e4828f003c01083ed1dcd050e2d380b10012051c0a186510d4e12b400292790182053c0ad869f057e546c2f1814b09164f8c8c392ad09a607b450f812282b70a749959163239e024a0a1c1470d4e00240a1817d02b5050e0a18b5082b7001493c951b0bc6052c06082c12572035a0a3c00524f2178c384414396ce1e0c59c412da2e6449410c4123824614ec3d782cd1dfd048e2ce859b06aa45e40d9411388064fca074cc2703c61eb407486f105b64ac43be8cc08217536c172827b21ca08d435040e981d216642ce901481d3408c2cd901281c7169c14d40d79b0a4dbc7768e911c5a35cc82f807d1e7d031e66f8cdd0eea32b204ec42507ba10143948043884a1f12013c59b0b3a433c236859b1b49002600480ad001201fc95680050086009c29480e8804f010c04e8671000a002414f807f255a4abc0b6839f02f607342f280c71206009a063c043013a19c40028009053e01fc95692af02da0e7c0bd93c3039a178c2f2802706560cdc3ee851c804f054c013409d800a1944004829f00fe4ab4957816d0086178ca8d84ad09860c4c33e40618d2a52743ee4043801201fc0028043053e12b432283d48013035c00280090bc605cca8d809d2312031c03081cd02963704002951b0bc6052c33886730bca050c2bd40c781ae00140b98009018e027405180e31b82073440f88f70ca212b446c85e32a360b1c2618749255903be02e803d00520e0c956409d81ae031c02e80050012178ca8d809d06560cec0a5800708661b0495640e38bc6546c0a5409d81ae031c02e8005007a00242f1951b013a19cc338814b031a3d240718217021600840ea92ad01de0e7c1c740e3895a00f47a4951b0bc6052c338805d03fa487486b868f2996038a085c6710ce600142f1951b0ca20db410b810b00421b8c34c80e986e24f8a071c9d50051027606b84ad018e001400485e32a36194404e81c7223e01cc0ea81bb037e038c08a825121e60c54989884b05f203a2071c5e32a3619dc0a5812c813b031c06b80050012178ca8d8147000a12b402e865102261ea413483d3243a435c07184d1013a4214a6593e30a5a0df40a441138106370447b40e380ba00f403a90d703fa044ca0e40d781ae031c02e8005007a002407181d301eb082c03a40e381ae031c00280090bc617940e981cd007a11ca06bc0d7018e0014004917300ba00f410186e9063603d40718671000a017401e85e30bca546c328812b02161b8c34c93e309de1a72085c5a70db2076a07ac0d7018e0014004805d007a080c07a80e381c6042a07ac009000a031c06b84ad007a03d42f291910812224c00f92368217001c01440f584224cb206bc0d7018e001400485e32a36194407a810b0ce2052c0e78f4901de054c605839f13861fb2077cee7028203ba085c0f501ae001400484ad02d6073c0858251232216cc8c38408821712b4004865105f2054c81f91192082579207ac0d7095a031c02e8005007a002432882010cee19cc37482f9036a073c88c80e90c1a178ca8d84ad0ca2130c243815b27c503a607483ae81af00240638005007a178c2f2812b08e5031e00280090bc605cca8d80f5018e052c0c68dc101ae462403080052a36178c0a586710ce602ec0ec81c100c607dc1a7907f0bde0dfc12690db2ab1035e0638009000a178c0b980d70656080c10a833b0176042604080630d8607da06bc0c7001203d43388173095a02ec09181090df1031e0b980f50c1600240028173095a02ec03181f7069e035c06380c3046d035e05d80630102011c219956326ee035c27640f58216073407a415b8a06162a07ac009000a546c07a85e30216051e0a5818c81eb05cc05d80630102042c004800501ea038c21940f58ca212b40b980bb021605ac17c814700c602040e3800901ea054c0ad40f5800a011c25686510bc6546c24084f708121bac16280f482b7001400485e5004d051e08581cd02160014a8d80090bc612b4328814b031a084c1088201041205cc05d81c70102018c93d870f00520b0c06183432a7e0db208ac01128110096a6d83630049042e0ad8005001205cc05d808100c604540858147035a10ca0a3c115000a05cc004815b0176042c6e08651095a0be404085e32a36051c24084f70625051e1268fbc8217020425686510bc6546c92a81a125fe12049f581471816042c008802303ca240c8c4914083cb085c1b4836322810456328817301761c3c00280090bc61794023811504760c6c239415b800a546c00485e30296084c100817301760204031802902b606b6a6590d682b705cc05d8651095a00240fb80050402020410980630052134ca8d85e30bca052c1a785330e4e57d438786770422) (ReplayFast.packedGroup 6 0x467a012c0230012024c002802b002a13548a1801f004a00f4328822b01ae038433d91870aae154c0ea80f10e0a081411280e911ee105c4c78395135103a603f8ee11c32575447b40e180120014011803d0456035c26a914300ba19dc8c3855703aa03d41c740d7803e461c2ab855303aa279c45e88f701e203547724093802a194406b8679000a08ac049802281bf156c25480de81af00142f180150e12035c339914481af00142f1870900464cb4049c4ad243a1a3c4ea4015800a008c256805d00121944a8d88650fda149429193e30cfe221401584d5002a040c10340158a4a017429193e30cfe0e7c4ab927f012615ec06b801501c213e206bc7010aa2152c27581270746030603b87691c85024e292852327c6024c38840778b36419c23390c2808340441e0900280570014004951b0ca20a74317874b2822178c44292ad1e9230848b189d4804b02d4011c009004610d4040807f017600240118435002e0014a8d92790182178c39f82bc804700ac011800524f20cfc012829f00ee1b3406b402b800a008c012829f001249e402082e50056148c06bc50d274e02ea015c005053e00aa020c005004600940048651053e49e425680770e8a19e404992c1008202ecaa1845481271b3419d831d0a1a4e8c2294077800a0a7c004951b0125009600280090ca249e4a8d84ad0cfe2194040810880470024002951b0bc6035c0048025004600142f1951b01d244e4085842900ee0ff485a888502124ab2085d51b06b62214956800f049d03a60128005001212b432886a7083e109c06092c10e7e4cac9f195f521ae141c1a14025800a178c004951b004a035e14f829501272214015c1f70175009601180050bc6002426a951b095a009419f8885255a07dc00b807f21ae14343688385017600142f285e3066e1c2c04980c1041600ac2ab83a680571a9c8c34025800a178c004951b004a22140964025800a179400484d5037e546c25686510162029c060873f10ca00ac9f180170042435c283834304b6085c18d80d6804700140048651053a56a4a02941100461bf405d4023800a00240c294050e9656a414e85e509aa30841f2831f0046044c05d4023830a1d2c61e8386801300140128009053a03a493f951b0c7e008c27880650342051c08584ad0eca06bc0a086d50a0651e20a0c6510e820de4306410b853a3acc256805d068614242294023800a002401280e9007a0a74256951b0216050420e941d035a087c0ad802302de067c9f583150e8e494a0d6c05d007a07ec003823e82b705040858005004a03a4004829d24fe18fc759841d29ba169ca0e80fb015a079c0a5c4f121e607342828a5b168243a458941418b4e05020a3c3210e8e1c020a0c0052a36002401280e90216051c31f94dd0281051e14e808302de051c19081fb24aa10dc1bb81a30291051e0b7803d053a087c1f283db00461d1c1bb8315033e50720a0c141021600140748025028e07ec02e803d095a194490e90d7299600a4192868f1385051e012800500120a74074803d095a01740a0821f0042546c90e90d7028e1d1c3a082ab0da9051e340868f03c50506897810b800a009401e8009021610740d9410b800a00940748009096600f4a6e85a7053a086c010821922e60c84056951b0ca219ec33f814b02820f5c282863c81df2ed45d98771176103a600280250bc600240d6870b01d203bc20e81470ca2074c085941d0fda06a400f84c6828f12b493f865103a6042c22687ed09e207640e0801f25961a342c740ef800a02d493f80ef028e0974256805d0146194408587ed003e056c3a0867127c6140c0c685550afa16da0adc65100ba042c3f6801f04160a7499683e507ba072c0dc84c70d32056a0a3c29d0ca2042c3f6801f004228ec27892cb27c61d043b189d481df001414e951b0bc600f42568651028e082c12e80ef0ce205cc08583dd27c61c5c8a994392b2d03be002803d2a36178c0a5829d028e07f410586510cfa1d04077801f090e1c5c1c383db00e606d42638232828f0a74328810b0c621fb2074c0050012178c01281ad0e16051c2d38005095a02d4051841d01d219c414e81b1041607940a087eb0f1d0796002829d29ba07f410584ad083a02d405180e90ce2228c0f28a0f14121dc450a41b1883a001401e81b281d30a7432880e90cf9051e2d3814703610796956872d01dd051e338800500120a7401294dd0bc606b438581470282078a0d9c05d037e43cc03a41b1800a002414e86510cfa1d049f18009000a00942f184ad035a1c2c02e9187066506b688c81a184d20c64211813106d9056e9f183792839050e22681cd09e2330caaa8cdd155614fc3ed4061aae2336a012c009004a01840a18651000a0a7433f87410e8e546c36a85290259050e0308025000a00240ad8142831b101c3b2859282e712b428185290b161fb42c4801705fd056ea63800482870d3c05d410b8a520d12032d173225e0862030c02500120014a8d84ad0ca2122c93c93e30bc6140c261801708a500960028009298e0194030800500120a742568651004a19fc3a083cb2276042c10c4025800a00240328061053a546c25686510bc6050c3a0802b0ce20f2c89d8025042e1a6c36a801b00420aac2294143800a0024030829d265a1bf403280ba82170d8c085406580c2002425686510d4e)) (q (ReplayFast.packedGroup 6 0x16742cd906e802b2d9c3ab8b38801300249979275053e072c00280090bb2016433c94fb090a4cbc93a829f08fa0f1c05d826d002a037c408802b082e450433c8cb919761dcc65681cf03aa4a9c032810b0c361704395405980124cbc93a829f03960024997800524ea0a7c13f83c70182016406f8497102e0b2c0ec81cd01963f9c1788c5f18a21dcc63040cb800604dc25e8b5119ba2094070811281830024997829f04fe0f1c93a80050182037c24b82cb0196105c0718fe705e23132071c4170596000c09b84bd189a32e4412887f01c31ce43cc93871c79037e81f80d980063eea065cffb0606000c8068fff1c264cc480740c1801201669979275053e176423e80bb002b01742a4803d04da01d46778131139a09ba004c0092a4e002400a85e524fa1384223929b0cf10056004801500561214292852327c619e2012c55b03a2158200ac015001201640028025228245143b386d10d921b3c21884b7000a4504ac694fb0cf20804109876d066e4bd43b386d10ede102c6c0833f228a02ec02e8029019e05fc2bd80658a8a04b2012c025002b0a54002958d01bd002600a8009039a4aba004c015001201640ec81c1039a44d46f18005102e0534aab80d902d604fc0978003028203ba011c0b5004500560048015015a008a00ac009000a00543b694fb0ece0cdc36487270e16001425b9145079900568a08015052a009605d911901e90056004805900ca1a042f280050cba005401281ef03ee054a012c00900b2032c03280050d024fbc2f185d10bca197406f876d0ede102c1e2833701c20cac0ba81c5004a193419a8b610eaa075c20d402581ae0304012401581c60052070c65d02a60384071c64d207d037e032914081971a042f280b51ae1002602c800501964abc9e1829f0162563433e81cd02da1a0439585e3059645042d980091ff6436c06f40cb8196001489a881729ba076403040d9aaae0cd4a6f859b00c1032e00280cb01b2038a074c0830799036688c847d225e45cc01e805d043a08e4384871108b21b342fb40cb8212078a04ec76d0ece0cdc364870a80b7254c93e4059a98e0a7434085e3000a0164a08818528fe5634244929b12a6450420e84250176032c06c4059a98e027405d81e5083a074c02d941d00b2030e061848280b3079420e829d298e050c04e80bb00b6507400282eb007a1a040fe80590416178c20885e5083a001440b8681039a0f8c1c386d124920764074405b83ca108ca63809d0176107402d803d11ad03a6002865d2aaa03a40918cc50c9a1b9474f90af056e404a0fbd2e9228107160e7829a813b0a7434080050bc64c84212809d0eda07148929140838b1db42129141084a0a4c9d5870a8287531c14e86810bc64c4c0a19411030a51fc244929b0caa157c26681f703f2108c20e81c5291e4b041c3843307c507e61f2843300ba02ea0fbc29d030a5044244947f0d02453c0029317042a16c4a844143853a1a042f185d10bca453c00281f709124a6c0fd84110846107496081f903a60764a6e814283f700140fb94fb053a1a042f1851083f34364adb83d283ef0a7433e41e5853a078e34085e30e12038a04ec4250d020cdc38581e306120ed404e914083c70cdc19f842522b245020e5d2a5017506fe23d9510837314ac2b441b782da16320d8c289076505ae0b58246813f540404f4065a23201920d7c28d0fe106b61a8857e82d30f0c0b441a9ab8600120d0c48f0f8d06362e8861882e71274ae2416f8db606da0b0c0052519056e03d882082974a9c87f826b043103ee0ec825d03ce507407d94dd02950556367917a81b3074c06c41478d961b3c3a84141826e3f52076d41b0a162f9a074c0e901d904de2ce859b2121049e71c859d1c79042614a80ba819700f413481fd0196507207ad173225e448496440df81ea037c26240938216186c04940efaaae03bc0848113048e049c3ef8db30326376a096ccb916720e74646412782c6119c83e41139c56058c829410b8c364dda084c10908ce04ba084d0531dd6058481640f59862308c3ba8c2e81db38f46e481551bb50016002872e81d31ebc76940e182a652dc00a40dfa836142a06ed0091c261f4c80640d781ae3eea064c4170191036601e937100ea0d6c93140d781b23eaa060cdcf066a119c7158f3d02ae40b2049c1451b81009671f9093212e415c998903a8047378c6b84015826e40b2004d1730822054a002c0050012005425686012bde1c7435186511ad21764a8d802301da088432092a70dda4e8cada86d480471a8c25686510c020dca00ac0090d46194400285d90cf1002632884ad002a008c00480250e7e1d14002951b0daa140c2908435003e4b2c2a98173031a162ca18822b21e606a4a9d83430382001c1b640258012001400a84350042007c011927f09aa546c32891ef28920dfc30685210b42156c8fc9449007a071c0da88091b22507406f80bd043900562568023000a0024a8d8015004a1d1439f88850daa01740e681d929e21572012c009002a0094015c1cd11bd00963288009000a1494011852327c6005426a862f2b3a546c44280a3015a49fc0e681d90382158c4a984eb0af6555c060897901de009406e9338804b1da43868db4802b008c00480930e8a0014a8d873f0daa0054010801f005600f401286710cea087c10d835d0c52) (ReplayFast.packedGroup 6 0x148534107a0b603ee01780fb08d2041c05a8d5a820f11a401a8005020200242cd851308b6363c68740fb9f9e00140178101001202d42cd93d720da1d7407d81071d124d7caf841078066166c7dc8d8e81f73df47368d43005a03ec25e41018e964a140c28297084a4c5ca7d92a7228103ee9218d8f10520ec41d2822e81f3469c66f40f58b3a1ff2017c0b5005e3f72077d39b10924d9a017c0df005d03862348cfe819f166c06740df88d2355a038c0051b3900be0018009000a01649eb80df005e12f44128829104620f441687a30fea01c40708e1d1c6234046d88e330e72145c027875d012e15043c28789209e15cc0cb8195237e0d4c15c92c481c312f4412879900663ee4044402fa0ee40d48398d7b1c6e3e3439c8163005e560a06fce01000a002402c93d71ec20a5c0199243029e241c02c8fd31f9e033e3ae80738b4e337a038cf7d1f163e242f88dec80872fa4a7f8c08808311ac8674027800a45048a280bb0eda53ec3b3833d066e19e43688727223609d494784b72a4609bca314023852e1094340958d0cfa17848a086550e1645cc19b8042802749f4af9871f24d9002600994c700124abc00281832362073414f93c3234e024c37692990bb24462010ccdf175e15c4665401b80362bcc60b8395183d006e00d83ab073231b200dcb2b07262c62009c023007a002400d873f0e961d14013817f256e04ac68a807304da01c41f49143002607649f192990af6047406f80e08027002400d8023004e04ac039817f04da00140098021007a34543a291a700820814105929880e7006c013802102fe008c01e812b1a2a4adc00487450e961cfc29a8013000a469c03981d90382207c94d93e30daa042ca178cef019d039e00182e8819f078409e812b01a200f4309805d089e14dc07380cf01bf01dc7ee40cf998633445d78cdf1556332c37380fd09b901ce00d8027004205fc011803d0256002400291a70126154c27c80f0808f30d43bc8c24804305fc011803d0256345400487450e7e4a6c9f186d5285e041c9538020804f002400d87450e96008c0098005234e011c013826d04d201cc038919f008234cc0ec81cd038248f4975813d067e03bc06f82071eba033c266855c81bf19ec19392992636132406f40ef800a469c09e92eb0e9619dc1e983272996037a020cde30e96079c04985530aae070c2bd8a610082105c2e440278036011c677801b008e00243a2874b0e7e008c01e8013000a469c0138d3303b207340e081d3103e4684188818d110a1b542ae84c901be0c9c33b92c881c32d4464b839518f9037e06f90db03be0b9c70b40df99962ebc66f8aab16a2325c2b881010e320e6409040278036011c0028009234e024c0ea80050012469c00d80470126155c009855324fa00540e1874b0596008c03480270af6037c1768417196e2fa45518cb51956189c07e80d50461037e009801b0012154c93e8040812707b404987830ef633da049c1ed19761ddc65b40278036011c004874b004600f400291a70bca009c049855703864bac00a89790197548468d40c1874a0e6464640938012006c33b80470e96004c00291a7064e0b9c703404780121d2c0118903004209b48de4021804600f40048005012617640a5821d0cde00840f080472505024e3a287088037008c0098009000a030469981d9039a07040e9801b1232024c06580df04da378c29c8d33234e1b3c39090d901c21ed45a88cdb19ae187c1b740df903e0014049803d01be1764a9086410216055430a40dfa9ba207c00291a701be042c8bd86cf0c1e2fec1b78b5081bf001433b911b064e0b9ca0f83ee8197074c22680c3083a5072049c1e90e7a03ba00dc0c103a607040e681d9001234cc0f391a1003646c4049923d067e378c45994dd0a1a047a049d1a1114a5374065809316a1032e8d08005234e19dc8c88327022a1c840a280e11b823e9c0f5401b818200248d081c1039a0764699800500460e2414e8423083a30348af801b1bc65374065931d029203ea065c1e71836335c63e91b719b5006e00480c1053a468401181d3007a085c00d80748183008c0028009234e032c09580df018203be376875121fe1c24953826b0bb24a9444993a081bf05f43a080df0e65032e0028009234e0304011803d0012001437680cb0bb209b40a5829d2a8e240c3a8821d0e4200841e68047808e12da065c8190011011e8f49520804702ec009c2950012001401185d92986032c9558013234205fc02381d31a29004e14a85d90e96099c9b6931d29860c24a4280f9233e004c0bf8d1509c6505a065c023129a002401182950bb2530c065826726da10948d091b103a6073427792808197008c14a85d9000a00248d3814b0181008e01180cb01c70a542f2927d09c24aaa065c0b507a9009e3a5873f079e450a011c295000a00248d3802324fa016caf9871f24da10940604023800a00248d380cb004e169c14a885903d2107c213813d0602073410c928b2342062c01140278012032c0f484251a660a5400291a70ba2178c8c88721004e03860ec81c1039a052419a8b20804f10948d881e91a66469c2d38425064e07040e680b50292009c64b8baf16a204cc1cc8dc11f7e19846ea40cb801200148d382950196030206fc31f26ee03cc26693e2819746f4a43915e818353742d381ec80b3)))) (q (q (q (ReplayFast.packedGroup 6 0x442c23190c080b700bc02d85a7019e175c3408553087d033e00290ca80b700bc00280230b36033c02d926b261e525a02dc02f000a5634058904d1cc6016c19380a7051a00247cf405b80b645cc7cf828d182a0c349018f16819f033c93585d70caa1a049369496819f02c42cd904d1cc6434c39c80b50a2e058c939802d1b51011e02380fa8047166c0118005020200bc14b958d0b4e0a5c2eb80cf0d01008e017800502020a5cac6859b0046169c067c425019e07b2083c03324e5033e05390ff290a1082047c11319be103c8d383c52bca023c18440c9a9f61d9c39383cc80b320a4411886f0fea05ca01cc49301e900be7f58fdd005e001401c80590eda0f1405181ab216a4d4202cc03900b2166c3ae802f19be032405193508193166c03184af27ba0abc9e284af00c6166c24e875d1052208c9ef886f0fea17d4726845908ea214201cc03900b2166c24e802f000a033c3b6876f29f6205c8d383c52b1a0cdc0d58679216a000c08392f5019240b2083c0a1053a38acaf08f84819f033c01c80590b361d7466f81d9038607540e78cbb17822af45b5841701fa041c3a58fbc820f1d7467c9141254e059464340cf805e0014067876d078a06ac85a80031f8d033e0678058807300bc08380392679041e2348039200503eeac68c3881cb01642cd875d000a169c0898cdf081e469c9aa95e480ab119c7fc4039814e00be01c8fe1007200bc002810900aa1d7407280fb03064abc083903f082e0b2c178811e81f71d74178800501f640fc20b811f078a066c65d411f98c2205c62640fb800a531c1508187030203ec05689070b3231846c58f95235a092c7bb8c08821300e40848e78822b57c488795c6821300e402a80e50212045408f8e0481c30a1c070411f856e12743ae921b05064aa44bf81dd0f3e1e5c1248245241221bc3d182df2b621a2497884130b5617e40ca87ee822b00247b2410980723f2202ac109007300bc00280090072015408a80ad020e410c08f8fb302423a4c2348d10824304842348d5a82433e2c6bb828104964ff208fd07708d2369a08ac0551cfe0454002803900aa431c7e780ad0926047c51184691b3d047e41187a32422356a02ac0390012166c248805900aa02b40838115023e39d420b84bd10524824735828105c6092c685411f820e02b40c184910b360adc08f84bd1052208c90487a325e24a8c0c78121082e0ee416f8d2b04fe04ea090c0ad1a9d047e4159210822b00bc01c8115005e3ea2083c1830e960a840c3878b26261a0432a855f036e04e202ac0590eba166c01c8009005e0014083805501f61d74248859b097a20a44168e75281639f207dc2a1023e563466f8c3903b20b5c65d40558eba12442cd82b70006047c09084bd104a20a4411883d10264824437882d0f461fd4ad8868925e2484488185ab08ea065c0ca800100aa15cc0918467077217e442d885d106e03ec0568d6a8247048ca0580ad1a91048e0568d4082430adc3ae849102420ee481893db104602b43d192111acd04862cd8f891efa4f6c413940a823f0a840c381812b1a337c61c8c6103b246b465d8f7705b63022083c02f1ce600bc01c8005020e0456234856e820f124480293db10461e8c0568d5f009e10b202cc0051fe100e602c8e51005e002401c8059000a431c7d98e7f0926001415b8f6b05064aa4af0879f2412571c16f90db0f021d2c1658c5e81c31e4c9c340738ef61dcc1db40598072002401780050b36124403980e101ca041c02c411399be205c65641078b361244af08535056e000c0838467077212f4414882310de1e8c3fa95b11c9a484488192a30b5633fc02a85f910aa1ef40b3811302e6387a089c18505962c12083c59b0922578470040e5805e3eba070c005005e002401c80731eea37cc73584910b3612f441187f50f4620a443788250f32000c05d82b71eb2393413f8649282205cc3f340738922166c7b780e10b36408472b807180661f8201cc009005e001401c807109263dac0398e831b763aa42ce95e080e73ecc70585e91fe501c68148fa51cc243442f48eac8073166c248802f01ca00e47398059abc236b201cc0e500b200e4233802f001201c43ae84910b3601cc15b87e1000612f44128829104620f4409920910de1e8c3fa95b11c9a4bc488185ab08ea065c0ca80550ae617e442d885d106e382407dc003237e150421e87310b721fdc340827f280d01ce0728059007200bc00480710eba166c0028dfd0922490c6c7814f04fe388c483807281cb0024735802f0012016403884910b36001405d8f75056e12f441187a325e2440c951800100aa37a40ca818f0b363dd43ae84912486363c0a7827f050e3ec49f080e5025603ec3b7890706163c6a07dccdf157a07640578cba81cb12442cd93e11d9501c6248859b000a3e8c03880e19d0e57846df4071800a395c01c859b0fc2408202cc059000a00249eb84bd104a1e647b0802f0b523802017c0b1005e390c0178e2f016a0382017c02f001203ec0838f93016a3f8474e8005020240fc00480710eba044c0bf81150eda1dbc40b8767234e0cdc96886c906523d140ab80e4822b0014080817f00e21d7481f811504aa3d1208ed581244104560ab8b6a82273b5481f828d000a0c340ae886d02261db43b7840b1b023caa089cf2b02e2149c3c88b1e8213) (ReplayFast.packedGroup 6 0x10ac9ad85190f42056a0abc003210d054e095815282ab000c7b14029807e4a9449a90a900ba178427984c9005211fc2294153a54a24d4854952324fe017427285cf21b2115c98283410fa1053624a947c829304ac01d81488297000c8448ea3218e04bca9082b727ee3e720a4d4f728f6068c0cf952e828f12442cb93e12bc23b2a0a2c4910b2e57842c1414387be0f8414e832c8283426c25d827f2a6d04fe02e803f027e0c7c12e80f721ae115c88d90a8827f42a401f85eb060e11fc2d6921c8277000c8054139a3be4e1a09bc5f50f75004e904886f0f46004a099c28b260d04c673789e11d4d04be1369520825b17b41568c3282470004881409188a24de404841219d42004c860411f9da2180c793411b8006423208ccc1b2439031e49a80c72151044e0018fd68213426c7f84107800638ea00ec01d1cad0406af08f6281f739940218ecc81f355d4088402980ba13342648241005103de842943501ed03960b193e5068d038e153896681ab16cc85440cf85163812064c285051637c2063d19d00ba1bec86b82d1013f01745f694cb07a6548a04ed0c700863a8a048d085166d01967518f9d0742431a02fc601095a541c918405b8992014e286833b067e069c023d2ed00bd010e1828243056e0a2cae085b90c8617d4a21886b10e21e643d58f58804b0a142e2801c802b12bc03184550bfe2534022860480270a2c32582b7094257041829103111a225c97894070d0e08a48cd805307ee1fba004c02f004a004c00480cf01c9004e2cd8005004a469c66f875d140a00bc0048013002a4acc00192a5000a02ec847802199c6525c25794ec802b00142cd8cdf0eba40843ad8015236243bc26f9496802b016c45290ff195a0ce419b836917e20b641648c50801300940178009002a008433b81cf1435008602284450aa6169a00ac009000a00948d3802f087200543ae80d4802b0024012802f002a00842a989348043169c00440158012070c0ec8003000a00948d38013005e02ec04085a70e8a154c2a6870924fa09dc0238043216a12bc04f845d090240ac34b8bfa801300142cd80150eba1d7c3ad8003004a469c009802f00ca02743a280910146002438480931d4e07340e081d3115a2d440108baf155631f4842819301a64d949c48ec0812320640488cdb0126173c0e081d3227233445d78aab17e2189c07e902b02de36a204ec0050b36004c01291a7000600543ad875d00ca1d7c0a3809100d2028c004881919b6024c0e681c103a6207c76f88ad16a22ebc555860f18a231f406980fd06b2335c16787b10231024640c8cdb012607040e9881f22722ebc555860f17e203f41ac8cd70c4208a43f785fa80cb1d1c384805b8712336c04983d107960ef40e081d316a231f464b8baf1556034c1a586df05e500960178025296a001407d85d70026016c2d3930f24fa4ebca3f81850fc5016e2cd80c700c20d94a649496804b00142cd80250eba0054009800300b60324017800500ca02742d34065a78601b43b6876f29f6205cac6833d066e19e404880f904ea02b403286dd17d230143bf8c06819300bc00285a7013a01b43b6876f29f6205c19e83370cf2451488d80f90bca073c064802704ea01942578c0120750096002802f0b36004c02d802501c601149e185a7030602b4aed81d904ee01b43b6876f29f61d9c901833d0cf21b24197911b00ca300482640e3800a00bc2cd801300b6009400180e300da1db43b794fb102e0cdc33c914501f2179406481cf00ca009c257903c80b7016c01786370b360014012818501c601b43b6876f29f6205c19b867907be480c8ad405b8b3600142d38024808f42742368d86804b337400a80470ee244d466d40238bc219e2009c0230b3600bc00280130eba016c2eb80fb19be00942d393150e8a155c2a98b6b0ada49f48a1832f1f7a329c1ca8c86804b001401780fb24ea52d424285a7020e52d42428cf9284a4c3c6438025033a32ea02dc0130eba008c2cd805a81f3179490940e3805e023e4a99119087d005666f8817234e005202dc02f0872001402d808f234e03560e781d5038607645b58abd178232ec1a880fd0b4e14d42a98cc701aa20bc26d408f800a016c05a808f013a01b43b6876f29f6205c3b3958d067a0cdc33c86c9052a446c13c8329039e01946008fc0813b254ca9f81cf28fd023e00285a700b501b60ec914080b7023c07c809c802700bc01180050026185c07d805b01c601b42d380cf8aa6525a036c66f052a09fc058859b05f607b4a12806d019d038e009861700b6001401780fb0b36038c08085a681c70bec063401380260a5413f80b10922166c0028e57097a20943cc8089244200cc05a8d4a813b0bec023c0c7002b0274af24013805e02c4011859b000a563402d810900261d1407181130aae1c2472b81c32b1a02d40ec8047002a046c146815d01820e941d58ecd02d231d208dc46d1add044e058811280270014017859b004602c4ac681090026169c089c3231859042634085e5064630b40ec94f882030404a5a4107a2824c3c0124101890a4c3c0e7856080db1cfc45290ff23d20cdc1b4838117e2395c98a85d7254a01b46b78d29292e05742ac93b080db01b421f811b1f7903eea7d91a72969033e39880b10b36395c95280cf1ade368c6a5851702c6041a067d2210f3a)) (q (ReplayFast.packedGroup 6 0x9a000c72f003a001401780a300020b2c73d84ab0a4216847f882b71306314428783cd0ca6096428183f1253607343a28c4d0f02317a039c41701c100060568fdd0e5e007401780a3000a01cc04982cb000238046db8e4f056e00f42ce8c5103aa04bc99c4001803a001401780a30e5e3f740498073013e39dc7e684930b3a4f84ac5882510461e643d191030002533c08f409f9fba0074002872f005e024c03984931fd200d42ce93e12486056476b86031e59024e0398e070926028c0498ea10b3a578473740938aca024c83284930b3a17a4ac593e1104a208c2e387990f46048ca6740938956024c01a82b709263e6c14187e1255202943cf40938bd23d9a039c0a31d4e028c0398e57092a00f403a812f025643049ff8f1080e73a9c72b8fa30bd24302030c7b72552021c7ca815f1d9101662ce8072803b00747f740438506411c156832f082e057418693b5039a304a00ec0ad003a010c01f8059129a111caed8061013e577c85489350ba6138404981850e86157c01581d500da548c8a982091841024e7fd8737126a138485485d3240600fc4a695db088e031c3a785530ab20eb4391809303a64684a9182090035031e49a84e12152174caef803f129a576c2238cf50056450465c82a922a61e0caa8816e813f027c030813a813f4044030c09f0e62010c02c803f003a2534aed844700c2577c85489350056174c2709141228a4bcc36a8725251e12ac3b6827d067a183ca3140619fba027c39b87310086016401f801d129a576c06c818523f2034c03081d900da458c61083df042242a204fcfdd0086016400e809f022642a449a85d309c21d0c49a84e1129a42a490195df030a00fcaed8a3723f200ac063914122c6241c10883de813f010c02c803f003a2534aed84470e5e577c90190a9126a174c27080e30e9e154c391871d012604f440f81c125e610246c0860f0956027ca3140618abe5794ace806081a71cc42ca877d0f021dcc2af8cb72b3a33da02ccfaf00b21cd47f440c3a2420354a91405981ce0e24021801d00b23f740f380690e5e034c40c8121018604ac0ea81d3024e07b49ce871d0bce1d32061d52304860974096831f018605f409f80f30dee1d34a0e81692a761c8c38e840d07b60abc13f82dd0fb248248f588290cca11c425e412d926a049e37b85f30e99034e00180d3024316747f440d399ba05bc2d381c303b207545df8cb9157603f420c8121254e3214069830f22ce06b2090c56500da15e4667959322d61402073c75301c721a420a405984da177c2c88647254e5664964401d815a007470b8043003a01647ba90a90b720a3c07185eb26764c8c3cf91fd25be408202cc059003a04ea02cd011003b010c7ee80e70242049c05195df215224d437d84e1003a0a149be81bd1b5606142f592f32bae168402c401da15216e405180e30bd64cec00e8db6824f039c3e5412181ce37cc0738fdd0086028c1428e4f0fd20a9207dc0031c7a028c09340e79fba010c14580e301ce04840aa80a3240642a42f585b9267603ec983879f23fa4b7c7b7412180863f7414580e301ce3da402180a31fba0a2c07180e7054a125473740e785164aa43cf91fd0242039c85485eb0b724cec96f8ff081cf039c2dc90a881cf4aa43cf91fd00060a2c96f93bd0cc6578432480e707e6423a090c0332bce000c84380a302424cec2f54121a5521e5c3d1879f10de482401995e70241049e00182a5092a36ca087c5b92469010e0568faf00863fba052d21d241221bc2fa82df0ef61a2a04ec4910b365782039c4932bc1010e7e580431c0d0166a488df71bf6166c15b8059097900966fa80251cb9010e05280731fba0a2c01a81872bba01dc089805d267602742558043007a09b409781c703aa06ec0e98157027248cc2dc92e91ebe191c95383de80870a2c9c3879f23fa04c401a828b1b1e010c0b585951f4606140b940779b263f72039cfcb1fba01dc43480a500e6388400180a500e6105c39b8127021e00f4083812f03a64932087c737082e0ab40c58c37184a043c452836b03b20c9a093c753197230dc0e981d9055a4e0466e812f024d01ce03981351d1901ce001803500d2363c2cd804300e645d203bc0a51fba01dc144914b1c4101de096803d2672119c01a8187270e1e7c8fe92090ff23a940018d8f208a422c03b8417285a0b8c03a82430301062e1568c37184a22b440581cd003504d69c3879f105a48248fe8035082e1cdca1682e305be1c1c98492150486089caec85b90c9e166c32387030f0e0fd415d87d50ec101ce9c3879f105a200c904879d006a185c20b873701c20b8c9849215044e0ad412185b90b7617142e1843b08ea193c32387030f0e1d8444788910ff61f3c41a825706620d243638501036201cc217813506e9061e01a95e6820b057c39a91e1020a1e7423a9464830351240d9417f863e042a0bad3870f3620543cf87c900764bdc26b87cc821f16842938171034a4bac087933b0956527a087c171034a4baca7485270b4244b408787231a5e162a0b9c5c5027105be5b481cf19b905b60018e9680eb0154836404d856e4aa4889879704861e8c03a804d2205055e3fc815726763a840b5c043218105a6211841d0685059e39d940302c6470c3cf879d08ea47f4885854704e650ea096d4590259059623390c882b7) (ReplayFast.packedGroup 6 0x47e2013cfd5015a38140518e79254a2534056802724061edc04487970f46126c0c7803f0882138485485cb0bb6221436a86231e56064c7f040018002015401580ad020e1e34000c03b00023eb201dc00100aa00ac09d40358cd219942dc847524761112000c0550056044c0128029015a0154952800104da177c0498fdf0b22135c01e8ed5020a3f92000c02500aa4a9400080610f3e47f405680271fbe015401292a51fca009401f92350b72111426b81051da90006000802500aa4a9402c40018002015401a84b1005205f40958025007e06e401d85db0c76487c27c801701e213942b5403ba152009201ac055005602b47ee81071fba00a401a805504da00942ef803d0b22135c01580ad0076015401292a5005600d42c884d70bbe00a4136803d1fba028c0d0800329ba12f44128799107a010c77a81332129010e00193e11df64ad477b403d82fa01d201ac0ad006a385c01a8fdd00aa009401592a5015a00f201ac055014600ac7ee81a129ba00d409d403d800639046f78285007900ee00180dc806b000c080402980520154015c025254a4cec02c4029805204ec8088029804a00d402e802b007600a402c403b807600d2015c025000200ac49a84e121520174021862d2a46518c094930480534a9401490a90256054c2e7921f0956436490e40438c7642a201ac04300aa00949528051000600d4056894d014a40dc85485b9015a041c001908d00061cdc33488670f424aa40998ec6806b000c95280ad2406029401a9203254a02b400180a5007a013484a8a2323ee500a026d203254a02b400180a500ae00f2021c02500aa4a9402680ad129a42a42dc85db1c8637e481f80711e0a010c7cb40718f6e02243cf91fd0e6e19a2026c78d004a01549529203013e02b481f803f00e20cd4045879d22161e7c8fe909f009a4292038c93f29ba427c85290a10a2e039202bc1671fb101360b1943b294a015a01ec00301f6390201cc013026500d681c82a5208d00be28c81590a864d6a012cfaf1f9601c40518039007a00940008fdd009a00d402a816d025e04a40ea81c7018618b4039826d007a04bc0ea8129038e030c316802f015a22dc10c82a90cea47e42b180770abd0276248814c806b01347ee8039007a0094056800100aa09b4089812f005e04a40ea81c7018618b401a8073813a1ad201ac035116e086413f82a91b1e19d48fc844b21b60adc03940c380ba4874a31958f1e0d027e1438862813b0a743a595d28127033c7f24075825605fa01cc0a3007201c60568e0680733d9c73d8fdd25521e7c9048075009a1cbc0128ff1056e00e48f795c71f7900e603882831fe24aa43cf9209056e0b7c20787970f464bc40c78595007206143a594c10abe076c03bc47b17da152203ac04d00b31ad4000404d8e5e00ee000933b005500e69548799104a00ec01c93c50b363a8a01dc07121b6112c15b81148073027475640278192009c7254025815a028c7e58fe91c0e00947ee8039000a00ec7538e6909264ffa01dc49527fe3b5a01cc07700021cbc99d86b4804b3fa4012817d025600ec7ee80010072041c02e8055005e18d4026405580560002026d21d28c612ac70d90852b1e03c201ccfdd000600940958001006a00e4002804d00aa016403a8e9680b304ac01d802f04c618d402c40758bd23e3a02ac00102560134002803b00a9013639e802a807300940be812b00763f74000804d0d6600e418f826d08e61774085403980021acc01a812b007600e4017944d04c6016690e84ab029605240a240398006046c01c8f8e809b3f746c9933b030e046a01cd44f02e9009601c8e4f00723a847ee800300720094002812b007601343018059025e421a02cc0050c7201d2026cf9b009a430201cc025000a3f7400080c30072000c095803b00b204bc7014059ab0e0164083802f048618d490e84ab144620a441192090126027c1408e2080b304ac01d871b04e200bc9f34039804a030c002812b00763f7401c80c71d4e01647374039800a04bc01c40c7892a00d42f480f51f01030e7038fdd004a0014173812b0076015430187ff00eb119c03a80cb06de090c9f6405580aa119c3ff804d1f3d027e16e82e3013e105c6d7409f856e38a46f387f31cc100e62ce8003006a00e406b8d8e8073000c74580391d35024e6f58df71ba6211c6d54025825600ec7ee80010006027c0499087267604bc0178df90c6a42fc90e848d0956009401a93872bb21e7c0ff80c32af100960128db8818717140ff80131ce1024e04f812b00763f7400080c300ba4cec097802f109a37e431a871b243a518c2559085252e053c0638e2101263952063c035028a052a049c73b0126161472840c39fba000c81b811b00060294083809382c61ceca0180930d05029691c90470516387a04fcfdd0ff2030c7ee80a502ca4ce40b191c308ea027a061c8691c4e3832052c4672089027e39d809f0a8e21043d094032671027e99c809388764c22017c03b0a3d00ae35c80050d6d004e3cf80130f2d009e06482831f2d00760e780f680033ebc397801d000a000495280ad24fe24d485485cf0056138401384ab23de487441982a3223a43644a2402780021cbc00e92a50056030c49a84e12bbe49fc05180ad004e1cfca6b402b80021cbc00e90a9000a00a409581532a4612ac08c40278056))) (q (q (ReplayFast.packedGroup 6 0x4de2005c59f0015016e70380598166009a02ad12d10861d1427a84cd0b81000e0018efc80a7000c795405180063f82026c0031fc5011e0018fe6808b000c83d40438166381a01ec0031aa9009e0018fdc8043000c84f401b80064042004c0ed0011000e00d84b90002000a00dc0b50007000c6ab40158a1a0724075400388da3fb400d80031c0d002601e8c0e800701840898015001248b47cc91570b72009c02f80030306286c13f859b02120082001c0df000601940104027a2ae002402f8009002a48b40138f990b72037c00180211fe2010c75083a11f35010e8ab84d71f3216e401085970281009e06f800300423fdc7b5828504964ff473f401580c2002400a81128013002400d8e0680130184013807f022612ac02284410776110c2e58c3b02260024013c027245a0182013c1130086009c03040438142011c06f8003004201cc0218285049601c2023c0450226110c2ed85cb0b72110405084ab00fe008432e804702f6286c13f8ff101be000c01092df10be55dc73d40478be613cc32d84cb0799010e06f8f868037021408980df00060b4c25c80bb0086006c441802101be000c01695dd218d010e3dd85f50042037c00190e30f3220943cf886f23fa124c325936b278a1dcc342401b9106008406f80032a4a0abc7f8801b21c500860108112807f14b41e640218042355a01ed2d3184500867f780611bc6018401f92b301be000c01084b9008a159c002950108da00f40268f9f00b2411201fc4b901be000c169802101750096169851b054e540413b8bc680433fbc050802100c212e4012894d00a212e406f800305a60014025894d24fa17940238063095e543c01f805b08b100fe11c90d90c1e087410d83390dfe0a7419540258042018401f80530972001403184af0102037c00182d3294e010c98784e709c24a3c442854b0a9e15442e7805d0cf20a8c9ec802508b209bc0e481da804b0204257930f251e139c442920300aa182401290b506764802021c7bb095e020490184b9000a018c06f800305a64fa40088055216a49ec9ee804308f2158ca60852303921adc3a282a325c64c7a02ac0050d2e4d3c88e823d0d960584164940f05460cdc1fd874b030a050a029c03f0042018406f800300a63fac0a38e0680a712e4028c00500924fa201fc02100c2525c9d384c90972037c00182d3000a12bc0294021814201846f18061004212e406f80032a4a0abc0028e57297e3e8a010c02101be000ca9282af007e0142010c4b9000a020406f800305a6008402a40519c1252fc7b4403fab1620a490488250f3212e406f800305a6549415784af0102143c002806300ea56f401f807704fe024c028808908b20efc281802b29de4a6c3a384b4812743bc3dd91ad242d0226157800500c612bc04082d32a0201441708459081e140c1f088330e8e1adc94c407790524824412879924420b741258de8807f053c01f407590524824412879905a6500c6f4824b035e0b72039c0df20d901c69fe8e7680c3037c7e5405985024ff202bc0190205011e2578063088e012c04092b724fa18749878431251e14dc7ae833b067e0434023405580c612bca9280810a424a3c34b84590a0620cc94d874523de1adc3f14043a16a069c0e181b5004a1572001c0031f5d0026022893700fe12ac290928f24063e648ab85cb0cb6060c2d0871f0331000e6ab80b11f96000c7e580a700110096270850d274d006e3cf886f026e510a004c113004a00240218fe90a4212ac35d801b1fdd010e73d8e070086253435d40439fe2192c2558495005a3d9cad3828f0f3e010c90a8d8f10de16e42218773001a4b7200dc937292e003ca7640098226009400d8008808743b4910401b9cf6381c00d8fea807b11b4865401b805a1aec4a694610bf900260048fef00364a843a58297013a10940c28c211c0e00b402e8595248600f43d79203008500f63d3837b09ce13849719494803700f4a5340099fde381c7f480550d5e43bca4b85d7129a01c400484e709c21cfc2ac87bf065e0e1400d82f71e96190a02ac09d00aa0164236805680b300b492184bd104a1e649108de304fe1ebc0a78ec309d244a42f085cf08c2450c3388009018222b400d405580c242cc016809d248612f441287992442378c761805902ba0152038cce5292d01862ca8843225a138439f92e30f7d01764f6855e80b300b46c7846d1ed9015e2cd90c280a31a5c88e928c804b00947d740298f461fd404c8573055e5062012cd571f9600a4053802480571784015403fa266381a012c0b1007e01440128e0680a3381c01f80510d7501562368e8e80a300b4249859d01ea4f8482390ef1d9d00fe35d803f1c0e253473d8f67005a0a3c2e6403f807e1aea026c46d1d01010e2368eda807f044c7f7803d8d5e525c49b85d7052e0034a3a94f1290100ae94d86e080533f2c0018ff0801312e400490428007000c2368fd71fda00ac014403b800a3fba015c6ab096248c430085090a0655d434d8d690ec6098472c864280531aac07c40279f32172c8ab807f2462017c1b880bc804b00b48ee8fbc80030094014805500560004013813b004a00a402a802b00024044013d0a90b9600fc22084e10076028c4a69203030a4a9405680270342000c02181072bc200f47c840438b2a575a01ed5e11072576201dc1850e86) (ReplayFast.packedGroup 6 0x4984099828b00a243047ab879f0f3a029c28c91fd22161cd4358894d0069004600787af00160004001801105a600649ac87970f464844866802921810066001906b007241b2008c00f001602e4001901f1e62400c80c815b2041003e000804f00221e5c3d18019001e000c02891030041003e00c80110f2e1e8c000800f004302e4010400f9bc6006400887970f461ebc005800100620b4c908805100ea02940398651039e003c034801b006f09dcab5401980221e5c3d180010b4602e403a8018804b00940229002804b4844836846b219500667d78015a4223fc2008c7af001600049ae808d26b241946f18f9b050602e480c400b8002169402d800b00320094008818f00de1e943cc8015006e3d5200ac0010016016c00c80250022063c03787a50f32169400a81790096378c7de815d00860232025c5a5002a05e40688054802b169489688430dee149c041800100b60064012806901a2005427a86d10da655f49c7401580160064862849f00b600948668011033e05c42d2912d010600040c7801506c2012c251908d08ca432405c894d203e3e8415b82830496026a025c409017201ac80f80651f4100962d284a7000601d40388f5480230064005805b0b4a0004027802500223d5401b87970f46440c79140378f5e023413f803726b23cdc7a081850e96017201bc03709fa3d046f18f2080231694068912d02e2210c6c093650dee1dbc3918011019a421427a844300964b8c862404b8e462b540ae804b02f23fba025d2e3208d00967ab90cd218e05e40b88d8126ca41243b790850095006600585a5000203440048063225a210c37b80b900ce1e5c3d1806f031e4d9406684f526ca004422185b9019a00642d2912d1b021c8c00488430dee020c03486d50b9616bc01295c11fe101be87c80970942431a033d0e31f5d018e004800b00b60004027803100a24984791400b80b60004027803101a202e40058f3100c63d5400492611ead018e05c8f31094a169403a932900c63d5cad98f52801712942d28521010644b40b8884326c653a400593eb0dee13848eb8011003211bc2d7844280b700c40a8805b010d018e8f782e680b700043cb87a300ae016c030c0091fe1016e00087970f46015c2d28fef00ea3fc202bc04f22060642029d1031f5d0146863807d1ead00e601c90028097057456a4043851a3d9a01ac043009200d2012cd612016119480e40098cba016c042804b000a0a9c28d80271ece3ebc954879f0f3647f49048795016e355c027824b03e6444ca0082af0562103c02882771fda00942df84c10cd21e040044051804e256c35485a50386073c5798fe91706057c03f404b80b6000c002804b005e3fa46ab8faf0516438c3cf91fd021e2182025c0050006012c02d8061004e355c7d7894d0b4a027c84c804f005a0a2c8718fed1e5a3b5c3cb879b04a602fc0a8807d0f4643c43ca87b900de03fc7f58441081e045c0c7925903e2023c2ac8ee68087010c3cf879d23fa442c055866880874c8c031400380063f2a010d01b27363cc200dcd9921863d4c13290bc8007000c0218027004202dc00d404588d64072010c0210121006e00d8d5680873f2c7eb802f08be355a020d2cd1f5d00be05b8026800b02e401340039f96000c0178005007b01cc053402f9dae010c0018005094e19440228051008242ec26c803d005e14540748f508083010403480730ca211aca35811121790146001804d800a129c0399528808b010c00180a3000a01cc328809508be38ec050846b00ce394a021c003000a02dc6ab40418a2e00f626c803d26d100be017803d8b2a01d2001cfcb1fde0004001801b88d63fb2001c003003600862d1895a8037000402d808500d24b3415940039dae006c000803d0086000c0208a270b7a430a001c001008600f4001804509b20134010901a809b289c2dc84d903ea01a46cb80811f39011601e801b2175010e01e80030166394201ec03d00f2006c7f4403d8086000a014c4d900430a2c08240038006014400d800108d60134027845f004210ac26c8517093e01ec02287350b324ad42568601246211dc41d84fb0c9200a200dc01b00021694235895b1fd9006e001800100b6006c028828b00fa04740c7845f008a015c9b2805280374b3400d40019aae02dc9ea80010079029e2d18bda814b01cc328953f001f24dca5a800f00ef00142d185a5094e01cc328928f081201dc0568005094e01cc32885d7014901de03980770ca200142538607014e02b621f84430092008a053c5e124aa4b8c69084cf2b49003633c80230882003422984cf25c61c9c8a040a5897e1af406d40a381660012050c0b90009027e25385a500e3020c42180990cae01c2048c95b100a003430084a703aa073c048409da632542a033c4a70c02019c40240998106149c1e640238996008a049c4bf0ed601dc19e916480570124251950b0886139401540898a4e020c1e6863302ed008e26f802309e5002e400865f00150206133825e807f129401f406ba33a218202fc94d00d6017a014c49f005101fe07e80ae80ef12140df407584460012039c6a5000901c62738c3a80d72534025806b0882218428185e709e500ce01994d480cb092c02784a1056e0a0c3eb4063a442478468b4061816e000202fc4a310c2012c03584410ba6132428683410c1e)) (q (ReplayFast.packedGroup 5 0x9a000ce7b00b2381c01380b9000200b40038005005e000c0058fe91dae3ebc90887a50f32533c49f8f2c800f00bc6ab802f00061294003800b005a00243d2879901723b5c7d7818901123ef4a668f2c8013015c00240078012001c80f800d259a41aa006c007005e0034001800b14863c3a003c027000e0014325800d005e000c007912909d216e49078801045a1cc40a78fbd05220d5a007c0091f5e4b347e54009800a1284017800b056e3fbc145887d1a463fbc00295c10b720034894800509420adc145887d05a600bc6ba8009277d003601380b9005e000c005800d001e348c6cd8d61001224fc14586670115003e006802f000a000c005802d001e3c3c80f893f2422534c7aa400f805a013c0078004801b00140178d95217e184480c4009800a00bc0098d60800b3fc40048fef1fe20054017803d0007355c00280031fde013c0169261002d00160028007001a43bc7e5400d801a00147e5400d9fd6001c9018011004e00ac7f684651fad00160058ed7001a00147f58011805a0042002c005000612840628017056e21f414182e71ece04944e3845f0aea3f5a00bc0051f5d00467f495331e5900367f5800b1dae000c02084a1056e21f4016804f24c20b4c0068f2d1fde0b9c0bc85a5004d003690887a509420adc43e8813005a013c93082d31fde09fc01682e7009e10ac8ed86490e9651dc2dc843d09ae1c542ca80ee800f002c76b40039aae3fc40058003001a00640398011000e3c2c7a890ef009a430c85d815900ea378c0d481cf017200da003c011003201cc00684a7005a002c0038ebb2a6654a4784400780220064328800d094e000c01690ef00424a3c00f8017000e4e2400d801d1e5a54cc2329086803b01242538075003a114a010c4870032000c00690ef0022129c039804d0b6a027403a84090e4e06a403640118006003400c8651094e020c1e6852f0a6254d400c8651001a129c04c8010803300247f74015808e0036004803a8017009c05c800b0002013c018800d001f49847d7400d80c2002e0058fe9001a003c29681a5094a168c2c7800126ba1e5c3d18083014e02e41f38015276e407a00ac0830a5a12942c783e7007e4ca433592e9004a528c22140118106129c00180730ca20f343708023087d0036000935d0f2e1e8c007800b01a202e47f7800d002a0044810401580024d743cb87a30029003604184a7000601d4039865103b201dc052928f0cf252d4298800d012500460278052801f02e4008800f0016034403d8019203e3cc480c80090a324d7481087970932402c02f80331ee900660078fef0022003c3d7800b0002013c03480310012) (ReplayFast.packedGroup 0 0x10152))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29472 : (runProg 6 (evenMask 217) (s29472,get4 s29472 0) p29472).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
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
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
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
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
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
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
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
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h56 h72 h80 h85 h102 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6421 u21 21) u44 44) u85 85) u108 108)
  have u89 := (R (R (R (R Z6422 u21 21) u44 44) u85 85) u108 108)
  have u59 := (R (R (R (R Z6423 u21 21) u44 44) u85 85) u108 108)
  have u123 := (R (R (R (R Z6424 u21 21) u44 44) u85 85) u108 108)
  have u64 := (R (R (R (R (R Z7617 u21 21) u44 44) u85 85) u108 108) u128 128)
  have good : Claims4 f s29472 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3602,Z7644,(R u1 Z3 1)⟩,⟨Z916,Z4652,Z916,Z916⟩,⟨(R u91 Z1590 91),(R Z5408 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2626,(R (R Z6961 u21 21) u85 85),Z2626,Z2626⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3864,Z7772,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1106,Z4949,Z1106,Z1106⟩,⟨(R u101 Z1898 101),Z5636,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2805 u102 102),(R (R Z7103 u21 21) u85 85),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u27 Z522 27),Z4184,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u72 Z1244 72),Z5107,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R (R Z2195 u44 44) u59 59),Z6721,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,⟨Z2998,Z7267,Z2998,Z2998⟩⟩,⟨⟨(R u80 Z711 80),Z4400,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R (R Z1495 u85 85) u89 89),Z5206,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2421,Z6850,Z2421,Z2421⟩,⟨(R u64 Z3280 64),(R (R Z7515 u44 44) u108 108),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3670,(R (R Z7671 u44 44) u108 108),(R u65 Z29 65)⟩,⟨Z935,Z4684,Z935,Z935⟩,⟨Z1643,Z5452,Z1643,Z1643⟩,⟨Z2656,(R (R Z6985 u44 44) u108 108),Z2656,Z2656⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4054,(R (R Z7798 u44 44) u108 108),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1141,Z5000,Z1141,Z1141⟩,⟨(R u37 Z1974 37),Z5699,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2858,(R (R Z7152 u44 44) u108 108),Z2858,Z2858⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4242,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1351,Z5127,Z1351,Z1351⟩,⟨(R u101 Z2304 101),Z6756,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3137 121),(R (R Z7313 u44 44) u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u80 Z752 80),(R Z4456 u56 56),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1512,(R Z5264 u56 56),Z1512,Z1512⟩,⟨(R u80 Z2465 80),Z6870,(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3380,(R (R Z7549 u44 44) u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3749,(R (R Z7712 u44 44) u108 108),(R u65 Z66 65)⟩,⟨Z985,Z4724,Z985,Z985⟩,⟨(R (R Z1760 u100 100) u102 102),Z5514,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2695,Z7006,Z2695,Z2695⟩⟩,⟨⟨(R u1 Z417 1),Z4110,(R (R Z7821 u44 44) u108 108),(R u1 Z417 1)⟩,⟨Z1184,Z5058,Z1184,Z1184⟩,⟨(R u72 Z2057 72),Z5752,(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨(R u57 Z2923 57),Z7186,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z654,Z4292,Z654,Z654⟩,⟨(R u91 Z1390 91),Z5158,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2350 u38 38),Z6795,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3193,(R (R Z7355 u44 44) u108 108),Z3193,Z3193⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4524,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1532,(R Z5309 u56 56),Z1532,Z1532⟩,⟨Z2557,Z6901,Z2557,Z2557⟩,⟨Z3456,(R (R Z7584 u21 21) u85 85),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3811,Z7744,(R u65 Z126 65)⟩,⟨Z1022,(R Z4917 u56 56),Z1022,Z1022⟩,⟨(R u36 Z1824 36),(R Z5583 u56 56),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2771,Z7029,Z2771,Z2771⟩⟩,⟨⟨Z488,Z4144,Z488,Z488⟩,⟨(R (R Z1226 u8 8) u56 56),Z5083,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2148,Z5850,Z2148,Z2148⟩,⟨(R u57 Z2951 57),Z7234,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z690,Z4344,Z690,Z690⟩,⟨(R u91 Z1424 91),(R Z5183 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2380 u102 102),(R (R Z6822 u44 44) u108 108),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R Z3237 u59 59),(R (R Z7491 u21 21) u85 85),(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨(R u65 Z866 65),Z4598,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1550,Z5358,Z1550,Z1550⟩,⟨Z2584,Z6926,Z2584,Z2584⟩,⟨Z3563,(R (R Z7607 u21 21) u85 85),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3615,Z7652,(R u1 Z15 1)⟩,⟨Z922,Z4662,Z922,Z922⟩,⟨(R u91 Z1597 91),(R Z5414 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2636,(R (R Z6965 u21 21) u85 85),Z2636,Z2636⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3875,(R (R Z7777 u44 44) u108 108),(R (R Z270 u8 8) u38 38)⟩,⟨Z1110,Z4983,Z1110,Z1110⟩,⟨(R u101 Z1903 101),Z5650,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2830 u56 56),Z7118,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u91 Z544 91),Z4202,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1249,Z5113,Z1249,Z1249⟩,⟨Z2214,Z6727,Z2214,Z2214⟩,⟨(R (R (R Z3099 u108 108) u123 123) u128 128),(R (R Z7272 u44 44) u108 108),(R (R (R Z3099 u108 108) u123 123) u128 128),(R (R (R Z3099 u108 108) u123 123) u128 128)⟩⟩,⟨⟨Z716,Z4414,Z716,Z716⟩,⟨Z1500,(R Z5231 u56 56),Z1500,Z1500⟩,⟨Z2429,(R (R Z6856 u44 44) u108 108),Z2429,Z2429⟩,⟨(R u64 (R Z3288 u56 56) 64),Z7525,(R u64 (R Z3288 u56 56) 64),(R u64 (R Z3288 u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3694,Z7680,(R u65 Z34 65)⟩,⟨(R u27 Z945 27),Z4692,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1654 u128 128),Z5462,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u36 Z2663 36),Z6990,(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4072,Z7803,(R u80 (R u72 Z388 72) 80)⟩,⟨(R Z1145 u85 85),Z5037,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1988 101),Z5705,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2891,Z7158,Z2891,Z2891⟩⟩,⟨⟨(R u80 Z596 80),Z4250,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R Z1355 u89 89),Z5133,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u101 Z2313 101),Z6762,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3144 121),(R (R Z7323 u21 21) u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u80 Z757 80),Z4470,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1516,Z5290,Z1516,Z1516⟩,⟨(R u57 Z2490 57),Z6879,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3386,(R (R Z7568 u21 21) u85 85),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3757,(R (R Z7716 u44 44) u108 108),(R u65 Z70 65)⟩,⟨Z1000,Z4732,Z1000,Z1000⟩,⟨(R u36 Z1773 36),Z5529,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2700,Z7012,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z443 65),Z4122,(R (R Z7827 u44 44) u108 108),(R u65 Z443 65)⟩,⟨(R Z1196 u85 85),Z5065,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u121 Z2093 121),Z5814,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2931 121),Z7207,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z668,Z4304,Z668,Z668⟩,⟨(R u27 Z1396 27),Z5170,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2355 u38 38),Z6800,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3203,Z7372,Z3203,Z3203⟩⟩,⟨⟨(R u80 Z815 80),Z4532,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1538,Z5327,Z1538,Z1538⟩,⟨Z2568,Z6908,Z2568,Z2568⟩,⟨Z3495,(R (R Z7589 u21 21) u85 85),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z141,Z3818,(R (R Z7750 u44 44) u108 108),Z141⟩,⟨Z1029,Z4923,Z1029,Z1029⟩,⟨(R u36 Z1831 36),Z5592,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z7046 u44 44) u108 108),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z497,Z4156,Z497,Z497⟩,⟨Z1231,Z5089,Z1231,Z1231⟩,⟨Z2161,Z5854,Z2161,Z2161⟩,⟨(R u57 Z2955 57),Z7244,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z697 u16 16),(R Z4356 u56 56),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u91 Z1429 91),(R Z5188 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2386,(R (R Z6832 u44 44) u108 108),Z2386,Z2386⟩,⟨(R (R Z3259 u123 123) u128 128),(R (R Z7495 u21 21) u85 85),(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨Z894,(R Z4608 u56 56),Z894,Z894⟩,⟨(R u27 Z1558 27),(R Z5369 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2588,(R (R Z6946 u21 21) u85 85),Z2588,Z2588⟩,⟨Z3569,(R (R (R (R Z7612 u21 21) u44 44) u85 85) u108 108),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R (R Z7660 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z927,Z4667,Z927,Z927⟩,⟨Z1608,Z5431,Z1608,Z1608⟩,⟨(R Z2644 u123 123),Z6972,(R Z2644 u123 123),(R Z2644 u123 123)⟩⟩,⟨⟨(R u72 Z287 72),Z3883,Z7782,(R u72 Z287 72)⟩,⟨Z1115,(R Z4987 u56 56),Z1115,Z1115⟩,⟨(R u37 Z1960 37),Z5674,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2839,Z7129,Z2839,Z2839⟩⟩,⟨⟨(R u91 Z557 91),Z4220,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1329 u25 25),Z5119,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R (R Z2221 u108 108) u123 123),Z6743,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨(R (R (R Z3103 u108 108) u123 123) u128 128),(R (R Z7276 u44 44) u108 108),(R (R (R Z3103 u108 108) u123 123) u128 128),(R (R (R Z3103 u108 108) u123 123) u128 128)⟩⟩,⟨⟨Z738,Z4428,Z738,Z738⟩,⟨Z1504,Z5242,Z1504,Z1504⟩,⟨Z2433,Z6860,Z2433,Z2433⟩,⟨Z3341,Z7536,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,Z7691,(R u1 Z40 1)⟩,⟨(R u27 Z956 27),Z4704,(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5493,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2677,Z6995,Z2677,Z2677⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z4088,Z7808,(R u80 (R u72 Z393 72) 80)⟩,⟨Z1154,Z5042,Z1154,Z1154⟩,⟨(R u101 Z1998 101),Z5736,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2907 u128 128),Z7176,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u80 Z608 80),Z4258,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u27 Z1365 27),Z5137,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z2322 101),Z6769,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3158,(R (R Z7336 u44 44) u108 108),Z3158,Z3158⟩⟩,⟨⟨Z764,Z4490,Z764,Z764⟩,⟨Z1520,Z5295,Z1520,Z1520⟩,⟨(R u121 Z2525 121),Z6891,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3432,(R (R Z7572 u21 21) u85 85),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3783,(R (R Z7734 u44 44) u108 108),(R u1 Z92 1)⟩,⟨Z1006,Z4907,Z1006,Z1006⟩,⟨(R Z1812 u100 100),(R Z5568 u56 56),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u101 Z2729 101),(R (R Z7017 u44 44) u108 108),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z459,Z4132,Z7835,Z459⟩,⟨(R Z1200 u85 85),Z5070,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u121 Z2106 121),(R Z5839 u56 56),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2940 121),(R (R Z7217 u21 21) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z676,Z4320,Z676,Z676⟩,⟨(R u27 Z1400 27),(R Z5174 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2362,(R (R Z6808 u21 21) u85 85),Z2362,Z2362⟩,⟨(R Z3207 u128 128),(R (R Z7378 u44 44) u108 108),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u80 Z819 80),Z4542,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1542,Z5340,Z1542,Z1542⟩,⟨Z2574,Z6913,Z2574,Z2574⟩,⟨Z3512,(R (R Z7593 u21 21) u85 85),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3825,Z7755,(R u72 Z173 72)⟩,⟨Z1035,Z4931,Z1035,Z1035⟩,⟨(R u37 Z1880 37),Z5596,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2790,Z7089,Z2790,Z2790⟩⟩,⟨⟨Z507,Z4168,Z507,Z507⟩,⟨Z1236,Z5096,Z1236,Z1236⟩,⟨(R Z2165 u108 108),(R Z5865 u56 56),(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u121 Z2975 121),Z7257,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u80 Z701 80),Z4364,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R (R Z1469 u21 21) u25 25),Z5192,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨Z2401,Z6839,Z2401,Z2401⟩,⟨(R u64 Z3265 64),Z7503,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z904,Z4620,Z904,Z904⟩,⟨(R u27 Z1565 27),(R Z5399 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2592,Z6951,Z2592,Z2592⟩,⟨Z3575,(R (R (R (R Z7616 u21 21) u44 44) u85 85) u108 108),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R (R Z7667 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z931,Z4676,Z931,Z931⟩,⟨(R u64 Z1624 64),Z5441,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2649,Z6978,Z2649,Z2649⟩⟩,⟨⟨(R Z323 u8 8),Z3892,Z7789,(R Z323 u8 8)⟩,⟨Z1137,Z4995,Z1137,Z1137⟩,⟨(R u37 Z1970 37),Z5690,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2850,Z7140,Z2850,Z2850⟩⟩,⟨⟨(R Z586 u16 16),Z4230,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1344,(R Z5123 u56 56),Z1344,Z1344⟩,⟨(R u37 Z2285 37),(R (R Z6751 u21 21) u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z3118 57),(R (R Z7307 u21 21) u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z745 u16 16),Z4444,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1508,Z5252,Z1508,Z1508⟩,⟨(R u64 Z2438 64),(R (R Z6865 u44 44) u108 108),(R u64 Z2438 64),(R u64 Z2438 64)⟩,⟨Z3373,Z7544,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3724,Z7699,(R u1 Z45 1)⟩,⟨(R u91 Z977 91),(R Z4716 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1712,(R Z5505 u56 56),Z1712,Z1712⟩,⟨Z2684,Z7001,Z2684,Z2684⟩⟩,⟨⟨(R u80 (R u72 Z399 72) 80),Z4100,Z7815,(R u80 (R u72 Z399 72) 80)⟩,⟨Z1167,Z5049,Z1167,Z1167⟩,⟨Z2011,(R Z5748 u56 56),Z2011,Z2011⟩,⟨(R Z2911 u128 128),Z7180,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z640,Z4272,Z640,Z640⟩,⟨(R u91 Z1380 91),(R Z5144 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2341,Z6773,Z2341,Z2341⟩,⟨(R u64 Z3174 64),Z7347,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u80 Z807 80),Z4504,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1527,Z5300,Z1527,Z1527⟩,⟨Z2541,Z6895,Z2541,Z2541⟩,⟨Z3441,(R (R Z7578 u21 21) u85 85),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3789,Z7739,(R u65 Z116 65)⟩,⟨Z1014,Z4913,Z1014,Z1014⟩,⟨Z1817,Z5572,Z1817,Z1817⟩,⟨(R u101 Z2740 101),Z7022,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z475,Z4136,Z475,Z475⟩,⟨Z1206,Z5075,Z1206,Z1206⟩,⟨Z2135,Z5844,Z2135,Z2135⟩,⟨(R u57 Z2947 57),(R (R Z7221 u21 21) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z680,Z4328,Z680,Z680⟩,⟨(R u27 Z1404 27),Z5178,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2374,(R (R Z6812 u21 21) u85 85),Z2374,Z2374⟩,⟨Z3211,Z7383,Z3211,Z3211⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4550,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1546,Z5349,Z1546,Z1546⟩,⟨Z2580,Z6922,Z2580,Z2580⟩,⟨Z3546,(R (R Z7599 u21 21) u85 85),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3858,Z7764,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1039,Z4939,Z1039,Z1039⟩,⟨(R u101 Z1894 101),Z5630,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2800 u102 102),(R (R Z7099 u21 21) u85 85),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z511,(R Z4176 u56 56),Z511,Z511⟩,⟨Z1240,Z5102,Z1240,Z1240⟩,⟨(R Z2169 u108 108),(R Z5871 u56 56),(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u121 Z2979 121),Z7261,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z707,Z4380,Z707,Z707⟩,⟨Z1477,Z5202,Z1477,Z1477⟩,⟨Z2414,Z6844,Z2414,Z2414⟩,⟨(R u64 Z3271 64),Z7507,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨Z910,Z4640,Z910,Z910⟩,⟨(R u91 Z1580 91),Z5403,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2618 u59 59),Z6956,(R Z2618 u59 59),(R Z2618 u59 59)⟩,⟨Z3589,(R (R Z7628 u21 21) u85 85),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3603,(R (R Z7645 u44 44) u108 108),(R u1 Z6 1)⟩,⟨Z918,Z4656,Z918,Z918⟩,⟨(R u91 Z1591 91),Z5409,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2627,(R (R Z6962 u21 21) u85 85),Z2627,Z2627⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3866,Z7773,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1107,Z4967,Z1107,Z1107⟩,⟨(R u101 Z1899 101),Z5644,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2806,Z7113,Z2806,Z2806⟩⟩,⟨⟨(R u27 Z524 27),Z4186,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1245,Z5110,Z1245,Z1245⟩,⟨Z2207,Z6723,Z2207,Z2207⟩,⟨Z3052,Z7268,Z3052,Z3052⟩⟩,⟨⟨(R u80 Z712 80),(R Z4406 u56 56),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R Z1496 u89 89),(R Z5218 u56 56),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2424,Z6851,Z2424,Z2424⟩,⟨(R u64 Z3283 64),Z7519,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3689,Z7673,(R u65 Z31 65)⟩,⟨Z936,Z4686,Z936,Z936⟩,⟨(R u80 Z1644 80),Z5457,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u36 Z2657 36),Z6986,(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4058,(R (R Z7799 u44 44) u108 108),(R u80 (R u72 Z384 72) 80)⟩,⟨(R Z1142 u85 85),(R Z5008 u56 56),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1985 101),Z5700,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2886,(R (R Z7153 u44 44) u108 108),Z2886,Z2886⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4244,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1352,Z5129,Z1352,Z1352⟩,⟨(R u101 Z2307 101),(R (R Z6757 u44 44) u108 108),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3138 121),(R (R Z7320 u21 21) u85 85),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u80 Z753 80),Z4460,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1513,Z5278,Z1513,Z1513⟩,⟨(R u80 Z2470 80),Z6872,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3382,(R (R Z7550 u44 44) u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3750,(R (R Z7713 u44 44) u108 108),(R u65 Z67 65)⟩,⟨Z989,Z4726,Z989,Z989⟩,⟨(R (R Z1761 u100 100) u102 102),Z5516,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2696 u100 100),(R (R Z7009 u44 44) u108 108),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u65 Z434 65),Z4112,(R (R Z7823 u44 44) u108 108),(R u65 Z434 65)⟩,⟨Z1193,Z5059,Z1193,Z1193⟩,⟨(R (R Z2058 u100 100) u102 102),(R Z5798 u56 56),(R (R Z2058 u100 100) u102 102),(R (R Z2058 u100 100) u102 102)⟩,⟨(R u57 Z2924 57),(R (R Z7202 u21 21) u85 85),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z663,Z4296,Z663,Z663⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5165,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R Z2351 u38 38),Z6796,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3194,(R (R Z7363 u44 44) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4526,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1533,Z5310,Z1533,Z1533⟩,⟨Z2558,Z6905,Z2558,Z2558⟩,⟨Z3460,(R (R Z7585 u21 21) u85 85),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3814,Z7745,(R u65 Z127 65)⟩,⟨Z1025,Z4918,Z1025,Z1025⟩,⟨(R u36 Z1825 36),Z5587,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7032,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z491,Z4146,Z491,Z491⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5084 u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2150,Z5851,Z2150,Z2150⟩,⟨(R u57 Z2952 57),Z7238,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z691,Z4346,Z691,Z691⟩,⟨(R u91 Z1425 91),Z5184,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2381 u102 102),Z6823,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3251,(R (R Z7492 u21 21) u85 85),Z3251,Z3251⟩⟩,⟨⟨(R u65 Z872 65),Z4600,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1551,Z5360,Z1551,Z1551⟩,⟨Z2585,Z6927,Z2585,Z2585⟩,⟨Z3564,(R (R Z7608 u21 21) u85 85),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3616,(R (R Z7653 u44 44) u108 108),(R u1 Z18 1)⟩,⟨Z924,Z4664,Z924,Z924⟩,⟨(R u91 Z1598 91),Z5415,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2639,(R (R Z6966 u21 21) u85 85),Z2639,Z2639⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3879,(R (R Z7778 u44 44) u108 108),(R (R Z271 u8 8) u38 38)⟩,⟨Z1111,Z4984,Z1111,Z1111⟩,⟨(R (R u101 Z1904 101) u102 102),Z5656,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R Z2831 u56 56),Z7119,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u91 Z548 91),Z4206,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1307,Z5115,Z1307,Z1307⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z6735 u21 21) u85 85),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨(R (R Z3100 u123 123) u128 128),(R (R Z7273 u44 44) u108 108),(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩,⟨⟨Z717,Z4416,Z717,Z717⟩,⟨Z1501,Z5235,Z1501,Z1501⟩,⟨Z2430,Z6857,Z2430,Z2430⟩,⟨Z3321,Z7526,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z35,Z3696,Z7683,Z35⟩,⟨(R u27 Z947 27),(R Z4696 u56 56),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5463,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u36 Z2667 36),Z6992,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u72 Z389 72),Z4076,Z7804,(R u72 Z389 72)⟩,⟨(R Z1146 u85 85),(R Z5038 u56 56),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1995 101),(R Z5721 u56 56),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2892,Z7163,Z2892,Z2892⟩⟩,⟨⟨(R u80 Z602 80),Z4252,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R Z1356 u89 89),(R Z5134 u56 56),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u101 Z2316 101),Z6765,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3149 121),(R (R Z7324 u21 21) u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u80 Z758 80),Z4472,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1517,Z5292,Z1517,Z1517⟩,⟨(R u57 Z2499 57),Z6887,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3390,(R (R Z7569 u21 21) u85 85),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,Z7719,(R u65 Z71 65)⟩,⟨Z1001,Z4904,Z1001,Z1001⟩,⟨Z1791,Z5535,Z1791,Z1791⟩,⟨(R u37 Z2703 37),Z7013,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u65 Z447 65),Z4124,(R (R Z7828 u44 44) u108 108),(R u65 Z447 65)⟩,⟨(R Z1197 u85 85),Z5066,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u121 Z2096 121),(R Z5819 u56 56),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2932 121),(R (R Z7208 u44 44) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z669,Z4308,Z669,Z669⟩,⟨(R u27 Z1397 27),Z5171,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2356,Z6804,Z2356,Z2356⟩,⟨Z3204,Z7374,Z3204,Z3204⟩⟩,⟨⟨(R u80 Z816 80),Z4536,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1539,Z5328,Z1539,Z1539⟩,⟨Z2570,Z6909,Z2570,Z2570⟩,⟨Z3508,(R (R (R (R Z7590 u21 21) u44 44) u85 85) u108 108),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z155,Z3820,(R (R Z7751 u44 44) u108 108),Z155⟩,⟨Z1030,Z4924,Z1030,Z1030⟩,⟨(R u36 Z1834 36),Z5593,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2780,(R (R Z7082 u21 21) u85 85),Z2780,Z2780⟩⟩,⟨⟨Z501,Z4162,Z501,Z501⟩,⟨Z1232,Z5090,Z1232,Z1232⟩,⟨Z2162,(R Z5857 u56 56),Z2162,Z2162⟩,⟨(R u57 Z2956 57),Z7248,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u80 Z698 80),Z4358,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u91 Z1430 91),(R Z5189 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2388,Z6833,Z2388,Z2388⟩,⟨(R (R Z3260 u123 123) u128 128),(R (R Z7496 u21 21) u85 85),(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨Z896,Z4612,Z896,Z896⟩,⟨(R u27 Z1559 27),Z5370,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2589,Z6948,Z2589,Z2589⟩,⟨Z3570,(R (R (R (R Z7613 u21 21) u44 44) u85 85) u108 108),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,Z7661,(R u65 Z22 65)⟩,⟨Z928,Z4668,Z928,Z928⟩,⟨(R u64 Z1615 64),Z5432,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R Z2645 u123 123),Z6973,(R Z2645 u123 123),(R Z2645 u123 123)⟩⟩,⟨⟨(R Z298 u102 102),Z3884,Z7783,(R Z298 u102 102)⟩,⟨Z1132,Z4989,Z1132,Z1132⟩,⟨(R u37 Z1961 37),Z5675,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2840,Z7132,Z2840,Z2840⟩⟩,⟨⟨(R u91 Z558 91),Z4224,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1330 u25 25),Z5120,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R Z2222 u123 123),Z6744,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨Z3105,Z7278,Z3105,Z3105⟩⟩,⟨⟨Z739,Z4436,Z739,Z739⟩,⟨Z1505,Z5244,Z1505,Z1505⟩,⟨Z2434,Z6861,Z2434,Z2434⟩,⟨Z3352,(R (R Z7539 u44 44) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3718,Z7693,(R u1 Z41 1)⟩,⟨(R u91 Z964 91),(R Z4710 u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5495 u56 56),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2678,Z6996,Z2678,Z2678⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4094,Z7809,(R u80 (R u72 Z394 72) 80)⟩,⟨Z1155,Z5044,Z1155,Z1155⟩,⟨(R u101 Z1999 101),Z5737,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2908,Z7177,Z2908,Z2908⟩⟩,⟨⟨Z621,Z4264,Z621,Z621⟩,⟨(R u27 Z1374 27),Z5139,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2325,Z6770,Z2325,Z2325⟩,⟨(R u64 Z3170 64),Z7339,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z770,Z4492,Z770,Z770⟩,⟨Z1522,Z5296,Z1522,Z1522⟩,⟨(R u121 Z2529 121),Z6892,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3433,(R (R Z7573 u21 21) u85 85),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3784,Z7735,(R u1 Z99 1)⟩,⟨Z1008,Z4908,Z1008,Z1008⟩,⟨(R Z1813 u100 100),Z5569,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u101 Z2732 101),(R (R Z7018 u44 44) u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z471,Z4133,Z7838,Z471⟩,⟨Z1201,Z5071,Z1201,Z1201⟩,⟨(R u121 Z2109 121),Z5840,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2942 121),(R (R Z7218 u21 21) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z677,Z4322,Z677,Z677⟩,⟨(R u27 Z1401 27),Z5175,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2367,(R (R Z6809 u21 21) u85 85),Z2367,Z2367⟩,⟨(R Z3208 u128 128),(R (R Z7379 u44 44) u108 108),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4544,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨Z1543,Z5341,Z1543,Z1543⟩,⟨Z2577,Z6918,Z2577,Z2577⟩,⟨Z3515,(R (R Z7595 u21 21) u85 85),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3830,Z7757,(R u72 Z184 72)⟩,⟨Z1036,Z4932,Z1036,Z1036⟩,⟨(R u37 Z1881 37),Z5601,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2792,(R (R Z7095 u21 21) u85 85),Z2792,Z2792⟩⟩,⟨⟨Z508,Z4170,Z508,Z508⟩,⟨(R u72 Z1237 72),(R Z5098 u56 56),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R Z2166 u108 108),Z5866,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2976 121),(R (R Z7258 u44 44) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z702,Z4368,Z702,Z702⟩,⟨(R Z1470 u25 25),Z5195,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2403,Z6840,Z2403,Z2403⟩,⟨(R u64 Z3267 64),Z7504,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z905,Z4624,Z905,Z905⟩,⟨(R u27 Z1570 27),Z5400,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2593,(R (R Z6952 u44 44) u108 108),Z2593,Z2593⟩,⟨Z3577,(R (R Z7618 u21 21) u85 85),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3642,(R (R Z7668 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z932,(R Z4678 u56 56),Z932,Z932⟩,⟨(R Z1627 u16 16),Z5443,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u36 Z2650 36),Z6979,(R u36 Z2650 36),(R u36 Z2650 36)⟩⟩,⟨⟨(R Z324 u8 8),Z3915,Z7791,(R Z324 u8 8)⟩,⟨Z1138,Z4996,Z1138,Z1138⟩,⟨(R u37 Z1971 37),Z5691,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2853,Z7143,Z2853,Z2853⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4232,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1347,Z5124,Z1347,Z1347⟩,⟨(R u37 Z2287 37),Z6753,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z3123 57),Z7309,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R Z747 u16 16),Z4446,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1509,Z5253,Z1509,Z1509⟩,⟨(R u64 Z2443 64),(R (R Z6866 u44 44) u108 108),(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨Z3375,(R (R Z7546 u44 44) u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3742,Z7701,(R u65 Z63 65)⟩,⟨(R u91 Z979 91),(R Z4718 u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u36 Z1726 36),Z5506,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2686,(R (R Z7002 u44 44) u108 108),Z2686,Z2686⟩⟩,⟨⟨(R u72 Z402 72),Z4104,(R (R Z7818 u44 44) u108 108),(R u72 Z402 72)⟩,⟨(R Z1174 u21 21),(R Z5052 u56 56),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u36 Z2016 36),(R Z5749 u56 56),(R u36 Z2016 36),(R u36 Z2016 36)⟩,⟨(R u57 Z2915 57),(R (R Z7181 u44 44) u108 108),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z642,Z4280,Z642,Z642⟩,⟨(R u91 Z1381 91),Z5145,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2342,Z6774,Z2342,Z2342⟩,⟨Z3178,Z7349,Z3178,Z3178⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4508,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨Z1528,Z5304,Z1528,Z1528⟩,⟨Z2547,Z6896,Z2547,Z2547⟩,⟨Z3443,(R (R Z7579 u21 21) u85 85),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3791,(R (R Z7741 u44 44) u108 108),(R u65 Z117 65)⟩,⟨Z1016,Z4914,Z1016,Z1016⟩,⟨(R u36 Z1819 36),Z5578,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2748 u85 85),Z7023,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z478,Z4138,Z478,Z478⟩,⟨Z1212,Z5077,Z1212,Z1212⟩,⟨(R Z2139 u44 44),(R Z5847 u56 56),(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u57 Z2948 57),(R (R Z7223 u21 21) u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z681,Z4334,Z681,Z681⟩,⟨(R u91 Z1421 91),(R Z5179 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2376 u102 102),(R (R Z6813 u21 21) u85 85),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u64 Z3214 64),Z7384,(R u64 Z3214 64),(R u64 Z3214 64)⟩⟩,⟨⟨(R u80 Z826 80),Z4552,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨Z1547,Z5352,Z1547,Z1547⟩,⟨Z2581,Z6923,Z2581,Z2581⟩,⟨Z3548,(R (R Z7601 u21 21) u85 85),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3859,(R (R Z7769 u44 44) u108 108),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1040,Z4940,Z1040,Z1040⟩,⟨(R u101 Z1895 101),Z5633,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2802 u102 102),(R (R (R (R Z7100 u21 21) u44 44) u85 85) u108 108),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z512,Z4178,Z512,Z512⟩,⟨(R u72 Z1241 72),Z5103,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2170,Z6714,Z2170,Z2170⟩,⟨(R u121 Z2980 121),Z7262,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u80 Z708 80),Z4388,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1483,Z5203,Z1483,Z1483⟩,⟨Z2415,Z6846,Z2415,Z2415⟩,⟨(R u64 Z3274 64),Z7509,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z911,Z4644,Z911,Z911⟩,⟨(R u91 Z1584 91),(R Z5404 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2619 u59 59),Z6957,(R Z2619 u59 59),(R Z2619 u59 59)⟩,⟨Z3591,(R (R Z7636 u44 44) u108 108),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3613,Z7646,(R u1 Z9 1)⟩,⟨Z920,(R Z4658 u56 56),Z920,Z920⟩,⟨(R u91 Z1592 91),(R Z5412 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2630,(R (R Z6963 u21 21) u85 85),Z2630,Z2630⟩⟩,⟨⟨Z247,Z3868,Z7774,Z247⟩,⟨Z1108,Z4977,Z1108,Z1108⟩,⟨(R u101 Z1901 101),(R Z5648 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2827 u56 56),Z7114,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u27 Z531 27),Z4190,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u72 Z1246 72),(R Z5111 u56 56),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2209,(R (R Z6724 u44 44) u108 108),Z2209,Z2209⟩,⟨(R (R Z3076 u44 44) u59 59),Z7269,(R (R Z3076 u44 44) u59 59),(R (R Z3076 u44 44) u59 59)⟩⟩,⟨⟨(R u80 Z713 80),(R Z4408 u56 56),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R (R Z1498 u85 85) u89 89),Z5227,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2425,Z6852,Z2425,Z2425⟩,⟨(R u64 (R Z3285 u56 56) 64),Z7522,(R u64 (R Z3285 u56 56) 64),(R u64 (R Z3285 u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3690,Z7674,(R u65 Z32 65)⟩,⟨(R u27 Z938 27),Z4688,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u80 Z1646 80),(R Z5460 u56 56),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u36 Z2661 36),Z6988,(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R u72 Z385 72),Z4062,(R (R Z7800 u44 44) u108 108),(R u72 Z385 72)⟩,⟨(R Z1143 u85 85),Z5029,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1986 101),(R Z5703 u56 56),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2888,(R (R Z7154 u44 44) u108 108),Z2888,Z2888⟩⟩,⟨⟨(R u80 Z592 80),Z4246,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1353,Z5131,Z1353,Z1353⟩,⟨(R u101 Z2310 101),Z6758,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3142 121),(R (R Z7321 u21 21) u85 85),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u80 Z754 80),Z4464,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1514,Z5285,Z1514,Z1514⟩,⟨(R u80 Z2476 80),Z6874,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3384,Z7559,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3754,(R (R Z7714 u44 44) u108 108),(R u65 Z68 65)⟩,⟨Z990,Z4728,Z990,Z990⟩,⟨(R Z1762 u100 100),Z5523,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2697 u100 100),Z7010,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u65 Z437 65),Z4114,(R (R Z7824 u44 44) u108 108),(R u65 Z437 65)⟩,⟨Z1194,Z5060,Z1194,Z1194⟩,⟨(R u57 Z2067 57),Z5799,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2926 57),Z7205,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z665,(R Z4298 u56 56),Z665,Z665⟩,⟨Z1394,Z5166,Z1394,Z1394⟩,⟨(R Z2353 u38 38),Z6797,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3201,(R (R Z7370 u44 44) u108 108),Z3201,Z3201⟩⟩,⟨⟨(R u80 Z813 80),Z4528,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1535,Z5320,Z1535,Z1535⟩,⟨Z2560,Z6906,Z2560,Z2560⟩,⟨Z3463,(R (R Z7586 u21 21) u85 85),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3816,(R (R Z7748 u44 44) u108 108),(R u65 Z129 65)⟩,⟨Z1026,Z4919,Z1026,Z1026⟩,⟨(R u36 Z1828 36),Z5589,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7039,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z492,Z4148,Z492,Z492⟩,⟨Z1229,Z5085,Z1229,Z1229⟩,⟨Z2152,Z5852,Z2152,Z2152⟩,⟨(R u57 Z2953 57),(R (R Z7241 u44 44) u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z694 u16 16),Z4348,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u91 Z1427 91),Z5185,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2382,Z6824,Z2382,Z2382⟩,⟨Z3257,(R (R Z7493 u21 21) u85 85),Z3257,Z3257⟩⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z4604,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1552,Z5361,Z1552,Z1552⟩,⟨Z2586,Z6928,Z2586,Z2586⟩,⟨Z3566,(R (R Z7609 u21 21) u85 85),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3618,Z7654,(R u65 Z19 65)⟩,⟨Z925,Z4665,Z925,Z925⟩,⟨Z1603,Z5417,Z1603,Z1603⟩,⟨(R Z2641 u123 123),(R (R Z6968 u21 21) u85 85),(R Z2641 u123 123),(R Z2641 u123 123)⟩⟩,⟨⟨(R Z272 u38 38),Z3881,(R (R Z7779 u44 44) u108 108),(R Z272 u38 38)⟩,⟨Z1112,Z4985,Z1112,Z1112⟩,⟨Z1958,(R Z5659 u56 56),Z1958,Z1958⟩,⟨Z2834,(R (R Z7121 u44 44) u108 108),Z2834,Z2834⟩⟩,⟨⟨(R u91 Z550 91),Z4210,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1324,Z5116,Z1324,Z1324⟩,⟨(R (R Z2219 u108 108) u123 123),Z6738,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨(R (R (R Z3101 u108 108) u123 123) u128 128),(R (R Z7274 u44 44) u108 108),(R (R (R Z3101 u108 108) u123 123) u128 128),(R (R (R Z3101 u108 108) u123 123) u128 128)⟩⟩,⟨⟨Z722,Z4424,Z722,Z722⟩,⟨Z1502,Z5240,Z1502,Z1502⟩,⟨Z2431,Z6858,Z2431,Z2431⟩,⟨Z3337,Z7529,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3703,Z7688,(R u1 Z36 1)⟩,⟨(R u27 Z951 27),Z4700,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5490 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2674,Z6993,Z2674,Z2674⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4078,Z7805,(R u80 (R u72 Z390 72) 80)⟩,⟨Z1147,Z5039,Z1147,Z1147⟩,⟨(R u101 Z1996 101),(R Z5734 u56 56),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2897,Z7165,Z2897,Z2897⟩⟩,⟨⟨(R u80 Z603 80),Z4254,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R Z1357 u89 89),Z5135,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u101 Z2317 101),(R (R Z6766 u21 21) u85 85),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3150 121),(R (R (R (R Z7325 u21 21) u44 44) u85 85) u108 108),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u80 Z759 80),Z4480,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1518,Z5293,Z1518,Z1518⟩,⟨(R u121 Z2516 121),(R (R Z6888 u21 21) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3415,(R (R Z7570 u21 21) u85 85),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z88,Z3776,Z7728,Z88⟩,⟨Z1002,Z4905,Z1002,Z1002⟩,⟨Z1808,(R Z5538 u56 56),Z1808,Z1808⟩,⟨(R u37 Z2706 37),Z7014,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u65 Z450 65),Z4126,(R (R Z7830 u44 44) u108 108),(R u65 Z450 65)⟩,⟨(R Z1198 u85 85),Z5067,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u121 Z2100 121),Z5829,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2933 121),Z7213,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z670,Z4314,Z670,Z670⟩,⟨(R u27 Z1398 27),Z5172,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2358,(R (R Z6806 u21 21) u85 85),Z2358,Z2358⟩,⟨(R Z3205 u128 128),Z7375,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z4538 u56 56),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1540,Z5333,Z1540,Z1540⟩,⟨Z2571,(R (R Z6910 u44 44) u108 108),Z2571,Z2571⟩,⟨Z3509,(R (R Z7591 u21 21) u85 85),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3823,(R (R Z7752 u44 44) u108 108),(R u36 Z161 36)⟩,⟨Z1031,Z4925,Z1031,Z1031⟩,⟨(R u36 Z1837 36),(R Z5594 u56 56),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2784,Z7085,Z2784,Z2784⟩⟩,⟨⟨Z504,Z4164,Z504,Z504⟩,⟨Z1234,Z5091,Z1234,Z1234⟩,⟨Z2163,Z5860,Z2163,Z2163⟩,⟨(R u121 Z2973 121),Z7249,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u80 Z699 80),Z4360,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1446,Z5190,Z1446,Z1446⟩,⟨Z2389,Z6835,Z2389,Z2389⟩,⟨(R (R Z3262 u123 123) u128 128),(R (R Z7497 u21 21) u85 85),(R (R Z3262 u123 123) u128 128),(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨Z898,Z4614,Z898,Z898⟩,⟨(R u27 Z1560 27),Z5372,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2590,Z6949,Z2590,Z2590⟩,⟨Z3572,(R (R (R (R Z7614 u21 21) u44 44) u85 85) u108 108),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,Z7662,(R u65 Z23 65)⟩,⟨Z929,Z4670,Z929,Z929⟩,⟨Z1617,Z5436,Z1617,Z1617⟩,⟨(R Z2646 u123 123),Z6974,(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨Z300,Z3890,Z7784,Z300⟩,⟨Z1134,Z4993,Z1134,Z1134⟩,⟨(R u37 Z1962 37),Z5688,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2841,Z7133,Z2841,Z2841⟩⟩,⟨⟨Z560,Z4226,Z560,Z560⟩,⟨(R Z1331 u25 25),Z5121,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨Z2276,Z6748,Z2276,Z2276⟩,⟨(R u57 Z3111 57),Z7279,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z742,Z4440,Z742,Z742⟩,⟨Z1506,Z5245,Z1506,Z1506⟩,⟨Z2435,(R (R Z6863 u44 44) u108 108),Z2435,Z2435⟩,⟨Z3353,Z7540,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,Z7695,(R u1 Z42 1)⟩,⟨(R u91 Z967 91),(R Z4712 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5503 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2680,Z6997,Z2680,Z2680⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z4096,Z7810,(R u80 (R u72 Z396 72) 80)⟩,⟨Z1156,Z5045,Z1156,Z1156⟩,⟨(R u101 Z2000 101),(R Z5739 u56 56),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2909 u128 128),Z7178,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z624,Z4266,Z624,Z624⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5141,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2329,Z6771,Z2329,Z2329⟩,⟨(R u64 Z3172 64),Z7343,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z4500 u56 56),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1525,Z5297,Z1525,Z1525⟩,⟨(R u121 Z2532 121),Z6893,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3434,(R (R Z7574 u21 21) u85 85),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3786,Z7736,(R u1 Z100 1)⟩,⟨Z1011,Z4909,Z1011,Z1011⟩,⟨(R Z1814 u100 100),Z5570,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u101 Z2734 101),(R (R Z7019 u44 44) u108 108),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z472,Z4134,Z472,Z472⟩,⟨Z1202,Z5072,Z1202,Z1202⟩,⟨Z2112,Z5841,Z2112,Z2112⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7219 u21 21) u85 85),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z678,Z4324,Z678,Z678⟩,⟨(R u27 Z1402 27),Z5176,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2368,(R (R Z6810 u21 21) u85 85),Z2368,Z2368⟩,⟨Z3209,(R (R Z7380 u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z4546,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨Z1544,Z5345,Z1544,Z1544⟩,⟨Z2578,(R (R Z6919 u21 21) u85 85),Z2578,Z2578⟩,⟨Z3540,(R (R Z7597 u21 21) u85 85),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3835,Z7759,(R Z191 u100 100)⟩,⟨Z1037,Z4934,Z1037,Z1037⟩,⟨(R u37 Z1885 37),(R Z5604 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2794,(R (R Z7096 u21 21) u85 85),Z2794,Z2794⟩⟩,⟨⟨Z509,Z4172,Z509,Z509⟩,⟨Z1238,Z5099,Z1238,Z1238⟩,⟨(R Z2167 u108 108),(R Z5869 u56 56),(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u121 Z2977 121),Z7259,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z703,Z4374,Z703,Z703⟩,⟨(R (R Z1473 u21 21) u25 25),Z5196,(R (R Z1473 u21 21) u25 25),(R (R Z1473 u21 21) u25 25)⟩,⟨Z2406,(R (R Z6841 u44 44) u108 108),Z2406,Z2406⟩,⟨(R u64 Z3268 64),(R (R Z7505 u44 44) u108 108),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z908,Z4628,Z908,Z908⟩,⟨(R u27 Z1571 27),Z5401,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2594,Z6953,Z2594,Z2594⟩,⟨Z3578,(R (R Z7623 u21 21) u85 85),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3661,(R (R Z7669 u44 44) u108 108),(R u65 Z27 65)⟩,⟨Z933,(R Z4680 u56 56),Z933,Z933⟩,⟨(R u80 Z1635 80),Z5447,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2651,Z6982,Z2651,Z2651⟩⟩,⟨⟨(R u72 Z334 72),Z4050,Z7792,(R u72 Z334 72)⟩,⟨Z1139,Z4997,Z1139,Z1139⟩,⟨(R u37 Z1972 37),Z5693,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2855,(R (R Z7145 u44 44) u108 108),Z2855,Z2855⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4236,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1348,Z5125,Z1348,Z1348⟩,⟨(R u37 Z2291 37),Z6754,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3132 121),Z7310,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z749 u16 16),Z4448,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1510,Z5255,Z1510,Z1510⟩,⟨(R u64 Z2449 64),(R (R Z6867 u44 44) u108 108),(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3376,(R (R Z7547 u44 44) u108 108),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3743,Z7703,(R u65 Z64 65)⟩,⟨(R u91 Z980 91),(R Z4720 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1737 u38 38),Z5507,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2688,Z7003,Z2688,Z2688⟩⟩,⟨⟨Z406,(R Z4106 u56 56),(R (R Z7819 u44 44) u108 108),Z406⟩,⟨Z1181,(R Z5053 u56 56),Z1181,Z1181⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5750,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2916 57),Z7182,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z643,Z4288,Z643,Z643⟩,⟨(R u91 Z1387 91),Z5146,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2345,Z6775,Z2345,Z2345⟩,⟨Z3183,Z7353,Z3183,Z3183⟩⟩,⟨⟨(R u80 Z809 80),Z4512,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1530,Z5305,Z1530,Z1530⟩,⟨Z2553,Z6897,Z2553,Z2553⟩,⟨Z3452,(R (R (R (R Z7581 u21 21) u44 44) u85 85) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3792,Z7742,(R u65 Z118 65)⟩,⟨Z1018,Z4915,Z1018,Z1018⟩,⟨(R u36 Z1821 36),Z5579,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2753,Z7025,Z2753,Z2753⟩⟩,⟨⟨Z480,Z4140,Z480,Z480⟩,⟨(R (R Z1224 u8 8) u56 56),Z5081,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2140 u44 44),(R Z5848 u56 56),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2949 57),Z7229,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z688,Z4336,Z688,Z688⟩,⟨(R u91 Z1422 91),Z5180,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2377 u102 102),(R (R Z6814 u21 21) u85 85),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u64 Z3219 64),(R (R Z7489 u21 21) u85 85),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u1 Z833 1),Z4592,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1548,Z5356,Z1548,Z1548⟩,⟨Z2582,Z6924,Z2582,Z2582⟩,⟨Z3550,(R (R (R (R Z7605 u21 21) u44 44) u85 85) u108 108),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3861,Z7770,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1041,Z4945,Z1041,Z1041⟩,⟨(R u101 Z1896 101),(R Z5634 u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2803 u102 102),(R (R Z7101 u21 21) u85 85),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u27 Z518 27),Z4180,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1242,Z5104,Z1242,Z1242⟩,⟨(R (R Z2193 u44 44) u59 59),Z6715,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨(R u121 Z2981 121),(R (R Z7265 u44 44) u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u80 Z709 80),Z4396,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1489,(R Z5204 u56 56),Z1489,Z1489⟩,⟨Z2418,Z6848,Z2418,Z2418⟩,⟨(R u64 Z3276 64),Z7512,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z913,Z4648,Z913,Z913⟩,⟨(R u91 Z1585 91),Z5405,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2621,(R (R Z6959 u21 21) u85 85),Z2621,Z2621⟩,⟨Z3593,Z7640,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3614,Z7648,(R u1 Z10 1)⟩,⟨Z921,(R Z4660 u56 56),Z921,Z921⟩,⟨(R u91 Z1596 91),(R Z5413 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2632,(R (R (R (R Z6964 u21 21) u44 44) u85 85) u108 108),Z2632,Z2632⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3873,(R (R Z7776 u44 44) u108 108),(R (R Z269 u8 8) u38 38)⟩,⟨Z1109,Z4979,Z1109,Z1109⟩,⟨(R u101 Z1902 101),(R Z5649 u56 56),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2829 u56 56),Z7116,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u91 Z541 91),Z4194,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u72 Z1247 72),Z5112,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2211,Z6725,Z2211,Z2211⟩,⟨Z3093,Z7270,Z3093,Z3093⟩⟩,⟨⟨Z714,Z4412,Z714,Z714⟩,⟨(R (R Z1499 u85 85) u89 89),Z5228,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2427,Z6854,Z2427,Z2427⟩,⟨(R u64 (R Z3286 u56 56) 64),(R (R Z7524 u44 44) u108 108),(R u64 (R Z3286 u56 56) 64),(R u64 (R Z3286 u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3692,Z7678,(R u65 Z33 65)⟩,⟨(R u27 Z941 27),Z4690,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u80 Z1649 80),Z5461,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2662,Z6989,Z2662,Z2662⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z4066,(R (R Z7801 u44 44) u108 108),(R u80 (R u72 Z387 72) 80)⟩,⟨(R Z1144 u85 85),Z5036,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1987 101),(R Z5704 u56 56),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2889,(R (R Z7156 u44 44) u108 108),Z2889,Z2889⟩⟩,⟨⟨Z593,Z4248,Z593,Z593⟩,⟨(R Z1354 u89 89),Z5132,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u101 Z2311 101),Z6760,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3143 121),(R (R Z7322 u21 21) u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u80 Z755 80),Z4468,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1515,Z5289,Z1515,Z1515⟩,⟨(R (R Z2482 u108 108) u128 128),Z6876,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3385,(R (R Z7567 u21 21) u85 85),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,(R (R Z7715 u44 44) u108 108),(R u65 Z69 65)⟩,⟨Z995,Z4730,Z995,Z995⟩,⟨(R Z1763 u102 102),Z5526,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2699 u100 100),Z7011,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u65 Z441 65),Z4116,(R (R Z7825 u44 44) u108 108),(R u65 Z441 65)⟩,⟨(R Z1195 u85 85),Z5061,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2086,(R Z5813 u56 56),Z2086,Z2086⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z7206,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z666,(R Z4300 u56 56),Z666,Z666⟩,⟨(R u27 Z1395 27),Z5167,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2354 u38 38),(R (R Z6799 u44 44) u108 108),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3202,Z7371,Z3202,Z3202⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4530,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨Z1537,(R Z5323 u56 56),Z1537,Z1537⟩,⟨Z2563,Z6907,Z2563,Z2563⟩,⟨Z3465,(R (R Z7588 u21 21) u85 85),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3817,(R (R Z7749 u44 44) u108 108),(R u65 Z130 65)⟩,⟨Z1028,Z4921,Z1028,Z1028⟩,⟨(R u36 Z1830 36),Z5591,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R Z2778 u38 38),Z7044,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z495,Z4154,Z495,Z495⟩,⟨(R u72 Z1230 72),Z5086,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2160,(R Z5853 u56 56),Z2160,Z2160⟩,⟨(R u57 Z2954 57),Z7242,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4354 u56 56),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u91 Z1428 91),(R Z5187 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2385,Z6829,Z2385,Z2385⟩,⟨(R (R Z3258 u123 123) u128 128),(R (R (R (R Z7494 u21 21) u44 44) u85 85) u108 108),(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨Z883,(R Z4606 u56 56),Z883,Z883⟩,⟨(R u27 Z1554 27),Z5366,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2587,Z6930,Z2587,Z2587⟩,⟨Z3568,(R (R Z7610 u21 21) u85 85),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,Z7655,(R u65 Z20 65)⟩,⟨Z926,Z4666,Z926,Z926⟩,⟨Z1606,Z5424,Z1606,Z1606⟩,⟨(R Z2642 u123 123),(R (R Z6969 u21 21) u85 85),(R Z2642 u123 123),(R Z2642 u123 123)⟩⟩,⟨⟨(R u72 Z285 72),Z3882,(R (R Z7780 u44 44) u108 108),(R u72 Z285 72)⟩,⟨Z1114,Z4986,Z1114,Z1114⟩,⟨(R u37 Z1959 37),Z5661,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2837,Z7124,Z2837,Z2837⟩⟩,⟨⟨(R u91 Z554 91),Z4212,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1328 u25 25),Z5118,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z6741 u44 44) u108 108),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨(R (R Z3102 u108 108) u123 123),(R (R Z7275 u44 44) u108 108),(R (R Z3102 u108 108) u123 123),(R (R Z3102 u108 108) u123 123)⟩⟩,⟨⟨Z724,Z4426,Z724,Z724⟩,⟨Z1503,Z5241,Z1503,Z1503⟩,⟨Z2432,Z6859,Z2432,Z2432⟩,⟨Z3339,(R (R Z7532 u44 44) u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3708,(R (R Z7690 u44 44) u108 108),(R u1 Z38 1)⟩,⟨(R u27 Z954 27),Z4702,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5492,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2675,(R (R Z6994 u44 44) u108 108),Z2675,Z2675⟩⟩,⟨⟨(R u72 Z392 72),Z4080,Z7806,(R u72 Z392 72)⟩,⟨Z1148,Z5040,Z1148,Z1148⟩,⟨(R u101 Z1997 101),Z5735,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2898,(R (R Z7175 u21 21) u85 85),Z2898,Z2898⟩⟩,⟨⟨Z605,Z4256,Z605,Z605⟩,⟨(R Z1358 u89 89),Z5136,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u101 Z2320 101),Z6768,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3155,(R (R Z7326 u21 21) u85 85),Z3155,Z3155⟩⟩,⟨⟨(R u80 Z760 80),Z4488,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1519,(R Z5294 u56 56),Z1519,Z1519⟩,⟨(R u121 Z2523 121),Z6890,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3417,(R (R (R (R Z7571 u21 21) u44 44) u85 85) u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3780,Z7733,(R u1 Z89 1)⟩,⟨Z1005,Z4906,Z1005,Z1005⟩,⟨Z1811,Z5567,Z1811,Z1811⟩,⟨(R u37 Z2708 37),(R (R Z7016 u44 44) u108 108),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z455 u89 89),Z4130,Z7833,(R Z455 u89 89)⟩,⟨Z1199,Z5068,Z1199,Z1199⟩,⟨(R u121 Z2102 121),(R Z5833 u56 56),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2939 121),(R (R Z7216 u21 21) u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z671,Z4318,Z671,Z671⟩,⟨(R u27 Z1399 27),Z5173,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2361,(R (R Z6807 u21 21) u85 85),Z2361,Z2361⟩,⟨(R Z3206 u128 128),(R (R Z7377 u44 44) u108 108),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z4540 u56 56),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1541,Z5337,Z1541,Z1541⟩,⟨Z2573,Z6911,Z2573,Z2573⟩,⟨Z3510,(R (R Z7592 u21 21) u85 85),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3824,Z7754,(R Z162 u8 8)⟩,⟨Z1033,Z4930,Z1033,Z1033⟩,⟨(R u37 Z1879 37),Z5595,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2788,(R (R Z7088 u44 44) u108 108),Z2788,Z2788⟩⟩,⟨⟨Z506,Z4166,Z506,Z506⟩,⟨(R u72 Z1235 72),Z5093,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R Z2164 u108 108),(R Z5863 u56 56),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2974 121),Z7253,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u80 Z700 80),Z4362,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1450,Z5191,Z1450,Z1450⟩,⟨Z2392,Z6837,Z2392,Z2392⟩,⟨(R Z3263 u123 123),(R (R Z7499 u21 21) u85 85),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z901,Z4616,Z901,Z901⟩,⟨(R u27 Z1564 27),Z5398,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2591,Z6950,Z2591,Z2591⟩,⟨Z3574,(R (R (R (R Z7615 u21 21) u44 44) u85 85) u108 108),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3637,Z7663,(R u65 Z24 65)⟩,⟨Z930,Z4672,Z930,Z930⟩,⟨(R u64 Z1621 64),(R Z5439 u56 56),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2647,(R (R Z6975 u44 44) u108 108),Z2647,Z2647⟩⟩,⟨⟨(R Z322 u8 8),Z3891,Z7787,(R Z322 u8 8)⟩,⟨Z1136,Z4994,Z1136,Z1136⟩,⟨(R u37 Z1969 37),(R Z5689 u56 56),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2845,(R (R Z7138 u44 44) u108 108),Z2845,Z2845⟩⟩,⟨⟨Z565,Z4228,Z565,Z565⟩,⟨(R Z1332 u25 25),Z5122,(R Z1332 u25 25),(R Z1332 u25 25)⟩,⟨(R u37 Z2278 37),Z6750,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3112 57),Z7288,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z744,Z4442,Z744,Z744⟩,⟨Z1507,Z5251,Z1507,Z1507⟩,⟨Z2437,(R (R Z6864 u44 44) u108 108),Z2437,Z2437⟩,⟨Z3372,Z7543,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3722,(R (R Z7698 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R u91 Z971 91),(R Z4714 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5504 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2682,Z6999,Z2682,Z2682⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4098,Z7812,(R u80 (R u72 Z397 72) 80)⟩,⟨Z1158,Z5048,Z1158,Z1158⟩,⟨Z2009,(R Z5747 u56 56),Z2009,Z2009⟩,⟨(R Z2910 u128 128),Z7179,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z630,Z4270,Z630,Z630⟩,⟨(R u91 Z1379 91),Z5142,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2332,(R (R Z6772 u44 44) u108 108),Z2332,Z2332⟩,⟨(R u64 Z3173 64),(R (R Z7346 u44 44) u108 108),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R u80 Z806 80),Z4502,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1526,Z5298,Z1526,Z1526⟩,⟨Z2537,(R (R Z6894 u44 44) u108 108),Z2537,Z2537⟩,⟨Z3437,(R (R Z7575 u21 21) u85 85),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3787,Z7737,(R u1 Z101 1)⟩,⟨Z1013,Z4912,Z1013,Z1013⟩,⟨(R Z1815 u100 100),Z5571,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u101 Z2738 101),(R (R Z7020 u44 44) u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z473,Z4135,Z473,Z473⟩,⟨Z1203,Z5074,Z1203,Z1203⟩,⟨Z2117,(R Z5843 u56 56),Z2117,Z2117⟩,⟨Z2946,(R (R (R (R Z7220 u21 21) u44 44) u85 85) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z679,Z4326,Z679,Z679⟩,⟨(R u27 Z1403 27),Z5177,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2371,(R (R (R (R Z6811 u21 21) u44 44) u85 85) u108 108),Z2371,Z2371⟩,⟨(R Z3210 u128 128),(R (R Z7381 u44 44) u108 108),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R u80 Z822 80),Z4548,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1545,Z5347,Z1545,Z1545⟩,⟨Z2579,Z6921,Z2579,Z2579⟩,⟨Z3545,(R (R (R (R Z7598 u21 21) u44 44) u85 85) u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z194,Z3854,Z7761,Z194⟩,⟨Z1038,Z4935,Z1038,Z1038⟩,⟨(R (R u37 Z1888 37) u38 38),Z5606,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2797,(R (R Z7097 u21 21) u85 85),Z2797,Z2797⟩⟩,⟨⟨Z510,(R Z4174 u56 56),Z510,Z510⟩,⟨(R u72 Z1239 72),Z5100,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z2168,(R Z5870 u56 56),Z2168,Z2168⟩,⟨(R u121 Z2978 121),Z7260,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z704,Z4378,Z704,Z704⟩,⟨Z1476,Z5201,Z1476,Z1476⟩,⟨Z2409,Z6843,Z2409,Z2409⟩,⟨(R u64 Z3270 64),Z7506,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z909,(R Z4636 u56 56),Z909,Z909⟩,⟨(R u27 Z1572 27),Z5402,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2616 u59 59),Z6954,(R Z2616 u59 59),(R Z2616 u59 59)⟩,⟨Z3579,(R (R Z7625 u21 21) u85 85),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3666,(R (R Z7670 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z934,Z4682,Z934,Z934⟩,⟨(R u80 Z1640 80),(R Z5450 u56 56),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u36 Z2655 36),Z6983,(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨Z352,Z4052,(R (R Z7797 u44 44) u108 108),Z352⟩,⟨Z1140,Z4999,Z1140,Z1140⟩,⟨(R u37 Z1973 37),Z5695,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2856,Z7146,Z2856,Z2856⟩⟩,⟨⟨(R Z589 u44 44),(R Z4240 u56 56),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1350,Z5126,Z1350,Z1350⟩,⟨(R u37 Z2294 37),Z6755,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z3136 121),Z7311,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u80 Z751 80),Z4452,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1511,Z5256,Z1511,Z1511⟩,⟨Z2463,Z6869,Z2463,Z2463⟩,⟨Z3378,(R (R Z7548 u44 44) u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3746,(R (R Z7705 u44 44) u108 108),(R u65 Z65 65)⟩,⟨(R u91 Z982 91),Z4722,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5508,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2691,Z7005,Z2691,Z2691⟩⟩,⟨⟨(R u1 Z411 1),(R Z4108 u56 56),(R (R Z7820 u44 44) u108 108),(R u1 Z411 1)⟩,⟨Z1183,Z5057,Z1183,Z1183⟩,⟨(R u72 Z2047 72),Z5751,(R u72 Z2047 72),(R u72 Z2047 72)⟩,⟨(R u57 Z2917 57),Z7184,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z651,Z4290,Z651,Z651⟩,⟨(R u91 Z1388 91),Z5147,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2348,(R (R Z6793 u21 21) u85 85),Z2348,Z2348⟩,⟨Z3192,Z7354,Z3192,Z3192⟩⟩,⟨⟨(R u80 Z810 80),Z4520,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1531,(R Z5308 u56 56),Z1531,Z1531⟩,⟨Z2554,Z6899,Z2554,Z2554⟩,⟨Z3454,(R (R Z7582 u21 21) u85 85),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3810,Z7743,(R u65 Z125 65)⟩,⟨Z1019,Z4916,Z1019,Z1019⟩,⟨(R u36 Z1822 36),(R Z5582 u56 56),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2758,Z7027,Z2758,Z2758⟩⟩,⟨⟨Z484,Z4142,Z484,Z484⟩,⟨(R (R Z1225 u8 8) u56 56),Z5082,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2143 u44 44),(R Z5849 u56 56),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u57 Z2950 57),Z7232,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z689,Z4342,Z689,Z689⟩,⟨(R u91 Z1423 91),Z5181,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2379 u102 102),Z6819,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u64 Z3221 64),(R (R Z7490 u21 21) u85 85),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u65 Z859 65),Z4596,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1549,Z5357,Z1549,Z1549⟩,⟨Z2583,(R (R Z6925 u44 44) u108 108),Z2583,Z2583⟩,⟨Z3551,(R (R Z7606 u21 21) u85 85),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3863,Z7771,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1095,Z4947,Z1095,Z1095⟩,⟨(R u101 Z1897 101),Z5635,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2804 u102 102),(R (R Z7102 u21 21) u85 85),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u27 Z520 27),Z4182,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u72 Z1243 72),Z5106,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R (R Z2194 u44 44) u59 59),(R (R Z6718 u21 21) u85 85),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨(R u121 Z2982 121),Z7266,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u80 Z710 80),Z4398,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R (R Z1494 u85 85) u89 89),Z5205,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2420,(R (R Z6849 u44 44) u108 108),Z2420,Z2420⟩,⟨(R u64 Z3277 64),Z7513,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨Z914,Z4650,Z914,Z914⟩,⟨(R u91 Z1586 91),Z5406,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2623,(R (R Z6960 u21 21) u85 85),Z2623,Z2623⟩,⟨Z3595,Z7643,Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29472 ok29472)
