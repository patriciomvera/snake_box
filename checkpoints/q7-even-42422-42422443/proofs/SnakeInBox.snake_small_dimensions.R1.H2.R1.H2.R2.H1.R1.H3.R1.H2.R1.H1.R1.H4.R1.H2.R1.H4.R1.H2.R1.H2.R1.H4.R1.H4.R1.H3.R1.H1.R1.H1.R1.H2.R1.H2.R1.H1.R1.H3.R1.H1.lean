import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s26898 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473751) (lf 57349) (lf 57349)) (node (lf 99517413531813) (lf 1026937272601968724) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115624304824) (lf 864777994706092062) (lf 106115624304824) (lf 106115624304824)) (node (lf 15504023721) (lf 8707745985290935238668) (lf 15504023721) (lf 15504023721))) (node (node (lf 9740205152083657170950) (lf 9664593987) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 59927477723173) (lf 774704907478728732) (lf 59927477723173) (lf 59927477723173)) (node (lf 6375989319) (lf 9298113870836938735660) (lf 6375989319) (lf 6375989319)) (node (lf 811091) (lf 8117360110635189665818) (lf 811091) (lf 811091))) (node (node (lf 46732801122323) (lf 1008893187278503966) (lf 46732801122323) (lf 46732801122323)) (node (lf 797232803100295312) (lf 138548129792112) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14967038151) (lf 9150593972437638709312) (lf 14967038151) (lf 14967038151)) (node (lf 1139548160517701820) (lf 8191345250811324891172) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 33537051025429) (lf 107214463893556) (lf 33537051025429) (lf 33537051025429)) (node (lf 33539064504365) (lf 7084333436405832597532) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202833862871) (lf 122054918258696) (lf 140202833862871) (lf 140202833862871)) (lf 3326235))) (node (node (node (lf 1204363) (lf 3391845) (lf 1204363) (lf 1204363)) (node (lf 2751782947) (lf 1135024766928781398) (lf 2751782947) (lf 2751782947)) (node (lf 954875284410613892) (lf 783718698971414568) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16846266603) (lf 122055320911886) (lf 16846266603) (lf 16846266603))) (node (node (lf 1269899) (lf 1026904287253135384) (lf 1269899) (lf 1269899)) (node (lf 1062946280693858444) (lf 774711504548495400) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15101190289) (lf 9372062976718496792620) (lf 15101190289) (lf 15101190289)) (node (lf 8389566517) (lf 130852890460196) (lf 8389566517) (lf 8389566517))) (node (node (lf 6641530511650192507012) (lf 954870334661230632) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702859460757) (lf 9371729699350954491928) (lf 134702859460757) (lf 134702859460757)) (node (lf 1117015867253227672) (lf 1144031961552699464) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8523817025) (lf 120959567364166) (lf 8523817025) (lf 8523817025))) (node (node (lf 121506572181645) (lf 1144021519816441908) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557187765) (lf 864776895194464284) (lf 106115557187765) (lf 106115557187765)) (node (lf 1843421) (lf 8781442887394336833544) (lf 1843421) (lf 1843421)) (lf 3178801))) (node (node (node (lf 9463472261) (lf 3309935) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663433) (lf 1117018061242564708) (lf 26940786663433) (lf 26940786663433)) (node (lf 180324806475784) (lf 1134999473396514856) (lf 180324806475784) (lf 180324806475784)) (node (lf 139104127590573) (lf 130851816718356) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 81605370723245044522893318) (lf 878300893853155356) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 131404458745999) (lf 1144008873016803372) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430134419) (lf 7084387492795500675124) (lf 14430134419) (lf 14430134419)) (node (lf 2040053) (lf 108864268189756) (lf 2040053) (lf 2040053))) (node (node (lf 14429642899) (lf 864785695783780396) (lf 14429642899) (lf 14429642899)) (node (lf 3825639465) (lf 6198817663272125448220) (lf 3825639465) (lf 3825639465)) (node (lf 16846119067) (lf 1135023662652325972) (lf 16846119067) (lf 16846119067)) (node (lf 3326211) (lf 8707755023276515573828) (lf 3326211) (lf 3326211))) (node (node (lf 122606218076303) (lf 963875882702389312) (lf 122606218076303) (lf 122606218076303)) (node (lf 139100905971869) (lf 8412670146501176623132) (lf 139100905971869) (lf 139100905971869)) (node (lf 13134604257418382426148) (lf 8117234002149041668108) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3440955))) (node (node (node (lf 9597689991) (lf 3187075) (lf 9597689991) (lf 9597689991)) (node (lf 101716168319113) (lf 1135043454868357240) (lf 101716168319113) (lf 101716168319113)) (node (lf 1925315) (lf 837764096207568940) (lf 1925315) (lf 1925315)) (node (lf 110621361578709332567638062) (lf 8781541973183208931348) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 97316510998665) (lf 85771236016156) (lf 97316510998665) (lf 97316510998665)) (node (lf 62126769446953) (lf 136349106503752) (lf 62126769446953) (lf 62126769446953)) (node (lf 14295916693) (lf 9371810782835944980538) (lf 14295916693) (lf 14295916693)) (node (lf 9372081034554964132026) (lf 130856782774366) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 12416393353) (lf 107214061240366) (lf 12416393353) (lf 12416393353)) (node (lf 16711622825) (lf 8412471988117571960860) (lf 16711622825) (lf 16711622825)) (node (lf 9298167940976811344076) (lf 76974940848136) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 3162383)) (node (node (lf 55528088969251) (lf 116557561364552) (lf 55528088969251) (lf 55528088969251)) (node (lf 12953575599) (lf 1035913683719208988) (lf 12953575599) (lf 12953575599)) (node (lf 134705543946405) (lf 130851279847436) (lf 134705543946405) (lf 134705543946405)) (lf 3211591)))) (node (node (node (node (lf 286727) (lf 3195229) (lf 286727) (lf 286727)) (node (lf 125905424130181) (lf 1117009265149542484) (lf 125905424130181) (lf 125905424130181)) (node (lf 565315) (lf 9298185920734395400222) (lf 565315) (lf 565315)) (node (lf 15436906664) (lf 8191345237617185357836) (lf 15436906664) (lf 15436906664))) (node (node (lf 84122371432581) (lf 702645114081869848) (lf 84122371432581) (lf 84122371432581)) (node (lf 11068532865974057410572) (lf 954848892573876252) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 6375989263) (lf 9298122878036193493036) (lf 6375989263) (lf 6375989263)) (node (lf 2007251) (lf 8117459189826991996954) (lf 2007251) (lf 2007251))) (node (node (lf 46732801187861) (lf 1135014319085289502) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 1144052853481914492) (lf 1482805) (lf 1482805)) (node (lf 15101255893) (lf 9150611986836148224064) (lf 15101255893) (lf 15101255893)) (node (lf 140204578824415) (lf 120958090969136) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 51131384569883) (lf 1008905281906409524) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570860077) (lf 8264925057125391384604) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202699579551) (lf 8117306057544056471560) (lf 140202699579551) (lf 140202699579551)) (lf 3309861))) (node (node (node (lf 1597587) (lf 3408231) (lf 1597587) (lf 1597587)) (node (lf 11342766243) (lf 123154631360608) (lf 11342766243) (lf 11342766243)) (node (lf 56630687899719) (lf 9150449844055423057960) (lf 56630687899719) (lf 56630687899719)) (node (lf 68726792478821) (lf 84672327663636) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1206988891270258698) (lf 1116976279800709144) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1433647) (lf 1134999474738790440) (lf 1433647) (lf 1433647)) (node (lf 13826097296) (lf 9150449847353957941294) (lf 13826097296) (lf 13826097296)) (node (lf 16980582645) (lf 1622086) (lf 16980582645) (lf 16980582645))) (node (node (lf 7822230220957683957892) (lf 92368305782824) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1098981675520925844) (lf 9150449835259330035736) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1794139) (lf 1144037459110920264) (lf 1794139) (lf 1794139)) (node (lf 8389599345) (lf 129757136912476) (lf 8389599345) (lf 8389599345))) (node (node (lf 990878240020267148) (lf 1008908580441292858) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 139100906021045) (lf 8412580074508629049372) (lf 139100906021045) (lf 139100906021045)) (node (lf 15504023779) (lf 8117459179931387346952) (lf 15504023779) (lf 15504023779)) (lf 3375413))) (node (node (node (lf 10000375941) (lf 3359091) (lf 10000375941) (lf 10000375941)) (node (lf 10920688686960707141640) (lf 1144039662764933220) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 876635) (lf 9372080988917983051816) (lf 876635) (lf 876635)) (node (lf 1067481769849749676) (lf 96766955749396) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 113810124972175) (lf 864776899690758172) (lf 113810124972175) (lf 113810124972175)) (node (lf 1071961176731410574) (lf 954862086713409588) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 51132995625029) (lf 864790092018352180) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389615707) (lf 120959433146436) (lf 8389615707) (lf 8389615707))) (node (node (lf 7895918115861830975622) (lf 1008900883859898412) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543129) (lf 7895918118056491204636) (lf 4362543129) (lf 4362543129)) (node (lf 68725987057749) (lf 1117015860944175200) (lf 68725987057749) (lf 68725987057749)) (node (lf 3514795) (lf 8781641078763290329156) (lf 3514795) (lf 3514795))) (node (node (lf 999886538786652302) (lf 1026926277485690944) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 9298023808194401697948) (lf 9298113862040845713436) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15369789605) (lf 7231817308207136849932) (lf 15369789605) (lf 15369789605)) (lf 3309885))) (node (node (node (lf 10134610055) (lf 3383707) (lf 10134610055) (lf 10134610055)) (node (lf 12416589993) (lf 1144052853146370172) (lf 12416589993) (lf 12416589993)) (node (lf 8634058124478226382986) (lf 864785693971841068) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 140203773255855) (lf 1261594) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 792713258540826760) (lf 1116978477548462108) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11216124835161333661736) (lf 116557897138260) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14832803989) (lf 1116994970223247418) (lf 14832803989) (lf 14832803989)) (node (lf 8389369917) (lf 108862657576996) (lf 8389369917) (lf 8389369917))) (node (node (lf 50031738740763) (lf 1035923581135798318) (lf 50031738740763) (lf 50031738740763)) (node (lf 11585104751533025091610) (lf 9371702679952213475356) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 9298154428528259072156) (lf 84671522357256) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3293455)) (node (node (lf 55528894308389) (lf 125357412614216) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819325087) (lf 1144000075715706908) (lf 12819325087) (lf 12819325087)) (node (lf 1612349146651181094) (lf 96766418878476) (lf 1612349146651181094) (lf 1612349146651181094)) (lf 3162443)))) (node (node (node (node (lf 1138821) (lf 3342685) (lf 1138821) (lf 1138821)) (node (lf 125906229436549) (lf 1144030862913814612) (lf 125906229436549) (lf 125906229436549)) (node (lf 1728707) (lf 6641602578033813061672) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 81373390077966) (lf 1925227) (lf 1925227))) (node (node (lf 756688309476966532) (lf 810731505138958360) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 103915728511117) (lf 1116978479159509020) (lf 103915728511117) (lf 103915728511117)) (node (lf 1958095) (lf 9298167914032467279916) (lf 1958095) (lf 1958095)) (node (lf 137455329886418) (lf 1343524) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 99516071190675) (lf 810740301231980584) (lf 99516071190675) (lf 99516071190675)) (node (lf 11363716799950966136852) (lf 6346436649659320827928) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 15101255833) (lf 1144019866925006912) (lf 15101255833) (lf 15101255833)) (node (lf 140204511576254) (lf 120958896275516) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 51131384569869) (lf 1035926879670681652) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311925) (lf 9371729701549977747484) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371954918371161129118) (lf 107761266884616) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3457321))) (node (node (node (lf 1409359877) (lf 3195245) (lf 1409359877) (lf 1409359877)) (node (lf 11745419427) (lf 1135030259721961539) (lf 11745419427) (lf 11745419427)) (node (lf 98531217821735768159698950) (lf 1144006672785145896) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68726792429613) (lf 1212436) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7526974222789667537028) (lf 1143997877564981272) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11142328850567662002214) (lf 94567664255020) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1728595) (lf 1144009971320029230) (lf 1728595) (lf 1728595)) (node (lf 16980549845) (lf 1949806) (lf 16980549845) (lf 16980549845))) (node (node (lf 2080579607) (lf 1134999474403246120) (lf 2080579607) (lf 2080579607)) (node (lf 1515687) (lf 1008889886931681304) (lf 1515687) (lf 1515687)) (node (lf 14967087323) (lf 138546787516488) (lf 14967087323) (lf 14967087323)) (node (lf 8389533761) (lf 7305793455477668479024) (lf 8389533761) (lf 8389533761))) (node (node (lf 1302559) (lf 1135009370007896122) (lf 1302559) (lf 1302559)) (node (lf 106115557138605) (lf 9298023790048298139676) (lf 106115557138605) (lf 106115557138605)) (node (lf 15504007331) (lf 5460875833932270125068) (lf 15504007331) (lf 15504007331)) (lf 3359031))) (node (node (node (lf 13221666949) (lf 3506547) (lf 13221666949) (lf 13221666949)) (node (lf 92919941079177) (lf 1144040758518464614) (lf 92919941079177) (lf 92919941079177)) (node (lf 1794253) (lf 6862999537914772619308) (lf 1794253) (lf 1794253)) (node (lf 62129856929839) (lf 120956211920916) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 7600842263877932630150) (lf 954848892238331932) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 35737416622125) (lf 1008911879311720512) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327672045589) (lf 1144013269854912564) (lf 64327672045589) (lf 64327672045589)) (node (lf 17114833147) (lf 120959567364166) (lf 17114833147) (lf 17114833147))) (node (node (lf 10330428896601853558792) (lf 1116987274916986924) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953526453) (lf 9371657643955939688476) (lf 12953526453) (lf 12953526453)) (node (lf 12839492374438441861204) (lf 9372063005305799114848) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3227913) (lf 8781713137456840015942) (lf 3227913) (lf 3227913))) (node (node (lf 8191210140077751713934) (lf 105562445316160) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592303) (lf 9371909845535072895004) (lf 4362592303) (lf 4362592303)) (node (lf 16443613413) (lf 1146892) (lf 16443613413) (lf 16443613413)) (lf 3547567))) (node (node (node (lf 13356032135) (lf 98965711314996) (lf 13356032135) (lf 13356032135)) (node (lf 1417261) (lf 864774701003046936) (lf 1417261) (lf 1417261)) (node (lf 1679501) (lf 94565516771372) (lf 1679501) (lf 1679501)) (node (lf 1144045712696787118) (lf 122056126218266) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 10134659219) (lf 1144000076588236828) (lf 10134659219) (lf 10134659219)) (node (lf 106114751783081) (lf 1144031962760986710) (lf 106114751783081) (lf 106114751783081)) (node (lf 134705007206549) (lf 1026926274868215872) (lf 134705007206549) (lf 134705007206549)) (node (lf 139105067180221) (lf 130852890460196) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 102815008792731) (lf 1116999921649516590) (lf 102815008792731) (lf 102815008792731)) (node (lf 137451705696443) (lf 774704902646890524) (lf 137451705696443) (lf 137451705696443)) (node (lf 69825498701911) (lf 8707556831907562078216) (lf 69825498701911) (lf 69825498701911)) (lf 3277077)) (node (node (lf 88255274378863047984037892) (lf 136348770959432) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325151) (lf 756691603649003550) (lf 17114325151) (lf 17114325151)) (node (lf 15504007367) (lf 120955675049996) (lf 15504007367) (lf 15504007367)) (lf 3293515)))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 1138823) (lf 1138823)) (node (lf 8412526037914533249156) (lf 117657073221718) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953868501719538221060) (lf 774711502401011752) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7449960547) (lf 103363622961166) (lf 7449960547) (lf 7449960547))) (node (node (lf 122891) (lf 107212584845336) (lf 122891) (lf 122891)) (node (lf 130304812884133) (lf 963857191340261406) (lf 130304812884133) (lf 130304812884133)) (node (lf 13893165199) (lf 1116987273641852972) (lf 13893165199) (lf 13893165199)) (node (lf 8121131093) (lf 108862657576996) (lf 8121131093) (lf 8121131093))) (node (node (lf 117110136316053) (lf 878307491728326696) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702859493557) (lf 7822194189957278826520) (lf 134702859493557) (lf 134702859493557)) (node (lf 16711852185) (lf 1008922871206674504) (lf 16711852185) (lf 16711852185)) (node (lf 8523849825) (lf 120959433146436) (lf 8523849825) (lf 8523849825))) (node (node (lf 103914386186381) (lf 1116999922052169780) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570810925) (lf 837755300114546716) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510338141) (lf 130851011411976) (lf 6510338141) (lf 6510338141)) (lf 3359023))) (node (node (node (lf 2483134469) (lf 3342701) (lf 2483134469) (lf 2483134469)) (node (lf 15503515783) (lf 1144037463741677664) (lf 15503515783) (lf 15503515783)) (node (lf 1035941177349128326) (lf 9150593959243499175976) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13429788191944845590572) (lf 108861583835156) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1171471) (lf 878294296783290396) (lf 1171471) (lf 1171471)) (node (lf 105015240155279) (lf 1026915282704957484) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430150867) (lf 9298167915131978907694) (lf 14430150867) (lf 14430150867)) (node (lf 16443416757) (lf 122057602613296) (lf 16443416757) (lf 16443416757))) (node (node (lf 10671562903) (lf 810742500255236140) (lf 10671562903) (lf 10671562903)) (node (lf 1368215) (lf 1134990677303492632) (lf 1368215) (lf 1368215)) (node (lf 14967070931) (lf 1144052852273938504) (lf 14967070931) (lf 14967070931)) (node (lf 8120967233) (lf 7305793462074738245692) (lf 8120967233) (lf 8120967233))) (node (node (lf 10551960982613777367054) (lf 105562444988480) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 139101174472877) (lf 85769423749148) (lf 139101174472877) (lf 139101174472877)) (node (lf 59930162520101) (lf 6051198665889813790732) (lf 59930162520101) (lf 59930162520101)) (lf 3506487))) (node (node (node (lf 1006706695) (lf 3424633) (lf 1006706695) (lf 1006706695)) (node (lf 11342766217) (lf 138547794247792) (lf 11342766217) (lf 11342766217)) (node (lf 1794255) (lf 9297969755648862617644) (lf 1794255) (lf 1794255)) (node (lf 62129856700463) (lf 8117360107336654782484) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 9731956877) (lf 1008913529384468508) (lf 9731956877) (lf 9731956877)) (node (lf 62126769446959) (lf 1144019868133081152) (lf 62126769446959) (lf 62126769446959)) (node (lf 102762974726246480931749908) (lf 864793387868880954) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114816747) (lf 122060555403356) (lf 17114816747) (lf 17114816747))) (node (node (lf 10268893321) (lf 1144008872681259052) (lf 10268893321) (lf 10268893321)) (node (lf 12953526441) (lf 756690504137375772) (lf 12953526441) (lf 12953526441)) (node (lf 12839492374438441811996) (lf 1144050653250650224) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3244301)) (node (node (lf 15235080355) (lf 1135012668542779456) (lf 15235080355) (lf 15235080355)) (node (lf 8523341883) (lf 9150593952646429409308) (lf 8523341883) (lf 8523341883)) (node (lf 16443547813) (lf 108861046964236) (lf 16443547813) (lf 16443547813)) (lf 3260741))) (node (node (node (lf 40134926082057) (lf 116561319952468) (lf 40134926082057) (lf 40134926082057)) (node (lf 33538393350157) (lf 1134990678645768216) (lf 33538393350157) (lf 33538393350157)) (node (lf 15906611405) (lf 7896161321232462676012) (lf 15906611405) (lf 15906611405)) (node (lf 7584210993) (lf 103364428267546) (lf 7584210993) (lf 7584210993))) (node (node (lf 945840594210685075) (lf 810734803673841694) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 97318390276241) (lf 1117018061578109028) (lf 97318390276241) (lf 97318390276241)) (node (lf 1540282755446358038) (lf 1135012667535720512) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 139104664395965) (lf 7305793448880598712356) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8043618171440365453450) (lf 878304193998700596) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738222026805) (lf 9150359765465805717532) (lf 35738222026805) (lf 35738222026805)) (node (lf 105785658228184424664186958) (lf 103363220307976) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3490073)) (node (node (lf 125905424130211) (lf 139651063988296) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115691421873) (lf 8264916051025648255006) (lf 106115691421873) (lf 106115691421873)) (node (lf 15503777959) (lf 7231916387398939181068) (lf 15503777959) (lf 15503777959)) (lf 3424597))))) (node (node (node (node (node (lf 155653) (lf 3490135) (lf 155653) (lf 155653)) (node (lf 95119098552453) (lf 1035944471856726100) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115624304816) (lf 86868935376926) (lf 106115624304816) (lf 106115624304816)) (node (lf 16711999657) (lf 8117459182130410602508) (lf 16711999657) (lf 16711999657))) (node (node (lf 9740205152083657170948) (lf 13087408240) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 59926403915789) (lf 783712106733486108) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449731143) (lf 9371900847131911159852) (lf 7449731143) (lf 7449731143)) (node (lf 1666398940121808978) (lf 7305793443383040573466) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 29139004497941) (lf 86870747643934) (lf 29139004497941) (lf 29139004497941)) (node (lf 864788446912544912) (lf 139647641436272) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14967038103) (lf 9298167925027583557696) (lf 14967038103) (lf 14967038103)) (node (lf 1139544861982818492) (lf 8781713118765142343716) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 51129237069845) (lf 954862086377865268) (lf 51129237069845) (lf 51129237069845)) (node (lf 33539064504349) (lf 783712101901647900) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202833862863) (lf 129751499767816) (lf 140202833862863) (lf 140202833862863)) (lf 3440927))) (node (node (node (lf 1335435) (lf 3457381) (lf 1335435) (lf 1335435)) (node (lf 3154452519) (lf 1144031962425442390) (lf 3154452519) (lf 3154452519)) (node (lf 1026932878448541828) (lf 837761894499958824) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040943843) (lf 130851414065166) (lf 16040943843) (lf 16040943843))) (node (node (lf 1155085) (lf 1035911486507892760) (lf 1155085) (lf 1155085)) (node (lf 1062952877965025420) (lf 864783497096069160) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 15101173905) (lf 9372080991117006307372) (lf 15101173905) (lf 15101173905)) (node (lf 7852564565) (lf 1441840) (lf 7852564565) (lf 7852564565))) (node (node (lf 7822122132367603810436) (lf 963862688562855976) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134702322458773) (lf 7084360455804573614104) (lf 134702322458773) (lf 134702322458773)) (node (lf 136353804877976) (lf 123152819290184) (lf 136353804877976) (lf 136353804877976)) (node (lf 8523751521) (lf 129755660517446) (lf 8523751521) (lf 8523751521))) (node (node (lf 121508719730837) (lf 864793392365174842) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115557187757) (lf 7822284264148849655836) (lf 106115557187757) (lf 106115557187757)) (node (lf 1859683) (lf 8117450172732132589576) (lf 1859683) (lf 1859683)) (lf 3211569))) (node (node (node (lf 10000343173) (lf 3342703) (lf 10000343173) (lf 10000343173)) (node (lf 26940786647049) (lf 1117018065000661092) (lf 26940786647049) (lf 26940786647049)) (node (lf 180324806459400) (lf 1144006672785473576) (lf 180324806459400) (lf 180324806459400)) (node (lf 139104127393965) (lf 90169885884436) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 87420906365063) (lf 837755301926486044) (lf 87420906365063) (lf 87420906365063)) (node (lf 855780697969049742) (lf 95667176210478) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14698569875) (lf 9297996781644673400884) (lf 14698569875) (lf 14698569875)) (node (lf 16712114361) (lf 120958896275516) (lf 16712114361) (lf 16712114361))) (node (node (lf 10671546503) (lf 878307491996762156) (lf 10671546503) (lf 10671546503)) (node (lf 3825639449) (lf 6420178592157042720796) (lf 3825639449) (lf 3825639449)) (node (lf 9224371956933029675162) (lf 1008923971792142422) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3416479) (lf 8781541999571487998020) (lf 3416479) (lf 3416479))) (node (node (lf 122606218043535) (lf 963877535526600768) (lf 122606218043535) (lf 122606218043535)) (node (lf 139100905906333) (lf 8486457122796149047324) (lf 139100905906333) (lf 139100905906333)) (node (lf 13134604253569890156580) (lf 8781316788803793485836) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3473723))) (node (node (node (lf 10134560903) (lf 3219847) (lf 10134560903) (lf 10134560903)) (node (lf 12416524453) (lf 1135043458626453624) (lf 12416524453) (lf 12416524453)) (node (lf 1925339) (lf 9150422824656682041388) (lf 1925339) (lf 1925339)) (node (lf 140203773485287) (lf 8707854076080038838292) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 9731940489) (lf 107212853608476) (lf 9731940489) (lf 9731940489)) (node (lf 11215908654132681343016) (lf 138548129792072) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 121510330785941) (lf 102262098165818) (lf 121510330785941) (lf 121510330785941)) (node (lf 2072701) (lf 130857722298476) (lf 2072701) (lf 2072701))) (node (node (lf 828746454143238280) (lf 954858787842981934) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16711622809) (lf 756690506821730332) (lf 16711622809) (lf 16711622809)) (node (lf 8265136760400524181660) (lf 8117197971152999383048) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3211535)) (node (node (lf 29140078370853) (lf 116561319460936) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575583) (lf 9298194926834138529820) (lf 12953575583) (lf 12953575583)) (node (lf 9003074083391570215076) (lf 90169349013516) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3227975)))) (node (node (node (node (lf 548871) (lf 3244381) (lf 548871) (lf 548871)) (node (lf 99517413499013) (lf 1117009268907638868) (lf 99517413499013) (lf 99517413499013)) (node (lf 581699) (lf 1134993975838375966) (lf 581699) (lf 581699)) (node (lf 136354878750888) (lf 8707854071681992327180) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 92919001391241) (lf 756688309610414104) (lf 92919001391241) (lf 92919001391241)) (node (lf 103915728511141) (lf 1008892088102420508) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449731087) (lf 9371909854331165917228) (lf 7449731087) (lf 7449731087)) (node (lf 2056419) (lf 8191246166121964421146) (lf 2056419) (lf 2056419))) (node (node (lf 83417800140907063963435012) (lf 1144001176099864606) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538661720085) (lf 6346382606463792283672) (lf 33538661720085) (lf 33538661720085)) (node (lf 16711868629) (lf 9371972915721065496640) (lf 16711868629) (lf 16711868629)) (node (lf 140203773386943) (lf 122057602613296) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 33537050976269) (lf 1008913530995081268) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860061) (lf 783712104586002460) (lf 68723570860061) (lf 68723570860061)) (node (lf 9371954918371161194702) (lf 8191093033839028895752) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3375401))) (node (node (node (lf 1597603) (lf 3457383) (lf 1597603) (lf 1597603)) (node (lf 11745435815) (lf 123158389456992) (lf 11745435815) (lf 11745435815)) (node (lf 98530627489893313900199942) (lf 9298023796645367906344) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 68727060930661) (lf 7231817312605183361044) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9887652997285959254020) (lf 1116999920173121560) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 26941189316623) (lf 1144006673993547816) (lf 26941189316623) (lf 26941189316623)) (node (lf 123159128408208) (lf 9298023799943902789678) (lf 123159128408208) (lf 123159128408208)) (node (lf 16712114405) (lf 1802332) (lf 16712114405) (lf 16712114405))) (node (node (lf 7822230220957885309060) (lf 107213658914856) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1098979476296204436) (lf 9298023787849274884120) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6376104027) (lf 1144039658134208584) (lf 6376104027) (lf 6376104027)) (node (lf 8389599329) (lf 130856648556636) (lf 8389599329) (lf 8389599329))) (node (node (lf 990895282651873420) (lf 102263910432826) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 103916399599773) (lf 8486367050803601473564) (lf 103916399599773) (lf 103916399599773)) (node (lf 15772459235) (lf 8781541966586139164680) (lf 15772459235) (lf 15772459235)) (lf 3391797))) (node (node (node (lf 11074117765) (lf 3391859) (lf 11074117765) (lf 11074117765)) (node (lf 10920724715757726105608) (lf 126453166243942) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12175328519692063621130) (lf 7084333445201925619756) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1135037413930401964) (lf 103364025614356) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 96217938911367) (lf 864776894858919964) (lf 96217938911367) (lf 96217938911367)) (node (lf 1071961176664227982) (lf 1135006071808557108) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51132995624981) (lf 9150449850652492824628) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389615675) (lf 122058944790596) (lf 8389615675) (lf 8389615675))) (node (node (lf 1253401) (lf 1026927928967725100) (lf 1253401) (lf 1253401)) (node (lf 3825541145) (lf 8264852999531353325596) (lf 3825541145) (lf 3825541145)) (node (lf 53332555767837) (lf 1135030259722092640) (lf 53332555767837) (lf 53332555767837)) (node (lf 3383707) (lf 8781713136357328388164) (lf 3383707) (lf 3383707))) (node (node (lf 999903581552459926) (lf 1026927930309902400) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9298023808194401632412) (lf 8265105201110486532124) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 130307497681093) (lf 7305604284502109274124) (lf 130307497681093) (lf 130307497681093)) (lf 3326269))) (node (node (node (lf 11208351879) (lf 85771571781660) (lf 11208351879) (lf 11208351879)) (node (lf 11879653513) (lf 1144052856904466556) (lf 11879653513) (lf 11879653513)) (node (lf 1679557) (lf 9150449846254446313516) (lf 1679557) (lf 1679557)) (node (lf 1144045712696983758) (lf 103364428267546) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1204243) (lf 1116999920441557020) (lf 1204243) (lf 1204243)) (node (lf 97318524526761) (lf 1135023663994601556) (lf 97318524526761) (lf 97318524526761)) (node (lf 16443416773) (lf 1135009369001164858) (lf 16443416773) (lf 16443416773)) (node (lf 68726792364093) (lf 120957285662756) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85232590831888008332066826) (lf 95666840666158) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105016045559963) (lf 6641602571436743295004) (lf 105016045559963) (lf 105016045559963)) (node (lf 9298167940976408625308) (lf 6493947543058389352456) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3326223)) (node (node (lf 55528894341157) (lf 126456924258376) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325179) (lf 9298275991627431346204) (lf 17114325179) (lf 17114325179)) (node (lf 1612345298024710182) (lf 103363488743436) (lf 1612345298024710182) (lf 1612345298024710182)) (lf 3195211)))) (node (node (node (node (lf 1204357) (lf 3162463) (lf 1204357) (lf 1204357)) (node (lf 6641602578041397330052) (lf 1144030866671910996) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1859779) (lf 7084324435803647606824) (lf 1859779) (lf 1859779)) (node (lf 7449976939) (lf 7231790287708884205582) (lf 7449976939) (lf 7449976939))) (node (node (lf 756688309946753158) (lf 864774700667502616) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 130304812916909) (lf 1134992877669023772) (lf 130304812916909) (lf 130304812916909)) (node (lf 1695887) (lf 9371954890327439704108) (lf 1695887) (lf 1695887)) (node (lf 2007157) (lf 96768029491236) (lf 2007157) (lf 2007157))) (node (node (lf 86321931657349) (lf 878300894658461736) (lf 86321931657349) (lf 86321931657349)) (node (lf 11363716797751741415444) (lf 6641602569237720039448) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 16711868569) (lf 9298276011418640646208) (lf 16711868569) (lf 16711868569)) (node (lf 140203706269886) (lf 122058407919676) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 86322065875085) (lf 98965375549492) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738221912093) (lf 6862999529118679597084) (lf 35738221912093) (lf 35738221912093)) (node (lf 9371954918370892693662) (lf 120955406614536) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3506473))) (node (node (node (lf 2483101701) (lf 3244397) (lf 2483101701) (lf 2483101701)) (node (lf 15503515811) (lf 1135030264486920288) (lf 15503515811) (lf 15503515811)) (node (lf 127008023044231) (lf 8265096200508301541416) (lf 127008023044231) (lf 127008023044231)) (node (lf 13429788193594314408036) (lf 96766955749396) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 7527046280383705464964) (lf 1144021517937393688) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91277957943850287122137102) (lf 954857688666898476) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5839167571) (lf 8265096203806836424750) (lf 5839167571) (lf 5839167571)) (node (lf 16980549813) (lf 107763951239216) (lf 16980549813) (lf 16980549813))) (node (node (lf 5838675991) (lf 1135014319756378152) (lf 5838675991) (lf 5838675991)) (node (lf 1515671) (lf 9150593950447406153752) (lf 1515671) (lf 1515671)) (node (lf 14832853203) (lf 139646433361992) (lf 14832853203) (lf 14832853203)) (node (lf 8389402689) (lf 8117459201921619902512) (lf 8389402689) (lf 8389402689))) (node (node (lf 17044242358287) (lf 1135014320964337722) (lf 17044242358287) (lf 17044242358287)) (node (lf 106115557138589) (lf 9371810766343270563868) (lf 106115557138589) (lf 106115557138589)) (node (lf 8634112179769926238370) (lf 78074720927756) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3408183))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (node (lf 11342766245) (lf 1144040762276560998) (lf 11342766245) (lf 11342766245)) (node (lf 1925325) (lf 7084360466799689891884) (lf 1925325) (lf 1925325)) (node (lf 69826572574823) (lf 122055723565076) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7600842271574581174410) (lf 954870333855924252) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 62125695688749) (lf 105562780860480) (lf 62125695688749) (lf 62125695688749)) (node (lf 12544308438262509879364) (lf 1116991671688364084) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16980599019) (lf 122059079008326) (lf 16980599019) (lf 16980599019))) (node (node (lf 1261038683667218440) (lf 1116999921515298860) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12416622761) (lf 6346436651858344083484) (lf 12416622761) (lf 12416622761)) (node (lf 12839366271999406669852) (lf 9372081019704308629600) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3326217) (lf 8707863122861712195676) (lf 3326217) (lf 3326217))) (node (node (lf 1306097770557636643) (lf 107215269527616) (lf 1306097770557636643) (lf 1306097770557636643)) (node (lf 8523358271) (lf 8412724189696705167388) (lf 8523358271) (lf 8523358271)) (node (lf 15906676933) (lf 96766418878476) (lf 15906676933) (lf 15906676933)) (lf 3178821))) (node (node (node (lf 7305658333200028598407) (lf 102264246198330) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 33538393350181) (lf 954846693550620696) (lf 33538393350181) (lf 33538393350181)) (node (lf 14832738501) (lf 1116987273641525292) (lf 14832738501) (lf 14832738501)) (node (lf 1144045712428351662) (lf 129752707727386) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10403094675) (lf 1144021518205829148) (lf 10403094675) (lf 10403094675)) (node (lf 97318524493969) (lf 1026943870007279712) (lf 97318524493969) (lf 97318524493969)) (node (lf 9003002017000365523092) (lf 1035933474257174592) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139105067049149) (lf 7231970443788607258660) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6862900449933387776138) (lf 1135002772938129454) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 137451571470490) (lf 7822194192156302082076) (lf 137451571470490) (lf 137451571470490)) (node (lf 53332690001951) (lf 90169080578056) (lf 53332690001951) (lf 53332690001951)) (lf 3375385)) (node (node (lf 88255274414894044227608580) (lf 136352529055816) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1581121) (lf 6862963501421172195358) (lf 1581121) (lf 1581121)) (node (lf 15504007335) (lf 122055186694156) (lf 15504007335) (lf 15504007335)) (lf 3342667)))) (node (node (node (node (lf 1204359) (lf 3342687) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 117660831318102) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940559313576148996) (lf 9150359772062875484200) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8255299691) (lf 107761669537806) (lf 8255299691) (lf 8255299691))) (node (node (lf 221195) (lf 954846693215076376) (lf 221195) (lf 221195)) (node (lf 130303739076749) (lf 1008893187614048286) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845519) (lf 1135001672419770412) (lf 16040845519) (lf 16040845519)) (node (lf 8121131061) (lf 120957285662756) (lf 8121131061) (lf 8121131061))) (node (node (lf 117108525670533) (lf 92368305455144) (lf 117108525670533) (lf 117108525670533)) (node (lf 101716973625493) (lf 774702706307989528) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711950489) (lf 116555749425224) (lf 16711950489) (lf 16711950489)) (node (lf 8523849793) (lf 122058944790596) (lf 8523849793) (lf 8523849793))) (node (node (lf 121506572230797) (lf 1135006071473012788) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570745373) (lf 9150422815860589019164) (lf 68723570745373) (lf 68723570745373)) (node (lf 15101321437) (lf 7231916385199915925512) (lf 15101321437) (lf 15101321437)) (lf 3440943))) (node (node (node (lf 4630618117) (lf 3162479) (lf 4630618117) (lf 4630618117)) (node (lf 8486285992611741450374) (lf 1035953267949748324) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035945575395639430) (lf 9298167911833444024360) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429788193594314358828) (lf 120956211920916) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 9961593097067773902854) (lf 774704907143184412) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 131404458762415) (lf 94567664582700) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698586323) (lf 1135002771931398190) (lf 14698586323) (lf 14698586323)) (node (lf 9298276040562678857908) (lf 129754184122416) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10268893319) (lf 878300894926897196) (lf 10268893319) (lf 10268893319)) (node (lf 104465954029718) (lf 1143997876692451352) (lf 104465954029718) (lf 104465954029718)) (node (lf 16846151899) (lf 8412724220483030745172) (lf 16846151899) (lf 16846151899)) (node (lf 7584096321) (lf 8117450201319434911804) (lf 7584096321) (lf 7584096321))) (node (node (lf 87421577519247) (lf 107215269199936) (lf 87421577519247) (lf 87421577519247)) (node (lf 139101174472861) (lf 1134992876326420508) (lf 139101174472861) (lf 139101174472861)) (node (lf 64328745918533) (lf 81373255860236) (lf 64328745918533) (lf 64328745918533)) (lf 3522871))) (node (node (node (lf 4764803079) (lf 3449251) (lf 4764803079) (lf 4764803079)) (node (lf 101716705222821) (lf 138551552344176) (lf 101716705222821) (lf 101716705222821)) (node (lf 1925327) (lf 9371756731943835041836) (lf 1925327) (lf 1925327)) (node (lf 69826438291503) (lf 8191237155624174780436) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 97316511015049) (lf 1026906486276390940) (lf 97316511015049) (lf 97316511015049)) (node (lf 35737416605737) (lf 123154966773832) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544308438262509764628) (lf 864793390553235514) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 17114816731) (lf 129757136912476) (lf 17114816731) (lf 17114816731))) (node (node (lf 101715094446217) (lf 810743599766863918) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526425) (lf 7822176177757792567324) (lf 12953526425) (lf 12953526425)) (node (lf 139103322218709) (lf 1144052852273938544) (lf 139103322218709) (lf 139103322218709)) (lf 3260685)) (node (node (lf 124255955353763) (lf 1135014321366990912) (lf 124255955353763) (lf 124255955353763)) (node (lf 4228243487) (lf 9298167905236374257692) (lf 4228243487) (lf 4228243487)) (node (lf 15369543845) (lf 120955675049996) (lf 15369543845) (lf 15369543845)) (lf 3293509))) (node (node (node (lf 9740061028098481635332) (lf 123154967126112) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 59927477755949) (lf 1143997877900525592) (lf 59927477755949) (lf 59927477755949)) (node (lf 14832738445) (lf 8265096202707324796972) (lf 14832738445) (lf 14832738445)) (node (lf 7584194609) (lf 107762474844186) (lf 7584194609) (lf 7584194609))) (node (node (lf 1220629) (lf 864777999202385950) (lf 1220629) (lf 1220629)) (node (lf 106114751766673) (lf 1135032460087623780) (lf 106114751766673) (lf 106114751766673)) (node (lf 1540278906820018198) (lf 1144019866924679232) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 139104127525053) (lf 8117450188125295378468) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8043618172539877081226) (lf 864790093830291508) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738222026797) (lf 9297933718055750565916) (lf 35738222026797) (lf 35738222026797)) (node (lf 105784551419033653416149022) (lf 107761266884616) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3522841)) (node (node (lf 99517413499043) (lf 963886877818667092) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115557171377) (lf 774706004842872862) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407143297191) (lf 8117360102938608271372) (lf 131407143297191) (lf 131407143297191)) (lf 3490133))))) (node (node (node (node (node (lf 286725) (lf 3539287) (lf 286725) (lf 286725)) (node (lf 125905692598437) (lf 116557561593940) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115624272048) (lf 1144001175227007006) (lf 106115624272048) (lf 106115624272048)) (node (lf 16711983273) (lf 8191246158425383026700) (lf 16711983273) (lf 16711983273))) (node (node (lf 84122371432583) (lf 136352529252472) (lf 84122371432583) (lf 84122371432583)) (node (lf 59927477723149) (lf 864776900026302492) (lf 59927477723149) (lf 59927477723149)) (node (lf 5302181903) (lf 8265105209906579554348) (lf 5302181903) (lf 5302181903)) (node (lf 2056437) (lf 8117450182627737239578) (lf 2056437) (lf 2056437))) (node (node (lf 46731190542357) (lf 1116979578335592478) (lf 46731190542357) (lf 46731190542357)) (node (lf 864788446912512144) (lf 1135043455203901560) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14430036119) (lf 9371954901322555981888) (lf 14430036119) (lf 14430036119)) (node (lf 2089087) (lf 103365904662576) (lf 2089087) (lf 2089087))) (node (node (lf 33537051025421) (lf 954870335466537012) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570860085) (lf 7822203199355556839452) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202833862815) (lf 130851011411976) (lf 140202833862815) (lf 140202833862815)) (lf 3391779))) (node (node (node (lf 1597579) (lf 3539301) (lf 1597579) (lf 1597579)) (node (lf 6912548903) (lf 1144031966183538774) (lf 6912548903) (lf 6912548903)) (node (lf 1026937276495052932) (lf 864783492264230952) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16846282987) (lf 122055320911886) (lf 16846282987) (lf 16846282987))) (node (node (lf 1206980094170578948) (lf 83572212760600) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1062952877763625100) (lf 92368640999464) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15034073292) (lf 864786790799114286) (lf 15034073292) (lf 15034073292)) (node (lf 7852564533) (lf 1540156) (lf 7852564533) (lf 7852564533))) (node (node (lf 7822230220957885309074) (lf 1008898684836642856) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 846777897163456660) (lf 7822284261949826400280) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 136354475983000) (lf 1117015860944044104) (lf 136354475983000) (lf 136354475983000)) (node (lf 8523751489) (lf 130855172161606) (lf 8523751489) (lf 8523751489))) (node (node (lf 121508719730829) (lf 878307492936286266) (lf 121508719730829) (lf 121508719730829)) (node (lf 139101174472891) (lf 7896071240443822080028) (lf 139101174472891) (lf 139101174472891)) (node (lf 6913040483) (lf 8191237149027105013768) (lf 6913040483) (lf 6913040483)) (lf 3244337))) (node (node (node (lf 11074084997) (lf 3375473) (lf 11074084997) (lf 11074084997)) (node (lf 31339370061833) (lf 1135032463510175844) (lf 31339370061833) (lf 31339370061833)) (node (lf 745551) (lf 9298275998224501112872) (lf 745551) (lf 745551)) (node (lf 1135037413930598604) (lf 7231862348601457147924) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 96216999387271) (lf 878304192388087836) (lf 96216999387271) (lf 96216999387271)) (node (lf 1071961176731410598) (lf 1135002773273673774) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8043744303020015894674) (lf 864790089333997620) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2039993) (lf 129754989428796) (lf 2039993) (lf 2039993))) (node (node (lf 14429708439) (lf 107213927022636) (lf 14429708439) (lf 14429708439)) (node (lf 8120639541) (lf 6641539521041959993372) (lf 8120639541) (lf 8120639541)) (node (lf 1810525) (lf 1144031961552912470) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 8191345268403510935620) (lf 3449251) (lf 3449251))) (node (node (lf 122608365592719) (lf 1008911878976176192) (lf 122608365592719) (lf 122608365592719)) (node (lf 7084401006900703232156) (lf 954848890426392604) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15906676963) (lf 84671790792716) (lf 15906676963) (lf 15906676963)) (lf 3522875))) (node (node (node (lf 11208302727) (lf 3416479) (lf 11208302727) (lf 11208302727)) (node (lf 11342749833) (lf 1144050654123114616) (lf 11342749833) (lf 11342749833)) (node (lf 1794187) (lf 9297996777246626889772) (lf 1794187) (lf 1794187)) (node (lf 140203773485231) (lf 8781650059574266019860) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11879456909) (lf 1116978477548142603) (lf 11879456909) (lf 11879456909)) (node (lf 11216124826914795126824) (lf 139647641436232) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14832804037) (lf 1144016568389795898) (lf 14832804037) (lf 14832804037)) (node (lf 8389501021) (lf 96768029491236) (lf 8389501021) (lf 8389501021))) (node (node (lf 1269787) (lf 954870335063883822) (lf 1269787) (lf 1269787)) (node (lf 9150449853405299277976) (lf 9150341751067296202780) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9298167940976811344028) (lf 81372987424776) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3244303)) (node (node (lf 24741763391493) (lf 117660831105096) (lf 24741763391493) (lf 24741763391493)) (node (lf 17114341567) (lf 1116978477548830748) (lf 17114341567) (lf 17114341567)) (node (lf 1892455) (lf 6936714439023520940044) (lf 1892455) (lf 1892455)) (lf 3342663)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277149) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 1135023663659057236) (lf 125906229502117) (lf 125906229502117)) (node (lf 1614019) (lf 1144001175227334686) (lf 1614019) (lf 1614019)) (node (lf 16644882600) (lf 8781641047976964751372) (lf 16644882600) (lf 16644882600))) (node (node (lf 684626317392527492) (lf 774702708119928856) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 97318390243469) (lf 1026906486611935260) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695943) (lf 1008900882047959084) (lf 1695943) (lf 1695943)) (node (lf 2056403) (lf 8707755000186771390490) (lf 2056403) (lf 2056403))) (node (node (lf 83418980840616371656237060) (lf 878296496611885096) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11363464596172608667668) (lf 7084252369413516525592) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 14430150809) (lf 1116998268758130752) (lf 14430150809) (lf 14430150809)) (node (lf 140204511707358) (lf 129754184122416) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 51129237020685) (lf 1026919680415924276) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738221977645) (lf 9150368772665060474908) (lf 35738221977645) (lf 35738221977645)) (node (lf 8265145767599913156766) (lf 8707601867903835865096) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3408169))) (node (node (node (lf 7158066364012550996100) (lf 3539303) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342766215) (lf 1117015865977405536) (lf 11342766215) (lf 11342766215)) (node (lf 98531217785703672605851654) (lf 9371810772940340330536) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129722662957) (lf 8781343814799604269076) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 95118293082253) (lf 1134990678310223896) (lf 95118293082253) (lf 95118293082253)) (node (lf 61026184060943) (lf 837764098355052588) (lf 61026184060943) (lf 61026184060943)) (node (lf 15034073232) (lf 1008901980485648430) (lf 15034073232) (lf 15034073232)) (node (lf 16712114357) (lf 1818718) (lf 16712114357) (lf 16712114357))) (node (node (lf 1237015) (lf 1116985075893731368) (lf 1237015) (lf 1237015)) (node (lf 1396149973103722518) (lf 9371810764144247308312) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 6241869851) (lf 1144040757645852744) (lf 6241869851) (lf 6241869851)) (node (lf 8389599297) (lf 129757271130206) (lf 8389599297) (lf 8389599297))) (node (node (lf 8117414155484147122316) (lf 107214866874426) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139100906021037) (lf 864776897878818844) (lf 139100906021037) (lf 139100906021037)) (node (lf 15369789603) (lf 8191345235418162102280) (lf 15369789603) (lf 15369789603)) (lf 3473717))) (node (node (node (lf 13221601413) (lf 3424627) (lf 13221601413) (lf 13221601413)) (node (lf 10920724719606218145800) (lf 126456924340326) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1695949) (lf 783720900679024684) (lf 1695949) (lf 1695949)) (node (lf 1135037413527748780) (lf 107762072190996) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 6420178585566483398790) (lf 878307490923020316) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1450033) (lf 1144013271063314484) (lf 1450033) (lf 1450033)) (node (lf 64327672045637) (lf 9298023803242437673012) (lf 64327672045637) (lf 64327672045637)) (node (lf 8523833435) (lf 129755526299716) (lf 8523833435) (lf 8523833435))) (node (node (lf 31337759285257) (lf 94567329038380) (lf 31337759285257) (lf 31337759285257)) (node (lf 8120639529) (lf 711654510547943452) (lf 8120639529) (lf 8120639529)) (node (lf 68725987057693) (lf 1144037459111051360) (lf 68725987057693) (lf 68725987057693)) (node (lf 3178761) (lf 8191345269503022563398) (lf 3178761) (lf 3178761))) (node (node (lf 999903581552459918) (lf 1035933476740448320) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564735) (lf 963856089681149980) (lf 1564735) (lf 1564735)) (node (lf 130307497681061) (lf 8117261023746805940236) (lf 130307497681061) (lf 130307497681061)) (lf 3350935))) (node (node (node (lf 13355835527) (lf 86871083409438) (lf 13355835527) (lf 13355835527)) (node (lf 12416524425) (lf 756688309945958424) (lf 12416524425) (lf 12416524425)) (node (lf 1810637) (lf 9298023798844391161900) (lf 1810637) (lf 1810637)) (node (lf 1144045712696983726) (lf 107762474844186) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1812111379) (lf 1134992877333479452) (lf 1812111379) (lf 1812111379)) (node (lf 106114751783085) (lf 1144030863249358932) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295802005) (lf 1144016568390123578) (lf 14295802005) (lf 14295802005)) (node (lf 114852565098911132447113276) (lf 122056797306916) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 85232590957989897477251082) (lf 107214061568046) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 138001394393243) (lf 6862963500321660567580) (lf 138001394393243) (lf 138001394393243)) (node (lf 1826911) (lf 8117261021547782684680) (lf 1826911) (lf 1826911)) (lf 3358995)) (node (node (lf 88253503491431971867082756) (lf 9329049672) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819226783) (lf 9372062967922403770396) (lf 12819226783) (lf 12819226783)) (node (lf 1612349146650951718) (lf 107761535320076) (lf 1612349146650951718) (lf 1612349146650951718)) (lf 3244363)))) (node (node (node (node (lf 1335429) (lf 3211615) (lf 1335429) (lf 1335429)) (node (lf 8412526040113757855906) (lf 1008923973604081750) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1613893) (lf 774711499716657192) (lf 1613893) (lf 1613893)) (node (lf 7315742819) (lf 8781316789903305113614) (lf 7315742819) (lf 7315742819))) (node (node (lf 756688309946753156) (lf 878307490654584856) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 130304007577741) (lf 1144000076923781148) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972615) (lf 9371972904725949218860) (lf 14966972615) (lf 14966972615)) (node (lf 8389599349) (lf 103365099356196) (lf 8389599349) (lf 8389599349))) (node (node (lf 99516339658901) (lf 837761898996252712) (lf 99516339658901) (lf 99516339658901)) (node (lf 103916265447589) (lf 6862963498122637312024) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711950549) (lf 9372062987713613070400) (lf 16711950549) (lf 16711950549)) (node (lf 8523849849) (lf 129754989428796) (lf 8523849849) (lf 8523849849))) (node (node (lf 103914386186389) (lf 107214464221236) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723839311917) (lf 7084360458003596869660) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371950412022486253726) (lf 122054918258696) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3391789))) (node (node (node (lf 4630585349) (lf 3260781) (lf 4630585349) (lf 4630585349)) (node (lf 11745419399) (lf 1144037459983581280) (lf 11745419399) (lf 11745419399)) (node (lf 1035945575865442498) (lf 9298113868637915480104) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13429734148749317144620) (lf 103364025614356) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 7527046286980976582794) (lf 711654512359882780) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318524477583) (lf 963864887921655852) (lf 97318524477583) (lf 97318524477583)) (node (lf 5704933395) (lf 9298113871936450363438) (lf 5704933395) (lf 5704933395)) (node (lf 16443547861) (lf 108863462883376) (lf 16443547861) (lf 16443547861))) (node (node (lf 5838725143) (lf 1144006673658003496) (lf 5838725143) (lf 5838725143)) (node (lf 1564839) (lf 9298167903037351002136) (lf 1564839) (lf 1564839)) (node (lf 16846135515) (lf 1135043453861691464) (lf 16846135515) (lf 16846135515)) (node (lf 8121098337) (lf 8707854091473201627184) (lf 8121098337) (lf 8121098337))) (node (node (lf 52228882915343) (lf 1144016569262653498) (lf 52228882915343) (lf 52228882915343)) (node (lf 139101174472885) (lf 954848888547246108) (lf 139101174472885) (lf 139101174472885)) (node (lf 1876069) (lf 8117206980551277395980) (lf 1876069) (lf 1876069)) (lf 3424567))) (node (node (node (lf 7231862348606289805445) (lf 3375481) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318121824393) (lf 136348770959472) (lf 97318121824393) (lf 97318121824393)) (node (lf 1679499) (lf 7822230229749414133804) (lf 1679499) (lf 1679499)) (node (lf 62129856897071) (lf 129752305074196) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7600842271574514024582) (lf 963856091493089308) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 35737416622121) (lf 1116998270368809024) (lf 35737416622121) (lf 35737416622121)) (node (lf 12544308438262509879316) (lf 1144013269855240244) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16980599003) (lf 129755660517446) (lf 16980599003) (lf 16980599003))) (node (node (lf 1261038683667202056) (lf 1135001673426501676) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 12416622745) (lf 6420223628153316507676) (lf 12416622745) (lf 12416622745)) (node (lf 12839492374438441861148) (lf 1117018059967430756) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3178765) (lf 8781713149551467921500) (lf 3178765) (lf 3178765))) (node (node (lf 11208532131) (lf 1116998270033264704) (lf 11208532131) (lf 11208532131)) (node (lf 4228341807) (lf 8486511165991677591580) (lf 4228341807) (lf 4228341807)) (node (lf 15906676901) (lf 103363488743436) (lf 15906676901) (lf 15906676901)) (lf 3195205))) (node (node (node (lf 1122313) (lf 9664815176) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 83572548304920) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906480325) (lf 1135001672419442732) (lf 15906480325) (lf 15906480325)) (node (lf 7584211053) (lf 6936714446720102334490) (lf 7584211053) (lf 7584211053))) (node (node (lf 14161191059) (lf 756691608145297438) (lf 14161191059) (lf 14161191059)) (node (lf 106114751783057) (lf 1135030261064368224) (lf 106114751783057) (lf 106114751783057)) (node (lf 1761367) (lf 105560633049152) (lf 1761367) (lf 1761367)) (node (lf 139104664527069) (lf 7305757420083579682852) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8043492070650799079562) (lf 1135014320159031342) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 137451705688218) (lf 8264916049926136627228) (lf 137451705688218) (lf 137451705688218)) (node (lf 69825498701855) (lf 1114120) (lf 69825498701855) (lf 69825498701855)) (lf 3408153)) (node (node (lf 95119098552483) (lf 138551552344136) (lf 95119098552483) (lf 95119098552483)) (node (lf 4362575921) (lf 7822194193255813709854) (lf 4362575921) (lf 4362575921)) (node (lf 16040911047) (lf 129751768203276) (lf 16040911047) (lf 16040911047)) (lf 3375445)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 8412526040113757855876) (lf 1117010364661170262) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 11953940565910645915652) (lf 9297933724652820332584) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040960235) (lf 108861181181966) (lf 16040960235) (lf 16040960235))) (node (node (lf 1155211) (lf 963853892469833752) (lf 1155211) (lf 1155211)) (node (lf 130304812884109) (lf 1134993977180651550) (lf 130304812884109) (lf 130304812884109)) (node (lf 14966972559) (lf 1144008871808729132) (lf 14966972559) (lf 14966972559)) (node (lf 8389566565) (lf 122056797306916) (lf 8389566565) (lf 8389566565))) (node (node (lf 117110136348821) (lf 107213658587176) (lf 117110136348821) (lf 117110136348821)) (node (lf 103915996881045) (lf 9150368770466037219352) (lf 103915996881045) (lf 103915996881045)) (node (lf 136354475983060) (lf 1135023662652096584) (lf 136354475983060) (lf 136354475983060)) (node (lf 8523817073) (lf 129755526299716) (lf 8523817073) (lf 8523817073))) (node (node (lf 121508719730843) (lf 1135014320561684532) (lf 121508719730843) (lf 121508719730843)) (node (lf 95509714830349899919622172) (lf 9297996768450533867548) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15101321437) (lf 7305703361494888349704) (lf 15101321437) (lf 15101321437)) (lf 3457327))) (node (node (node (lf 4630683653) (lf 3211631) (lf 4630683653) (lf 4630683653)) (node (lf 1384489) (lf 125353654616164) (lf 1384489) (lf 1384489)) (node (lf 8486466157489704943750) (lf 9371954888128416448552) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104127639781) (lf 122055723565076) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 9961593105863866925062) (lf 878296495806578716) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 131403519221903) (lf 1116987275252531244) (lf 131403519221903) (lf 131403519221903)) (node (lf 14295916691) (lf 1144009971320356910) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 130853695766576) (lf 2039929) (lf 2039929))) (node (node (lf 14429659287) (lf 837764098019508268) (lf 14429659287) (lf 14429659287)) (node (lf 1515577) (lf 9298275989428408090648) (lf 1515577) (lf 1515577)) (node (lf 14967070875) (lf 1008922872280514644) (lf 14967070875) (lf 14967070875)) (node (lf 3162371) (lf 8117459212916736180292) (lf 3162371) (lf 3162371))) (node (node (lf 122606218076311) (lf 954868683447631936) (lf 122606218076311) (lf 122606218076311)) (node (lf 103915996946589) (lf 1144000075715379228) (lf 103915996946589) (lf 103915996946589)) (node (lf 59930162274341) (lf 6493920523659648335884) (lf 59930162274341) (lf 59930162274341)) (lf 3359035))) (node (node (node (lf 1543626759) (lf 3473785) (lf 1543626759) (lf 1543626759)) (node (lf 97318121808009) (lf 139647305891952) (lf 97318121808009) (lf 97318121808009)) (node (lf 1695883) (lf 7084387488397454164012) (lf 1695883) (lf 1695883)) (node (lf 110621361578709332567834702) (lf 8781532965983954173972) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 9731956873) (lf 1026927927893983260) (lf 9731956873) (lf 9731956873)) (node (lf 62125695672361) (lf 125353990062152) (lf 62125695672361) (lf 62125695672361)) (node (lf 14832804051) (lf 9150449853951027707962) (lf 14832804051) (lf 14832804051)) (node (lf 17114816699) (lf 130856648556636) (lf 17114816699) (lf 17114816699))) (node (node (lf 10268876937) (lf 864786795295408174) (lf 10268876937) (lf 10268876937)) (node (lf 16711688377) (lf 7895963154052764991516) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218653) (lf 9372081032898448162936) (lf 139103322218653) (lf 139103322218653)) (lf 3293453)) (node (node (lf 1351717) (lf 1144019867797536832) (lf 1351717) (lf 1351717)) (node (lf 8523341855) (lf 9371954881531346681884) (lf 8523341855) (lf 8523341855)) (node (lf 134706081079493) (lf 122055186694156) (lf 134706081079493) (lf 134706081079493)) (lf 3342661))) (node (node (node (lf 9740205143286557491204) (lf 125357412974692) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 59926672416781) (lf 711654512695427100) (lf 59926672416781) (lf 59926672416781)) (node (lf 15906480269) (lf 8412670155297269645356) (lf 15906480269) (lf 15906480269)) (node (lf 1657386792662171696) (lf 108861986488346) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 15944596496403) (lf 954849991749959710) (lf 15944596496403) (lf 15944596496403)) (node (lf 106114751733905) (lf 1135033559599251558) (lf 106114751733905) (lf 106114751733905)) (node (lf 14967038163) (lf 954868681635692608) (lf 14967038163) (lf 14967038163)) (node (lf 1139548161054703836) (lf 8117459195324550135844) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1286173) (lf 878307492533633076) (lf 1286173) (lf 1286173)) (node (lf 35738222026781) (lf 9371720694350722990108) (lf 35738222026781) (lf 35738222026781)) (node (lf 105785658228184424664121374) (lf 108860778528776) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3162395)) (node (node (lf 125905692565667) (lf 1008922874092453972) (lf 125905692565667) (lf 125905692565667)) (node (lf 869299194305118384) (lf 9150359766565317345310) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1071983720075411622) (lf 8781442889593360089100) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3539285))))) (node (node (node (node (node (lf 155655) (lf 3178845) (lf 155655) (lf 155655)) (node (lf 125906229469349) (lf 116561319690324) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115490054320) (lf 1008893185466564638) (lf 106115490054320) (lf 106115490054320)) (node (lf 16644882660) (lf 8781541968785162420236) (lf 16644882660) (lf 16644882660))) (node (node (lf 92919001325703) (lf 138548129915004) (lf 92919001325703) (lf 92919001325703)) (node (lf 11068532865974057410596) (lf 85771571232796) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 7449862223) (lf 9150548925446248644652) (lf 7449862223) (lf 7449862223)) (node (lf 2007267) (lf 8191237158922709663770) (lf 2007267) (lf 2007267))) (node (node (lf 46732801155093) (lf 1134993976845107230) (lf 46732801155093) (lf 46732801155093)) (node (lf 864788446778294416) (lf 1144050654458658936) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 999917328870719638) (lf 1026926275673751616) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8523735135) (lf 107763951239216) (lf 8523735135) (lf 8523735135))) (node (node (lf 51129237069837) (lf 963869285632622644) (lf 51129237069837) (lf 51129237069837)) (node (lf 33539064438813) (lf 7895990175650529263644) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202699612319) (lf 6936714436824497684488) (lf 140202699612319) (lf 140202699612319)) (lf 3227941))) (node (node (node (lf 1335443) (lf 3359079) (lf 1335443) (lf 1335443)) (node (lf 6912598055) (lf 1026943873429831776) (lf 6912598055) (lf 6912598055)) (node (lf 8412670172895966150788) (lf 864783494948585512) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1941613) (lf 129751902421006) (lf 1941613) (lf 1941613))) (node (node (lf 1206988890263601156) (lf 107212585173016) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 8707709976289488437388) (lf 1116985076229275688) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123159128408208) (lf 864786793483468846) (lf 123159128408208) (lf 123159128408208)) (node (lf 7852433461) (lf 1605700) (lf 7852433461) (lf 7852433461))) (node (node (lf 7822230218758660702340) (lf 1026927928699289640) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1098981675520925860) (lf 864774698855563288) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 136354475966616) (lf 1135030259721961544) (lf 136354475966616) (lf 136354475966616)) (node (lf 8523620417) (lf 122060555403356) (lf 8523620417) (lf 8523620417))) (node (node (lf 846763051944411276) (lf 963872584167505978) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 103916399665325) (lf 8265006121918684200988) (lf 103916399665325) (lf 103916399665325)) (node (lf 6778806307) (lf 8781532959386884407304) (lf 6778806307) (lf 6778806307)) (lf 3309873))) (node (node (node (lf 13221568645) (lf 3482023) (lf 13221568645) (lf 13221568645)) (node (lf 10920724719606218145828) (lf 1144039659006836836) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 876623) (lf 9372062974519473537064) (lf 876623) (lf 876623)) (node (lf 1135037413930598572) (lf 8707601874500905631764) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 96217938927759) (lf 864776894657298443) (lf 96217938927759) (lf 96217938927759)) (node (lf 1071953480082833550) (lf 98965710766132) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1744981) (lf 7822284277342989189172) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 108864805060676) (lf 2056315) (lf 2056315))) (node (node (lf 14429642887) (lf 954870334929666092) (lf 14429642887) (lf 14429642887)) (node (lf 4362543145) (lf 7084261378811794538524) (lf 4362543145) (lf 4362543145)) (node (lf 68725718605909) (lf 9298185957018279116896) (lf 68725718605909) (lf 68725718605909)) (node (lf 3482023) (lf 8707854102468317904964) (lf 3482023) (lf 3482023))) (node (node (lf 855771350710796430) (lf 1008913531800387648) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 9298023808194401697964) (lf 9150539909450900865052) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15369789637) (lf 6493947545257412608012) (lf 15369789637) (lf 15369789637)) (lf 3277117))) (node (node (node (lf 13355786375) (lf 3539325) (lf 13355786375) (lf 13355786375)) (node (lf 101716705222793) (lf 1144050657881211000) (lf 101716705222793) (lf 101716705222793)) (node (lf 1925259) (lf 864785691287486508) (lf 1925259) (lf 1925259)) (node (lf 140203773452463) (lf 90170288537626) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11879456905) (lf 1116978478823964700) (lf 11879456905) (lf 11879456905)) (node (lf 11216124835161333678124) (lf 1008922874427998292) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16443482325) (lf 9298185936127558189114) (lf 16443482325) (lf 16443482325)) (node (lf 8389500989) (lf 103365099356196) (lf 8389500989) (lf 8389500989))) (node (node (lf 32437673631771) (lf 1026927929101942830) (lf 32437673631771) (lf 32437673631771)) (node (lf 1414197357364871227) (lf 9297915703657241051164) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 9298167940976811278492) (lf 81372987424776) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3260687)) (node (node (lf 55528357437477) (lf 123158389325896) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819325103) (lf 1134992876326748188) (lf 12819325103) (lf 12819325103)) (node (lf 61029808365639) (lf 8707601870102859120652) (lf 61029808365639) (lf 61029808365639)) (lf 3490121)))) (node (node (node (node (lf 1106053) (lf 3293533) (lf 1106053) (lf 1106053)) (node (lf 125905692565637) (lf 1135023667417153620) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630403) (lf 6420241649148895789096) (lf 1630403) (lf 1630403)) (node (lf 16644866216) (lf 8781713105571002810380) (lf 16644866216) (lf 16644866216))) (node (node (lf 756683911430455428) (lf 783709907374686232) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 130304007577765) (lf 85771571560476) (lf 130304007577765) (lf 130304007577765)) (node (lf 1827023) (lf 9150593961442522431532) (lf 1827023) (lf 1827023)) (node (lf 1859795) (lf 8781541976481743814682) (lf 1859795) (lf 1859795))) (node (node (lf 86321931657363) (lf 783718703467708456) (lf 86321931657363) (lf 86321931657363)) (node (lf 11363716799950966136868) (lf 702645112269930520) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16711950551) (lf 1135012667536048192) (lf 16711950551) (lf 16711950551)) (node (lf 140204511707326) (lf 107764756545596) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 51131384569877) (lf 1026927929504596020) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738221977629) (lf 9297942725255005323292) (lf 35738221977629) (lf 35738221977629)) (node (lf 9371954918371161194654) (lf 103363220307976) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3424553))) (node (node (node (lf 872488965) (lf 3178861) (lf 872488965) (lf 872488965)) (node (lf 15503532199) (lf 1135030260728823904) (lf 15503532199) (lf 15503532199)) (node (lf 98531217821732469624815622) (lf 92366493515816) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68727060930605) (lf 90169885884436) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 6346382602072256233604) (lf 1135014318682636312) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 61026049777679) (lf 864785696119324716) (lf 61026049777679) (lf 61026049777679)) (node (lf 15034056848) (lf 95665028399150) (lf 15034056848) (lf 15034056848)) (node (lf 16980549861) (lf 1933420) (lf 16980549861) (lf 16980549861))) (node (node (lf 1677910035) (lf 1116999921246863400) (lf 1677910035) (lf 1677910035)) (node (lf 1564857) (lf 1143997876692123672) (lf 1564857) (lf 1564857)) (node (lf 6376087579) (lf 136347495825480) (lf 6376087579) (lf 6376087579)) (node (lf 8389533793) (lf 130856782774366) (lf 8389533793) (lf 8389533793))) (node (node (lf 990895282651824268) (lf 1116994971498381370) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 139100906021021) (lf 9150449837458353291292) (lf 139100906021021) (lf 139100906021021)) (node (lf 15772475619) (lf 8707863076682223829000) (lf 15772475619) (lf 15772475619)) (lf 3506485))) (node (node (node (lf 11074183301) (lf 3473779) (lf 11074183301) (lf 11074183301)) (node (lf 10920724719606218129416) (lf 1135033563021803622) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1679555) (lf 9297942734051098345516) (lf 1679555) (lf 1679555)) (node (lf 1957999) (lf 108861583835156) (lf 1957999) (lf 1957999))) (node (node (lf 7600770206283894702214) (lf 85771235688476) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 26941189365801) (lf 105562780532800) (lf 26941189365801) (lf 26941189365801)) (node (lf 51132995510293) (lf 9371810779537410097204) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523833403) (lf 130855037943876) (lf 8523833403) (lf 8523833403))) (node (node (lf 1261038683667218452) (lf 107213927350316) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 8120639513) (lf 9297870667660967264284) (lf 8120639513) (lf 8120639513)) (node (lf 68725718556701) (lf 9298276029010826690656) (lf 68725718556701) (lf 68725718556701)) (node (lf 3211529) (lf 8707863110767084290118) (lf 3211529) (lf 3211529))) (node (node (lf 999903581552427150) (lf 1035935129564659776) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4362592315) (lf 9298122869240100470812) (lf 4362592315) (lf 4362592315)) (node (lf 125909316706469) (lf 90169349013516) (lf 125909316706469) (lf 125909316706469)) (lf 3408193))) (node (node (node (lf 13355901063) (lf 92368641548328) (lf 13355901063) (lf 13355901063)) (node (lf 6789194545579406164104) (lf 774702708455473176) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1941709) (lf 9371810775139363586092) (lf 1941709) (lf 1941709)) (node (lf 1076488969238724782) (lf 120956614574106) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10109185061857406386195) (lf 1135014318951071772) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 97318524526737) (lf 1008923973939626070) (lf 97318524526737) (lf 97318524526737)) (node (lf 16443416725) (lf 1008911876090298432) (lf 16443416725) (lf 16443416725)) (node (lf 139105067180253) (lf 129753378816036) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 87421711769747) (lf 1116988374428614702) (lf 87421711769747) (lf 87421711769747)) (node (lf 104466222637210) (lf 7084324429206577840156) (lf 104466222637210) (lf 104466222637210)) (node (lf 53332690034775) (lf 8191047997842755108872) (lf 53332690034775) (lf 53332690034775)) (lf 3195157)) (node (node (lf 88255274414894044227608610) (lf 13087146056) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114325167) (lf 9372080982320913285148) (lf 17114325167) (lf 17114325167)) (node (lf 16040911075) (lf 108861046964236) (lf 16040911075) (lf 16040911075)) (lf 3260747)))) (node (node (node (node (lf 1597573) (lf 3277151) (lf 1597573) (lf 1597573)) (node (lf 8412490009117514285188) (lf 1026938372113596502) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 55531042054213) (lf 7822194198753371848744) (lf 55531042054213) (lf 55531042054213)) (node (lf 8255283307) (lf 1163278) (lf 8255283307) (lf 8255283307))) (node (node (lf 106507) (lf 83572212432920) (lf 106507) (lf 106507)) (node (lf 103915460010125) (lf 86871082860574) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714439) (lf 9298194935630231552044) (lf 16040714439) (lf 16040714439)) (node (lf 8121131109) (lf 107763145932836) (lf 8121131109) (lf 8121131109))) (node (node (lf 99516071190661) (lf 864783496760524840) (lf 99516071190661) (lf 99516071190661)) (node (lf 103916265447573) (lf 7084324427007554584600) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101239449) (lf 9372081002112122585152) (lf 15101239449) (lf 15101239449)) (node (lf 8523849841) (lf 130854501072956) (lf 8523849841) (lf 8523849841))) (node (node (lf 121506572230805) (lf 1116991672963498036) (lf 121506572230805) (lf 121506572230805)) (node (lf 33538661785629) (lf 7084387479601361141788) (lf 33538661785629) (lf 33538661785629)) (node (lf 1843297) (lf 129751499767816) (lf 1843297) (lf 1843297)) (lf 3457325))) (node (node (node (lf 1409392645) (lf 3309933) (lf 1409392645) (lf 1409392645)) (node (lf 15503581351) (lf 1144037459110920259) (lf 15503581351) (lf 15503581351)) (node (lf 963883583311200390) (lf 1008898683024703528) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13429788193594314407980) (lf 107762072190996) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 7527046286980775231620) (lf 756690508633669660) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 131403519221927) (lf 1008900884195442732) (lf 131403519221927) (lf 131403519221927)) (node (lf 6107619411) (lf 1008901981559586862) (lf 6107619411) (lf 6107619411)) (node (lf 16443547829) (lf 120958090969136) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268893331) (lf 1144021519011135528) (lf 10268893331) (lf 10268893331)) (node (lf 1564823) (lf 1116976278525575192) (lf 1564823) (lf 1564823)) (node (lf 14832853147) (lf 1144050653250650184) (lf 14832853147) (lf 14832853147)) (node (lf 8121098305) (lf 8781641067768174051376) (lf 8121098305) (lf 8121098305))) (node (node (lf 52228882882575) (lf 1144021520219095098) (lf 52228882882575) (lf 52228882882575)) (node (lf 106115557073053) (lf 1008892084880998428) (lf 106115557073053) (lf 106115557073053)) (node (lf 59930162520133) (lf 81373255860236) (lf 59930162520133) (lf 59930162520133)) (lf 3473719))) (node (node (node (lf 1105927) (lf 3408249) (lf 1105927) (lf 1105927)) (node (lf 11879653543) (lf 136352529055856) (lf 11879653543) (lf 11879653543)) (node (lf 1695939) (lf 9150395803058917769260) (lf 1695939) (lf 1695939)) (node (lf 69826572574767) (lf 130851816718356) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 97316511015053) (lf 1008892087766876188) (lf 97316511015053) (lf 97316511015053)) (node (lf 62125695688745) (lf 1135012668878323776) (lf 62125695688745) (lf 62125695688745)) (node (lf 12544308434414017740820) (lf 9372062981116543303732) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16980598971) (lf 130855172161606) (lf 16980598971) (lf 16980598971))) (node (node (lf 10268893333) (lf 1135014320024813612) (lf 10268893333) (lf 10268893333)) (node (lf 16711622837) (lf 7084306414808068325404) (lf 16711622837) (lf 16711622837)) (node (lf 12839492372788973043740) (lf 1135043453861691504) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3195149)) (node (node (lf 15235063971) (lf 1116999922857476160) (lf 15235063971) (lf 15235063971)) (node (lf 4228341791) (lf 1008892085954936860) (lf 4228341791) (lf 4228341791)) (node (lf 16443547845) (lf 107761535320076) (lf 16443547845) (lf 16443547845)) (lf 3227973))) (node (node (node (lf 40134925950983) (lf 13087408200) (lf 40134925950983) (lf 40134925950983)) (node (lf 59926672416805) (lf 1116976280136253464) (lf 59926672416805) (lf 59926672416805)) (node (lf 13758931085) (lf 1144008871808401452) (lf 13758931085) (lf 13758931085)) (node (lf 62129856946225) (lf 96767358402586) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14161240211) (lf 783713201077731358) (lf 14161240211) (lf 14161240211)) (node (lf 106114751766697) (lf 1144037460319125600) (lf 106114751766697) (lf 106114751766697)) (node (lf 1540282755446358086) (lf 1116998268757803072) (lf 1540282755446358086) (lf 1540282755446358086)) (node (lf 139104664527037) (lf 8117414159328276348964) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8043618172539944263818) (lf 1144009972192886830) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1548349) (lf 774704905331245084) (lf 1548349) (lf 1548349)) (node (lf 69825364418591) (lf 96766150443016) (lf 69825364418591) (lf 69825364418591)) (lf 3473689)) (node (node (lf 99517145063587) (lf 139647305891912) (lf 99517145063587) (lf 99517145063587)) (node (lf 11806208975238779568176) (lf 7895981169550786134046) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16040911015) (lf 130851279847436) (lf 16040911015) (lf 16040911015)) (lf 3391829)))) (node (node (node (node (lf 1597575) (lf 3375461) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 1135024763170685014) (lf 1368103) (lf 1368103)) (node (lf 1026937276964839618) (lf 9371720700947792756776) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15906726115) (lf 120955809267726) (lf 15906726115) (lf 15906726115))) (node (node (lf 1171595) (lf 1008889888743620632) (lf 1171595) (lf 1171595)) (node (lf 846773498580074636) (lf 1144001176435408926) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040714383) (lf 9298276000423524368428) (lf 16040714383) (lf 16040714383)) (node (lf 8389566549) (lf 129753378816036) (lf 8389566549) (lf 8389566549))) (node (node (lf 117110136283269) (lf 954855489308098600) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702859460773) (lf 9297942723055982067736) (lf 134702859460773) (lf 134702859460773)) (node (lf 123159665344664) (lf 1144030862041055304) (lf 123159665344664) (lf 123159665344664)) (node (lf 8523817057) (lf 130855037943876) (lf 8523817057) (lf 8523817057))) (node (node (lf 103914386137229) (lf 1144013270727770164) (lf 103914386137229) (lf 103914386137229)) (node (lf 95509714830349899516968988) (lf 9371783744745506291740) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1843423) (lf 8117360100739585015816) (lf 1843423) (lf 1843423)) (lf 3522863))) (node (node (node (lf 4630814725) (lf 3285391) (lf 4630814725) (lf 4630814725)) (node (lf 22542605918217) (lf 125357412712548) (lf 22542605918217) (lf 22542605918217)) (node (lf 40136939708425) (lf 1116985074618597416) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127639725) (lf 129752305074196) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9961593105864873598986) (lf 783712106397941788) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 131403384938639) (lf 1135001673762045996) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698602707) (lf 9372062977818008420398) (lf 14698602707) (lf 14698602707)) (node (lf 206716307144760) (lf 107764756545596) (lf 206716307144760) (lf 206716307144760))) (node (node (lf 10671546515) (lf 878304193461829676) (lf 10671546515) (lf 10671546515)) (node (lf 4362543157) (lf 9372062965723380514840) (lf 4362543157) (lf 4362543157)) (node (lf 14698569883) (lf 9298185950421209350228) (lf 14698569883) (lf 14698569883)) (node (lf 3252619) (lf 8191246189211708604484) (lf 3252619) (lf 3252619))) (node (node (lf 105014032031887) (lf 954870336271843392) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100905971885) (lf 7896161312436369653788) (lf 139100905971885) (lf 139100905971885)) (node (lf 13134604257418382426180) (lf 7305577262904345001996) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3391803))) (node (node (node (lf 4764852231) (lf 3506553) (lf 4764852231) (lf 4764852231)) (node (lf 11879653541) (lf 139651063988336) (lf 11879653541) (lf 11879653541)) (node (lf 1794243) (lf 7822257251347178405932) (lf 1794243) (lf 1794243)) (node (lf 110620845065368920025317422) (lf 8707754996888236507156) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11879456911) (lf 1035913685531148316) (lf 11879456911) (lf 11879456911)) (node (lf 62126769446957) (lf 9664593992) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916741) (lf 9298023806540972556346) (lf 14295916741) (lf 14295916741)) (node (lf 16846250171) (lf 129757271130206) (lf 16846250171) (lf 16846250171))) (node (node (lf 12416393365) (lf 95666840338478) (lf 12416393365) (lf 12416393365)) (node (lf 12416524441) (lf 8264898035527627112476) (lf 12416524441) (lf 12416524441)) (node (lf 139103053717661) (lf 76974940848136) (lf 139103053717661) (lf 139103053717661)) (lf 3326221)) (node (node (lf 24741763391523) (lf 1144021520621748288) (lf 24741763391523) (lf 24741763391523)) (node (lf 12953575611) (lf 9298185919634883772444) (lf 12953575611) (lf 12953575611)) (node (lf 134706081079461) (lf 129751768203276) (lf 134706081079461) (lf 134706081079461)) (lf 3162439))) (node (node (node (lf 9740205152082650513412) (lf 9664815216) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 33538124849165) (lf 756690508969213980) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695823) (lf 9150539918246993887276) (lf 1695823) (lf 1695823)) (node (lf 958547) (lf 129752707727386) (lf 958547) (lf 958547))) (node (node (lf 46730922074131) (lf 963857191004717086) (lf 46730922074131) (lf 46730922074131)) (node (lf 864788446912544936) (lf 136349106503792) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14430134471) (lf 1008911877164236864) (lf 14430134471) (lf 14430134471)) (node (lf 1139548161054572732) (lf 8191246171619522560036) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 15944730714125) (lf 98965375221812) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723839311931) (lf 6862972507520915324956) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202833862875) (lf 120955406614536) (lf 140202833862875) (lf 140202833862875)) (lf 3195163)) (node (node (lf 125906229436579) (lf 1008922877850550356) (lf 125906229436579) (lf 125906229436579)) (node (lf 869299194305118384) (lf 9371720695450234617886) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16711999717) (lf 8117450174931155845132) (lf 16711999717) (lf 16711999717)) (lf 3359063))))))
set_option maxRecDepth 524288 in
private def p26898 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c9449289170a3614544458fb7123e21bc07482f50b4219c448788df0352195c45b81050fce38b24acc0a111e2242c4ac8e7913693f9e1dd81aa9cf3059c1c38e788e8f0d2c3a347778f22211c3bb4fcd8da21a427dbc0190022024273fc46508ba028404f802500460064008858d1f6e071a6e4c5f70675257e35b832a8cfb19f417f884587de1c4c15b833a8cfb1b4437e82930dfd05566c8845d08aa12a4252859f0b420554306860f12be37244ea82e10e62298436886af0e1a1bf4388864f0cce189c1e6896f0cfa088c7f288449b9318344f8846708aa027c04e801900220f947e387130da217dc5308dc9012222a4074807905f62544325862f1b2d3726530846708aa028404e835b080a0cec17d815712a2192c0d4862f11ce39fc79481871be9257e6c881550c1a183c2d4845d08aa1294254846708ca0094010801900222994392871713aa29844af85170a220d6c21084c5086e3724202833507c219c42fe4dc98d5e16a4233845d0046004417a82fb0ce217f419a869108021bc41da8d998426178a4afca6513e2119c22e809f013a00640088091115203a403c82f512de19c432b8d9882ab117422a84a50b42167c25480a1013e0274010801900221b14360851b0a2a143c04880e902aa0bd46e48fcd12be049c09181ab0782258c7f387310e2e27727f3c9d90e4a29a24b1c0a1013e008400c83ef0e26073415b81490675257e050809d0352258c4af4fcd91261cc439288ad111e22c26e4c9bd0e621c94506888f1421258e050809d1135257e46487310e4a23b4478888f8da20fbc3884155813a027c0088019012203a416680a111be06a46e4815512be223c4b188bf00f204146b24dc98142027c0118021003200441a0834706962244449832b06520bec1fc8217039a17fc0a4823b0675237e050809d00420044093812303560ef41d982fe82ab117400c8025086e004422a8421014202740d48155112e2784467889b820a222671487e79b6e1e4e0c38e3a82ab088c0aa889b13f601e40998747849a1e443a3877702a50556111846708ba22240aa824d048e01e40ee889d065622440f48109114217fc33788a30caa110e2148e6082ab088c050809d0f161e343a58743104e1fdc0aa8079113a12cc22088a30bfe2284351841709ae134c0c681831b91110632a84290bd905563c987490fce1e443a387770882110c20b8155114222742ff84291145055608281549113222446a8079026612cc126878b0f261d2c3a487ff0fce13ec2218429082e237c2ff88da9b23117422a80a1013a36447e682cd094a27b44948a5512d6146c28a850f0b42088c4528a0514320d2c03c8133049a1e443a3877702a203ec08281a911c13f963a5879905613f8e3a4877883a316240e84fe18dba1a42774cee905063c8a7efc0e9094d285e50b841713f53f7600c80111fb705740484fd99dca3c341418de89faf0a147824fd587aa1b2c1b34d919b223f3622e84550032004452a8fcd1fa602427e6c09f013a03a443f4d919f9a117422a892914aa36444f68079114a3f4e28d84a49b2336444f64fd1904e21a43c54d9192520aec166864f08ce11746c885ff0cd6292c112887f05ea27441a3824d0f161e443a58747104e1ddc2f684291432143c2898a29114a1ccc52c81530da204c438885891205364600c80110c12199c52e8d910122023c28d82f514521c9c4e84d9194ba364451487271fa5364651e8455002200942118515140a105c6c84fcd88ca117422a809f004a006400889ed1fa208dc16583e107de0fb44948a5513a2297448185ff1f9a108c51e8a290a3614542878091114a281450c859500f2105c2bb8da49fa7274417a887e9fa3027c16382cd12522954525822510fe0bd44e883471f9a28a428d85150a1e22945028a1900f204cc21484b3049a13ec3c58fcf90d21ffa7e6c7330e4e296452e83ef05931b4438742c7858e0cd4164477183aa08ea381c83f0ee11c0629b8174880f1c0c342870086e71b5c1b94403880e0cbc2014fcb9a0a353439b8d509f9334346ab871b1ab13f1e1f287109f8b012c7b94fc3813a01240584fc18a0210da7dfc8330faf214c3eb4fbd88f601240d080b09ecb01347b24fbb85660cb43cd885b0f6910e620784389f730a34059479d908e1e727dbc139026e1634232802c9f6b027c0684fb3807209d40538fb185ca1d5c43187a29ee702747b9473f814e1d6439f87d708353ebe2aa8fad8eb63eae41f880c9f5310242de841a9f4f10242de803f08353e9611982310cdd3e8e35786909f4311bc015802309223e7e30e84688f1320643c44f9d8a721a427cdc61d0c913e661568f909f2f124c2544f958a7a11a27b8c0391ee2029e04b80a69f2700fc121843f00b601fa7c8c09901793e3e135808e9f1b0d6c20247df90c21f7a7c5c6770c693e2643487b09f0f09740474f8580be02f27c1c265011d3e062378f7f892212a27bec3f10da23db27bdc7551ef321843b0477d90c21df27bbc77f10c61d8a7bac83710321d727b9c47101653dc60f887590f0f214c3c344af89260342256c4ad089a12ba7b7c4b309f13db62c287109ed7043c089802c9ed308bc19d4f67893e03527b2c47708453d8e3338f61846e17f27afc507027a149a7aec5a50b813d6e19f81eb071a0c3a7acc26904ae0cea7abc5a50bd1) (q (ReplayFast.packedGroup 6 0x440918127078206aa4aec34f0142027c28489b9138201e409981510ee61de43a587490ffe217c35f867f09f215b42bb81c911f524c64138941013a02840d48721126223c2413c0a1013e0084008859b0aba156c0e48123104e1c8445888f11422257448548278042004409180a1013e072446489bd1126257447d41d1839a0554010801103a21b44413859b0aba156c8018fc702461ec44b988c9137a25744494973804200440918737114a2384502895d820a1a02413c155039a07442cf88269283028404e81a9119224c67f68888904f1b447e387110e1a0f341f883ef0c9e1ec4483882711261cdc4524907922e1cdc494482782620d3c05088270d5e1bfc37e864105fe241c39b896b04460b547dd8e77036a3c2a483c37712ba250477b8ffd115b23241e0897a904f22b439b895d104e2722456c96b147a209e11186971bc91ec647d873712051a06050809f1c2238f40da8e288bd3089435f88550e961ec43ff8827065a17a434084f9134e0f5c47f489f90d221520e8c1cd113e16840e8489f82aa1e463c8872d0e5227423c8ca590e6e27623a2c34d113d157e423879083a305540e8855f12aa1ca44a6455f87ca05543a2879b0abd1ed6506872914091e6e4b9809f05ea101419882c28e8b0f944cd8155115a0d3c0e690090e520b4c4d48931120e0f54111832d0f6a1d143cd82b10c9e167c3895009839a22b48018929120604c4167822313da01e43a350038142027c2c281c89337028436e8374915b22b40aa41d182aa22b4008802103a20ec41db812102aa266c6c88fe991da1ca4470499b93361ca44c94de5865a1ec43a588550d7d07460aa88ad03a226ae4988729125122b64568729114907460aa83e5135607441a88400911704cc09888fe83a325cc111888b026604c448387291432074448149ab813e0bb4161833107fd25ce4b5872912e5222e1a689a3014202744d483d5065a1ec43a587a910aa06ac4458a591326238434a838502060c42445c34d0e52266c43dc69b0d7d157e443872910fd07360aa81cd111626ac51489491fee1b4480383b9080e1bfc359887b0abd26ae0aa87350e3e24a452e8155135628a2483c1330262287c0e889069357400c0aa873511160734050809d00460044368894d0772268c2038fe90dfe06b44d586410d66238410c8a3d13260e0c0f48de4911705544459003200d216642d8858a0071dd40aa488b82aa222c5144ef7814202741678e759e1239dc0c38de8945339d4514872b14b139d63948735145d26a64d887291355222e0aa81cd13520ddc1da888b13133ff44c487351325222e008802102aa07344d483bb076a048444588b7122236460818888935309c44d487350e561c7c6c84de58142027477b8e75030e37927f4c02100221b4437f86b10d66049a6c8c46708aa297452c84070da219244e2c6af0dfd26a64d189a9124a028404e81ab11ae0e1c514871d0e5228d45178ffd0da23fbc4c441cd82aa119422a8021002207342b189c50346049c7f4835108020f946c88ff7946a1c745144fe98eea401a6c8c7350e3e29724e2c155039a115423285610ac6028404e89c5034e0eec1e19002938b05540e6845508ca15842b180a1013a008c0088271034e3fa41bb83bb0426271439c897b137a245c44981e3020e38ba273c6b306e507360aa84dd09d2139c0e649c59ffe24924d1c0a11b2121ee17d887a913f0934379c6bf0f22211c42e455f813a008c008829f0c8208621b9c351065107362328455014202740e681a70ace0dcc3798735132622942af88e08de7028404e81a71312227c2af88d686e702841b9809d034e027c194832f06660d440e3877511ae26a44e2890106fa1bca3bac7350e722742379c1671cd5157e08180a1013a36dc71481851c6907360e6855f0de61bec3ba888b124a22dc39c8917076a268c488477586ee0d347fb90090eea262444f88d70d36040c805c31112731eac446c74310ae1afa3bac34d0e3e1ce43ba83b91176223449c89a3820638c23bac3770142027c4bd894113ba224c464869b075a040c4d183111c521eac0b3874311f61dd41f881c7025a053a804c3b5077e400e4a0873912913fde7fb83b50752400c803c9c50e6e28a2801c2710046004439c89a311921a44801832b200b172410b50038142027c1978333038e23ec800c1671cd13fde13880230022084c7fb4fff9ffa26227fbc09d1d223abc1418dd0839b0ddc23284550ace3fdc1db81cd20020ecc7ff5001924a1cac4984fff9ffa2624395899a9ffb0d3434d81e31ff71afc1878ff9921e215a7fbcff7145e1cb44e24ff78e561ce44ec41cd92921cac4aa41c983920cdc0e64fed9fda06347fac1831b892226050809d11113fce34586fc9fe31bfc277812683a30fc40e84fef8d661bfa7f6c0a1013a376c71d817f1cdd3fae1f284049fd3119422a80a1013a06a40d383c10ac139e62d085629b230f7c1b741d18142027c0a281d0936b2004415c847105524b6496814e90931d2c424868292c73f3c3b9492d8eea243e43287aa91bf1b74388489b8e961ec4196478f90b61e3a437c869104d1f9e0a7832d1f121dca0aacd9102aa24b443787e70d8a117422a80a1013e0274252859f0b42146c28a850f11163edc48f80e912c6237c0d4889b116d1f9e233845d0142027c04e89350e46) (ReplayFast.packedGroup 6 0x27244dc897b082e0d1435f88570e861fdc26984d70a8a03ec08481a9119106b634c86d10a2216044dc88930e2221d433f834f066e17d430086bf0a0e272442b84b1082e1d0c3fb84d309ae151407d81ac8b7f04d425984fa87ef21c40a9873707ee16fa37cc0a1013a166c4b986f88f9f119c22a80a1013a15740d586fd0f570f0c32443f78da21194050809d004a00841fb86af0c0a180433f859b0b021bf42e28691098a138437cc1d1122d19fe368846708ba217a1fbc46708ca11740128023004200643a5860313e20fdc7e085f510e90fde33f89af079e290422a8011004a108c47c86870d261ac43598f631412265c4b7841706f20b641fb86f91d7d0fde19f8a09122a1eac3a187cf07ed245e0d488e6922b0cfc050809d1eb60c444a8810911ce0f0c0d548f994821b44233845511f2145c2ad850911521bfc37e8a1d069204cc1bb8649077e0f0c4cb88e70d4a24460818907925a0c4247cca410da2028404f8a09082e23e438883f1120a23f670d8e6d036a3b2a47cc46708aa0084008859b0dfe1bf432483bf078604a40e888e68fff1b4443a85ef0d211d2e36885b30c0e1aa428a850f098a1a422dfc7250e6e21c40a9846708ba1154012801900222994301851b0a2a143c302842313ee10e43358a51116228445118a470b4a1a8c25984290266105c27d8f430ffe19d43a5881f0b7d23d611582f10585222e34d888a913f14042c6488d87c61012445c3451ff522261378887866a1012438c45d08aa129242fc71110ea1e6e1f7866e8eeb0e0477341cd8ba6108a0aac66f0c0219220a9c15502a61dd442f415382aa217c38f87350f3607340a9835b125229741f2840106ee0ee41da8989129921b634c8f6f0d7e227c3ff485f8f3607340a98155124a217c7fb835b07ca10041bb83b9076a3ffc4a4485f82aa07348034827848e1ed61968f890f151ec64cf810914211e6e0aa81cd145119f646b872b11d907460e88888839b054c0aa80a1013a073433e85a1035119fe1f5899a8cfb028404f859f0392144428b80fb022a057433e86990d36260a33ec67d0cfe247c49189110e9312cc44680a1013a1eac3fb831109aa0ddc2a281aa8cff19f422e8019004a10dc04f809d0cfe23e44c1897f130e04d425986bf10aa215c3a587430ffe1fdc7b784fb09ae15dc21f8429082e267c4c8898d0b523d8c4ad82230e8a0b3407488708cff19fc3a4837720151d26050809d035615142ae879b143e1ca450c467f8142027435f88570e861eac1888377035615743da467d869a0d1448841cd82a6145c0e688d10a2223540aa8699116e0d3435f88550e961ffc4138fe88bd301d40b141cd8cfe054c288851702aa027c04e8021002207342f4874902ae057c0ae81290d661ec42cf85a110da21cc0748907069a19f409a885f0d321afc42a874b0ffe3dbc2bb89dd0e6e297243ac6d10e1921ce22a845d095121b64e0873714311ec60aa859f0f61217e508872113791ec6050809f03921ec23a4c0a1013e22242a2859b03921a0447a88fd11fe0d3434c879a8bd319fc2f485a1111117a60a9835b039a145c0088455004a1084288845d003210dc23280a10042057409483b5134610041f283e30b2a17a448d8923122a24d447a81670aee3a1c745843f1add17a6010801102a6145c094835b0d660ed4193840107c20f8c1f283350806268c012851108ba006421b81550b420d3422e8467080e1bfc147868b12b219c438e85fd140a25ac4818a1914961a6432d81350aee17a20e6c67f02a6145c0aa846508aa15a43da81550f2205540a98889135614443a481cd0d320d345348a230a9e1e6e25986bf09aa215c3bcc8650fed1d260aa869902a6145c0ab815f13560d340ae801108aa0094210851108ba006421b83e513360cec202821f059a1d242cf879b0e2626a41ea864f0d7e3f9442a474987ca266c80180a1110e21b4439854f02ce1d246b6467f8cfe1de445b467f82a6144428b8155069a19fc3bc88d111aa1a6435f88550e961ffc413c827116a04d47b7856d0aee23c43688fc711921cdc47048278142027c0e481390b0a071c47883e30e4223223bcc5a103a11d260508e851d1210fc43a467f82a6145c0aa845508ca15a47f481d181f6028404e8fec82a705540e881530cfe29a43948a5c8cff05540a981cd8e3a1c5452c415383a205540a988b10e3a22920a9c15303a2055448b80791159054e0aa834f104e073401080110cfe24c40a980fb0242048c0a883b506a2142420083e31115054e413895d02a6006400880911ac9054e0e6882702aa0d3c33f893103a2028404f874907c6071c09681528e930d3c3a488f10e3a23823a4c10311f204c40a9467f82aa0d3c3bc874910be19fc4d3c6990d7d19fe41381cd0cfe269c498c55d1261269e0108011024623444ae89830b4236424aec3b509cd19fe3bc874910be05541a7882703a2073435e86b10ab619fc38e86bf0d36183c4cf83b506a20c9c2ea84068cff2974284867e9263028404e8fe68cff1de43a4885f0ee61d2c3ff834f0142027c50c86bf026619fc27c856d0aee0724481491783a2055449a871d125122b64fb871d13d906b6050809d020a22b40d688c8915b041408388ac904f07440e68155104e24c407d8973122e1cdc3908a5c922f2774449895d122d25ce050809d0042))) (q (q (ReplayFast.packedGroup 6 0x27c03582bf01a1263625d8542931306ec19d45338a661a42136c26d0675261e15482e28f770cb43e887ba8eff218c3bf4983804e049a4bfc60f0c1a16a42fe497b808a099410e4749881a11cc023874892ef103423584209293027c29e81c1129125be6ea896b9d86061c73549698e9e1d5e431875692b7104423449598b3e12924a8c40d00a6108a4a6c6e51e75236e05088da901b203441f87d8929305d400d80ce92831b6c388493d988a30ec38f8c4887fb0d6c1fe8162926b24d40c881891b8924d66ed81851cdd24c619882c48edf003c3b744b989721a42425c84b0d0524b60248193125303cc094492582720fb40e34923803a085a3b7c01d0425109e206846b084d020e431876e8103020c000808087fb0cdc1fe491f81c6129a48dc22b0589245e04f806101ba033a48ac6250c461a42085c0ed0215241e0148468920b1b5c1b8490388261a4247dc5990aa923e618481f287ff0d641ff48f58636049a478c0d91f891f1e41a839d107e1f1a3afc7cd0ebd2026431880891bf0284079870091b703cc29e8174919331b40568ad6918700bc0534447888e2272458c453089a22b62fa866e915300bc03f48a382460ecc09348a1846e0b1244ec897014d203e41b880e912f3dd431b47a790321e9a37cc03b0df1224e136815b012122461128f56906f206441b459388ee02da2c7c59308b2163a1d3c3eb11bd0dbe1d38329064e0dbc02781fb01e600b2212c047084921fe08a87f386aa0ca23c8c79113aa29843988a548ec31d84430874c8ea31fcc225467d90a61d421cdc67d11cd0e2e1c588c3071222ea1c5c38b073624f2418c863106121ae232845d1cfe0f942c5485f87ca0d7420247ff82ce0da23fbc333065e071a3eac52f036a05aa3e7c33708091ef634080a68f631d8c3a5c8630fa91d2627284208e871df43aa46f9814a1064340c75f0f9a1f7233fc3b5024110f63f188530ec90fde0ae808c83a321a43de41cd826a21b20d6c1871ad105564388153014202740aa81ad13a2073428a86b10a2e156c2848a55114a28641a787210266297436886ff06ee07441e089930d3606a407d890683a3156c47081d10d62156c36886fd0dfe145c233845500420044270867f0241073643885a1014202740e681a9039a05540a98871035a274407d8a05014202740d589730782146c288899314aa286419f86a70e9107360aa815310e206b44e8846708ca11540128021002223840e881230252146c28886b314aa13143908a5d0da21d0a0d6c1ad039a100c17e887e839b281449888e10142027c0108011076a04a44c9810903a2166c0e48681120506b649888e10042004428b855b0e96009428b855b0d6224c423384550042004437f84070d1a10f409081cd09e50556438815308ce117422a809f004200440d6893107ee145435885170ab605543d88407087a048437c443d86b210f419382010c911be649886f90ab607423d8c9310df20084008874b876a04840e841558da20f9437f86fd11ea0b241dc815487ef054c0d6835910e224c4010801107ee1b441f28fc70b36100420283b505fa04a40e8886a87ef21c40d6893102a6008400883f70c0a10f409489310df216840e846f991ce1c7447844b185fa12a2221c33702c510f63578359076a081c19343f782a606b41ac88711262115401280210022109c1fb871d11e2284452388ad082e10f409486b3076a0c9c12f8402887b25743d88e3687ef24c4233846508ba027c0108011087a06c4221866b0f9e12c4091895d0df2143c2ca87f70e96280450889e107ee27ea3fbc45d08ce19ac49888db119e23c41fb88d48e971a04082810911211be601080110246028404f8a651412239c45486f90fee04147168e15036a3992221c02508aa004421389310142027c01086031412290447389f1082e110c09188a90df2041472d8e2b036a384a221ca650362119422e8511143a16542bb8eca887b028404f843d0c0624141f181c9038e04e437c443d804a115400884271262119c22e809f004219ac25887cf0246257422189771162267c5088a4714a21954083874b0879110e498802100221f3c091895d08ba00643fb843d0872181c28787ff07ee263451d8a011142041c22147ff80420044091802508aa109c44e88d513f6285c0828e5c8fef195c32989688f9f146c303443d92620084008812312ba0084008812312fe278444b81071c810fde22e8025003213d421e84550022109c49880210c0e146c091895d0f9e10a432983f68f9f25a44c88a031146195c083874b882e3972258c2f1058d0fde050809d1c0e3d0c7478e61082e05fc46841ad87ee21c40a9846708ba11540128019002206b447d8f7d13ba1c744ea86030a2a143c30289b9086e10844e6866b137a27044e484290ca6105c7a141ad87ee21c40a9846708ca117422a80250046008400c8011036206b44ea86030a2a143c30289b9086e10844e689bd13821d2c4e4842913ba165420b85771e7d06b61fb887102a61c744ee86d1035a145c2ad86b10dfa1bfc2338455004200444a084e109a61f3c32483bf024106b6368846708ca11540128021137a06b44e084c5026a12c42b6859b10da0d144bd86b30e871bfc37e867f877e1924269c5c50d2112c64de81ad138212cc012802108ca131434c80a1013a19fc3ff86010d66) (ReplayFast.packedGroup 6 0x3de481c504d80360242528c53d039d03860708a50a097138434850498c3a19c2823c76b0ea140d601a8485087e21a43d8c7b10835236e0e088da93db1adc81a47b393da1eca820c43f006a4102822c2770c2640f480e50438386033a820cf930b7a273281fc5a90d2140f641b87b2a07700fc2de841ca073017c24280baa06f141421b5035841a0c9a819c2ad017d3fa60bc8fe902e940c603382669f33122c7cc502f8b7a28f2816c339058940ae2b385630d621b4c348502980da2076207881ca04f131c20c502587d205e2716c03d1c59177614a80b28b97150429f85cb0bba1a42811c65f0bae1da2810c04d08ee1394210501f846616c40ed501d8b7a3e2e3098f8a84db0964136501b82c2056419d5019890e1e12420c0cf10823ed280bc4171395166e15f82c1067514c6298859b0ac540560e181c5067521061f68840a02703cc0bc46df88d205e436f8370a0231d3c3ab8948a01f0cec362860ea01b07fc016500b865e072a47ac15f11e9266e034806b067526260df8988912308944cd8890a0131ab43628326a00f056c4d45003803a08627ffc15f02ae0cea4e4c40f13913f6e0218fda9ff701c419d4ff789fa13127f6c0bb1ef60292278c4790dea13c42b44a1d8c3a028450e4fe987d224127f3ce890d213f9602c807c9fa33d940524267892e099a7e2c5990aa13f062fa86089f7b11f414d804b016d272630e89c89f771a044f84fb98e061d6a7cac5f908753e2613a80a69cb711d472d4f5b9eb627827c2c489036a02fa0fbc1f700593d9e09086b902453d96340841a9eb71d8c3ab80a69e87188479dc61f0d213bde09081230d720c9a773c0ed02fe1f5247cc42d0552179433741ed898e105c47c8124825704ac0f64e8f8a661a443108468902b1edc40a4e6189123982744c0f509893a160138216937326e4194443d885a10f44f0412b861204960958013024939fe13a8243118625a44544e778a7e1a424adc6f50dde14cc4ad86909cdb0f9c4824e6b84ea3e4c4b488c29ccb063426786f89cc306d405d4e5d9ef6278272dc5d313b938b626784189c57174c4e84e1b8eaa02aa269c5d109a51fa62e088190fd13856226845b0c911db6415876c9413122c5044e138b6a19226f2c52f0ea21e040b54d918c42187c6b6c4df09d61a42534c7dd14cb1d7c0524a618eaa029252ec42b08321f7c3e94a598baa192252ac6b10dfd2946025828d015d292e076818302d504fe19d813f028600b2523cf790175290635a84f2947b1b9433d863a947718a42ab4a298d1e178a50fc5f50869287624d8f9494331b9433d8636942f140421a49cd939a106a508c52902ed282602c8f9890c7075c4314a05902620a2501c4f508612806295875093f7063401b80aa93ef17dc33745e1889215522e7c5cf0bc21a424f8c4cf083927b62eb865e935f03cc0ba4949805e0292456cf590609224e24b88ac90d3016405d486584fa230a431c5c90bde16ca430c0591f21216e24c806d01a9214e132809090a316441f5c6dd07d60dc2427c2ad13c121360da87d5000e02ea425c613055a1982133c5f50871095612a82670675211e24c806d019d20ee02c87551ef23e42413c02f104d1be604b86f88e7f00ec39f4823881226ba410c04311251f5604d87d48f2705fc3c9481d892a3f023fcc09d1f7110662048418883b102420e441b8812106a218c40b086105b604d816c885f102c217442d881610b20b5c09b02d502fe04c80be8183026406040bb813202ea215c40b0855029604b80a48153025c05440ab812e02aa3e8c49d12911f163e887c48f3f1f443cf477b8fa21dea3f5c85b0fd51f3642d87f8801b1f3400647cb8f9a1f2a3c0c7cd0f011dae3e6876a8f6f218c3db4803903a200a3fdc81d0ff5206642388228f2f211c3cb481390ca212a0e9c86503a51fc643288208f7f21943df479590ca1e52077c86901dd1e6643487988f9320643e447e390a61f8a3c2c8610f091cf6430873c8fdf218441d47ed90c2204a341c8510d051fae42686828fd3213c341444b8fde112a3dcc7ed08951ede3f5844a8f671fc422547858fd2112a196c7b906591db63db832c8e831ecc19641d38f0a074a077c76d01dd00363a0800c8e7b1cf400649e1890a02647c249dd808e108a212c40d0849164e04e85928e0302843804177814205da0b9c0a102e505e6050817882f702840bd4435881e10d2066c09f0199276604f8f6681ab027c06a4175814205d2262c411098902d604e80b4816f027405b40af813a02ba210c40d084110ee207843a886f103c21b45b3882616ca20fc40d083d108e206842281a7027c06940cf813e033a257c09f095d02ce04e80b28163027405840d1893e034248bc493122d275604e8fbc93a310347b2483f898e158a40bc83f102d27363a5874e9393125c23445338a6a14ca44fc495113d270622684590ac5210615a833a8baf206442045c78b8e175c34849bd8e0e19824dcc04f042d02f602f809908161d3c3b187e100fa01fc05d80bd085604cc1ed8223104d26be01d82830b7a1cfa4d4c063135126ae11e85e50c1126a6032833a9347184c3304827915201f41a58826933f1b8c294856093373f4412349979f7e18d23a9c7cd0ea5264e1418ee6812b09ac049c093001e02524c8c05b11510876131833a842b087400a821481a3)) (q (ReplayFast.packedGroup 6 0x4172215c43f0855453624480baa297012405b50198a56406284dc46b1efd39b603080db211d245e0308917213644123eac0ed0fa919ce1d68e6c8cdb19cc22d866ca29311f405b514781e605ca334c5030b190f2e38983a707ca0f2a332c6650cd211a28a2c6a5062144ee35283812275450e050809d12df24d44b74f6f8ae63dba8a0c1090a962c9289fc6b902321fca893c115224d44f611386551ead44ee0f5830e8d9f1b3c1b3513983a21ea289bc079049944d61118246a2671a84188513186a244be3598326924b028404f8924a25b097410b512b87de1c4a837c3bf080d291e1f386709293291c4a44661891619823a1c03b20de1a0481d45df8a5a177c3a180a8a02300bc02c901100fd28be1a986b7040e0caa506c3e3080123e61ab832886e7121447c411d8d7204741b949fd941a28bc2a789fca25319f403d5127814202740d351258df6192a506d1250a961534506512591a2152447647b98fae1ee247fc5710aea23fa84dc3ed2135440e071910287ef010c1fb481b8ed6206a3eac1b50faa3ddc0605123876e100a3d0c7a105cd4486172834705cd447e0d291129f1300e47c4511d848609d4174511b86d60b1288cc1931f85445e50482ad222931962448c64a22b1e84172511380960a5c05b439d87ea0e7250bc35f04dd0c961aa8324892b125450b46618cc23e42888c27102fa02a2887c4610059443615e907ca21705740495059a0b201f2847c2bd211d248e00789228cc31da42eb8660a213120c2165107891a019c21c510580c212ba881c0411ee544067d880a8873b1ba41ce50ff8ec61d5c84850c988f6066c86450fd86a60c9287dc31d042543e603682668bbf061c0b545cd8bbe1734348505f88a2417a2f5c3d70f75169611285a50bd543de1dc8406920f02842a0836d120d43be24290eea1eb11bc25447e988d6254230dc6130c361fa2863c5d508fa0a6c7cd48f980be3de43ef88f91f210c7e10b821503ae0c7c34847f988e203943fc50798b3e431a48fc04101c6123483c891ea1e700ec20c447389ca11ca878c46b083d28162d28617140a3d5a877c7df1ef2017c21580bb09ea42a2876c46d0b421292875c48d0b42129a216c05b085943a613e80a6907f05f441f444784fa111a873c5d50c8d247e238891e94cb15545328810a1cb03dc262425b87f6096c18350a5a14a02a27b7c1351edd136e2a4869f09b5438e23890c89f2b01c47ca4ffb80de3fea23bc477084143861f8817aa0bb066c82e50df81160d7c0b150dd909a1d5286dc48d091e141a1ffc2fd07fd436624884a4a1af061442650d59ebe1472663c05b087e01f24c1c04f1306086a636c6f3048d2c9625984d4964731b459181050206331a591cb0d1646042459250d380da126421b4a1f892e287a868c2fd0c1d433e5d08ba3082e2ea2866c35b0801432e2888436920f241c0bc50c9808202c2863c48f094d110e1ad84430801431617d8402a187013c09380270431430627a90bb890a10aa636cb0d172a041c5d14c65836a21a2239c473083d31765438a89082e2a3256dcadb15ce105c5794c538ab61ac437e4b6b8b0a0e5e1f8871287270e4c1cb838719810e3e1c7837d16d60de45b7437d871e0df41c18c5287230a141c84c5980b2416403f4b6d80da10e21c7cb6d18a20e3c62e439184fe3bba1bfc37f18da31641bc8c6486ff0dfc62e838518a50dfe1bf839118a104ee08c90ba826f04ec09b802ca17f00ec053484d8efa3de4244884c9fa300ec7e850bd828200b285dc6b90655030602f8485018142e601d87bd0831367602f80591b3942de02c807ea16b061405450b3809e048239fc4090e7d42c67bb87d4a15f26a404850ad8842178a523c059148e1d52855c27d0cee18da854c1b10b19429e0c69091214b3eb42a950a38a5a1552850c50b086d15ae02f842c8acb1594228856aa13f11c406c80b0a13b11c4254509b811a023c115901aa133124c25350978e0e15f2421c75f1085225e44b80aa8857017c2154a4b8a5a292a3e5c7cb10211e063c08810901b20342a95095805e016443080bb115201f41ed8131059e088c4135093862e0482848c037031a029251dc187120b00ec0524701881200ec267818d014a1d543ac875b0f0a1f5c7d58a3b08390fa6007801b0a6e066c0bc8701016e159c1f483ad1209423e24f8fb48c9b024428984368497089412546478c8e114c326508d80f21d12845c5811f8d422629e8176a10f00b4118833aa10b1b4c36a8468a107003c00e821aa1031b4437e43698d9e0da283fc3b3080141f603684991f6941ee76486e51d9941e603384370a2202324eec46b13b941de0988107029d41d630e864aa0e71b4438840b581ca02d2838c00f0871411e23784a491f714ac47d4fa9813206d42979047017522463ac87570fae3ea4448841a8f2b091c14387950f1941be14180a6a0db0a3405b506b898a3cea834c4c51e85419e2b1856b0a521b8c832c785105e18da3fcc04b0ff1418e2c583f10e1d224602d874f0fc201f403f842d06962242830c61d0c8940962af87ac8fe340944d745c1848e1fc42e0505f88c6192282ec5370ac51fc63f8878ca0b701240d080b6a0b3291c3a6444b8896415e7d585509e77193432486d31e754156017863520a73dd40534de581da3792828c2e5017e1e867bc87a0a09f) (ReplayFast.packedGroup 6 0x436423f8459107e3ac2922c2710076385c7529141063a43ec2da802708363f443ee817d0ea642cc0a58fe4907f1d3c157883ea37f0a2c8df489180762242921c8231d2149061f2835d080148fe2f28494a47b04e40b1523b8dce18da636c34d18d9414e829863aa47312243c2444b890e112a91bc6e50c6d1f662fa8267092e287c7e0860d09fe176436289150fb148d614582fe8fb31e6c7fd47038fb21c0c08647138e0e1c4c58152339f56155a225c6e50c26025c20485990a564064225882f082e48b2918c68d0df9074e35786fc81ff00ec04b840900b2230c912873f21721d5407f814d0b6e041439e90110442074c3c68246a45f0abc052522d8c2619d4319522b88da159a82cc05920b148a61d48178a12b009c00a81288e9f1d3c3b19094a44f116422884a88fb716f43ed8fa68c6f19d431b49978b7a19d44cb5225918625a47f2514185164502157c48b00b21d543ac8f790cfa02ec7c882af00f9414e01d9052a4473fec40e5221a36605ea90fc8270d5e183a413c60f0c1a16a42f142af82620f6c157882691231204448521d8b7a18e290dc757107f1d2c41f521982be13bc293521780da10da90ac537033a159a8e6c31d2399484e03080dd1f0543ce360832309de1aea861c03b083643cc2da90c2825700240955211898a24528e3c53d238d483e0ae8852a41b1b141b24897831a1b9444b4991887e26428edd1db00f923d602788f4a35712048d5520b9312216a904c41303ae00b218ac31506c93ec67d890e8a40f17bc30651bd8a4e46f4307520586a20cea772c2831dc9480e2da873e9f0701147c152018d8a1492777c2751ddd47fe0bf8e3ea3fb121c8d551fb8d8a18328fcc4ef0646049a3d9c6130f651e068fc87811495203e407863aa30313d40d89180a3f314b426781830aa547de2a48418a3eb1b8c2638564a3e71bac0c485548c371b1419d46198c32186a8f8c61309061e128f7c61309061eda8f6c27b0dd641928f5c3e50e253fde2708ff689fb13f434851e9903a3b827fbc0f51fed479e2f58804a187131c86151e58482207a3e3c3f50f8d18de3098636a3c71c2437051e18432009c09451db81fe1cf2809c19320252db624c8b6c9ebb1a8c40fcf5d1eae21bc40f502d82b6476a429c04510a5379619b902c8fb71f6c41b863a8137026c6f251df833e02ba130c26104a20cea8eec19502f1476e18d90b2932f184c4cb51d1808a09848e851d9804e084a8ebc2c110b546e624e81c1237205ea8eac4170aad4196309867720c91f1e13d867b0dce1f1c31b407b8f1219f403d5045881241128e9c2590bee183210ec2530439474618d82128e831efc3a051cf8e0e34428e6c0f3032a42ca8e0c53702ed46ae04d91c09cdf14f48d54e298326451a181c2b901a60f8c18147938f2638a40c68e6e9c531e4c714500d84224032742c21512ba0c1a4b5c0131d0924d6051893512d5472e0d791ab035547267d680aaa08701a482151c78382276400d817aa38b1144231864a908301ac4204f179e2e06440c68e349e2f3b0c0c58e3a901b133c4068e2c9de33c5c7784d6f8a5a14ac6b74f1784fe3c5a8e1c29323311a063408e2c8a4316142c48520829301a40e1850301e2055c0a451b188f21bec8d8912585264492747c4791d1d466e226919aa38314bc3c251bf863a260c10a91bd829608f40404e679d36061c73351bb8e0a15f28dcc01b019d46de29487050362167c2c851b581e60654027831d025146ce2a08e76a363118c2b351af89fe1a428d6c0170056084a8d5c0f302f546a635b8326a34f051419d49bd890e26f28a0c31d04293ea62448fa8879721d41e545df8d4e45021f4c1870bbd0e4e23d83e886fb0e4c1be464d80ce193283bc34320ed212e33b884a8857121421551a5844a17b24fec17d13f9468e34b86bea16b0a1485a4fd784fa3f5a4c9c285132541fe1a8907e94b30a3c52c4e65881239924f8c03d13e111061138440a2eb11f48ba51a181ce426a8cfc3e3219915ae242856a816b11c405a487b868a21ea1b4c3d906d13fde29c8ff6932f265c20d519d893a07141f780d4a0b711ec82d511f88f6447a882c0dd220904761d9811ca2630ed48984477809a11da09dc3550275218e3118862a337116c32551998df6191a8cbcb0715b21cb4584512588f244924dcc9b9042946560338f86a3271824307864d0bf9464613580e70126463e180830707c243328c6c139039d462e24690f4a313039c87a5187891a43b28c2c6770cbd460e1328092a30314ac2bd517f82ba02527c7c0e71f1d45f622890d8a127057c8494f87808a3e1a3cdc79b0cd544b6022912ca2f71f4c20d50fb809e43ea7ddc03b1f76424241fd0f3107e24128bcc4cf2075164e026859291bf065c46f517788da168484c501d84ee40728bac29d0165245e06e8916a2e720443af90909f0f039c7c350eb88da43aa8b8c48f21d945be2f28a030b191a0634089faa2db1a1c35585fd0c1145ae80d8090a2d3011c7c75167891a10da8b2c8590f81438e07190e2a04f409c4e05163822200b28b0c501143d240e2088902a2bf167c28f515d891a12a20f8c3730e9901ee03d800903e1456e2ed87e8a2b3142421b51578a1210d28aac40b0a5612043c251538ba611ca8a7c475229d45462958556a29f174c211441f88ea174c20f505d88f6)))) (q (q (ReplayFast.packedGroup 6 0x53613f8f1481fb019c8b3400d80760784006826b08de039c8ae91891f0212b404980fd04e22a9207ec3011c2a171428d8f610c1903be84382350675003600680ef1cca3aaa077c0ef1c61003670b81e100fa00ec20482cd07b6003405390b90eaa1d643ef87d7083616d42e088230b4243b425682f91c2900361ed8e1703c235d4138807d0076102404b82cd00b22b1c0c58add0b6a106c3ee8753216e3f940a680fd001a077c110879487b7385c07786ef1ace00ec05387590cfa1d547bc922507b6461c72746ef81de078423786ef0b6a3f440be86f508de1bbc2ea8d708deb16848d846ef84e2470c3238f9b0dea1bbc6b8ce4b04fe390a56ece1521d9170635180a70eb219f43aa80970b812b1e01d84091b291bbe12f821512ba0ca417f83310ddd11fe0f3879483c303bc0f0826b01ce11fc256915f01252a9605387590fae106c2da874f8a36183a23fc26b01ce09c4180830707c2024c1ad807d154a11fc73280e7095a168476d447f81ce26a47c38e4703ce078c56e895f158d078603e8d8301de389c03e803b0812025c166805908fe489446190b90eaa1d6433e87d700fe106c1a586a303c238fa23fc07d007610241668d711cca3b6c2d090ed1b2a11fc01d817d0e9e409a2e0d22500b242dc1a581e1a3b607842e04d959fa21be405287590cfa1d54351809700b240447f291db03ce36523a7c0590076102404b87dd0e961d4c3a78fe5216e077c07e800c9b2b05342e04d7180fa39526b4c74b020a10623bdc0e709c7168425640f5891a1292077c0f501de138c3bd40f581ea35d23fecd95109a35a207ace1709c603ec01d922511861d543ac8f790cfa0f6c754803b09c6385c46187590fae106c2da80ef0cfa42dc11e90b9098e48940a5846f091a1294307850f0d8210dc00d800f024e03d4147829320110f6e01d90b7090a0f6a377c32f05950f6e1a5805910c202ec11183da89e311e427885690dde3f9a07acf3b01ea41aa3bdc03b014e42e43ac84c70fae106c2da877b04d6010c0ae8fdb0c1e006c00e812720120a3c896477ba172131c01d80a70eb21f5c20d85b504d60a4c323804302ba3f6c00d81270782048a3b9c2930c8e1bdc79d44d5891e167c82344b5807606448e4823f8dd223ea097c2b70cdd03be710823f09c6389c6b8825f009e077407d807d0076102404b82cd244a230c02c814b0eaa1d6485c867d0fae131c85b841b21860d2c351831d0b821cf407584b5025e048c3bd84d50a8a053c051877301de05940d5477b825e0d2c3fe877b029d170611085a70b8108fe2718e27047e35c603e8d82939b21346b8423f81f601f401d922511861d543ac8f790cfa1f5c85b841b0b6a08fa3f3c59f113d08fe1a5823d00b23a7c7e0823f1f2202ec1edc13107b61f9a4e4cd230e6233ba271c4e306ee09c48c8920304e2138c13f82cd1c2e2724027825f0baa417c10b8fa100763ac46ba922f02fa06444d78eaa9393138c13f8e908af314ac2bc41a3834626be27487b18b42270487644e39d4a138c073804304e209ac7c7830707f20fec4d444e39c2e480c23784e302fa1ec2271d20308de385c27187b1935e097c3d849af88de463c3d8cfd104e20b342da8f9b0f62079c8088d748f6300ec6b9922f1d41138e90184e308de385c01d89af047a097c8928e911aea1ec485b85b5139926be90184e308de385c01d918f224a3a446ba80590f6216d42e285d108361f4c7bc91b3014226bc0d880bb2072122c75489c91d611ec602c82711f36417c75889af091606c462c80bb03ce1ec2892ceab1d1f061c73444e388de09c48cc86fb224a17142e891c52336119c230856909c63a3a921cedb030e39ca901c07d1d5d3f06242848b1daa3f04771506ba0be41aa8dfc15d2399463e2ea9140a12f14fc26941ad835a35fa713c07d1c4d401e245852f036a425a2bcc7070af103fe021808f200e024a03ec0ff00fa09ac07384ad0126463c138915f8a36480c30749b5936a3dba807cf8f01263a16032851b12fd388e19d82b7060a38761f286709c33019c7ed42b7856e386207fc07d01fe0a2c7424adf832a26ba07fc07d01ce3874313841504d612b40498e230e7e03fc56f4e1d84e201f470e8e8584ba01140738f8f060e096c032806307f20cea70ec07d01ce189c20a826b012612b470e8e238a36487a710c0e722fd387656f862f15c5386615d833a9b1f0a146c7489187e2162a41fc5a121b1208e30490ed0bca12342b58d7c80fb01f46ba47139eb20c02340c3fb060910be7ac900e855f167c256407da4861c4c39f825f00fa037c217868105160aba340c5b515763a143158abe885f01f406f871324861cfc2da803b014e1d6433e90b9098e46fc157c62722ee2b7c20380ff8c562b8a03ed2430e26097c01d80a72172131c39f85b510460b3430485e5055e38c421780ff00f910be34082cd091a03fc8768e1e855f097c39f85b50c12179401d80a70eb219f43aa87df2172131c41182cd237e0abc03e856b1d5101f63ac867d0eaa1f7c166803b1c3a016c884842f00fa224427a814b22be3882157c0a70eba20dc2fa883f055e3ac241fce192476388a389c28504e2490c41f849301be097c1818301057a0ad47528eb104b60cec82186750e263ab241fd243050a208c166803b04be491470b8e311cca3aac23685a121da) (q (ReplayFast.packedGroup 6 0x113c2288453080e19c421985131e1e075c8024433864e183c306897f153a17242198f0e973f2e645cd871d173d3dde1aa825f064d3d9622c88409bd7192c8e2906893630f8c6f5438b871625544d8838711d93c3e26286e10d213b9e1f292049ce30f8411b92049bd71d4c0e34dab87c6451c4b74d53884a058a660c115035d30f61428f0e97bb1c5461e47538ea605ca5e8c233047217725a8c3df21992b9e2a7854d15cd2d2e3178f1496932d245a58bcb0aee2f725a5c5750ae62f425a4cb4b169215c45a842b580d60ad40664b9380d61772544cb73151615245444b7395262bac2a58af495fb04d41a6886c903f195440f4acb96ea2dec2a48b72958b10e42834a9da01a46a22eec11722c508b611685dc8f771b9447d479f81323de43c280bb0a5242a23a3c79b20e51bbe01a8f65118510f602f848508791776114802c8abb16b401643838706040c8a243d18db21c3219fc26522150bae26790a68567166485341f3813e127c7cf40d781ae11c47cb41ef8aba0eec203400583e600140f741b3856606cc37382b3009203942ee89d503661ba479442b381ca27543778f1101ca1bbc02481b30bba1b9478a424f8d0a1a2c2f141e98b0a072a0d9c0e50092275437785dd080e012423880e5016205f47b986ef059a06cc5828b010e3a1cdc5848ad707ca0bb417b907f219a2b145c98acb14f2088c34d908d15c506ce0728ae30ff21bbc8048acb009211c4058817d22323dcc16680fb095212b4247849303922a740d98afb0c0a17fc5c98afd044a146c53c807902621d1a0dbc4291b5506ce0728493091e072454e8b01059a07a45c982eb05ee180c5628ad715fa0f4419f82270caa44f4416879f0f760acc0d981b71ce107a6352834103d20c4c3d6855f049e01e428d8a7888fb067c23e4c8b866a0cbc1374c8588e2038c83c4bff8a7a39bc56f885097f33b9c7bb8c648e03123c25244ab88de12aa04bc0970a5612243804a358126023c032901a94470b044ec45c78a8214fc2e3447d88fa0a748a54a15a086061c86e490b87c6073a480c7251aa50e661cc8389198123fe24984a491af2e4416b8be891ab235451a8a150aee240246ac8ff144615cc48548b591aa22d42b988d697ef2fdc6428bf90aee324a5fbcc8b17ee15c45ff4c8b8ae615d46454cc386f60e541c68cc298d73e447e48c6b1a210e461c88deaa3f3011c8d5c06701213e463828f908957124425546c38d864862879c5d921e544a620591aa9dcb013c8fc4b9784fa3b9212dc28b04b5212e245884a8fe311c45cb46cf81e61fc21c7c6a7071d0f661ec86ce940b0a3c87340bd890a02f236fc5bb140907b605086de807f00fc0f64b6b8db211a22bccb6b2256034a243c4870af127264e48d269f1332dc8958d4c9ee3039c1574959891e2562004c243005e3e247b88759001244a221ec6710cd60aa42f2843ca3e3102c8f847138066090c03f4303a11e01a415e83030e25477e3cd82c2a3bb19ac3cd8940a3b73e4c21f81f0a393036487a51c38a12434a855c613215539761568e5ca373116c32251b1887e0dca836c2670bea224c03782f323f60ada276c2830cea184c836405180a213b2819c48b2065432607190c89ddf09f47774faf831a3ebc4fd519187de1c3a8c7c237067546263578ff30bc54456009801b011d0b1682782c4a05731ac7e48d5d98d635727c8d02b1f9231ac7c8502b8e3a1c9438b8d129abb1cc46ae4c6b8e6e1c846354f918e3a1c546874c6b8e5a356a547c71d0e4a31aa534c03b151e02aa2d7c03b14d210721c9d1151f2103de207809d033614dc2d080f708d20e4c81585af087113b627689769c8f1504723443789fe10da8bac2ad05cd459e24d866ea2bf019c21c8601011d453601d8409012e14b48a644c98a5a13228a6c7850eaa410a7e1c19f1f8544b60e08590904b17ac41285c29fa301048ba4b9781ca3dfa5c9cb67015a2aa251dc02f01551be60cc91128bc302a43ae875b106e3eac2f086388993061c04b840914761be42648fd0871f0d0c083831286fb0e3c1be8b9717260dec5ca4b97871a0e045cb4d51a25a453468087251aa14536391873b1a2944b639b87350e3a3412882c71515ad430e30f85b2a0db1b9444e504f9f6a0fb40675003808a400c04845838b0615fc2345043830e02920a0c4c1028203e2813c04b20d9404602c914c9fcf0f941ef86e082d71dfc0b54fe58bea18327e0c2431f65227e228889e9f433d8c3064f8788ea174c322497b853217544bd4ef7a09e1d52779c5ff0a453b1637185549cf314f48dc4e6d853a4522725c331066a1002723c0f306da477230cc6b70d2103de27f80f689931d5435184c90c321e12721c4590ad12b1e37485548ddf012456340f781ee1bba547ca8f0eb11e0e42c87828df71b8c2ac447988f21bea2eec47d0bb9389e07991dc9b2b1b9491642918522066405a4d71869a091a48bc047122d359e49d81e912952b7614282831de52b1e14891de954b12748214a8f8fae1072528c1391ded264e8d4912f0c8d1bee37d921481b7441415a80db092639b41358093095a146c4bf8511242d208e0f4888a8723264c1c84795951e2a143928a948ea729440bc46f5877a049a1c8c3911e291bbe26e84c48b8308544b5922887b706c43f342219d8a064476d41e188da14dc0efc4e91cf1) (ReplayFast.packedGroup 6 0xf8c4d89205056a10120b3c255022e075c1d883b3015e18c4088842515ce0e841da8355117e167c6ef8a890dca22ec6e28c0917be059c6734a89a28e389c4d8898908b2117c5444631884a021c6f885b983ae095408b83b107662d4212ac1d707660ec412a835502c618c404384251bb60d5412a816303ae0ecc1d886311aa616e421283b50dca2d046eb4a8d9fea36da53fcfd904ee378a2a6c54d0a9e152c693454d9a3a153468c4631808202ba12ac2550b730d540b1842515ce075c1d990e31bbd09561aa81631aa6021c0eb83b107660ed4577851b04aa144c20283e307ca163c53f85b90c6222fc75545b98b722f7c6a38a8d1a7d16e631685b8951b152c75545b99a62350426dc4171d4d109626d84250b722bba2f9cec9031a38da2dcc42509b6075c1aa831d0c1e137604582fd1111043601b810c884b021c57381d707620ecc1d083b506aa13742dc8aad084a058c288811702220c742138a8d1566451c4d890d31d5e09f41418e931d2e35cc2f98e98884b075c1da83b3076216e45568ae7084a05745788ab4956f0634719827d1c7d2ad6546818d1c5e0a0c71f4a8d95262a3462e86311d992ace733828324852ab655f8a810a9e2aca066c3e307c203322f9c43f00f916e60438eaa89bb136c0eb83b1076a137455e8abf0e562ada26ec1d707660ed443f84dd09b6021c57381d7076a0d542dc8f47084e045c6a945b98b7218c43168b008b732bcc57c872b15f5137626d81d7076a2b6c5a084dd0c621cac57c44dd810e2b9c79444db86aa13740b181d7076a0ecc26e851b0be621fc289808715ce0ec41d080fb022e0c742138b6115622ad455c8abf155a2acc55b84b30d3a1b2c20b84db1df63d1c3fa85b910912d860438ae71e520a0c5b045f389ba144c28d86ad03ae0ec41d983a1076a0d540b1811702222dcc1fc82fd240a18242fb85f3046608e423384651e1e0f2c4358bd11783115c22784a496e7075c26e835502c60c74289851b0146021c57383b107660ed454f83e307ca163c18f8a7f9596242e5fb8ed889bb242c12ac6ad03ae0ec41aa83f904aa481426e832292171ab40438ae703ae0ec41d983a1076a0d5428d851302ba0cac0228b73011625ac3d88ee7240a0f8c1f081730b1e1e4c5a48a7f1776242c7854bbb96ea2dec38c8b7c92170b3c4854b9f88b2116c7874b738d5a075c1d8832386aa0574578832a856b0c8c15a89b1039612744204b6183ae0d540b1831d010e3baa5adcb5b1972152c65a4b5b8a9e15346594b5188e202da54cceeb05063ca245fc8bf15312b2e5658b5b16a232425adc54f0a9a31ea2c8cb610b2215342a48b5a96c330d461d854b16cd2d7e395871919412d767138e471ced16462c88b5e96a3152c640446788ce443a232c46508be00b2128c2510c1d2d065758afb082e2b8a485cb6916ce2d845a08b5d0c6215dc796453587c62d4448544dd81121ec40ae832a863f3bbc7ec40878b42021a128cf690c0d021e0eb83b3076a0d542b28119010e058a0fbc2510f61021e0eb83b3076a159409d804502320ec426e81f708ca117c29b853501f2021c18f41f783ae0ecc1da922a810f011404381f696a3036c2024b4b87c210123c0c1b50f012bc613289231f052a260358af090ff21fc5444afd8e562a42578c335013e421c7da410d831a42447dc810c95cf075c1da83b10c8d2a7e1aa840495332f7c5e0854917a51ffe1eb87fe8e0315d438040cd80c2033253fcb91171e1c645c4494d859e29fa476c6990d3e2faa379c2cf0de5239e5f58b4f16ce2f3c57e8bc891c3322c30748d1889a390a0c4cedb1e2a062473948bf917e152c2a68d3e917f34ec2a78d4683af075c20144a788b21144253487f82fa2b9c5b945919866153c61d4575889a11442c8457190fe15d454f8571153115d62b9857515e122ee1f181ca846b0f8411a9204916f2edc394871517d121ce3958be68b671ca42d947b183aa085a22ec6131bed0e2e0c48e6883af44fc0eb845d003211542328467224e1ec417e82f50716450c2b1851b219a0cd41f28671219625fa1c5c7b105ea0bec17e81d7224e115422e82cd16a244fc1aa88d1116e22fc1c5912f03ba1294192851b11cd0e2e47088bb08ce11541c5864b169623b23d8c87303ad1bce1118c6c864b088c6b8834d0d321bca191d14702f23d944d841d7a27e0c8c19281150f62075c35b86ad21a2253254dcf590c1d25360eb86b7227e0c8c1928117084e045435686b316a2183c17b8f590c8e02bc1f28dab18ba2532191c1d70d6e1ab41918a9b15df437c3074a9b84be183c306820d1ce20c0243fcaf715de15dc54d41d7a27e21fc3d88355065205740eb428d8baa183a0ebcf77219a0f841f2833506aa0ca4193887f16a20a346d581d70c1e08342ea8407173e2edc5dd838916ee1c5c5be4bbb9e2a1b94761494d880e2edc5dd894d1e292eee37486e71e8d2ede5f38beb0e3a2fba2d9cbeb0e6a2f6a0ebcb51219a0d541948f770222045c193913f0a26146c0eb828f851e10ce2ea8e15208d075e1f28335080e10cc226845908b63c3c0eb85c9241216cc2f8821700e60bec84c443387ca10cc22984a4976b2ed45dd8549176d10ce21984a4953b36b47a6843f1e8910ce2288f0f03ae172410b82fb09590a361aa83290222045c43f8327227e409c7de828d089a))) (q (q (ReplayFast.packedGroup 6 0x1ffc3e08859084f0d3435f43d783ae0ec41eb871519390f5e0eb83b106aa13745fd42b58a2e020c0eb83b10742305c63f8c5f069a1b2c15a871519050ad628b81d707420ec462f837706aa3b9c28884dd043e31e45fa83d70ffe04d43a042498a2e020c0eb83b1056a109c1aa81d70762020c28b82b5087611041f28511080a0b3426e872908823b9c10f869f0106021c0eb83b107420ddc1aa8c1b18c6321c36584b317fa1ffc3e087c50f1e1f343f588670b461bb431384d912be058c0ee80750491136635b80fb063a136420a85e289bb0f942c285350e2222ec72381628883020c0eb83b10e521c5c65042b58106075c1d883b5183a327c15a871d19450ad60eb83b50a2e0ec46408083193e1a641a6895712aa0d541f28ee70a22101410f8c89059a1d1435f807510aa058c437811702222f4463a82b5192e1104627443b8a9e109e3948c7e884b021c0ae8a2e87971a6434a8d4083b32de43948b7a82cf0f541b340838a36020a085cdf11e1209d4775408383ae020c088811707620ecc1d0810b02ce07644d8914716a208d67478dd083b3075c1da80830232042c11a816716b627f41d983b11596021c35b8111063a144c0ec815d022e0d541e584250b5a1774035826f0b220b3c2e28fd901b202ba212c35501060f2c7f581d7076a0464085823502ce2d6c1d983b11596144c0ae831d0222021c35b83a1173e10941378591059e109c8238fd8884f11f42c985e2884b0f2c19a8a9e8797021c0eb83b1046a181406f830082cf059c1e54421835a358a1e5c23503ae021c041811902220c7428981170842113482381d707660ec40438083022e0c741da81190aca144c088823508421134228858d08a63c9c2ff866f084e10941e58bf6884f021c0eb8083022e0464088831d0a2608d4238842187660ed42b286b7076202dc6f584210bfe178c12785ab084a109c76c858f07ca459c38744278ada3f1c5fb4425953237c211ac10b03ae0ed41d880870d6e020c08c8111063a144c0ec83b30aca045c1aa83e1056a115443589fd124a3b646f5842111aa093c388410b83ae0ed41d880870d6e020c08c8111063a144c0ec815d0766159408b835502ce042c2128e71046a0ad421d845510d6233c45a8421153910961d983b50aca0c7435b83b116a2109c6f584a50922123c21244278aca1134228845308de16342ff866f084b0f2c5a48f011c122eec1418f528217075c1da83b301060464085887e856b0f8411a908683b31034209844f1bd6178a085c1d7076a0ecc0418119010e0ec40b383a10d6e0c74085851302ba044408b81d906460fe417a92050bfe3e542128acb00a206cc213844d08a2114c237858d0cde093c15a4427884a2b2c6f590d9094a093c24782b58e1e2d2415a842709ba10a47748e0489bb2f0c2a48be2884f2efc2a48bce856b2f2c5ea842905690c8e5a880e883b3075c1da83b30106046404383b11596059c1d086b7063a042c289815d022e0d540ec8feb0b1e2d2454f8c8b0b220b7475c41d98d6e0ec41da83f905ea0bf42ff920500d6035411d844d2336076485642b597122f5432a8f2482cf075c1d083b3010604444d883e3056a037c54f410b8a2603ec3188bb9178a2f5c5f38b99179a1a7c36584b3164a1fd47e788491ede168c5a68b5d117617fc2b68be1085213da041c1d707660d540b190e306aa075c043895f145e146428d851302c6059c04284271fd60ecc1da856501063fac4af840507c6176c2c7832316923b2a041c087145e0d544af821102c6042c0eb85190a36144c0b380dd010a109c1d883b307420ed40a583090106124425284530ce239c4335410b891a1932041c5650b6a13742f98771007a1c0c6fd85b90ec61534041810b1b991c0e01e89f1099e1c0a3b8c5651b7a3704565859105ba18c65e28bd70a922f9a2f9c56503ee17cc6de8dc11b8636c41568b4b16b517ce2b2854d1ba615942dc8acb0b220b3c6d989e11bb116e67018db5109e38322a6c4090b6a1d8c3a589f11c0636d470680990baa382c20291ef07c6284226ec5b509ba15342cac18d1d55153601d8e411c2238e42a687630eae029c2ea8ab71cb243a4731454d909e392226ec9050eaa1d647bc87d709ba27c47198e111c72213c72044dd9c3e3adc76e884f1da1109e1fc82f5240a17fc3b843238be6375a0b3c3b3076a15941088a2f07620e840448a35222a0f8c1f283f902e617540b381f78f262a346f841678b1e15945a48bbb1e5a21fc6f8827d1e1104ee36d8f9c810f059c08c813b03ae0ec41aa808707f2058c0869204810f059c08c835502c6075c1d88167010e1ae4191410d808a07da044c04b015d021e0b381190276021c57381d707620d5486f850d02c6145c04487b1084e04346f88ee71db63adc13e920507c6163c485410d884e075c1d881670232437c09d835502c602243d8896b0a2e143426380870296223477383b307420c240b9858f09ba04343c98b491c791376773858f07662a345a48df2884f075c0b3811906aa058c1d990e2884b15345da41678b72059a12ac451089a0f8c1f2859482cf059c318825503ae0c741d983b506aa1374212874f117d1096573842503ae095418e8117084e2a220b3c255022e075c1d883b3015e109c18e842515ce059c544cddf1bae16f46e742b586aa075c1d083b30222) (ReplayFast.packedGroup 6 0x168e37886f71205164629586e51f8912f61218033097915c611182d71ae11536113865b1ead151e26784090aa6201c40587850fae184470989f08a6b14ac1ec451d8cea13de372880f0f75137613e8f8b105e20e47bc875f1f320004874445584ee090c22a44c98d961ffa241d0b118c905ae63281b50a5e03b40b58762821b09f40868eae886f123c29c8468884311bc2e884210c95043608682750baa3a42086c27904ea09c426e8ea51c2a3a4426b846f086e011408686490c3e09944919192886f028c87a82cd01d2135c758846f0c8e1bdc79d8e911d56456c75384831d5201b421b44839aea3a44241843f099239947348e3109c246d226ed1991d49136682781ca89af11bc7cd44c180e217ec21c44bd80b242dc3b08f9888cf43642fa915688cb14ac51e86e50b32415c41a44558cee445a220c0e308e23dfa181c49f060507c614188c2822f11bc08b405b80b607c403f443b863a25ea212c46b08451086378869087b3026491c43d78ab629521e5c3e512810e6e18e804f23c104fe1f6813e87270f047f743678d5a23e212bc6ad06ae0caa0a3c1472179045608a83b30d5a1fca0a8c1330966041c27d896302a109260918127063a06aa11ac43f0019087e21f842c842303940ffc47122b90796309848b0ea1075e0738f7e82a70a0c37285e0828311ac4ac411988d6045e06f8f9682233e448158d16821720ec4614089805e022405340f991863dd47c540e1855a122c1c9408992d22642043c3f505cd02162c483f1028a1c44346850681070d540eb83b507420ecc1d880870d6e020c0f28085011203840b1811702320c7408883231112101415a83e307ca216c5a8914700a203e42e2810b159616447ec8235059e1102085c10b02822dd45af8b7a828310847688ec9087e31dc639871518e903e607c85e28223050407082fd03ae0fe404481e501060ecc1da815302224494233414183ae02141aa8163022e0ec41d98b511ba10446902808506aa058c08880870d6e075c1d983a11c4e2d743a9845f0b5a2e4a07cd19b208d03860f284ac811f459435f4089810a07940eb83b3076a0d542b2811902c502160f28083010e1adc0eb83b107660e841aa8249063a08440448085011e027405b80e1089e1144202900d07c603e40bb81410a39023e04480e7011d033601d87bd0839023e044808506aa03340eb8249063a079404386b707660e841da840507c60f9404783d901f312f421d80f8811f08440ff8173043e11940fb84550acd022606681d704920c7421281e5010e0ec41d983a1076a022412b83e307ca023c00d817303ee159428683cb0b1e15c46f9408f8422023a12bc249010e08442128a34819b0d540eb8249010e084421281e507620ecc1d082570a1a0d9c066808f222a26c40328ee70b1e2d241cd83f914690e6e20283e11e162a0c4a68a8086cf0d540eb824904ae021c0f28083010a0f5c1d983b507360d9c46c900c87af0e8418e86b7076612f407c843b07ad119e1b38bd90b662f5a1b3c36717d61cbc5f2444197122e3c3958b8c88770f8c8e0817709e615042e7425786aa075c124831d03ca020c04386b707660e841da8257010a14741eb83e307ca0e6c10f8141098242240bb854121b640fc562421f842207fc35b821e87b3079404181d7063a0214043821103fe1adc1d983a1076a21c438083d9043f40342338465043d0f6628e8141098205dc7af845101e90f5e073840486cf1cd4439425783ae079404183b3076a095a066c0db019a101212bca9315221cac5454249810e0d540ae895e843f1b8448141e5810e0794517815d010e07941aa82071112095c1aa81e503ae021c103888907f248120f2c51703ae0ecc1da824906aa075c1d981e506ce058c871821e87ab0634718421f83ee087c2cf8534843f021c35b81d707660e840bb853f0a8240fc10f43cb9cd205fc71843678a22045c28b897703ae0c7408885170106021c35b83b1076a209c2378dea85631c545554289881a113c32585e284932344876421f810618320f2c1e5043e075c1d9808306aa0ad4548421f83ae0ecc1da821f16ce1ca45b1421f83ae0ed41d980830a2e0d540f2821f116e0f84202851109ba21142b688e6843f0d340eb83b50766020c28b835507c2101445b851109ba21142b68729178a2f340e68b4c83cb075c1d981e516aa2e0c0eb83b507662e3c1d08b7f0d96020c5c6869506ee0d54213885503a2087c1668405079a0d9a10fc51703ae0ecc5c28083171a0ed45c78695084e215c3bc88551f9e0d5410f874500ea058c28880fb170e12cc26b843f0b7e2d0c26e8248843f0ed41d98b8f043e3b9c124c7151721079612485170106075c1d983a1076a0d540f2840507ca0a1e14388b717c90a1e45b8bb70e2e2fb20f2c377059a0fe41e581e517d62e745e48b6711da088c1438855084d0a1e1ea81d10f32059c1ec82b10d8e0f5c5f741e58c5e1ca45e388e911ca2e6c5b288ed0d960f547ea82230f861f143ce879710ce0ac414382890dda196432881e50a8e1e1453043cb97ca2f9c5b183cb084e21540e88fd50e522e621ebc64f0e1d092604181d707620ecc1da824903b307645bb42b587c20bd4202424983ae0ec41da82491936092404181d70762326412481d707620e8463082b50492075c1d88c190d961a7c0eb837707ae)) (q (ReplayFast.packedGroup 6 0x28ca370c9e70a2a278a1b3c46108be005c014851b0d5a240c37083df074241fc0918366868f0cb44ed871713a50cb619687050ea50cb61f98703065a29ac209841111aa181435585ff12663f84527886b14b60d1c17082251366143c28d83cf144222bc099889b0f161d0412648d5865a1a84522886b13ea105c28a8a0e865b21ac46a8515065a1cc447286a0865b1cc420984110c0a1aac2ff851b0ea6281c49588a7149a143c7f08347044a286c4d684b302660f3c196880309f610a44f748e590fe27ba46cc9f91492105c50948d587e61c0a468c3f11ed9233e20b8a2690ff28fc20b8a068f271e4c43f48bf8f26271a41ac0170052146c41a48b78d521e5a435c86b0e621ccc51548b58fd613ca444c45f005205e43fa81748f27222439d87251471086e01580170f26086a365c8b50d9628aa45ac73b0e72295a444ca5f0e4e28aa43fc9df0e46274a439c413081a078c0f3899d148a1adc2f1486788261034433486b94661cec52d48678d56178a42cc413081a178c30291ac908b1aa4840483b94ae297c38a8a5a907317fc33748358a2a048a416c3e11c39207e4ac91ea901f113c22b8fd28163113c00b80b105f602da402c9570fff254c394894e8ff726747fe8a628feb16141d347eb802e00a4090851702511f3e35884f28f9b359c0f181e7131d1f164ed870313a617fc39789cf138e10a428789c28e831d044fa47c388ae411a3dfc34f23451ef61f784d520e51eb675f83f51d651e663ce879912651e76495835913a51e66394892e8f2f1b4448147938c0a084a3bcc96d12e21ca44ba47518ea2297c52b872113a51dde230845f06ba3f9c20047038e06296c52b872d13a51d863b08a2d14661ca4515477191de238c39488ea8ec31d8452d873514c51d86397872b14ad1d463a887250e6e299a3a9c7530e4a1cc4535475394be1c6c52d475193be1c744eb474180f222ba381c70313b61ca44eb47038e6e1cc453146cb8e6e28b2350c40d1d4d0bc61ac82f08d3b134c322465581ce12a22f5c457089e12a22efc22f0bf916ae1ac88888b1f405c4df45659012428a1bcc37912860e044be437986f60de449d438587020e144ab40b3889e005c05983b70161157616e89428a97118422782930b5513c619987ce8993187424ec4910ce111fe240842c888745cc2ab43d787ae110c649871d191d110e391873519410f5e64c8c9d0e3e3232186c26b0c190bde209855c81c3049c2dc9008800319dc13e80e1055a00047d842cf8da20eec1eb42479e2e091c6db818f1bb5091e78b8dd4829f14f424e912c827b0f8c1f080d281070d740a7808319620f8417684048107053c09e8083165e0d741678c311a66088c16b870306960ee41db83a3076234e45de8ce519a2040c37687a90f5a07442af84c9048e30141f18ae50ec21012167c14f01062cbc1ae82f70c0a180c6998403080a34ac69683a307620f8c113913d19ca3344602882d06861b2a0a7c13d01062cbc1ae8c771d4a053c30286031a6634ac69682f1196244f416788291a72243c1da83a519a233941a1913a85e30f841788404859f1a743168227227a207c41481eb0f7e33447ea82ce829f34cc0418b2f18620d2c1ae813d1d4a31dc57282b5029e32c42028223061a0f341f183df1a72301467281310e823f520a7c083165e30c41ae813d1d4a31dc15a8cb1061a053a188c6a103c60c44187430d86960eec1da8bbd19a2040c0f1830d06234094010414f98620d7415a8cb1044631dc16e8083165e0d2c09e8d390c5e053c23f8d2a859f0e84672414f98ee34e4317835d056a32c409e8ea507f21b042ff8d2d0cda1954771872f238a28142e28d291d42145428787611a3e334483f832b177a13c42a78edc827b0ddc0418b2f06ba100c5068401059a30141f08131196204f46688367201203ec0ee825f18620d2c111814f0eee091a09ec35d06ee10041ef8ce507021c0c63b4115844e207a041c51b1a520b3c668811501062ef409c813d180a163c69085730a32055c68f895d0a96159476c42cf8bd60b3c61883410886146c694835d0a3210042898d1f06ee348435383110f5e1fec2ef8b25177a15241dd8d388bd70b3c61883410a3634a41f083e307be32c46028ce50446146428987511a3e34848f38f6e859f34cc28d8d2906ba146430286030a26347c6958d2d1a4217ac16784048bd70f841f18cb1180a26d489e44438a3203ec28d8d291a3e04245de87530776144c8cf90cd0886100c6908c0507c20f7c13587511ede32c46728c31100a088c1a085ea8ea71d4c69c476185fa0bec61881e318ed1d4e699851b0e5e34a23a8c131026a2cbc2898d208e8b080487e4703a18a2b92167c2fd15c9008616791348023008400881208d370d0c34d46f593360352376c343226505fe71b817f1bad1a6e34d89108d9704c42f5469f8cd608dc338427f807209fc053465b8c3a19aa27ec5270a3e1b0427e41e188d642620cbc19703c1077e23681de8ca32824156848b20450c7e328831f1be919661a1876c8ca30c7c53f464d808e25da318c03b21d1158e6a48d4b0e5a33fa005cf790c261e140058f9882ff05fc73445338a66158a2fdc48d208d17ce8748f7b1f31002613a80088bc311bc32445cf86660cbc0e745bf82120c422dcc6f5024516ce0cf91128b5b12348af45ab8c96) (ReplayFast.packedGroup 6 0xa422f86a90826104434886d702f200942308457089e256c2d185eb080602c417e90c514b225bc45e88c1117223140f1877485131184227845703ee241c123411d881a005c20880290a321862056c2e10ab900ae08e80ad0bd6104c2068017003e115c1a386af0ea200ac17e82f106b2101420183e307760ee42d180d5064609942f1402b815a04742f58751068e118422b840f0056100c17a86711c9625fa015c6af08261034015801707720ed42d18d9883d30ab409ac03b1eb5047608e80ad089e115c09a84a50ab60d1a09ac11d015a113c22b84a5081a005c2088029068e1d44358813509e6145c1dd867e823b1bb411380ad11b21c7443f40ad823a02b430785eb065a07a41f282fd080907a619683590c1d02b608e8461089e103420886d1064a07a405686b10ab6314c37f86df09e502b6056811d044e21fc39b86ec83d31b2c056c6d1064a047411381e9015a263c4be8417130a0a2435886d1064a1034208855b059e22d2192c41308221afa144c9950e6a262a0f4c11d0bb61bb2056c6d1023a089c2ed887f0b1e0f9439a8741211602b20e6c1f70a9904d62f58461089e43143248406815b17ac1848523219a3e341bb83b905fa02b4445411d8e0604743b081350659022e0458a16826b17ac1f2808314c60d140e689b3026a43141ff8957070a195a09ac08307ca0c24230844f06ee059c32581e91f8e234409a890883d3103412791ad04c6097c2024135868a1184209856d0b02288409a888b10da077450786b505110736041841308221b747f083a70fea422c35a856d121228840e68a0e82cf020c2f583e505f6448c1d184f111de22244d9900103d2242208ec083133a0cb427d86dd13661adc52d8a630826103c1a8816706ee0c9c4f681dd040e255c499860d070e0b747b188ef12ea04741928a0e82cf0d441f284fb0dba26cc36386b714c6296c2f584610826103c32c8f630ef2100420283b105fa0a24499816703ba1f043c785708cb30d442f5840505fa183232bcffd12651536469841711b9089e5e089ef044e27cc2a6871d13f115364f78657044e27cc2f5873713760bf41ac8fea844f089c4fc8083116e27d2113c6570c0627ac1b089ef0bd6020c4fa851b11321814287872513d227944dd813305fa0bc42df840512c226041e682270cb2153232bc657010627d232bc6bd13e627bc2cb85eb08c2005c22b80290a36226428a86e1116e27e439289bb06ba16fc15a8981024e19c44b081070cae395a35ec6bd0c1e27bc041871d13ea27e4381c6af0f2d1bb650589f3082e290a36fc7ab0fd51afe359869087a716f4749438d871a24fa1e7c3d3079e26da258c4b1117d1a5613d8eae8c33048427945db8d621e5a2dfc461089e0ed44ae9131106a100c52c81ee8a973bc46fb4531825207da27dc41308221862196c32d0106276a1a3c083068e29aa260c1dd10e512c62cb8792886f1aac42c4427806a331a1ccc6a70b7d0e0e208843686870d0c1c14395872a0e621d0c7251ab90d9e01d841a869f0d3c4d343118bb62542126c48d0871088e34c84268437124482341eb88da14c20f3c4970981020e3718082817b00bc05e41518c261b7a059c037112d020e04184fb068e0cb4209840f01660f940f389f303d610141ac835b0f3222ac03c81511f4225c20a8c08309f60d1c05983e5080a0d444cc835b11560cb41ac8799067a100c1bb8a5705ae088c188824d100a1e34891890f02a223aa0f5c08303ce295c4f984fb0d4211842278017003e103c0f582fb0ffe192c3178f23087e3e3c6cb41eb810622120f3c4fb068e020c05983e5065a104c20786950e5227bc0f382cd03d610041bb821b12560d3435f885503a20d9c7d0877886cf220c17d87ff06223f544ca83a11359086e27d81e7089e115c25841eb8826103c1ad879d114e423411182250ef23d8c52641e78e5213ec1a3808301660f941968403080a0ddc1ad83510f3a229c4ca8ffd10f6201442b83b7121e1dc40a8c1030dd902ce533872914bd020e5e0851509f60d741a386a101061ddc20083e512061aac46c40ad8f9a249c48981eb1219020e5e0851509f60d1c35080ad06ce020c46c8a13134218142ff850f0a3624dc5298a2511660d040a840ad86ee2f0428a84fb06ba1a841f28feb0a961d4c0f380b1016602b483f82b50436219c38141e789f62f041ae8feb0ea6152c1f2837708c2113c22b84a901be0ad417d881f10721454350802b002e00a410b81e720fe095c28d812283cf005c015821703cd1c0e3c587c5082e25144b0891d0e0626020f3c78b0f8a105c4f78945001a247431581e71bcd1f164b3892712961c0c4c7478b924225944a3870313091d4e28a86a10c0a0bf443e8877082e21e23a0c8cf13fd1c0e1a083108bdb06d473444fb8e060cb435089d30e5e271c28a850f0a3626fc4e188951376105c2598133139618142ff87c51232273c27d834b044a2004415855f0bda19e489b43478e0a0d1c3a0883a87430d441ef83a108011d0638e871714c50d1e38283470e8214543a983670f162674350850f0a3628844fa88af082e0d0c52286050bfe24cc0a88a4e86cf14541b3478b8e2e1d0428a87530d422654287851b143627bc453887f068618142ff892b149a054603c842902a11d4e5078717140d1d063a087170e3228aa3a0ca5b0e46))))) (q (q (q (ReplayFast.packedGroup 6 0x1ce43938d588e3f0e546a88d110e3e343221ac4ff08691de667a8d2f0e4234ca2c0cbe50b022eb23bbcd2f1a661c54698477599ea1ccc6984685a36605da226c44d2371116622c91dc8d03028c73a465b8e5e1a122e2c7310d01115e2ea84568ad3189432d44218b8a1082005c09900150926027824881ef123407b41e581320792011c3391081006613280450032008c2b482188ee3180c258424b8c3a092a3b0c19114c91d4e2708e888d171a1c34586fe8ea30e9c1f3866c8e8f0fd467a4741957a2afc38a8ac08e071b6c34884bf0976148a32cc65915c5051e0a385068d771bdc35d46fb99fe323416d8c368d7b1af437d87310e6e2c1237dcad50e522b5a35cc72f0d711bce49e87190e56311a376ca9315161ccc54243878dda0e1c5f2873917590e1e39d83868ddb2f645eb8737174d1b8657e8a928dbf2bfc581871516011b2e6a68d4b0e3633fa363cffb206e0cea0aac155064d0de6569837916011afe00991d88c37186c35f87370e4a2c1a35fcaff0e422c0a35ecb0115fe1cb456946b98e6a1cec68946ad9a6a1cd469846a18d422eb45b182d517151a8635082d905ae2d5a350cb5505c22e022b1c5630d42353c39b8d028d431cc439787291a011a1639d87231a2d1a0638b872f1a0902c68cb80b1220a2b52158caa905622a9a33fc93d17ba30e2332c3f10051196e29d91e28cb32b8438a8ae48caf13bc0924653837e288a30dcad315aa1c7456c43ed87e20fb433843a18d623f320bad1b302e90e566a88fcb1a921c8467f437f8c360dfc1ca8ccd0702337a088cf91022231ac1d087291a29194669387291a490bfe15d82fe8c370fcc661837e85ff41241f282fe8c33125c30e85f523b90dc61f58a4706e117ae03884b08bbb01240c991488bb70fc483945cb8e66309a037c26700de172a0c7c18f047d172e7fd8f590d8a3f922dfce5b1e61136626c80ce800f001c7f643f780ce0fda2d1c0430971163e29582ea8b0f0a7c323403f824600fc11e836e8b071664295880c8b031c845f44273831e0fd437488fb0f9609ca2b4c8531fb61fca2aec6c10a450e1e39a8bae86170e1c185455b8bee186a2a6d0431cd113ee14c831d130513ce346868509e5130625f832489730284079802c8963477c33744698142172c1924461864e1bfa22fc2851e21115e14c8f9a889f1b043074437805617f2162c2c51f69104e384843c882314b48f9440f87e2288a206d16f0cdd0536141814c88033eac37d864487ff064411f43cf9ada107a002c78900090e7e0c78f148597017c165438f8fa638b21c3c49b070d0e364d4916a870f14ec3128324870b371c46f8dbc86f31c6c58141ed81e61b3c0f6436f802641321abc2d718950c2e24d8f9d064909ce139830b0dd20e7a1a8c5b509b906060c08e6886970aec180830507f20a9209fc3270a85005e00b813e81df005c0774147802e051a116c017045904de00b81368693005c2ee41f3802e07ca1a3c01714390d1600b8582865b005c806432b802e1992193c017210907b600b81ec864b005c23442fd802e3daa016c01700590bee13e8ea2859f0a6487342cba1623982144c4191eba106a134c2690d01092e3a3865a847306040b5423387ca41ca113c1911d7d081e01780351bad073629381cd0a4907be35c83530655078e08690be839b1ad425c41b781fa441c4ee864d0c0214348fc41678342416c04e8537016d04e624991c8823b00d420e40b7802e03cc024901302ea1b3c0e785cf0272050c7b3836f024102c638d8721160902b630986770ca102462e78a51039d020e1a98207235100ae00b8233047200b2014c01712822dac388402583961bd2010c4c721e1007e2c38940802f1a8400f832d1782005c28a802a802f0fcc00f802507ca005c010802901221014201808312ae0d441ac879906ee1fea014c017003e1d82010c017003e17ac17e82f505f602b4041802914c5005e00f80250106217c920880f0bd60bec4ab80ad05fa24cc26082f512ea283c22f844f115e005c1a580210f1a243c1c7899d0d5a0ecc481856901620a2447740ad8bd6118422782fb0c9502460b38402805324cc507897512ae130434c86f2804b007c1a34017802e00a4451401f80560094354801f0122073422f844f08ae00a487684a5080e43dc0f785bf086e05e405b409188ae024200fc6a9004a115c00f80918da243b437e401f839a00942308017003e115c20784b10a3614542878227064a17fc30288670cd602440ee811d015a246444a89d31386273c03c8653036d02b639283cf114e286c52680ad125504764ef8a25116624dc52983cf015b01e41a48133044a1ed412540258bd6118422b87c300561aa40e685150f2e168c0128331065e0d5c1ae8361064a17fc320866b015a047478282ff01be0b2a012c5eb0f8600ac2d180250826118422b844f12b6145428d801700520b3c2df840303c6049c07281ae859f1f0c2f5802b0b460094209846108ae113c4ad86a90f2e14540e6851b002e00a419286050c8217544c98127023a02b478280e5035e091c16740ad815a274c49582db129d02b605689370e4a24620e6c6d70d52240a08ec379134a0e344bc40b7805602dc2588515064902de01586a9044e113c00b8029077202dc08e812903990c96113858f10fe1c9446c42cf91c6233439288f283c7) (q (ReplayFast.packedGroup 6 0x22bc3a642cb859638c2216c489006a102402c8099087e22dc3a687d3216e106c11e85b50c12183c2f285ef0d8210b43f087e50f6e1dac30880bb23660c92460c7f11b751f662f2821e859702cc46082cb0172233426787d9119e01d405180e8919f42443ad8fab031a12b42cb86e50ab11f66732843f099e1d0c74e87d91da52336165883f1db12306059883f0596233479384cf00ea02e475c88c10cf61b94467843f03ce3b4a467cd1b000e34c2466c7f11bb90b2e41f82cb012e3aaa165c0b3107e1d1c16584cf118214ac24880750172079c75488c5887e22dc1c741e788e212440f384a4918301d405c80e91ba619ec3728ae9000e2c023a3c7f11ba10b2e45e8eb71bb61d1c46082cb1cd1079e2fa81e7143e22fc21a84b10a1e218c31286070bb21a423a3c471118210fc8208e9b0df2100c3a38ec29183124423884a500ea02e476885f5143e10d42878607117e176405c8915114d22f63f88dda87b310fc701408784f6021a05ed21b01790b2e21f8485006a03b463281b505961d8c6b49058816702cc6ba434b81d20aba059c0b31d4d075e2018407176102ce71888c1117a3aa475781d701660d2c46283d90c61231675b909107b310343aa40b383ae20fc1ec827d1d56133c05943d988123adc75c818d099e3eec848852b07b110362cf849112b21144229840c918311046e8440d80be12147bc87df207227840d882a908190e3613280450c12183c2fb86c50719075e073849103ae12b4229826b012a05840ac851b23a6388a41fc46d107d22fe3f881e708e2027424b85f5143e458486c850f1fca322c16180290cd902ce33d80b2917b40c46ba48b988e22562125c49104951d1e33d8746916f121420580990f0a18441b948b58d1248c20c3ce8b0fe6061c459c6e514c922be8778463236122ae3448a2880b70a4c451403389223a6c75b80330486016a453c4910bd717d42f582668cbf03a424885f504ce4574038865e914b47fc71f816b1dbd167686b8e1a88cf039c256437183560a56237861d09ae0f0c32240b5852a02d209fc13f0649024630e846f014212441928541068e03cc0c98371012102fe2448f790fda02fc2be82a90e0a1322048ce2907da0242209c70b08a6124425183ed0ae90d2e236859d21b1056e248846681ff056c07f425d8c4a104a0adc25d01ce12447c191831efe0194031815b08a6388a07fc0e704d60d2c07f47c584ca17ec3e2851b0519226671b8dd7006e2212439c0e31b3d21260d090e282170ab4086810a901b0a4c406414d829a21222e6c53f0a82173482f44b98142226425c48518a7a214473741ff81ce465412e804503fd1dce269877283ff3e3c4399182808307fc02047cb8c264612040c033010113b60ca87ca816f064c05b4039807213b205dc48901751e4e17a879288b3118c22c42ff89220bfa0ffc0e703fd00c601a803088af11bc22b40238662008a451c46f20e921ae29f90e483e711bc0f9434788de0d1a05bc0a1016d108621085e088d311d4234400b8916002a07bc47b01ed18a620586290a5221aa44dc3270df9226609b80728ac321d438686db0ac1225e76d805d1d6d22566c1805d1aed1956235865491271144252488980720a0c2258996884b134c2f041f1891a122c309828303e219d43ae90550bae16d432e84250bca41c2442cecd00ba3aca441c1b111be17b2424c8491b1910e6246843922ae003c4bb4881995e30841708ca490ff22943c78b3a90fb35ec76684551d2d1e8633c87a090f31a5491d47a1855a35ec75f8a090f5a1a543d0404181ca12b4020826b201d21de13580e722d2024c439ce85095921b61568de890d719dc30982ad00be213c33087650e0a1f8c860858a8acf159c43a8d2890cf35e488f8d7290b31b144bf481b8bda39a42978798902b206c78247138a5e2052319c63323ea1072194cc7100f22c6a095c2990651020612187130256020240ac0990c26205480340af809202740c99119015e114405b48538d022412424c2851b0d00c601980311c89210614182851de920ee2f69010907301e461b48358d0e3fca415c247035e2a4a3a8d1610ea1207e24c806d0a0a140426c47518bea125c133806f00360aec3a8879b0cda118c87047d984be1f623e5c7cb15bd206e37386e91e69017613e805d014d203e20b905280bb1d7402e8754901b1bc43254805a1fe213a059c18d0dca27ec059875b089248ca400c4071c8e1bf2003c7cf0d6248c2001c18707d2000c00347ff84ca400a3fdc40b0c51195e19086568fe714b42958e8a8fd73bdc054405d8f4e175c7bc805c8f9b435c3aa90b4817717b405d47c5808a1f123e5c6cf231a47323e2c26523551f0e04482d702691e5e204879714111f0626385b88c531e5c42743d98eaa1d6c1ec8fab0c5245423dac3bb02e51eae869918110b500163ae810700091e7644090188257052c09545df8c0e177c307476d8cde0fb46e4465f88a612c22d2c4d110910f76154889280bb09f433b8613055a122c26e80011f32212c42790332242197c11285a500ba0f743b64799a0661e5e3b581e4879f187c31083ce8b8b17144808d028f270ad41f089308f1f0f4438686db06491d86374876084ff09fc7d683fe8f1b2cb403c8c2c8f17319440d90068aef353460385771a851c7e64c872118d10e566a883950e3e) (ReplayFast.packedGroup 6 0x6c41549221074e19c433689150bca1384501886a8123018c051803301fe02e4006883f092202440778189a48624143aa8f79031227346d74189907610fc7a74091812220fc24880b901de00ec0c48283032615343aa8f791ae620ec21f8efe83273bf421f8d88831342fc3aa8f7902ea03b602c843f01d905d60d687fc828b06b46b786e50aa903be07981451c8e065407787110cd61a7c2f78fff0cae05d434885cf234e138443540ef86d60fb40b94091807620fc24880a30172097c04891410b6a03bc263841d0b5e1f4c3ee81ad1ef21d7c41d854d1db103be145831d009e084c0ea86bf11ea09240ab8fff056e0fe491a40b382fa131c2d7406380c63a9a048d1cd236a13b428b889280c7024426a80910166018c05c8c850fc900ae130833b135203bc0158fa50475018e0598091031200cc05c87e502ba010c1578959082620fc032826500c60dbc85781ab205901960ae8043055e256420984530b3e126c0c983330672140c85787710a49018e01980b90fca057402182af12b2104c229849b04ca483c1c6831d06de007403280632166084c25883b70bfe0c5419d4189817200cc048853d0166126c2cf87e512b20abc0de84130312064e0ae804304da42bc36286c3104d06264ac82af0826114c01980b90fca126c29e859f037a46fc907801d00ca126c16182a310a247443b640b3806606cc048859f016600d424d91611bbe376421f840d04ba1f840c487d3029616f420c84fd1b9d062601a843f081a45ea05fc4ef236a101c87940b78d5e2002048c033044a02dc0c487f10c3a11bc248809d064a14a405c809108fa01d4863883f117e086c22c85970bca02fc75c8e9d23b63b4a05fc059091217b405d80bf0eca201c3f1821f1d823b441c58ac6831302dc11284910c3a016403a80b91f02086c074859720da059c7348ddd1bb214bc24485ed017610fc3b3843d102e46ea0b3cf8108de124430e80a1064a14fc2a08459084a134c2f782f903cd02de1128dd10066064c05b81b3092211c441f90d90806101c2cb81671dbe3ae47898ed90d2a1b9c1fa838b1192075a0b3ce6900b212242f6852f01761d8c3b2876710121f8c40b857d0af61c1427a8a1f02ce3c5476d8189047d059e244805908123ea4308866b0bca087c76084111da102de0c98075006602e40b381b3080e02da0c9c075006602e40c981b308e216cc45f8ead00b202ec3b2867d052e3aec74f8f931da90a5e7518ea920823a420c9c033033e012403a80b9015e05140d98323052e229c1c740b788e24364024819316a2100405b815f0a36145c29f84590a8224b42fb85ef0d2227b47ff90f311c1100602480f3016e3d9c1398458871f01240cf80f31c8e02dc29f84590bee17bc80f869109723d9a1b9c43f090a00d4434903518b21d942da823d0fc61f6430441cf881228020a2c19508c62b7c36781cf231a051432b87531229024623e80490bba0a6c04842cb89ae271445142898a8203cc7b391b30dfe16a432242738bde46ca112cdd1088235d201fc2770b7a010c372867b147a119427b87db1066131c0be8787007d02ce6b080ff00673a9c05984d5059608940518075016602e41c780b30c3a11bc1b982cb044a00cc05c88b6844b00cc7298033059602cc30e8491017209cc2f58401115e38e424480350bda316441d87650fc619f43b1874b0c4e193c2b582251c663e4c1444401814238e430e846f09220c94294842c84e72304019c2cb006602cc41f80a300ea02e4139838f81d23e02139c61d08de09cc1b9d06d22b909ce11c8ed308023b4211cc0b9046903b605d8ed2806709cc41f82cb016639a4076838f0fe200cc30e846f09220274192821b0b2e08e43c086191da508e6019861d08de124404e83250c323b42019c0ed08de124430e843f06e61f4c7168ed90472120c761817d222600ca1c7ce691bba07dc2414273907e0b2c059844f0b9a1fc430e846f0922028419286190a7e15047698ed11d6a0e3c74c8273084a0a7476045cd81660b2c41f844f0c3a11bc24880a1064a18646ec444f8c3a11bc24880a1064a10fc1b9874d0fa638b46ed838f1d363e4c45e8eb685970b2c71844018a56133c853859704350b2e16580b3107e11bc30e821b0b2e3aac2678fbb212206342da84010eb50e3e14d85cc859702cc7c08dd101c635d2059c0b31d4d079e22786908167079c16580b3071e377c03a80b90fca458400683dd887e3b521c7c8b903cf0b2c72a80b30596079c1c781e700ea02e441f87431db603a48488e651efe12b43aa843f08a6165c7bc82eb088a14ac43083dd1e9d1d0e05c800d087e20fc76d90910eaa3de476f805901761d4476a41e7907e124476d81e7118a14ac76f41e78fe201d405c81e71da90e3e6ef82cb871e0b2c05980b90e8601d48b087e5116f0034457c43f1c9d1d0e165838f0166167c24d803522c225642388dbf087e103412e87e10fa6052c7d384191b7213f6263886309f90e3e059838f0596102402c807501721f94006843f115e133c8488fbb031a1d0c3aa875b0b6a3eac15789590826167c8b0849b0dca3a642ab825f088a11242ad85030f3d22be21f9161107e3c822adc60f0ab618220dec1bd0cd11f96157895908e203a21c7c2cb01661f9445c91611bb210fc206838e8fcb0b2c41f88b91bb51f8624d843f084e))) (q (q (ReplayFast.packedGroup 6 0xa7409f88a280cb1d242d08fde80c71874234403f81d2426a019c9150b8e0c92015c19921c5000e001802b00c600cc05c80a30cbd00ce0018033092e099c2fa8a1f00de006c007843505761e6c458891521b2056c36085110c0e1adc093402ba062000a008c4850076102404c827d21d242e439f81350eaa1a8c2db82ab0fbe42ec2b584b31eae0544414889d0f0a1b24409400d8dca475451e4003801a11bc7bf90d90b2e20fc26a861d00c6028c01980b9005603a4021815d0006004401f8ec7014606ac49a8043120a1d6c7d58ed10fe6154c2aa84c70dc6048c092864501060dba01fc61d092211bc05080f3064a150429f845909a60a2432283931fe10046237840300663dfc05c8063014603a40ae8043107e1354008803f039224d40d588fd0f5a2d1a01fc46f0c3a124441f84d500c600cc05080ed064a1d542a0845905964444144401180be12140ae804308de1874248883f0146004449a81ab120a1d547bc87df13c20aa4264866f0bca17bc21884f5007e3edc1b783251ece048c36d904a802311bc30e8491107e135405080ed064a1d5422c890502fa0a22001c00d08de3dfc05c8063014600ac0748491107e1354019845701de004447e80650b7e3cfc77c8e831e7a1224001406580c620fc23780b90066124426a80ef01223dfc05180e900ca3acc3aa807281233a3c7644073821a02a2008c00d092211bc26a861d017200cc03180a3005603bc008832508b214a47bf80e902ba20fc01d807300ca02443ad854d1da102467d58ed11d1e11bc86c85971d8a010c237861d114619142da86010b5e0dbc3e0401188de3dfc074815d092220fc30e8fdd04b212c430084d706e219141df801080e71d5448290bf021a1a02032c05f090a02e4019849109aa11bc30e80ef02ba010c41f8f790fbe278415484c90cde17942f7843109ea00fc7db836f064a1b6c2a1898d0d1216e4779906a807f180c30085230c8a13841d0402b801a11bc86c8597092220fc26a861d00c600cc05c8e2114b2059c0158935007e23f47638d7b090a252201fc935007624143aa803f1da21fcc0a387611e2500fe7bc805f236202ec6c0402b88de1874248883f09aa203414984d71146109412584e10c0217fc17f80730a4625cc260400d801a0abc4ac84130b3e00cc7fb80b9005600fc3f2804302ba01944318265071a176485786910fee1c24380403f817200cc006802b055e2564209845308a2167c4388ff7107e124403180a300e600fc07885030cd2162c292851f0362050c38486c1098e1a4437e88630bde19bc1ba82f305de0bd430485b505ee047c08d837d078e24d41c887eb0b5e3ce2039c15702be3ffc15b89f6807f0abc4ac841308a6167c24881c71eb21c042ad8709007e481c0e6402b855e2564209845308a2167c438849101e606f403987e50086057403291bf04da00ac18d8403241901ce248859f12b211440de80f3055e104c2298871107e3dc47ac855b016e00fc30685f70bde3ffc03981cd049e1c242b4804f065a1c040b88120807f1b142ff812e801b0244006883f0922018c05180b9017e072449a81ab007e03a42568f7f14fa2a1c2cb845311fa02cc0c4403f80c6028c41f8091017e06ac49a80b9039200342038403007e3c5476f85ed169e2d1c1fa8814807f20fc0488063017e24d40068fd701521d547bc8033017200fc47e90391d8d00fe2038fd702ba010c05181ab007e099490790f306de00748168123098e03342da82a3137102fe031800d00660244753883f0922028c05c80bf04423c5448287550eb63eac07f80e91efe3b5422991b11afe0ffc6d740ff828a057405084911daa03b431180ff032505160ae80f30922218c77281931da902fe41f80a301723f5c05f82a7028a03a40a68ab0828b057405f803b1fae029c3aa883f028a03b47688ed3028f3b0413f8e98828b00ec7eb80a70eba20dc3aa80a1107e1244308862301fe064c7688a191d6903fe311815d00861a2427786c123a6148c0ed814681db12443ef8f79090a017c4f082a90cde17942f78431032613d4277855c817f00ec7eb80a70eaa20fc2488863017e064c0ea400384ea000a048c03300c60034753883f0922028c05c809101d212b47bf859701de114c0e480b303123b7c2f68a96816700ec05987550eb63de47d580ed01fe20ec0a28da881ff061c7a640eda36205146bf4091907e124404840b3807643a4429409182ba02e40778091007e490c48287551ef23b7c2f6884d20723a3201fc0b31d6a3b4474c803f1da502ce02f8e69172e42fc3ae8755106e3de47308eb91db240bc74e40918086028c18e82650ffe0dbc2da812101660922006c83f092200cc0068e211d8e02440318ecd014602e420380ed039224d40d588fd169a2d3c31787ea81db018c0768add1af6230c3ad8fab1d923b2c1ff8ebe81db018c0198863017e30f40c98755118635ea048c491006602e4077800d00c620fc0198e211d8e02e447e90390ec61d5c6bd802f0a9a3b22006c063014600cc07f8091017200340768ed5087e360a076c83f080e02e4006814d035a24d448287551ef203b449a890502ea1d520a6c14d087e21040eaced31da212d4760414d829a35fc6c084b51af106b6248886321e606b421f8ea8835b363c85f87551afa064e3ef8f7901e6121402f903913c2) (ReplayFast.packedGroup 6 0x47ed805702463e643b1876910621e9c2eb80e900c6135478e4063855a122c13e8063215503a60748f1a8003000478e846f01d2256478d4001847a048c0008f068247008402dc05b1e3d03a62b680e9024600dc71b8e5b1c7d03a6019812f01d104d670c8601220d04be0108037024638dc720835113b9048e0288ea681d300dc050ce3300a23aca019c11b1aea00bc019811f00a2048c44280a11cd2047c0cb81450172028c09180e9025e35d408d81350c2600cc017864f0e0e19d40a18e470e1a2b942258f08828b048c0978eb88247046c09a8613023e02846ba848b017205140cb8123081208d40a391871d15051e0cb8099110620ec4a4876302fa1edc29481de8247028408f8145032e048a0a2ceab023604d408f80511d5a3a9c225807c82873f5c40a889c826b00cc75740a5806e3952019c03300a2047a019c033025e3a8a019cea7026a11bc6ba80b9014a047c72382351d521dcc2708032814b00dc7188ead026a35d40cb80a50eb63eac75283ff1d550296079819708de00bc46180a504e205f40a1845b08c607b20a1c46f0c92192c7f48541138904d60508e68825f35d408d8a090ec61d5c095c10d1185048e0288e7a82431d8c3ab81e282171c1c33c8cbc814302840b28d7500b2046c0518ead18ca14bc3b1876b0eae1d2c0858409118624140f28fa904e206143088f1508de19242da8367087e3b048c3896e82173ab409080510142042c75f80510f9a3c72085cd751d5a00bc50a812100a23c64274810a824302840b28d75006e02e40e48e3d02ca028c0d380371c6a31943b1877f0a5e06d401781850b3a05b41c4838106f62d3c5a284e7168d02866ba80a10eaa3de46328eac8143028408fc0371c6102860d18d75005e410c755405b8042016a04bc0371cad016e01b80511cad00de01080368073085c0958218806f3ac424580a1091a025c2358311023e00dc05180b90246016c44b818d212204843aa875b036e3de47d58895141200e475d41238142461c0a08eaf0142123432a846b0622048c76c8e9b1afe1c1c0f84123831a42443ad8fab007300e43dd8e9c812f048c767811f1dc602848c38edd031a025c84884cf1dc21d6c0908fab088a1b942ab4123825e1654097811f024604d47668edf1db614ac2cc82ea826b048c756812f1d4e00dc052875f0c26122c04c81cf1d5504be8c380a08247122c0508121230e3aaa090c18d0142207402b803712b211441ed8fec823f028408f848d0bf63a9c8a7841f001e456208fc0a10bf613542d080a10bf6165c755858f1d5903fe43f80ef80f2310a076c0211dad028601080a11d6102f620a80fe814302f475580ef01da02e409084d5023e3a9c756841f079e14ac2638f870dc60282090c0ed01de02e408f8eaf0c26048475381411d590486848875501324554754410b883e3a9a077cea30916042c07640bd8172028c0768075017a03a427140bd9d5202f407680b9046a3a9c8a98eae817b03b402c80370be603bc0ee915b017a456c07680b91d4e047e11a8ea8817b11b40768075014602e475a80e91d66168421f84a7017903be076803700b217cc7518ea901da00dc04c80b9046a45c408f8e971d3a168487680ef09ca2fe414289c11cd2067474a411f81da02e411a8099050600dc75380ef88d6168427284730b6a0482076c0ed1ae90256135809506020c1c0ac81610a360f848c7830c81db03bc07689dd01ff000c75840ed81de03b475489dd006e047c4428eb3100a04d2077cea9004203bc75885b5004203fc0978123023e04d601b80fb01463b2475985a1109e04343b18757015605fc0c584791d7d04be7dd90911d9e3974759412381fe03ec051811b1132047e08f8ea28243184c053875d0eaa20dc8f8899f0c71047e08681e881ff008401b87490ba603fc44b8edc81ff42443aa8f7901fe046e0108eb081ff213c75140ef804221dc2da8ea71f761dec75540ed81ce09ac04a874f08cd033633a89bc817f1c1c5d940bb887e38b2059c40903c902a60108f2e8143063422140658892185430b855709961692031c67705ce1c6c4d1403f875639e40d4403389fe21aa010c0210282000a010c00300a200cc01083d500dd008675680330172000c0518021007e018c0018033004201444ee864d0ba616d4263852b00ca0acc71f406580ca38cc086846480cb14ac1594063804200cc05c80030922028c755805b88d60192010c033000601442358491234212942cb806f004239a429680631c7a360401b876114ca3c4c37186e500b62292031ce69091217b442689490eaa42446b240219d5a00cc037800308d6124425285972342014429580a9004200bc052875b1f56154c26390f100c63aba010c4911aca028401090a6815314ac001846b092212942cb91a1015200bc45940a99aca00dc459406f892243b4755404da1e21454307403380060144037817d0e8e3744810804d08ee27442c984c709be13ac2da8271006639a4755838b030638f47198e3508ca39b471f4073873e38fa037cdd11d5a000c02880731cd2408422080a90bda02cc403847709be131c23584910b3216442ac86e900de38ac0b58e3e80df360c0378d7881673de43be8a4b18ca3592054ced91c7605ac6bf40a180c6360a039c00308ee137c27580338006274404e846b092200ca037c09d0c3a)) (q (ReplayFast.packedGroup 6 0x16c04a84e300e5011e039804700b501c600580211db901060058f29230e01c42d0805b0082365a038cf23013a01c478640a58342077a04ec03900b640840108f1d087e12f4771407180e2016c04bc0e509c5017600580011be100e6748805d1d5e01cc2d0803880e7002c755407180163ca2033c1a1135d017602e80011bbd017600580011be2000402e8dd300e2019c156805d0b42008423780b921da2564163884f0ed21e9c33c8cb70baa3854226827110ea45d43938cbc80e300048c38dee80cf00840008de080bb168414740478b42010607184ac80730a6c219402b8a761b64192400b80723abc020803900ce046c015805b00ba002c6b98e9d141202b4247859f0ec6179441884951b2a3a642da862913a210fc43e400b80ba010408d802b08aa09dc6c0848f246e20bc7bc87ef001640cc8db884a8083010401c8067023600ac02d852b008e16d44e8807100e63a4c2de8eb280e7122c04c887d208a1e5c6b9407180723aba023c039008e3aba02ec0411d45011e08d86130a5615b4020848b0042026437287070b3219d46ca882f0fde47c480c800b0cba10240238eb31d6a179421c40418072019c08d802b00b611c407281b3042241e425685971d5a01c420480410c26025c29a805c8083016c0d982cd1b06010476a8781087e39a42c1829100e5025e20486130b7a14d46b98e991c5e1f4c05d40718a56016c07284ad0b2e06cc245809900e216d44e880631d9a38dc76391f10e26201c734818f05223afa038ceaf0dca184c02d80e50cea0264916879d105d00e601c805b005601c404ac0e51d4501c626a8e2b231635d47518ea71d5206cc05a843f1c6205f42c18eac8073046c15682cd09aa016c0108471013a02e41638ead0e0e00e433c878f197900e633c803909422b0a033c11b0056016c3fc915b00ce39a4038829b1f7a175426a843302fa191c2cb86e3012a0ab404b87631f0a28246c040978aca39a204acd770f163ae2038c05b0ff23a8c734852d0172008402d87f9058e046c0388ea7023600ac7578409055a122c04c86770f2e1fec3d98d81247e35f2038c2ad1cd214b405c856d0bda072447b87991d5d019e8ad805b023600ac23886f900ce14ac03880951d4e122c04c8409012e1e5c75740979b0647b46bc409580b61fe4751407180ce14ac2b6805b08e202e401087f9058e456c08d848b01320a6c7de85d50bba10cc0be85e10b2e0f440388eb30a8e38ca038c2ad0215019e02d847112b23ab202fc7a11d6500ae015811a80833aec0d98e3e8057016c01590e322060084020912300ce017c752406781c63f44757405f9d4602e415682c70cf20fd4653402b80b6247c01585b513a2017c031c40908163b1a02fc05b190a026408d8ead220609c43099019105e48da015c05b190a247c010805b21c605f4881827100be00ac205851d1da5017e871817d220609c477084f70cf6010475e402b8132184c015901900bb20bc6ca402b8916189c02d90e3220609c42a28099017201043728eb922464194156852d1cd200ac789840707ea0b1c655405b80023742023ca3710ea28c2022c707000500e62b687070b3219e47c440378cf2473a019c61301990066204903d05024872001c059055a1982000c003000213540194003800200cc8b880b90146000401980030695004622889588007000c01b80010066006401c80b912b211440088f211e3208d46c9403ba34e1b1454d4039806e000c728401980a23942001c003000235d2001c0010066167c01d80390006122c05c8045046a0064921894903623b5444f8958808b00ec02880391e3900ee0528039805e0004019848f0b3e047c02880190a9a1d5475380030c2601642458001006602e4204914d046a1e7c2808e7c80330004019853d01e601442cf848f0006122c32780b917fe06c44a4817d032205e47538ea506da08d400c8ea8800700840014019891e14042cf90630fcd00462cf848f0a021f9c44885011f2a0042001c0011b0a016c0018001006600dc720881d00e2123c280859f01ea11443f3858b07e200469118fff2401000e001823901d9000e000803309aa03b475e8ee3087e004413e87c2800300043bd8003004200dc01d8e568007000c00080371c4238ea001c00300023dc40008037003200e201dce21000100e67108e3c803300040738021006e45fc0ff84671c6e38bc04a827f111238d41498e3e800700040738021008e27742d688768003047c00080191d523a8c20a80030242213c7584019807611bc0ae80190146019c70c9107026a03f480f84ff0b4617ec2f888210c06461c2848039053e06ac4c98124807300e47a186910de2191201cc3210d75006600c87c50075006602e80450076000420a800304ca1754307860900be1b1436082990072006401385b1086d017e2ea8265008a248c3d885e11c2a187c8c9405d80ba000475180bd1d4a09e40f48ea880bb10ec01dcea3021a017401d80011d460ab485f875d0eaa1e9c7bc8f9900ae3f6c11e867905c9017605e80008077000420a8003006e395c000803b220e179401b8e33091600dc1568e3f0c62210c3e5403b800200dc724803b006e018c02e803b006e017c2f98e5480c71054001809680bb017472f4001806e00040288e49000227742da8051024600dc26e8e551cb6000601b8e4d1e0e) (ReplayFast.packedGroup 6 0x167c0a780d30dba0af48c8412f8066037c249909d0066124c06f8121022e046c011812f20522db48699187095a1b1c423907d221a14442878597225600ec01980db1aea180476f81311eaa1c1c53d8aab00f22b92098cdf50a5600cc06d8d75005e186c3b083fb1e2904be01980df0006124c09081170236008c06d8d750016165c2cf85a1025e423c15e801b01a60cec7ac84a90ab60c0c45681b10d8a09a422884530b6a19c4138919f07d61c14042852302f2131c0be813502623b7a09acf4714d2382a098c52b0aa6201c40587ed0fae15f408e84811e8104be01980df0926008c091c33b1eb22162005c00b0065000e01984930005048601980690376033a05dc03308de150405d411f874a1ed208dc03301be124c15c81bf01a5045e08b8032821700cc15e8304809700cc025909e81fb322c84d891a81f329d453882e114d903de75782fb1ba103d6814803281db00cc8148ed4813f027c01940e984fa03e2073c1110f2200a2072c2d5185d00862cb8021208d038e1fe813721be2d5a033c493013e033c2578989057e019a066c2d905aa3062065d11b02e5030633d889c817b0cc41ac897e8177188405a40b9864e3e8a05ac09f09260c92059c43f011226ac884400182620002057c6a90df902b6249809f1c5611d420f85d309d611842c340a98c3a124c04f84750ba6191487884df027d014e23a842308ea187432284d70ca6045c715801300a60a7c26b8295075a41cc0b980c70991029623783830d390276237809b91fe00ca04cc3470dee09cc125405f8e1e071402f40978926027c2bc84a30f1d02565f38d0f2246326a043c96903c501ce24980d9213901c633c8fc08043123c2cc84930041019e6f280cb09b20b140b782310059018e1f7802880bf0fbc069405d80322cea02dcc43187e1c546204059827200ca024c32718a5011e358889a808b29043e7864480830654092403d961e2ee403c8b6280730ddc1514001800206e2019c0011c2d00860008e2480332ce438a8b368017037c256400388d612a2000c00b0002011c6c980010042002c7958095000200e400584551d36000c000800b22b63b22001c095007202b42f280010032002c00184951db1000e001800100163b42001c0390c26025433b80030f2e1b3401a8a090eca1f8c33e87630e9602b400c8427085610fc2f384b7026613e420d88030b761a0a000d171003200046f9917100320084797803308f6025400c80390916184c33b90210b4200f478981a5223e438c6c58da504ee02ea01ed02100323b2c01980191b02038c04a803904f600cc00c8d81219239a420482ad0c26122c313809913aa43ac7698e3d030221e43e386e7105e41947bc8169018100ce04a803d055a00e400c80331e2619dc50487690f4e021a01ec019015100ce00c80211e5e447c04a80190072115477640198042002c01980191e5500ce01e8067004200046fb8019806600e40228018806700f40198041000201446f640418066006401e8021001600040208e0d1106461c1b98e06808300e4204801900b2184c7d48033001600046ed8033003200f400081971106461c1b98dca806700f402881b31e0e00f40198883003240443b580a50a5206cc01080411d7900ce01e81b3016900660198019007a00e40108051036601240d0819721c636846b58d9b0c2610247d491871b390126019803d036611c402480190ada00e4010800b017221cc79b8d9f1ee60fdc0578fc30c2609c47998e811e0a44a4417923a8067006401e800b000200cc6fd8e211ac500ce00c80011abe00f40cb800100a203ec2b68039004202e427181c901ce0e146fc8dfd0a5e10240f2876b10da3e1200cc03d00a2006401080011bee017401e888300720ab481987690bae00ca00cc03d091200e4005809900b6017c031807321c6038c0cf833f00e239a47618e9b0c2614bc373801880e7002c6bf406380ce00f202fc03d00ce00f402f82ad007219dc02d85ed0912002c6d1910301c6442c138823d20a1017e010800b1e9221246d3405b807a11c400581972232038c6bf4041816600e201ec07300b6025c020805f007a00e4204807300b6122408d86130b4202f433a80630bda39a404e809b23fa3c140be882f0fa6447c1e9863280c7046c05e870700e6168401c86130082017c01e805b08e215b4010819b219214dc07b905d1aee367475a84c7087e018c2b340bd8072046c309805f081201cc02d84890c4e026433b82ad0e0e26f4001883d10621edc80e88790a5e39a4864886680bf03a4072807300b600e43139021017a3a5c88f805f1d66438c864817d019903a6072807300b61fe48108e9681cb01cc02d809700e6016c05e902103ba016c01c862701ca438c43e805b00e6408478340e580b601cc810817d034a066c75980cd80b6010401c8627055a017c48f8e690faa3b1a05ec07300b640840108ece817700e42de84090132419c26386351f7e40ea05ac00b1e11027673481810135018e20484890132297420c856f0f71010604e80631c66025c02040638042390403180590072184c15686770e0e1982031c0211c82010401c8d652042247c8648063103501163098677008902760008db68083002c728403980b601cc8108ea7007201cc2d080410bf63aa201cc0950072046c023884f0eca19f47c98d74812b)))) (q (q (ReplayFast.packedGroup 6 0x13ac252889b12b2025c28a87e913ba16ac088402380163794011407796a62dc403c8b0a80cb00cc00580c7046e032a01cc033001643c42358423001e124c25781e10a2a019401c860a80cb00cc005846b0846003c25787e913ba03f2025c00b054100e682788a0800300cc878846b00022ebc28a88fe80032774878803900022c3201cc033013e11ac24984e509d6145c8238ba711361cac5d840018066027c0058ba108d600046ba849300f22d5c6458bad12b200a438e8bb28023245c01940018066012c8ad92131aea2e84032807d00ee00e45b78001002207140e18083043a2d5a041c033242635d40ee8079150a2c34063851917022ebc1a6808310ba157c2b88bac8107468c43d8ba9041a2e52008c0330b3e124c008858c800300cc2b6850d0a06142c5868baf00f22d5c12982630402087480a8b95079a2d1c43d8783000101f601990290073019403e810b007101f6019800b1742484c6ba915b00fa3acc21f8eb480fb00cc025915b242635d45d0807716de019426384930106375c7658a3b0eba1d6c3d38fab017e2d5c1748205175243b403e8ec8817f00cc5428ba1047a01e458685170a1a2e9c5d28573168e031c3504083974201dc263843f1bb23b4c48285af0eb63eac5d68033092643b4768807d8a564544852862b0042048a03bc00b010610fc75a810d1bb100e6019804b242601942499047174235d4036824d21a642842868b0d00f22d5c3008ba9175a00e45b7862d1d5d00e60058baf03ba08045ca80391115019603b804b00ca11b486785c90bb216842994077809601948ad81eb1d9611b441f85a11d9e158405f40658016027c01992131aea456c5d0806501b62dbc03b807d172a07ec1068201219e2d5c7598079150a2c341a480c50d41036e8ad8083219e002c2ea80f6810b04346e8408380163acc0868dd680fb002c019830900ca2e8c9098d7522b6124c1388077024a42540278129003603ac0798e6900fa433c10c8eb31bae3b2411e8a3b07d21d740d887a7130e035203ec03300161a9c5d08d7503ba17541028b5706820c4c3d4890f10de215c1118baf0bfe144c5d68bab16da2e9421491a5024619dc75a4077801600cc5d08ba3242635d48ad8db71c6638dc482843f219e105c3ae8e390baa20dc03682671c7e3e2c72040658066002c04f8ba12426456c07d80831d66375c0868b6f00ee2e545918065040a07f41078b57026e036c0b140778066027c9098d7503f608041058b5700f2036c586813702c501960058033242635d48ad80831d66375c542810d16de03ec1848b2300ca0cf4122816316ae0ce404240658016456c0418eb31bae3b24848875b1f561d7441b810d16de2e8c26881dd00ee0c3c75f87a905323b343728065143101de005803306122c8c5d181011752484c6ba915b01063acc6eb8ec921221d743e4875509a2043407d8ba1040e077446388cb06ee01f403b80db04821cf40b1923d0b4e04b45a388250739036e019800b242635d45d08079161a01dc5d1915b040e077446388cb067a1b141aa8baf172a088c445869910aa217442b8819121e0c4c08080831d66375c764827921221d743aa875b106e1cf47d580db1752169c2e140db8b6a175476686eb00ca18e2041c00b00662e8c5d092131aea10fc8678417099e17546ed8ed11d6e3b6c074806d04ce3b7203ec1af00fa2a14005809f0066094c5d08d7501b610fc8678083041207e430080e316da2c8c71c40db80163acc6eb8e37021a2dbc3a28b23010b002c04f808b21be07d4101813680fb06bc1238b5680331c5c00c400b8066046408b800b1d5e021403e8ea6801700cc00580df023a3aa401980db1aea04be21f8ea682470f74766411d8066207c8694085810a3742012c0250065046e199900a8217470c01940d78eee035c69c871d1a69035e38b87291a6d02de2b186b9016e1ccc3958d0c816f1ae468787391aad02ae2e286ca807700cc24f80af0da21894338402380660ccc19b81bb0de9002e019849301be048408b811b004600ec098800b02320cec7ac80ab07f6042c2bc40ab86763d6436283fb04b6487c088403b8066037c256803301be124c090811b00463d6401d90cd0a22042c8698122807700cc05b811b0926037c090812f007602148bb8131022e101c055802306763d6436280d7104e093c45586b70d6a1c441b285230a0e41f41768df108be1d0206bc03301be02dc2da812f22ee021401d8117080e02ac06b86e71e21035e01980df0236124c0908023067645dc01d882b01e60c6c47a90b3098e14240be90d302460c0c1388df114d23c6205bc0330236124c06f81210066124c06f8023085d02ae08c8032807700cc24980df213a00ea042c0d7006500ee0198131025e124c06f8121022e046c011800b010a434c423907d221a0cec28485110a1e44ac08c8f59007602ac05b83fb04b60d9418c8826816f15143728407105502ae2a280f3015602dc47a86e5054a2afc2a586750dbd02ae18b8040810b00cc09a800b0b2e04bc24980df0242046c01180db1aea04642548f590d8a114422981230c1e423c15e867102160c0c2da801b01a609a43fa835b04e2021437281790a4605f42638559101620443eb875f023a02ac6f641358066124c06f81210236008c19d40ab805e089c05541318066037c24981c11cf2) (q (ReplayFast.packedGroup 6 0x1c6468741c38e4e31a20e0c3bb01a506fe2f8814e837b17f40d085e30c1105b6076835d077229dc38a8a78822f1ca459940f582c61e4c45d80d481db04f4067406f827a05b2006c59f1ba201bc00680ed087e45c40de40ed800a04340f187590cfa03b2006c4d5000a078c3ac875b1f5619f43ae8837021a0034076c1bf12b10036002843f01da043407a8117001a112450c411782fa063408b8e3880df00140f1875b1f561d6433e875d106e04340008e69013611bc0378e8f0a5a03d40df8123001b043400641bf822a42e437784c70b6a46f4362815f030215d2037c46f000a04348b881e30eaa1f7c0378edd1db603a42da80b3037b03d476841bb887e048c76892371dad06e6564810314e505ae0aa80ae8017002c138816b000a3abc13b8e90836b33244458d0c822b11b4228806d022a0014072807b037606d40de8c2518020b7463381b90ce62e8466c8177200106f617082df182a2fc40dc867316b205dc8008c228377045400280e500f6128c236845100da33d461782db035a31c460181b90ce62ee40bb900119c506e633983c32395045608a846f1d5d06c633c8ee2822b000403680c708de11b42518115036206de33d8004836b128c0d6c1ad139106ce1a98201019106c6154823d1a4633d40d98d310016081c00282e50f461d5c3a588c31bae47dc6ed4115894611b423781151a4633d40d881b38e721c9c69788451a6506c60d68d22822b128c236846f00da06c467781150e6a33da08acca5022a33e4422872319f50456301800505a6319c679804b03ba08041028cc519e21a9431581148363128c0d8873b195906c616c800481cb22040d880e519e906c616b82d9184906b63ba873b0e5e33e20d5cb2b00f230aa0d3cc270e6631020d2c8391661068e09080d10675040658d8b1705c22c4203ac05300c2031c080405580ea0152064c075019102360468d748127024c6ba415d82ba35d2021c0431ae9031e0638d7480c301846ba41a1a2da25fa066c2d10199026604c8156807f00fc0d740f380a247a2032c0650d8d00663718018817b0d7405e40f181e603c20c5c18b02fd04c6247813080bf123c02f419f81d620b20cec0eb0d3d066e03290a0833303ac337419781d619aa0c9c05309510236030808c8057123c0154191814242220c7c3e502db0d640674015802a424a078c01b01e205b20c5c02b00bd04c62bf85850262030a0c4c4631d123d0a0c3d1b3004906161cb912b018503de02990f480cf014c876400b801603da019c0330016019a04fc09f0cc9025e04b803280bf017c0194063813e018a04ac00b012902d605a8032814b027c05240b9813e02e2015c09f0055060e04f889a807f00fc01941818016223209fc09f027d05fe04f878e82f31eac0194175a41600ca0b8d1d7006505be207803282db1364019416b91e200ca0b4c09f061500a604f80288117002c045416780161eb20b1c00b09e104f609e803282c3002c7c64017813e005a0afc00b10bd056e04f822c826f027c09b4159813e0d220abc1f30065054e511803282a3027c1a2414f96da00ca0a6d04f006505265528032828f434c01941458b3600ca0a1c989006505068e3803282730524019413590b600ca099d19d006504c604f832a825b4264019411da1f200ca08cc00b2245045e46d803281a30344019410b8fa200ca080cfb5006503f60df803281f7276401940d581aa00ca062c0c5006501ae035803280d301a401940eb893e00ca071c00b1d6d037e04f832481bb027c17e40db858200ca06cc2bf0065034e0058402819f002c20240cb80160a8a064c00b04dd031e06e803280c30184019402d813e00b2061c0d3006502b60678032815312bc01940a1838200ca041c0c3006501ee063803280e70324019406d81b200ca032c4990065014e249803280a301b401940118eba01ec3ac400980e600ca001ca71159e01e455140018066000c06c80111aea37440a08000800b002c7514001a2b600cc249846b094a165c876805300a200042da8065021a020c71f8edb1dbe3a7c0c690910a56090c00480052149020e032810d10ca1d7441b8033092643b400085b500fb28f475540658066002c249846b094a165c8768053000216d420a80a11d263aec75b818d02a5014e2e98000808f027c023404d806601ac11584ae8093002c19888868073027c019866500c6034a009c09f00910006005846b21e2139427580010026137c3f489d100a20c7c1508033013e124c44d84a50a2a00e401986070bde24548d980b4807306a40fb81d8802700cc00090f109ca11ac211800f1f02256402980a8800300cc04f800b092601f401c90f109ca137c275846b0846004c3f4805113ba12944ac8515012e01340f785ab0c0e02b46c88f3b045e0ddc7c3813f07860eb4137816500ca0cf401990f1092611ac25285090a2e145420a80010106032c06d8d451676356466a81330d35036e3908cd3166e355405f8ce881972c9c6838cc91a1a336c3df8ff90685020e041871d0e4a34245948ccb19ba02fe1a1913906d1020e0418ce11a2a342c5968ccf06861a5c49c408380161cdc59f8cbf19ae0b6408180a0800300cc878849308d6129428a80010b021c9439b8bec809b00cc249846b009a129203ec03321e211ac24984a50a2a183c04f8033001611ac24990f109ca) (ReplayFast.packedGroup 6 0x32dc3998cba81a3000c25180b50cc61822061c067000e0294049802b0006031c000805308a2118c36d906101860544468802900c605c428d80050162039483d8123019f10fc3728ed0818745f400340ad834e30da054c16f003e0352049c0a50056071428d8003018e024c058871b1a6603bc59d40a5800e01bc0cf806f000e0d740c080a48057001c015835d00de06040cf80a582a6114c00d809b0a2a01de23186c10a1e4842015c005000e02ac03b906102ae18742ff819708b200ac0524077800e047433d80070156000403b8ecd0cf63b5400180c700da002c6e8808905c2014c4ac80e500c602a203bc003018e000403b40ab800611bc08a80050cf6047402fc003018e00040914007800e11bc01e805e812b0b5c00240778cf6048a02fc003000e128c02f8c3701a231040af85ca80bf019c001800708de128c005805f018e01dc6a58d2300f22cc41b185130a3234f4002809502be01bc0c0811904aa15dc5eb854f1db102560558cff0e0a0b540068f8880ef001c23780030946002c02f80c700ee0fcc39981150162144c28c8147019e350203bc00300da11bc065800b08a201dc04a8d0f02fa0d740c083a302ee302c8008cea80ef019c001806d08de032c22880c700021c6403b811500f22c9c2898519028e33f42a4804280ef0d740af818102320e8c606817717d24004676405f807a326c64687330e3231a40af8c9c807b001400bc67b0361001e033800300da031c02980c3066a026c02f8515000e167c28d850f002e47ac0a3879307c60f7c00280d5003601dc0d080ad023203840b981f7007a235c16b8717171d02b600180c7048637ac194867b0cf23c0a03bc077183e306438b8c1c80ef019c00d800300da031c08c80e102e607dc01e8b690e2e2d9a003c0c30136017c00380178006031c029859f0a3605fc056400780ce000c03680c700a61e4c1f183df01a60354002801b001e146c00b876f000e04640b981f7007a19ec33c82991dc5005e03380d3002e0c741d9817303ee01da068cc4318821c6461b4043808610fc790400d800601b40638001001a3a9a061c05300de023406180d10cb602aa068c06f00a6023406181c4819f000c063806d1ba20004753880f0245030e029808d000601bc063859f0a3602b60028093015a02c438d80ff1a6502c659c8d3100f23102056c73105c21c9462440938006031c04980a90f1a1c5c0d540a999f21c5c67d409399ea2c9c03c8c26811b00a4015870e80df0d74067405f84e2002c323864b238a1aac033851b00163d0c001806d018e014c2cf850f0a2a21ac0c484c5035207dc002801b007a03d416e82df16ad01360e982148087019c78c403f80ce04340714039810a0012019c61d02d2065c2d484d68007000c07b800a80331bcc33f40178762034a001c0090005001e28d8515024d000e00380030a3612b2001c00300a6001c07c8017055e03c40988193095a11bc28a80330032049a019c003008600140988033029201340d9403380ce41ba00bc007000604c4157806700a603c401c818508de03440618fff0e22032c0258e47049214542564007800604c40298007002e0abc0788039030a11bc06880c31ffe032c025831d2166046435e401780a607242cf805f0259001e0988007002e186a00cc04f0095005e1dc80d2800f000c021813100a61964058813d01a601240378fff002e0ac2001c067007e001c0008053000600640c280c30e221a3427986bd00a6058c076835b0a46047428340198006001c02980b101da01bc1ad82b10126196403c8a79003229ea00bc07902da29ea001c067007e001c09881af0012014c07c86c50372005c0ae808d0a3614541d581a9000603f40a6801b244e05ea001c06700a600240d48121077a000419d806b009a024c001803300aa083c71880a90e362bec57584db15c502a65668a7b020e2bb200bc06703721b1402980f9007e001c09881af001200e40c2846f01a2030c02581a3067606a4034810b015202b410581fb002d06e60048dd100ce1654718414982920732085c3c9074e023207cc35d01d900fe033800702620024029859f007e042c0fb81d5151603b41ae86e0800f019c09881af00120ee41e180070b3e042c0fb8a8515161c9c39c8a951522071c422400780ce06bc09883bf075a0f0c1dc80090002014c0e4819308a211bc00387950c3607dc090817701fa03e40268361067503e6256851b000a03e47188105037106be03381af01ee101a0d7c053039e06bc23888b9007106be03381cf01a604c40298247035e075401c846f019507562cf86ec839f019c0698009048e06bc04641cd86f22aa41708ad682930de4398871715b104b6033840708de04b2070c01b001e038202fc067077e0f0c0a481c70da2017c37e80d10e161ac4357833b009604941af839a81870fc406d80c28393223c2ed80c282bb057456c8ad70e322b420aec15d16121ccc57b415d8e361c9c57a408d952a2a1438d8a9280870574021808c83172a3c38f413182622b040c58aaf0e4a2aea0c5c05301da01bc0c5413180a60724098803883932aec033846f03922abc39b8731157a211455f41c980a6063c076818b86b629bc5508ab100f2024a098c053031604c409641c780a611bc0c58131095500fe033803e838b071405587330e4e356a0e2c0ab1a22))) (q (q (ReplayFast.packedGroup 6 0x1c3718dd1010a01cc461875d0eb21d6c41b87d71f5601c431b8e3f1dbe063447d40719dc63b3c75091791c8101860338053000e000c251816b0c1d015e0338835000d00d60c082b501a90076033800710ea1b4400e86870dfa11bc30f81510139007600382c9066a21d409980510bfa004c26a80670002001c8c488450c15004e003801310ea0b240998335065e03240304013806a0d8411e801d0026001400386f10dee00c4000802b00ae19e43bc812f1d51015e76b800300da3744000802b1d9e01060438990806306fc8d78146802708f400982a9000a000c036802b00623b8c33d8dd11f663a82018c031000601b46e880711d3d00c6001806d0002001c37186131ba2043410380c08027007401a836106be0d4c0028067000200ac0038003072a128c02980130662015c0c186870bfa04d40a3850102360104018806d1ba2051c2808597000200ac02f807380ce3b6c7648e9b1dba16f4074405f828e13d408680a70eaa1fb402f8ee3090e3b7a02fc10d014e1d543f6875d106e001c371867b246e111c0bc80f280af019c00080072312181a01ac02b003a001c00180c906720cd4114822f0456014c036803500ae002c02f84a3007b00f46468c690e4e327202fc0670002001c8c4802b01920cd4029833902aa02bc128405780a6001c37b80570c7a3d0c128809d09aa1454287886b0049015e23780530842037c3478539030d00d602586430c7e190437886f701be430c8d986910a72009200ec359009203240154007800e017c1ac804901a600ac06482cf00ea01cc02f800706b20fcc0c0802b05e204d4002823d0012002c174805300021e8c3d280d50eae20c433e8057003a048c454807f006a380200ec067000a219422e8a191bfe007401a807e80eb01cc02f800706b20fcc0c0802b05e204d4002818f047a1324004800b05d200043d1849d0cda1d5c41886110c06035c091886514320072039c05f0092034c0038359030200ac06482f1026a00140c7823d0cf619e4167800900160004039866d0c06048c06b40739ea2383c0448f4a80bf00047538003018e01b46e8805f000a0434003823d01123aa202fc05f00a6001c0288063022204740bf81330119018e301814e803b019c00e405f8006031c00080070946045405b8603029e017c021c0670085017e00180c7000e128c05b8603029e0014000811508de048c33d86e51a96166400fc00d1d5900761ec8dfe8033019c00180c7000a01b40008dd1021a048c46181b70eba440441b82a9033206ec76492371d9d005e19a832f0191001e00180c7002e001c00c801d003e311439b8c40803f1cb43988c3e803b001c6148c2b0e52309a00cc017000e02dc00380170222000c00f80530002128c2cf80e7012e018c0b880050486039400c828d1d3210fc74b40198006001c00b81110946014c2cf80970c1a198c06f85ef0c1e018c073801f02e20014072816f065e0cdc0368001003a1adc3818827236617a41068018803b001402f8111074e000c036801d06ee032c1bf405f85ae0b846548729195500760028243000206d416a805d02461b9465d401980ce00743b790fb198225bc350401780be005c00c859f0e01017e00b802b000e000c1f2816112b2128c02f807300ea01f403c865080fb001c61d8729187101d608b8b3480bf001c02f80750e6a1cbc6228079167901d6003805f01621cac61f8079166d01ce0d28d22802f006400b8049000e000c3c98072802f005c237802b000e055c45190610796116408c828700b601d4033846f20c216a40ab8001023a17448d980d71da210fc04840759d1e02ec84b4017802e01760338eaa802f3ab400b805b800601b46e8401781a6006400b800b07e600ac002864f0002014c003802f014e1d743d3805d00b6035415482e304863a7c08e8863024618347b180d680bb00bc053875b1f561d743d388370b3214ac33d86e50c7616443dd911d1f5e16d4263817d1d220e6c718405b80ae014401780a70eb219f43aa87df02463b3476a8e7f217222a437784cd0902479410f4017800a005c00c802b000e47ac02d80030092035c03c805d06b60ad4039c13512fd00ae06380028033000c03d8075000e006400f802b00b606041f1800300f6058c06b8073039601f426480bb0c1e02f426984ff028d01f6002800100ef19ec33c8123023a3b8a039c00309462562015c019003e001c015807901ad00ae00f818106b6000c03d805d012a2c7458f87151641007e00180730b0a128c04f401983020d6c0038019003e01e4015805f8d5a1cbc3958d2e805706041ad801f00f2349c0c0835b003e01e4692872903020d6c00f80791a45007e00f8b3516661ca4598401f803e2cf439a8b38803f1cbc3958b368033001c00c806707c6007c0c0835b02c6034c000802b01420e9c3888e2709e6149a015c1cb0b121492014c35d0301001e00180070126017c01584a30bfe014c2cf851508b200a406f816f003601da015c05f000e029401580ad000a019c04d8003018e16d4036800105b6374408e809d035a048c461875d106e01f204dc00300da031c2ff809d035a026c005807908a631a459381990096083c0fe8363026e051202fc007014a024c01580c302ae03440708d0f023a019c00180c7000241ec0d680cf00bd0386056800505aa0384333860881c3) (ReplayFast.packedGroup 6 0x2df200ec00309460e5200cc01300160034009800300a6003c00d8215047a005400380250da61b5c3688155078a007408a817d00c6180c00c402580ce003c00d90830026001c057801d0e1a05bc839401d802a00d200dc0670026001c35786fd00161b4436986d5002a000c05a84a3004a17fc0cb803c802b019c0098057000e22d4007800307760ed41dc83a500a6005400d801d0d5e02e422884a3001605dc2ba83d7008e18143b780f4803b420c10a82f101a9006e033800707720ed4009800f0da2063c026401580ce014c00383b9076a004c02b88b5001e060401483590016085435780b90dfa1b44012401389aa019c00180c7000e1bc437b8031000a003c2ea82990bc2187c82f846f0002115c02c86e30866165c2ef85150a36143c79d84fb10d613140fb896b047a004c6e8802f14ca14ac29687f300823a1a009c059000e1bc437b80311ba2019c0078299086617542f0861f08de000c063800108ae001c37b80590bbe145428d850f1e7613ec43581f71d92019c48287550fbe3b74768803f0165003e003800300260004036800f002a055c30e86f10dee13240cb80c501b6006c1df83c30bde065c80f819d00561a4425d84c3005a01d402a401b8036003c00980150c3a065c001806d09ae17fc01c80348037019c009800f002a132406d861d02ae11bc00386f70de20ee4037816100660264210898d097e148a00ac00f00260054002800300da001c025800b002e0eec0238b7716fa1aa438e8b78802f019c0058007116a03ac00180350d52060c48a84a3032e180c0558c9d03861bea007c067002600140008007001e005c8c488450cce181a00bc0050092003e033800f002a000c0368013005603ac003801702ae02a4034806b003641cc197801d013206a200dc61d03321bdc0ab85ef0275005e033800f002a000c0368001002600ac0039189108a006c0c7801720e6009c1c384a302a2198c303402780ce0ebc0a081a88037019c00388450002487a007c00500ce001c00788b500ae0e8436886fd0d66009c4228015002600ac0758003003601140ca805f00c20324197800d20e501860338007116a015c1d0884500d60ce419a80fb0a42072a02fc1130116043c0ad4045800e000c1c381251efa022c03580d4804f001c1dd83e502c2049200dc6a10786002c038400f802a000c0368013005603ac00381570c3a0664054801b001e01a40358005004e07041e182950c0200e40384027a126007619d80c907ca1a8200ac013000e017c0ab861d0de21bdc03084bb0d2200542f78198802b019c0098007003a017c000815700c212ec237861d008a1bdc378869100e619040be888f0cce04e48618145004e0052039c61d0bde065a030c0670026017c00e80070c821bdc30e83ad077e000c036806100e613240ce80db00f202640fb407982fa01d67ff812480e7019c0ab817d01d6001c054888f0cce0d1c09d81f7212a430a030c06702fa01b400d800f010605cc298405f803a000c036804a803b0074001806d007101263de8006803b05f4009801d0092017c01a806109ae18742ff819680c3019c0098035000601b401580eb000e22d402b86fd030600ec48a86d7022a031406c8197078a00140ed860304ae0564030405f80ce012400e8013000e1b4437e84d700be092c4478601000a01c6038807318d20334626407385c20d5a038cc19181e0b64609405f89ae055c00386d10a72134a024c01d02fa001c35986a9078a00d400683a6806b062c6378ca10e6e327200ec06702fa000c0368013000e0ed400e81f70092011c358812506b600d400d800f02510126033800300da00740fb8007076a05f4009815709ae1874378819f02c2049425d84d2808f019c0758007116a1bf40c189150da200940cf806e803b001c1d2817d0026026402b801d0d5200a4342401d80ce001c00983a502fa064404c823301d6009400e8182804b000c25183d6803b019c000800723120e940be81910466059402483b506ee1a4c358801d02860cf41ac835b004a328464a8c5b1046307a012c025008e2c6462f80bf18f9011e1cc87a9121e074442b8369162a0d3c631402598a2315c0478368803b001c1d2817d032208cc0b283b5002600ac1bb9147023e001400d80fb02a600d41788161067a00940238b1318223154082801c808f011c58c8c1702060072023c3990f521ebc0e88fe306d22fcc83b8b14804b320c62d8c1f021200761218e2e8027000c0638005008e001c01286f70de2004c00e800d00e2310c001806d0002374475687071d423b3c735805e80e3011c01280070dee1bc433c800300da00046e88ecf0082017e0188ed6808f00141218e90804b019c02b8001000e4624009801d000601b4029800d008e182490f80050d52017c08a80710bfa3d8419c8331066a009403088010bd101c6003921f028e144c03040658d8a0192030c04b0016040403c8c13183e1c9460c405f809200a403781bd07c204d2023c0670006004c00080072312014c0c186a90c161acc023806100ae22d4036800d0dc601c4002805b005e0214039807d00a217e401a807502ea017c09f85990c22030476f407d80ce001c45a90d480eb051c02885270a0a01942f483e70096076c06e83c4806b000c029803480e3019c00080072312014c0c180610d860014001806d0002)) (q (ReplayFast.packedGroup 4 0x55437f86a9138a00bc3078021047a1d8417485290cf2055c770401180ce004c007875b1f561d6433e875d0f12016c00180c7000e0024203800500a611bc0aa8a551fde00bc00080a30dc614ac2cc83ff11f604347d785511d7e38d40be800b024a3a540a582430022105c040401380ce003476c8067000e0024029840708de055437f86a9138a1a2c00985df00ce001c0048407001a014c2378155138a016c00180c7005e00040ab84d708b209c42f280a70eaa1f7c768804308fd004e0338005001a001c00480d3023a21d401b8edc801f016c00180c702560012005c06702fa25bc123804f1251002600582710006031c0048dd111861d6c7d5800d000e1b8c02e800f11f63ab2007c0670026003c0048dd1000e005437e86b11d1e06348da8e30802b019c00180130016031c0008053000e0eb41e183bf001209c400a86d50da2055400e84a3022a00146e888c31d4e1d7441b8077002e00640dd814f028e144c0338051033604940fb817701fa17e4032401980ce000c003803b00ba01ec0bb8e8e802f2eb45f4872717ad002e03380150026001c00c86b30dfa1b4400580170009002e0338007001e006c00980190d661bf436a86d30da2002c00483c1063a0ea40018053016a128c01281f70b82008c0bb80fd043900965ba8b770e46) (ReplayFast.packedGroup 2 0x670006001c3718009080e016c051800d003e014c000846f02ce00140aa81e307ea271437f8fef14aa1d6c76186a91f56183c30388fb045e05f4123800b01160492006c06700b6000c06380070012101c0098005001a00447898279001e1d743d3805308de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26898 : (runProg 6 (evenMask 217) (s26898,get4 s26898 0) p26898).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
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
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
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
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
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
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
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
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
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
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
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
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h38 h52 h80 h85 h104 h108 h116 h120 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u116 (R u108 (R u104 Z1861 104) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6297 u16 16) u21 21) u80 80) u85 85)
  have u89 := (R (R (R (R Z6298 u16 16) u21 21) u80 80) u85 85)
  have u59 := (R (R (R (R Z6299 u16 16) u21 21) u80 80) u85 85)
  have u123 := (R (R (R (R Z6300 u16 16) u21 21) u80 80) u85 85)
  have u64 := (R (R (R (R (R Z7422 u16 16) u21 21) u80 80) u85 85) u128 128)
  have good : Claims4 f s26898 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3721,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z920,Z4598,Z920,Z920⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5258 u100 100),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u116 Z2677 116),Z6998,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R Z166 u8 8),(R (R Z4035 u8 8) u120 120),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1113,(R Z4753 u8 8),Z1113,Z1113⟩,⟨(R u37 Z1969 37),Z5479,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2926 57),Z7337,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z469,Z4226,Z469,Z469⟩,⟨(R Z1250 u120 120),(R (R Z4899 u8 8) u120 120),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u108 Z2201 108),Z5735,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R Z3208 u128 128),Z7552,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z677,(R Z4432 u100 100),Z677,Z677⟩,⟨Z1505,Z5104,Z1505,Z1505⟩,⟨Z2414,(R (R Z6788 u16 16) u80 80),Z2414,Z2414⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3776,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u27 Z938 27),Z4644,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R Z1760 u100 100),(R Z5330 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u101 Z2734 101),(R (R Z7077 u16 16) u80 80),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4098,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1144 u85 85),(R Z4784 u8 8),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u104 Z2046 104),Z5507,(R u104 Z2046 104),(R u104 Z2046 104)⟩,⟨(R u57 Z2953 57),(R (R Z7409 u16 16) u80 80),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z506,Z4280,Z506,Z506⟩,⟨Z1352,Z4978,Z1352,Z1352⟩,⟨(R u108 Z2272 108),(R Z5767 u100 100),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u64 Z3271 64),(R (R Z7599 u21 21) u85 85),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨Z715,Z4468,Z715,Z715⟩,⟨Z1527,(R Z5138 u100 100),Z1527,Z1527⟩,⟨(R u108 (R u104 Z2472 104) 108),Z6827,(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3824,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z995,Z4682,Z995,Z995⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),(R Z5413 u120 120),(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,⟨Z2797,(R (R Z7200 u16 16) u80 80),Z2797,Z2797⟩⟩,⟨⟨Z326,Z4140,Z326,Z326⟩,⟨Z1194,(R Z4812 u8 8),Z1194,Z1194⟩,⟨(R u121 Z2106 121),Z5587,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R (R Z7435 u16 16) u80 80),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R u91 Z554 91),Z4326,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1396 27),Z5057,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2322 101),(R Z5812 u120 120),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3327,Z7738,Z3327,Z3327⟩⟩,⟨⟨Z765,Z4522,Z765,Z765⟩,⟨Z1545,Z5159,Z1545,Z1545⟩,⟨(R Z2563 u52 52),Z6911,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1029,Z4722,Z1029,Z1029⟩,⟨(R u101 Z1899 101),(R Z5450 u120 120),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2830,Z7263,Z2830,Z2830⟩⟩,⟨⟨Z391,(R Z4174 u120 120),Z391,Z391⟩,⟨Z1219,(R (R Z4865 u8 8) u100 100),Z1219,Z1219⟩,⟨(R u108 Z2147 108),Z5662,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨Z3155,(R (R Z7481 u16 16) u80 80),Z3155,Z3155⟩⟩,⟨⟨(R u108 Z611 108),(R Z4384 u100 100),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1429 91),Z5082,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2376,(R (R Z6718 u21 21) u85 85),Z2376,Z2376⟩,Z3382⟩,⟨⟨Z887,(R Z4554 u100 100),Z887,Z887⟩,⟨(R u91 Z1584 91),(R Z5183 u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2587,(R (R Z6944 u16 16) u80 80),Z2587,Z2587⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3743,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z925,Z4610,Z925,Z925⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5301,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R u116 (R Z2696 u100 100) 116) u120 120),Z7022,(R (R u116 (R Z2696 u100 100) 116) u120 120),(R (R u116 (R Z2696 u100 100) 116) u120 120)⟩⟩,⟨⟨Z178,Z4050,Z178,Z178⟩,⟨(R Z1119 u21 21),(R Z4759 u8 8),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u37 Z1973 37),Z5486,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2933 121),Z7364,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z478,Z4248,Z478,Z478⟩,⟨Z1307,(R Z4903 u8 8),Z1307,Z1307⟩,⟨(R u108 Z2250 108),Z5740,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z3251,(R (R Z7572 u21 21) u85 85),Z3251,Z3251⟩⟩,⟨⟨Z681,Z4442,Z681,Z681⟩,⟨Z1509,Z5108,Z1509,Z1509⟩,⟨Z2427,Z6800,Z2427,Z2427⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3786,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z964 91),(R Z4658 u120 120),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1773,Z5370,Z1773,Z1773⟩,⟨Z2758,(R (R Z7173 u16 16) u80 80),Z2758,Z2758⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4110,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1148,(R Z4797 u8 8),Z1148,Z1148⟩,⟨(R (R u104 (R Z2060 u100 100) 104) u120 120),Z5539,(R (R u104 (R Z2060 u100 100) 104) u120 120),(R (R u104 (R Z2060 u100 100) 104) u120 120)⟩,⟨(R u121 Z2973 121),(R (R (R (R Z7414 u16 16) u21 21) u80 80) u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z510,(R Z4298 u120 120),Z510,Z510⟩,⟨(R Z1356 u89 89),Z5009,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2276,(R Z5773 u100 100),Z2276,Z2276⟩,⟨(R u64 Z3275 64),(R (R Z7620 u21 21) u85 85),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R Z719 u80 80),Z4486,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1533,Z5142,Z1533,Z1533⟩,⟨(R u121 Z2516 121),Z6850,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3833,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1012 u52 52),Z4692,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u37 Z1885 37),Z5417,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2802 u120 120),(R (R Z7215 u21 21) u85 85),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z335,Z4146,Z335,Z335⟩,⟨(R Z1198 u85 85),(R Z4829 u8 8),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2122,(R Z5604 u120 120),Z2122,Z2122⟩,⟨(R u57 Z3111 57),(R (R Z7447 u16 16) u80 80),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z560,Z4342,Z560,Z560⟩,⟨(R u27 Z1400 27),Z5065,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2341,(R Z5847 u120 120),Z2341,Z2341⟩,⟨Z3337,Z7757,Z3337,Z3337⟩⟩,⟨⟨(R Z772 u80 80),Z4530,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1549,Z5163,Z1549,Z1549⟩,⟨(R u116 Z2571 116),Z6922,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3881,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u116 Z1033 116),Z4730,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 Z1904 101),(R Z5460 u120 120),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2852,(R (R (R (R Z7294 u16 16) u21 21) u80 80) u85 85),Z2852,Z2852⟩⟩,⟨⟨(R Z400 u80 80),Z4179,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1227 u8 8),(R (R Z4872 u8 8) u120 120),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u108 Z2156 108),(R Z5702 u120 120),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u64 Z3174 64),(R (R Z7492 u21 21) u85 85),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z634,Z4402,Z634,Z634⟩,⟨(R Z1470 u25 25),Z5087,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2380,(R (R Z6764 u16 16) u80 80),Z2380,Z2380⟩,Z3388⟩,⟨⟨Z898,(R Z4568 u100 100),Z898,Z898⟩,⟨(R u91 Z1591 91),(R Z5189 u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2616 u52 52) u59 59),(R (R Z6959 u21 21) u85 85),(R (R Z2616 u52 52) u59 59),(R (R Z2616 u52 52) u59 59)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3749,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z929,Z4618,Z929,Z929⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5314,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2700,(R (R Z7038 u16 16) u80 80),Z2700,Z2700⟩⟩,⟨⟨(R Z191 u100 100),Z4070,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1135,(R Z4765 u8 8),Z1135,Z1135⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5492,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R (R (R Z7398 u16 16) u21 21) u80 80) u85 85),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z488,Z4262,Z488,Z488⟩,⟨(R Z1330 u25 25),Z4937,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u108 Z2256 108),(R Z5749 u120 120),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R (R Z3260 u123 123) u128 128),(R (R Z7582 u21 21) u85 85),(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨Z691,Z4450,Z691,Z691⟩,⟨Z1513,Z5114,Z1513,Z1513⟩,⟨Z2432,(R (R Z6808 u21 21) u85 85),Z2432,Z2432⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3811,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z973 91),Z4667,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1791,(R Z5381 u100 100),Z1791,Z1791⟩,⟨Z2771,(R (R (R (R Z7189 u16 16) u21 21) u80 80) u85 85),Z2771,Z2771⟩⟩,⟨⟨Z295,Z4118,Z295,Z295⟩,⟨(R Z1170 u21 21),(R (R Z4803 u8 8) u100 100),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2064,(R Z5550 u100 100),Z2064,Z2064⟩,⟨(R u121 Z2978 121),(R (R (R (R Z7421 u16 16) u21 21) u80 80) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4306,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1380 91),(R Z5038 u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2304 101),(R (R Z5784 u100 100) u120 120),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u64 Z3279 64),Z7643,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨Z724,Z4506,Z724,Z724⟩,⟨Z1537,Z5146,Z1537,Z1537⟩,⟨(R u121 Z2529 121),Z6884,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3840,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1018,Z4706,Z1018,Z1018⟩,⟨(R u101 Z1891 101),Z5431,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2810,(R (R Z7221 u21 21) u85 85),Z2810,Z2810⟩⟩,⟨⟨Z349,Z4154,Z349,Z349⟩,⟨Z1203,(R Z4852 u8 8),Z1203,Z1203⟩,⟨Z2136,(R Z5616 u100 100),Z2136,Z2136⟩,⟨(R u121 Z3132 121),(R (R Z7455 u16 16) u80 80),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z589 u44 44),Z4358,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1421 91),Z5072,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2350 u38 38),Z5851,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3353,Z7794,Z3353,Z3353⟩⟩,⟨⟨Z776,(R Z4538 u120 120),Z776,Z776⟩,⟨(R u27 Z1558 27),Z5171,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2578 116),(R (R (R (R Z6933 u16 16) u21 21) u80 80) u85 85),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3998 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1095,(R Z4740 u8 8),Z1095,Z1095⟩,⟨(R u104 (R u101 Z1935 101) 104),(R (R Z5469 u100 100) u120 120),(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R Z2856 u120 120),(R (R Z7302 u16 16) u80 80),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4186,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1232,(R Z4882 u8 8),Z1232,Z1232⟩,⟨Z2162,(R Z5711 u100 100),Z2162,Z2162⟩,⟨Z3193,(R (R Z7499 u21 21) u85 85),Z3193,Z3193⟩⟩,⟨⟨Z647,Z4412,Z647,Z647⟩,⟨(R (R Z1495 u85 85) u89 89),(R Z5092 u100 100),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2388,Z6776,Z2388,Z2388⟩,Z3417⟩,⟨⟨Z906,(R Z4578 u100 100),Z906,Z906⟩,⟨(R u91 Z1598 91),(R Z5198 u100 100),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2623 116),(R (R Z6965 u21 21) u85 85),(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z933,(R Z4634 u120 120),Z933,Z933⟩,⟨(R Z1734 u38 38),(R Z5323 u120 120),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u37 Z2712 37),(R (R Z7071 u16 16) u80 80),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4084 u100 100),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1139,(R Z4776 u8 8),Z1139,Z1139⟩,⟨(R u101 Z1997 101),(R Z5503 u120 120),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2949 57),(R (R Z7402 u16 16) u80 80),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z501,Z4272,Z501,Z501⟩,⟨Z1346,Z4957,Z1346,Z1346⟩,⟨(R u108 Z2265 108),(R Z5754 u100 100),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u64 Z3267 64),(R (R Z7591 u21 21) u85 85),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z705,Z4460,Z705,Z705⟩,⟨Z1518,(R Z5134 u120 120),Z1518,Z1518⟩,⟨(R u64 Z2438 64),(R (R Z6816 u21 21) u85 85),(R u64 Z2438 64),(R u64 Z2438 64)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3817,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z982 91),Z4672,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1814 u100 100),Z5400,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2778 u38 38),(R (R Z7193 u16 16) u80 80),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z300,Z4128,Z300,Z300⟩,⟨Z1182,(R Z4807 u8 8),Z1182,Z1182⟩,⟨(R u121 Z2093 121),Z5570,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2982 121),(R (R Z7429 u16 16) u80 80),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4318,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1390 91),(R Z5052 u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2313 101),(R Z5788 u100 100),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u64 Z3283 64),Z7688,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4514 u100 100),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1541,(R (R Z5153 u100 100) u120 120),Z1541,Z1541⟩,⟨Z2548,Z6903,Z2548,Z2548⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3860,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u116 Z1025 116),(R Z4714 u120 120),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1895 101),Z5441,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2816,Z7232,Z2816,Z2816⟩⟩,⟨⟨(R u104 Z383 104),Z4164,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1210,(R Z4858 u8 8),Z1210,Z1210⟩,⟨Z2142,(R Z5653 u100 100),Z2142,Z2142⟩,⟨(R u121 Z3142 121),(R (R Z7474 u16 16) u80 80),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u108 Z600 108),Z4366,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1425 91),(R Z5078 u100 100),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2355 u38 38),(R Z5870 u120 120),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3375⟩,⟨⟨(R u65 Z872 65),Z4546,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u27 Z1566 27),Z5175,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2582 116),(R (R Z6937 u16 16) u80 80),(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3637⟩⟩,⟨⟨⟨Z161,(R Z4016 u8 8),Z161,Z161⟩,⟨Z1109,(R Z4749 u8 8),Z1109,Z1109⟩,⟨(R u101 Z1939 101),Z5473,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u64 Z2868 64),(R (R Z7321 u21 21) u85 85),(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R Z455 u89 89),Z4202,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨Z1239,(R Z4891 u8 8),Z1239,Z1239⟩,⟨(R (R Z2193 u44 44) u59 59),(R Z5715 u100 100),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨Z3203,Z7522,Z3203,Z3203⟩⟩,⟨⟨Z669,Z4424,Z669,Z669⟩,⟨Z1501,Z5099,Z1501,Z1501⟩,⟨Z2403,(R (R Z6782 u16 16) u80 80),Z2403,Z2403⟩,Z3437⟩,⟨⟨Z913,(R Z4588 u100 100),Z913,Z913⟩,⟨Z1634,Z5215,Z1634,Z1634⟩,⟨(R u116 Z2630 116),Z6972,(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3722,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z921,Z4602,Z921,Z921⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z5273 u100 100) u120 120),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u116 Z2682 116),Z7003,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R Z167 u8 8),(R (R Z4036 u8 8) u120 120),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1114,(R Z4754 u8 8),Z1114,Z1114⟩,⟨(R u37 Z1970 37),Z5480,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z7353,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z471,(R Z4238 u120 120),Z471,Z471⟩,⟨(R Z1251 u120 120),(R (R Z4900 u8 8) u120 120),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u108 Z2203 108),Z5736,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R Z3210 u128 128),Z7564,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z678,Z4434,Z678,Z678⟩,⟨Z1506,(R Z5105 u100 100),Z1506,Z1506⟩,⟨Z2416,(R (R Z6790 u16 16) u80 80),Z2416,Z2416⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3780,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u27 Z941 27),Z4646,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1761 u100 100),(R Z5353 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u101 Z2738 101),(R (R Z7080 u16 16) u80 80),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z247,Z4102,Z247,Z247⟩,⟨(R Z1145 u85 85),(R Z4788 u8 8),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u104 Z2052 104),Z5508,(R u104 Z2052 104),(R u104 Z2052 104)⟩,⟨(R u57 Z2954 57),(R (R (R (R Z7411 u16 16) u21 21) u80 80) u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z507,Z4282,Z507,Z507⟩,⟨Z1353,Z4980,Z1353,Z1353⟩,⟨(R u108 (R Z2273 u100 100) 108),(R (R Z5770 u100 100) u120 120),(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,⟨(R u64 Z3272 64),(R (R Z7602 u21 21) u85 85),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z716,Z4470,Z716,Z716⟩,⟨Z1528,Z5139,Z1528,Z1528⟩,⟨Z2488,Z6842,Z2488,Z2488⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3825,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1001,Z4684,Z1001,Z1001⟩,⟨(R (R (R Z1844 u40 40) u44 44) u52 52),(R Z5414 u120 120),(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R (R Z1844 u40 40) u44 44) u52 52)⟩,⟨Z2799,(R (R Z7202 u21 21) u85 85),Z2799,Z2799⟩⟩,⟨⟨Z331,Z4142,Z331,Z331⟩,⟨(R Z1195 u85 85),(R (R Z4822 u8 8) u120 120),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u121 Z2109 121),Z5596,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u108 Z3094 108),(R (R Z7438 u16 16) u80 80),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u91 Z555 91),Z4328,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1397 27),Z5059,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2325,(R Z5819 u120 120),Z2325,Z2325⟩,⟨Z3331,Z7739,Z3331,Z3331⟩⟩,⟨⟨Z768,Z4524,Z768,Z768⟩,⟨Z1546,Z5160,Z1546,Z1546⟩,⟨(R Z2565 u52 52),Z6915,(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u116 Z1030 116),Z4724,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1901 101),Z5451,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2843,Z7280,Z2843,Z2843⟩⟩,⟨⟨(R u104 Z392 104),(R Z4176 u120 120),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1222 u8 8),(R (R Z4866 u8 8) u100 100),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2150,(R (R Z5668 u100 100) u120 120),Z2150,Z2150⟩,⟨Z3158,(R (R Z7486 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨(R Z612 u80 80),Z4386,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u91 Z1430 91),(R Z5084 u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2377,Z6725,Z2377,Z2377⟩,Z3384⟩,⟨⟨Z894,(R Z4556 u100 100),Z894,Z894⟩,⟨(R u91 Z1585 91),Z5185,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2592,(R (R Z6946 u21 21) u85 85),Z2592,Z2592⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3745,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z926,Z4612,Z926,Z926⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5308 u120 120),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 (R Z2697 u100 100) 116),Z7024,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩⟩,⟨⟨Z184,Z4058,Z184,Z184⟩,⟨Z1132,(R Z4761 u8 8),Z1132,Z1132⟩,⟨(R u37 Z1974 37),Z5487,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2939 121),Z7365,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z480,Z4250,Z480,Z480⟩,⟨Z1324,Z4906,Z1324,Z1324⟩,⟨(R u108 Z2252 108),Z5742,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3257,(R (R Z7573 u21 21) u85 85),Z3257,Z3257⟩⟩,⟨⟨Z688,Z4444,Z688,Z688⟩,⟨Z1510,(R Z5111 u120 120),Z1510,Z1510⟩,⟨Z2429,Z6801,Z2429,Z2429⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3789,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z967 91),(R Z4660 u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1787,Z5371,Z1787,Z1787⟩,⟨Z2764,Z7178,Z2764,Z2764⟩⟩,⟨⟨(R Z272 u38 38),Z4112,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1154,(R Z4798 u8 8),Z1154,Z1154⟩,⟨(R (R u104 Z2061 104) u120 120),Z5540,(R (R u104 Z2061 104) u120 120),(R (R u104 Z2061 104) u120 120)⟩,⟨(R u121 Z2974 121),(R (R (R (R Z7417 u16 16) u21 21) u80 80) u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z511,(R Z4300 u120 120),Z511,Z511⟩,⟨(R Z1357 u89 89),Z5010,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u37 Z2278 37),(R Z5778 u100 100),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u64 Z3276 64),(R (R Z7621 u21 21) u85 85),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4498 u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1534,Z5143,Z1534,Z1534⟩,⟨(R u121 Z2519 121),Z6854,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3835,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1013 u52 52),(R Z4694 u120 120),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5420,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2803 u120 120),(R (R Z7216 u21 21) u85 85),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z343,Z4147,Z343,Z343⟩,⟨(R Z1200 u85 85),(R Z4836 u8 8),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2124,Z5605,Z2124,Z2124⟩,⟨(R u57 Z3112 57),(R (R Z7448 u16 16) u80 80),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z565,Z4348,Z565,Z565⟩,⟨(R u27 Z1402 27),Z5066,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2342,(R Z5848 u120 120),Z2342,Z2342⟩,⟨Z3341,Z7766,Z3341,Z3341⟩⟩,⟨⟨(R Z773 u80 80),Z4532,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1550,Z5165,Z1550,Z1550⟩,⟨Z2573,Z6923,Z2573,Z2573⟩,Z3604⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3978 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u116 Z1034 116),Z4732,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u104 (R u101 Z1932 101) 104),Z5461,(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,⟨(R Z2853 u120 120),(R (R Z7296 u16 16) u80 80),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z406,Z4180,Z406,Z406⟩,⟨Z1228,(R Z4874 u8 8),Z1228,Z1228⟩,⟨(R u108 Z2157 108),(R Z5703 u120 120),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z3178,(R (R Z7495 u21 21) u85 85),Z3178,Z3178⟩⟩,⟨⟨Z640,(R Z4406 u120 120),Z640,Z640⟩,⟨Z1476,Z5089,Z1476,Z1476⟩,⟨Z2381,Z6767,Z2381,Z2381⟩,Z3390⟩,⟨⟨Z901,(R Z4572 u100 100),Z901,Z901⟩,⟨(R u91 Z1592 91),Z5190,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2618 u52 52) u59 59),(R (R Z6960 u21 21) u85 85),(R (R Z2618 u52 52) u59 59),(R (R Z2618 u52 52) u59 59)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3750,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z930,Z4620,Z930,Z930⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5316,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 Z2703 37),Z7043,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z192 u100 100),Z4078,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1136,(R Z4766 u8 8),Z1136,Z1136⟩,⟨(R u104 (R u101 Z1988 101) 104),Z5493,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨Z2946,(R (R Z7399 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z496,Z4264,Z496,Z496⟩,⟨(R Z1331 u25 25),Z4953,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R u108 Z2259 108),Z5750,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R (R Z3262 u123 123) u128 128),(R (R Z7583 u21 21) u85 85),(R (R Z3262 u123 123) u128 128),(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨Z702,(R Z4454 u120 120),Z702,Z702⟩,⟨Z1514,Z5115,Z1514,Z1514⟩,⟨Z2433,(R (R Z6812 u21 21) u85 85),Z2433,Z2433⟩,Z3514⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3813,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z977 91),Z4668,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1811,Z5383,Z1811,Z1811⟩,⟨(R Z2774 u38 38),(R (R Z7190 u16 16) u80 80),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z296,Z4120,Z296,Z296⟩,⟨Z1173,(R Z4804 u8 8),Z1173,Z1173⟩,⟨(R u57 Z2067 57),Z5552,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2979 121),(R (R Z7424 u16 16) u80 80),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4308,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1381 91),Z5039,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2307 101),(R (R Z5785 u100 100) u120 120),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u64 Z3280 64),Z7654,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z735,Z4508,Z735,Z735⟩,⟨Z1538,Z5147,Z1538,Z1538⟩,⟨Z2537,(R (R Z6886 u16 16) u80 80),Z2537,Z2537⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 Z1019 116),Z4708,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1892 101),Z5432,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2811,(R (R Z7222 u21 21) u85 85),Z2811,Z2811⟩⟩,⟨⟨Z350,Z4156,Z350,Z350⟩,⟨Z1205,(R (R Z4855 u8 8) u120 120),Z1205,Z1205⟩,⟨(R Z2138 u44 44),(R Z5647 u120 120),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z3136 121),(R (R Z7456 u16 16) u80 80),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4360,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1422 91),Z5073,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2351 u38 38),Z5852,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3359,Z7834,Z3359,Z3359⟩⟩,⟨⟨(R (R Z852 u21 21) u25 25),(R Z4540 u120 120),(R (R Z852 u21 21) u25 25),(R (R Z852 u21 21) u25 25)⟩,⟨(R u27 Z1560 27),Z5172,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2579 116),(R (R Z6934 u16 16) u80 80),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3632⟩⟩,⟨⟨⟨Z139,(R Z4002 u8 8),Z139,Z139⟩,⟨Z1106,(R Z4742 u8 8),Z1106,Z1106⟩,⟨(R u101 Z1936 101),(R Z5470 u100 100),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2857 u120 120),(R (R Z7304 u16 16) u80 80),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u65 Z437 65),Z4188,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1233,(R Z4883 u8 8),Z1233,Z1233⟩,⟨Z2168,(R Z5712 u100 100),Z2168,Z2168⟩,⟨Z3194,Z7512,Z3194,Z3194⟩⟩,⟨⟨Z665,Z4414,Z665,Z665⟩,⟨(R (R Z1498 u85 85) u89 89),Z5093,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2389,(R (R Z6779 u16 16) u80 80),Z2389,Z2389⟩,Z3432⟩,⟨⟨Z909,(R Z4580 u100 100),Z909,Z909⟩,⟨Z1606,Z5210,Z1606,Z1606⟩,⟨(R u116 Z2624 116),(R (R Z6966 u21 21) u85 85),(R u116 Z2624 116),(R u116 Z2624 116)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3757,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z934,(R Z4636 u120 120),Z934,Z934⟩,⟨(R Z1735 u38 38),Z5324,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u37 Z2714 37),(R (R Z7072 u16 16) u80 80),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4086,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1140,(R Z4777 u8 8),Z1140,Z1140⟩,⟨(R u101 Z1998 101),(R Z5504 u120 120),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2950 57),(R (R Z7405 u16 16) u80 80),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z503,(R Z4274 u100 100),Z503,Z503⟩,⟨Z1347,(R Z4962 u120 120),Z1347,Z1347⟩,⟨(R u108 Z2268 108),(R (R Z5757 u100 100) u120 120),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u64 Z3268 64),(R (R Z7592 u21 21) u85 85),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z706,Z4462,Z706,Z706⟩,⟨Z1520,Z5135,Z1520,Z1520⟩,⟨(R u108 Z2462 108),Z6819,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3818,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z985,Z4674,Z985,Z985⟩,⟨(R Z1815 u100 100),Z5401,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2779 u38 38),(R (R Z7196 u16 16) u80 80),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z322 u8 8),Z4130,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1183,(R (R Z4809 u8 8) u120 120),Z1183,Z1183⟩,⟨(R u121 Z2096 121),(R Z5582 u120 120),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2998,(R (R Z7431 u16 16) u80 80),Z2998,Z2998⟩⟩,⟨⟨(R u91 Z546 91),Z4320,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R Z5053 u120 120),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u101 Z2316 101),Z5796,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u64 Z3284 64),Z7691,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨Z761,(R Z4516 u100 100),Z761,Z761⟩,⟨Z1542,(R Z5155 u100 100),Z1542,Z1542⟩,⟨Z2558,(R (R Z6904 u21 21) u85 85),Z2558,Z2558⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1026,(R Z4716 u120 120),Z1026,Z1026⟩,⟨(R u101 Z1896 101),Z5442,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2824,Z7252,Z2824,Z2824⟩⟩,⟨⟨Z385,Z4166,Z385,Z385⟩,⟨Z1212,(R (R Z4861 u8 8) u100 100),Z1212,Z1212⟩,⟨(R Z2143 u44 44),(R Z5659 u120 120),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u121 Z3143 121),(R (R Z7476 u16 16) u80 80),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z605,Z4370,Z605,Z605⟩,⟨(R u91 Z1426 91),Z5079,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2367,(R Z5871 u120 120),Z2367,Z2367⟩,Z3376⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z4548,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u27 Z1570 27),Z5176,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2583 116),(R (R Z6940 u16 16) u80 80),(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3639⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4022 u8 8),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1110,(R Z4750 u8 8),Z1110,Z1110⟩,⟨(R u101 Z1940 101),Z5474,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u64 Z2874 64),(R (R Z7322 u21 21) u85 85),(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨Z459,Z4210,Z459,Z459⟩,⟨Z1241,(R Z4892 u8 8),Z1241,Z1241⟩,⟨(R (R Z2194 u44 44) u59 59),(R Z5716 u100 100),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨Z3204,Z7525,Z3204,Z3204⟩⟩,⟨⟨Z670,Z4426,Z670,Z670⟩,⟨Z1502,Z5100,Z1502,Z1502⟩,⟨Z2404,(R (R Z6783 u16 16) u80 80),Z2404,Z2404⟩,Z3439⟩,⟨⟨Z914,Z4590,Z914,Z914⟩,⟨Z1643,(R Z5218 u120 120),Z1643,Z1643⟩,⟨Z2639,Z6976,Z2639,Z2639⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3724,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z922,(R Z4606 u120 120),Z922,Z922⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5276 u100 100),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u116 Z2688 116),Z7004,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z172,(R Z4040 u8 8),Z172,Z172⟩,⟨Z1115,(R Z4757 u8 8),Z1115,Z1115⟩,⟨(R u37 Z1971 37),Z5481,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2931 121),Z7356,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z472,Z4242,Z472,Z472⟩,⟨(R Z1252 u120 120),(R Z4901 u8 8),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u108 Z2205 108),Z5737,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3211,(R (R Z7567 u21 21) u85 85),Z3211,Z3211⟩⟩,⟨⟨Z679,Z4436,Z679,Z679⟩,⟨Z1507,Z5106,Z1507,Z1507⟩,⟨Z2418,(R (R Z6791 u16 16) u80 80),Z2418,Z2418⟩,Z3479⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3783,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u27 Z945 27),Z4648,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1762 u100 100),(R Z5363 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u101 Z2740 101),(R (R Z7102 u21 21) u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4106 u120 120),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1146 u85 85),(R (R Z4789 u8 8) u100 100),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R u104 (R Z2058 u100 100) 104) u120 120),(R Z5532 u100 100),(R (R u104 (R Z2058 u100 100) 104) u120 120),(R (R u104 (R Z2058 u100 100) 104) u120 120)⟩,⟨(R u57 Z2955 57),(R (R (R (R Z7412 u16 16) u21 21) u80 80) u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z508,Z4286,Z508,Z508⟩,⟨(R Z1354 u89 89),Z5003,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u108 (R Z2274 u100 100) 108),(R Z5771 u100 100),(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,⟨(R u64 Z3273 64),(R (R Z7603 u21 21) u85 85),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨Z717,Z4472,Z717,Z717⟩,⟨Z1530,Z5140,Z1530,Z1530⟩,⟨(R u57 Z2490 57),Z6843,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3826,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1006,Z4688,Z1006,Z1006⟩,⟨(R u37 Z1879 37),Z5415,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2800 u120 120),Z7205,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z332,Z4144,Z332,Z332⟩,⟨(R Z1196 u85 85),(R Z4824 u8 8),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2112,(R Z5598 u100 100),Z2112,Z2112⟩,⟨(R u116 (R u108 Z3098 108) 116),(R (R Z7441 u16 16) u80 80),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4332 u100 100),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1398 27),Z5060,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2329,(R Z5834 u120 120),Z2329,Z2329⟩,⟨Z3333,Z7754,Z3333,Z3333⟩⟩,⟨⟨Z770,Z4526,Z770,Z770⟩,⟨Z1547,(R Z5161 u120 120),Z1547,Z1547⟩,⟨(R u116 Z2568 116),(R (R Z6917 u16 16) u80 80),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u116 Z1031 116),Z4726,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 Z1902 101),Z5452,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2847,Z7285,Z2847,Z2847⟩⟩,⟨⟨(R u104 Z395 104),Z4177,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R Z1224 u8 8),(R (R Z4867 u8 8) u100 100),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u108 Z2154 108),(R Z5671 u100 100),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u64 Z3172 64),(R (R Z7489 u21 21) u85 85),(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨Z618,Z4388,Z618,Z618⟩,⟨Z1446,Z5085,Z1446,Z1446⟩,⟨Z2378,(R (R Z6749 u16 16) u80 80),Z2378,Z2378⟩,Z3385⟩,⟨⟨Z895,(R Z4560 u100 100),Z895,Z895⟩,⟨(R u91 Z1586 91),(R Z5187 u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2594,Z6948,Z2594,Z2594⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3746,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z927,Z4614,Z927,Z927⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5309 u120 120),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u120 120),Z7025,(R (R u116 (R Z2698 u100 100) 116) u120 120),(R (R u116 (R Z2698 u100 100) 116) u120 120)⟩⟩,⟨⟨(R Z189 u100 100),Z4062,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1133,(R Z4762 u8 8),Z1133,Z1133⟩,⟨(R u104 (R u101 Z1985 101) 104),(R Z5490 u120 120),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u121 Z2940 121),Z7367,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z485,Z4256,Z485,Z485⟩,⟨(R Z1328 u25 25),Z4910,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u108 Z2253 108),(R Z5747 u120 120),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R (R Z3258 u123 123) u128 128),(R (R Z7575 u21 21) u85 85),(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨Z689,Z4446,Z689,Z689⟩,⟨Z1511,Z5112,Z1511,Z1511⟩,⟨Z2430,Z6803,Z2430,Z2430⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3792,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z970 91),Z4664,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1788,Z5372,Z1788,Z1788⟩,⟨Z2766,Z7186,Z2766,Z2766⟩⟩,⟨⟨Z287,Z4114,Z287,Z287⟩,⟨Z1158,(R Z4801 u8 8),Z1158,Z1158⟩,⟨(R (R u104 (R Z2062 u100 100) 104) u120 120),(R Z5544 u100 100),(R (R u104 (R Z2062 u100 100) 104) u120 120),(R (R u104 (R Z2062 u100 100) 104) u120 120)⟩,⟨(R u121 Z2976 121),(R (R (R (R Z7418 u16 16) u21 21) u80 80) u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z512,Z4302,Z512,Z512⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5011,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u37 Z2285 37),(R Z5782 u100 100),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u64 Z3277 64),(R (R Z7624 u21 21) u85 85),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨Z722,(R Z4500 u120 120),Z722,Z722⟩,⟨Z1535,(R Z5144 u120 120),Z1535,Z1535⟩,⟨(R u121 Z2523 121),Z6869,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3837,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1014 u52 52),(R Z4696 u120 120),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u101 Z1889 101),(R Z5427 u120 120),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2805 u120 120),(R (R Z7217 u21 21) u85 85),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z347,Z4148,Z347,Z347⟩,⟨Z1201,(R Z4837 u8 8),Z1201,Z1201⟩,⟨Z2134,Z5606,Z2134,Z2134⟩,⟨(R u57 Z3117 57),(R (R Z7450 u16 16) u80 80),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z579,(R Z4354 u120 120),Z579,Z579⟩,⟨(R u27 Z1403 27),(R Z5069 u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2345,(R Z5849 u120 120),Z2345,Z2345⟩,⟨Z3351,Z7782,Z3351,Z3351⟩⟩,⟨⟨(R Z774 u80 80),Z4534,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1553,(R Z5168 u120 120),Z1553,Z1553⟩,⟨Z2574,Z6926,Z2574,Z2574⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3982 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u116 Z1035 116),(R Z4735 u8 8),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u104 (R u101 Z1933 101) 104),Z5462,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R Z2854 u120 120),(R (R Z7297 u16 16) u80 80),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u1 Z411 1),Z4182,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1229,(R Z4875 u8 8),Z1229,Z1229⟩,⟨(R u108 Z2158 108),(R Z5704 u120 120),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z3183,(R (R Z7496 u21 21) u85 85),Z3183,Z3183⟩⟩,⟨⟨Z642,(R Z4408 u120 120),Z642,Z642⟩,⟨Z1483,Z5090,Z1483,Z1483⟩,⟨Z2382,Z6773,Z2382,Z2382⟩,Z3401⟩,⟨⟨Z904,(R (R Z4574 u100 100) u120 120),Z904,Z904⟩,⟨(R u91 Z1596 91),Z5191,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2619 u52 52) u59 59),(R (R Z6961 u21 21) u85 85),(R (R Z2619 u52 52) u59 59),(R (R Z2619 u52 52) u59 59)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3752,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z931,Z4622,Z931,Z931⟩,⟨Z1712,(R Z5317 u100 100),Z1712,Z1712⟩,⟨(R u37 Z2706 37),Z7051,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R Z193 u100 100),Z4080,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1137,(R Z4767 u8 8),Z1137,Z1137⟩,⟨(R u101 Z1995 101),Z5498,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2947 57),(R (R Z7400 u16 16) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z497,Z4266,Z497,Z497⟩,⟨Z1344,Z4954,Z1344,Z1344⟩,⟨(R u108 Z2261 108),Z5751,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u64 Z3265 64),(R (R Z7585 u21 21) u85 85),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z703,(R Z4456 u120 120),Z703,Z703⟩,⟨Z1515,Z5116,Z1515,Z1515⟩,⟨Z2434,(R (R Z6813 u21 21) u85 85),Z2434,Z2434⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3814,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z979 91),Z4670,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1812 u100 100),Z5388,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2776 u38 38),(R (R Z7191 u16 16) u80 80),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z297,Z4122,Z297,Z297⟩,⟨Z1180,(R Z4805 u8 8),Z1180,Z1180⟩,⟨(R u57 Z2074 57),Z5557,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2980 121),(R (R Z7425 u16 16) u80 80),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4310,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1387 91),Z5040,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2310 101),(R Z5786 u100 100),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u64 Z3281 64),Z7675,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨Z739,Z4510,Z739,Z739⟩,⟨Z1539,(R Z5148 u100 100),Z1539,Z1539⟩,⟨Z2541,Z6895,Z2541,Z2541⟩,Z3575⟩⟩,⟨⟨⟨Z87,Z3858,Z87,Z87⟩,⟨Z1021,(R Z4710 u120 120),Z1021,Z1021⟩,⟨(R u101 Z1893 101),Z5434,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2813,(R (R Z7224 u21 21) u85 85),Z2813,Z2813⟩⟩,⟨⟨Z352,Z4158,Z352,Z352⟩,⟨Z1206,(R Z4856 u8 8),Z1206,Z1206⟩,⟨(R Z2140 u44 44),(R Z5649 u120 120),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z3137 121),(R (R Z7458 u16 16) u80 80),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4362,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u91 Z1423 91),Z5074,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2353 u38 38),(R Z5857 u120 120),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3372,Z7840,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z859 65),Z4542,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1564 27),Z5173,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2580 116),(R (R Z6935 u16 16) u80 80),(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3633⟩⟩,⟨⟨⟨Z141,(R (R Z4010 u8 8) u100 100),Z141,Z141⟩,⟨Z1107,(R (R Z4747 u8 8) u120 120),Z1107,Z1107⟩,⟨(R u101 Z1937 101),(R Z5471 u100 100),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u64 Z2861 64),Z7309,(R u64 Z2861 64),(R u64 Z2861 64)⟩⟩,⟨⟨(R u65 Z441 65),Z4190,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1235,(R Z4887 u8 8),Z1235,Z1235⟩,⟨Z2170,(R (R Z5713 u100 100) u120 120),Z2170,Z2170⟩,⟨Z3201,Z7513,Z3201,Z3201⟩⟩,⟨⟨Z666,Z4416,Z666,Z666⟩,⟨(R (R Z1499 u85 85) u89 89),Z5095,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2392,(R (R (R (R Z6780 u16 16) u21 21) u80 80) u85 85),Z2392,Z2392⟩,Z3433⟩,⟨⟨Z910,(R Z4584 u100 100),Z910,Z910⟩,⟨(R u64 Z1621 64),Z5213,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u116 Z2626 116),(R (R Z6968 u21 21) u85 85),(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z935,Z4638,Z935,Z935⟩,⟨(R Z1737 u38 38),Z5325,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u101 Z2729 101),(R (R Z7073 u16 16) u80 80),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4090,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1141,(R Z4782 u8 8),Z1141,Z1141⟩,⟨(R u101 Z1999 101),(R Z5505 u120 120),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2951 57),(R (R Z7406 u16 16) u80 80),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z504,(R Z4276 u100 100),Z504,Z504⟩,⟨Z1350,Z4976,Z1350,Z1350⟩,⟨(R u108 (R Z2270 u100 100) 108),(R Z5759 u100 100),(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,⟨(R u64 Z3269 64),(R (R Z7594 u21 21) u85 85),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨Z707,Z4464,Z707,Z707⟩,⟨Z1524,Z5136,Z1524,Z1524⟩,⟨(R u104 Z2463 104),Z6820,(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3820,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z989,(R Z4678 u120 120),Z989,Z989⟩,⟨Z1817,Z5402,Z1817,Z1817⟩,⟨Z2784,(R (R Z7197 u16 16) u80 80),Z2784,Z2784⟩⟩,⟨⟨(R Z323 u8 8),Z4132,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1184,(R Z4810 u8 8),Z1184,Z1184⟩,⟨(R u121 Z2100 121),(R Z5583 u120 120),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z3052,(R (R Z7432 u16 16) u80 80),Z3052,Z3052⟩⟩,⟨⟨(R u91 Z548 91),Z4322,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1394,Z5054,Z1394,Z1394⟩,⟨(R u101 Z2317 101),(R Z5798 u120 120),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3317,Z7735,Z3317,Z3317⟩⟩,⟨⟨Z763,Z4518,Z763,Z763⟩,⟨Z1543,(R Z5156 u100 100),Z1543,Z1543⟩,⟨Z2560,Z6905,Z2560,Z2560⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3862,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1027,(R Z4718 u120 120),Z1027,Z1027⟩,⟨(R u101 Z1897 101),Z5443,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2827,Z7255,Z2827,Z2827⟩⟩,⟨⟨(R u104 Z386 104),Z4168,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1214,(R (R Z4862 u8 8) u100 100),Z1214,Z1214⟩,⟨(R u108 Z2144 108),Z5660,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z3144 121),(R (R Z7477 u16 16) u80 80),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u108 Z606 108),Z4378,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1427 91),Z5080,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2371,Z5872,Z2371,Z2371⟩,Z3378⟩,⟨⟨Z883,Z4550,Z883,Z883⟩,⟨(R u27 Z1572 27),Z5177,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2584,(R (R Z6941 u16 16) u80 80),Z2584,Z2584⟩,Z3641⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4028 u8 8),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1111,(R Z4751 u8 8),Z1111,Z1111⟩,⟨(R u101 Z1941 101),Z5475,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R (R Z2882 u40 40) u52 52),(R (R Z7323 u21 21) u85 85),(R (R Z2882 u40 40) u52 52),(R (R Z2882 u40 40) u52 52)⟩⟩,⟨⟨Z460,Z4218,Z460,Z460⟩,⟨Z1244,(R Z4896 u8 8),Z1244,Z1244⟩,⟨(R u108 Z2197 108),(R Z5721 u120 120),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R Z3205 u128 128),Z7533,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z671,Z4428,Z671,Z671⟩,⟨Z1503,Z5101,Z1503,Z1503⟩,⟨Z2406,(R (R Z6784 u16 16) u80 80),Z2406,Z2406⟩,Z3441⟩,⟨⟨Z916,Z4594,Z916,Z916⟩,⟨(R Z1653 u80 80),Z5219,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2646 u123 123),Z6980,(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3742,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z924,(R Z4608 u120 120),Z924,Z924⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5294 u120 120),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u120 120),Z7007,(R (R u116 (R Z2694 u100 100) 116) u120 120),(R (R u116 (R Z2694 u100 100) 116) u120 120)⟩⟩,⟨⟨Z175,(R Z4042 u8 8),Z175,Z175⟩,⟨(R Z1117 u21 21),(R (R Z4758 u8 8) u100 100),(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u37 Z1972 37),Z5485,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2932 121),Z7357,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z475,Z4246,Z475,Z475⟩,⟨(R Z1253 u120 120),(R Z4902 u8 8),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R Z2222 u123 123),(R Z5739 u120 120),(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u64 Z3219 64),(R (R Z7568 u21 21) u85 85),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z680,Z4438,Z680,Z680⟩,⟨Z1508,Z5107,Z1508,Z1508⟩,⟨Z2424,Z6795,Z2424,Z2424⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3784,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z954 27),Z4652,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1763,(R Z5369 u120 120),Z1763,Z1763⟩,⟨Z2753,(R (R Z7104 u21 21) u85 85),Z2753,Z2753⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4108 u120 120),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1147,(R Z4796 u8 8),Z1147,Z1147⟩,⟨(R u104 (R Z2059 u100 100) 104),(R Z5538 u120 120),(R u104 (R Z2059 u100 100) 104),(R u104 (R Z2059 u100 100) 104)⟩,⟨(R u57 Z2956 57),(R (R (R (R Z7413 u16 16) u21 21) u80 80) u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z509,Z4292,Z509,Z509⟩,⟨(R Z1355 u89 89),(R Z5008 u120 120),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u108 (R Z2275 u100 100) 108),(R Z5772 u100 100),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,⟨(R u64 Z3274 64),(R (R Z7618 u21 21) u85 85),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R Z718 u80 80),Z4482,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1531,Z5141,Z1531,Z1531⟩,⟨(R u57 Z2497 57),Z6846,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1011 u52 52),Z4690,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u37 Z1880 37),Z5416,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2801 u120 120),Z7212,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z334,Z4145,Z334,Z334⟩,⟨(R Z1197 u85 85),(R (R Z4828 u8 8) u100 100),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2117,Z5599,Z2117,Z2117⟩,⟨Z3105,(R (R Z7444 u16 16) u80 80),Z3105,Z3105⟩⟩,⟨⟨(R u91 Z558 91),Z4336,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1399 27),Z5062,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2335,Z5841,Z2335,Z2335⟩,⟨Z3335,Z7756,Z3335,Z3335⟩⟩,⟨⟨(R Z771 u80 80),Z4528,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1548,Z5162,Z1548,Z1548⟩,⟨(R u116 Z2570 116),Z6920,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3879,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1032,Z4728,Z1032,Z1032⟩,⟨(R u101 Z1903 101),(R Z5454 u100 100),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2850,(R (R Z7293 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨(R u104 Z398 104),Z4178,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R Z1225 u8 8),(R Z4869 u8 8),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u108 Z2155 108),Z5696,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u64 Z3173 64),(R (R Z7490 u21 21) u85 85),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z621,Z4400,Z621,Z621⟩,⟨(R (R Z1469 u21 21) u25 25),Z5086,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨Z2379,(R (R Z6751 u21 21) u85 85),Z2379,Z2379⟩,Z3386⟩,⟨⟨Z896,(R Z4564 u100 100),Z896,Z896⟩,⟨(R u91 Z1590 91),(R Z5188 u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2606,Z6956,Z2606,Z2606⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3747,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z928,Z4616,Z928,Z928⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5313,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u120 120),Z7034,(R (R u116 (R Z2699 u100 100) 116) u120 120),(R (R u116 (R Z2699 u100 100) 116) u120 120)⟩⟩,⟨⟨(R Z190 u100 100),Z4066,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1134,(R (R Z4764 u8 8) u120 120),Z1134,Z1134⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5491,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u121 Z2942 121),Z7368,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z486,Z4258,Z486,Z486⟩,⟨(R Z1329 u25 25),(R Z4917 u120 120),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u108 Z2255 108),(R Z5748 u120 120),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R (R Z3259 u123 123) u128 128),(R (R Z7578 u21 21) u85 85),(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨Z690,Z4448,Z690,Z690⟩,⟨Z1512,Z5113,Z1512,Z1512⟩,⟨Z2431,(R (R Z6807 u21 21) u85 85),Z2431,Z2431⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3810,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z971 91),Z4666,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1789,(R (R Z5378 u100 100) u120 120),Z1789,Z1789⟩,⟨Z2768,(R (R Z7188 u16 16) u80 80),Z2768,Z2768⟩⟩,⟨⟨Z294,Z4116,Z294,Z294⟩,⟨Z1167,(R Z4802 u8 8),Z1167,Z1167⟩,⟨(R (R u104 (R Z2063 u100 100) 104) u120 120),(R (R Z5547 u100 100) u120 120),(R (R u104 (R Z2063 u100 100) 104) u120 120),(R (R u104 (R Z2063 u100 100) 104) u120 120)⟩,⟨(R u121 Z2977 121),(R (R (R (R Z7420 u16 16) u21 21) u80 80) u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u27 Z515 27),Z4304,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u91 Z1379 91),(R Z5020 u100 100),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2291 37),(R (R Z5783 u100 100) u120 120),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u64 Z3278 64),(R (R Z7625 u21 21) u85 85),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R Z723 u80 80),Z4502,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1536,Z5145,Z1536,Z1536⟩,⟨(R u121 Z2525 121),Z6875,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3839,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1015 u52 52),Z4704,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u101 Z1890 101),Z5429,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2806,(R (R Z7218 u21 21) u85 85),Z2806,Z2806⟩⟩,⟨⟨Z348,(R Z4150 u100 100),Z348,Z348⟩,⟨Z1202,(R (R Z4849 u8 8) u100 100),Z1202,Z1202⟩,⟨Z2135,Z5607,Z2135,Z2135⟩,⟨(R u57 Z3118 57),(R (R Z7451 u16 16) u80 80),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4356 u120 120),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u27 Z1404 27),Z5071,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2348,Z5850,Z2348,Z2348⟩,⟨Z3352,Z7788,Z3352,Z3352⟩⟩,⟨⟨(R Z775 u80 80),Z4536,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u27 Z1554 27),Z5170,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2577,(R (R Z6932 u16 16) u80 80),Z2577,Z2577⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3986 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1036,(R Z4736 u8 8),Z1036,Z1036⟩,⟨(R u104 (R u101 Z1934 101) 104),Z5463,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R Z2855 u120 120),(R (R Z7301 u16 16) u80 80),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R Z429 u25 25),Z4184,(R Z429 u25 25),(R Z429 u25 25)⟩,⟨Z1230,(R Z4876 u8 8),Z1230,Z1230⟩,⟨(R u108 Z2159 108),(R Z5710 u100 100),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z3192,(R (R Z7498 u21 21) u85 85),Z3192,Z3192⟩⟩,⟨⟨Z645,Z4410,Z645,Z645⟩,⟨(R (R Z1494 u85 85) u89 89),Z5091,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2383,Z6774,Z2383,Z2383⟩,Z3413⟩,⟨⟨Z905,(R (R Z4576 u100 100) u120 120),Z905,Z905⟩,⟨(R u91 Z1597 91),Z5192,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2621 116),(R (R Z6962 u21 21) u85 85),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3754,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z932,Z4626,Z932,Z932⟩,⟨Z1726,Z5318,Z1726,Z1726⟩,⟨(R u37 Z2708 37),(R (R (R (R Z7069 u16 16) u21 21) u80 80) u85 85),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4082 u100 100),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1138,(R (R Z4774 u8 8) u100 100),Z1138,Z1138⟩,⟨(R u101 Z1996 101),Z5501,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2948 57),(R (R Z7401 u16 16) u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z499,Z4270,Z499,Z499⟩,⟨Z1345,Z4955,Z1345,Z1345⟩,⟨(R u108 Z2262 108),Z5752,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u64 Z3266 64),(R (R Z7586 u21 21) u85 85),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z704,Z4458,Z704,Z704⟩,⟨Z1517,Z5127,Z1517,Z1517⟩,⟨Z2435,(R (R Z6815 u21 21) u85 85),Z2435,Z2435⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3816,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z980 91),Z4671,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1813 u100 100),(R Z5399 u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2777 u38 38),(R (R Z7192 u16 16) u80 80),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z298,Z4126,Z298,Z298⟩,⟨Z1181,(R Z4806 u8 8),Z1181,Z1181⟩,⟨(R u57 Z2076 57),(R Z5568 u120 120),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2981 121),(R (R Z7428 u16 16) u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4312,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1388 91),(R Z5051 u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2311 101),(R Z5787 u100 100),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u64 Z3282 64),Z7676,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩,⟨⟨Z742,Z4512,Z742,Z742⟩,⟨Z1540,(R Z5150 u100 100),Z1540,Z1540⟩,⟨Z2547,(R (R Z6902 u16 16) u80 80),Z2547,Z2547⟩,Z3577⟩⟩,⟨⟨⟨Z88,Z3859,Z88,Z88⟩,⟨(R u116 Z1022 116),(R Z4712 u120 120),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 Z1894 101),Z5440,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2815,(R (R Z7225 u21 21) u85 85),Z2815,Z2815⟩⟩,⟨⟨Z382,Z4162,Z382,Z382⟩,⟨Z1208,(R Z4857 u8 8),Z1208,Z1208⟩,⟨(R Z2141 u44 44),Z5651,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z3138 121),(R (R Z7459 u16 16) u80 80),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u108 Z595 108),Z4364,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1424 91),Z5077,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2354 u38 38),(R Z5869 u120 120),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3373⟩,⟨⟨(R u65 Z866 65),Z4544,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1565 27),(R Z5174 u120 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2581 116),(R (R Z6936 u16 16) u80 80),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3635⟩⟩,⟨⟨⟨Z151,(R (R Z4012 u8 8) u100 100),Z151,Z151⟩,⟨Z1108,(R Z4748 u8 8),Z1108,Z1108⟩,⟨(R u101 Z1938 101),(R Z5472 u100 100),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2863,(R (R Z7320 u21 21) u85 85),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z450 65),Z4199,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1238,(R Z4888 u8 8),Z1238,Z1238⟩,⟨(R (R Z2191 u44 44) u59 59),(R Z5714 u100 100),(R (R Z2191 u44 44) u59 59),(R (R Z2191 u44 44) u59 59)⟩,⟨Z3202,Z7516,Z3202,Z3202⟩⟩,⟨⟨Z668,Z4418,Z668,Z668⟩,⟨Z1500,(R Z5098 u120 120),Z1500,Z1500⟩,⟨Z2401,(R (R Z6781 u16 16) u80 80),Z2401,Z2401⟩,Z3436⟩,⟨⟨Z911,(R Z4586 u100 100),Z911,Z911⟩,⟨(R Z1627 u16 16),Z5214,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u116 Z2627 116),(R (R Z6969 u21 21) u85 85),(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3775,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z936,Z4642,Z936,Z936⟩,⟨(R Z1759 u100 100),Z5326,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u101 Z2732 101),(R (R Z7076 u16 16) u80 80),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4094,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1142 u85 85),(R Z4783 u8 8),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z2000 101),Z5506,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2952 57),(R (R Z7408 u16 16) u80 80),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z505,Z4278,Z505,Z505⟩,⟨Z1351,Z4977,Z1351,Z1351⟩,⟨(R u108 (R Z2271 u100 100) 108),(R Z5760 u100 100),(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,⟨(R u64 Z3270 64),(R (R Z7595 u21 21) u85 85),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z714,Z4466,Z714,Z714⟩,⟨Z1526,Z5137,Z1526,Z1526⟩,⟨(R u108 (R u104 Z2466 104) 108),Z6823,(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z992,(R Z4680 u120 120),Z992,Z992⟩,⟨Z1822,(R Z5412 u120 120),Z1822,Z1822⟩,⟨Z2788,(R (R Z7199 u16 16) u80 80),Z2788,Z2788⟩⟩,⟨⟨(R Z324 u8 8),Z4134,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1193,(R Z4811 u8 8),Z1193,Z1193⟩,⟨(R u121 Z2102 121),Z5585,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R Z7434 u16 16) u80 80),(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R (R Z3076 u44 44) u52 52) u59 59)⟩⟩,⟨⟨(R u91 Z550 91),Z4324,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1395 27),Z5055,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2320 101),Z5805,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3322,Z7736,Z3322,Z3322⟩⟩,⟨⟨Z764,Z4520,Z764,Z764⟩,⟨Z1544,Z5157,Z1544,Z1544⟩,⟨(R Z2562 u52 52),Z6908,(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3863,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u116 Z1028 116),(R Z4720 u120 120),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 Z1898 101),Z5445,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2829,Z7262,Z2829,Z2829⟩⟩,⟨⟨(R u104 Z389 104),Z4170,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1216,(R (R (R Z4864 u8 8) u100 100) u120 120),Z1216,Z1216⟩,⟨(R u108 Z2145 108),Z5661,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z3149 121),(R (R Z7480 u16 16) u80 80),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4382 u100 100),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1428 91),Z5081,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2374,(R (R Z6716 u16 16) u80 80),Z2374,Z2374⟩,Z3380⟩,⟨⟨Z884,Z4552,Z884,Z884⟩,⟨(R u91 Z1580 91),Z5181,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2585,(R (R Z6943 u16 16) u80 80),Z2585,Z2585⟩,Z3642⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4034 u8 8) u120 120),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1112,(R Z4752 u8 8),Z1112,Z1112⟩,⟨Z1958,Z5478,Z1958,Z1958⟩,⟨(R u57 Z2917 57),(R (R Z7329 u21 21) u85 85),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z463,Z4222,Z463,Z463⟩,⟨(R Z1249 u120 120),(R (R Z4898 u8 8) u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u108 Z2198 108),(R Z5734 u120 120),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R Z3207 u128 128),Z7534,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z676,(R Z4430 u100 100),Z676,Z676⟩,⟨Z1504,Z5103,Z1504,Z1504⟩,⟨Z2411,(R (R Z6787 u16 16) u80 80),Z2411,Z2411⟩,Z3443⟩,⟨⟨Z918,Z4596,Z918,Z918⟩,⟨(R Z1654 u128 128),Z5221,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 Z2675 116),Z6995,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3716⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26898 ok26898)
