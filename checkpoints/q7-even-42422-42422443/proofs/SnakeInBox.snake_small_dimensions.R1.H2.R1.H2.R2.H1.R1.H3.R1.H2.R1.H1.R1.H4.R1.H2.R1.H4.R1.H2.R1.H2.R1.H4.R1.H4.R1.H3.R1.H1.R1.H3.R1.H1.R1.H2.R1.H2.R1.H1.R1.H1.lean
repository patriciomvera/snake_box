import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s23403 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 107212987236382) (lf 286725) (lf 286725)) (node (lf 57727649128485) (lf 8265096195010743402526) (lf 57727649128485) (lf 57727649128485)) (node (lf 9224371956933029675162) (lf 1261594) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17114833147)) (node (node (lf 2214715405) (lf 1035935128759353396) (lf 2214715405) (lf 2214715405)) (node (lf 131954281685166) (lf 8855392020763685584954) (lf 131954281685166) (lf 131954281685166)) (node (lf 7047258149) (lf 122057602613296) (lf 7047258149) (lf 7047258149)) (lf 141304359002353)) (node (node (lf 10404368998033204142098) (lf 1144037459983581280) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 17114341567) (lf 8117234002149041668108) (lf 17114341567) (lf 17114341567)) (lf 1117024664621465800) (lf 3359031)) (node (node (lf 8191210140627843072142) (lf 8412499009715336232988) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1925315) (lf 87970459942926) (lf 1925315) (lf 1925315)) (lf 62129722695729) (lf 3506547))) (node (node (node (lf 1597587) (lf 107214866432040) (lf 1597587) (lf 1597587)) (node (lf 59926672416805) (lf 1026922976333217832) (lf 59926672416805) (lf 59926672416805)) (node (lf 8265136760400524181660) (lf 8191147090228696973344) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 14020102025498824900700)) (node (node (lf 1220629) (lf 1116999922454822970) (lf 1220629) (lf 1220629)) (node (lf 516135) (lf 9150666026733141884986) (lf 516135) (lf 516135)) (node (lf 61029808365639) (lf 1949806) (lf 61029808365639) (lf 61029808365639)) (lf 141303419248833)) (node (node (lf 51129237069845) (lf 1144046256076603504) (lf 51129237069845) (lf 51129237069845)) (node (lf 141300197744817) (lf 6493992581253686394892) (lf 141300197744817) (lf 141300197744817)) (lf 13429788193594314407980) (lf 3547567)) (node (node (lf 6510092321) (lf 7379562406379015110684) (lf 6510092321) (lf 6510092321)) (node (lf 7449862223) (lf 1163278) (lf 7449862223) (lf 7449862223)) (lf 1153054011731837160) (lf 3359103))) (node (node (node (lf 1237127) (lf 878300894926897196) (lf 1237127) (lf 1237127)) (node (lf 131403519221927) (lf 1035953265466703912) (lf 131403519221927) (lf 131403519221927)) (node (lf 9371954918371161194702) (lf 8707854082677108604960) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 14093889002893577404478)) (node (node (lf 6641530511650192507012) (lf 1008916280780783688) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362543129) (lf 8855464092651374805076) (lf 4362543129) (lf 4362543129)) (node (lf 66527500755045) (lf 129757136912476) (lf 66527500755045) (lf 66527500755045)) (lf 3277077)) (node (node (lf 121506572181645) (lf 8855148809891132719132) (lf 121506572181645) (lf 121506572181645)) (node (lf 178126521434116) (lf 120955675049996) (lf 178126521434116) (lf 178126521434116)) (lf 9298226494919463764140) (lf 3293521)) (node (node (lf 1335331) (lf 8855401011470265925660) (lf 1335331) (lf 1335331)) (node (lf 14698569875) (lf 87970862596116) (lf 14698569875) (lf 14698569875)) (lf 8389566565) (lf 963877532842246168))) (node (node (node (lf 1269899) (lf 954870335063883822) (lf 1269899) (lf 1269899)) (node (lf 62125695688745) (lf 9150593961442522431532) (lf 62125695688745) (lf 62125695688745)) (node (lf 12987084341976450695200) (lf 120957285662756) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 70927023808609)) (node (node (lf 10330428900450345598996) (lf 1144030866671910996) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 137451705688218) (lf 5460875833932270125068) (lf 137451705688218) (lf 137451705688218)) (lf 66528037642281) (lf 3424553)) (node (node (lf 88521357615247) (lf 6420241642551826022428) (lf 88521357615247) (lf 88521357615247)) (node (lf 7047028807) (lf 8707854071681992327180) (lf 7047028807) (lf 7047028807)) (lf 9372026984762366017742) (lf 3408231)) (node (node (lf 125906229436549) (lf 9372026939125384740892) (lf 125906229436549) (lf 125906229436549)) (node (lf 122060220809366) (lf 129752305074196) (lf 122060220809366) (lf 122060220809366)) (lf 2039929) (lf 837755301926486044)))) (node (node (node (node (lf 1138821) (lf 878307491057238046) (lf 1138821) (lf 1138821)) (node (lf 10920940896786378440740) (lf 8855464062964560855070) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 51133398294557) (lf 108861986488346) (lf 51133398294557) (lf 51133398294557)) (lf 17114816731)) (node (node (lf 401423) (lf 1144021519816441908) (lf 401423) (lf 401423)) (node (lf 1387172460663054356) (lf 8265105217603160948794) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 107598678076773038304280612) (lf 8191345257408394657840) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 141304358904033)) (node (node (lf 102815008776339) (lf 1117018065000661092) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819226783) (lf 7305604284502109274124) (lf 12819226783) (lf 12819226783)) (lf 893035) (lf 3506487)) (node (node (lf 2214846493) (lf 9297942725255005323292) (lf 2214846493) (lf 2214846493)) (node (lf 8634058124478226382986) (lf 6493992582353198022670) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 7584161841) (lf 3424633))) (node (node (node (lf 106501) (lf 117660831105064) (lf 106501) (lf 106501)) (node (lf 130304007577741) (lf 1135009369000722472) (lf 130304007577741) (lf 130304007577741)) (node (lf 9298167940976408625308) (lf 120957017227296) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 141304224719085)) (node (node (lf 46732801155093) (lf 954870336271843392) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515687) (lf 8412670170690432434248) (lf 1515687) (lf 1515687)) (node (lf 131407277777095) (lf 129757271130206) (lf 131407277777095) (lf 131407277777095)) (lf 9482761497348356702400)) (node (node (lf 51129505521677) (lf 1144050657881211000) (lf 51129505521677) (lf 51129505521677)) (node (lf 141300197695649) (lf 8117306059743079727116) (lf 141300197695649) (lf 141300197695649)) (lf 130307900350637) (lf 3260741)) (node (node (lf 106113677910169) (lf 8265042150715703230492) (lf 106113677910169) (lf 106113677910169)) (node (lf 16040845519) (lf 108861181181966) (lf 16040845519) (lf 16040845519)) (lf 2056437) (lf 3473791))) (node (node (node (lf 11208351879) (lf 1008913530458210348) (lf 11208351879) (lf 11208351879)) (node (lf 131403384938639) (lf 1117019159478976552) (lf 131403384938639) (lf 131403384938639)) (node (lf 9371954918370892693662) (lf 9445804910420125663264) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 140203773386943)) (node (node (lf 1237015) (lf 1117002671837872200) (lf 1237015) (lf 1237015)) (node (lf 8120639513) (lf 9298167937122211463254) (lf 8120639513) (lf 8120639513)) (node (lf 62129454243913) (lf 130856782774366) (lf 62129454243913) (lf 62129454243913)) (lf 3473689)) (node (node (lf 990878240020267148) (lf 774704900767809564) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 56630687899719) (lf 130851279847436) (lf 56630687899719) (lf 56630687899719)) (lf 62129856897071) (lf 3539287)) (node (node (lf 124255955353763) (lf 9150593952646429409308) (lf 124255955353763) (lf 124255955353763)) (node (lf 121510330785941) (lf 8117306064141126238228) (lf 121510330785941) (lf 121510330785941)) (lf 7852564533) (lf 1080971123154092056))) (node (node (node (lf 774704907278172292) (lf 1035935128356700206) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3288703017) (lf 9150620983040286703660) (lf 3288703017) (lf 3288703017)) (node (lf 123709958095008) (lf 130852890460196) (lf 123709958095008) (lf 123709958095008)) (lf 70927023611969)) (node (node (lf 1261038684137005078) (lf 1080981571400237142) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 4362592303) (lf 78074720927756) (lf 4362592303) (lf 4362592303)) (lf 136904835916005) (lf 3195179)) (node (node (lf 105014166282383) (lf 8264916049926136627228) (lf 105014166282383) (lf 105014166282383)) (node (lf 876623) (lf 9445732841830971326476) (lf 876623) (lf 876623)) (lf 9372026984762097385646) (lf 3195245)) (node (node (lf 1026919682161262724) (lf 837756396002148382) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1794139) (lf 9445732846229017837588) (lf 1794139) (lf 1794139)) (lf 1693419988130267192) (lf 954870333855924252)))) (node (node (node (node (lf 1138823) (lf 1035935127282958366) (lf 1138823) (lf 1138823)) (node (lf 1342130966160048162) (lf 1026915279751708712) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 68725718556701) (lf 9445804907121590779930) (lf 68725718556701) (lf 68725718556701)) (lf 9372081034554964132026)) (node (node (lf 401441) (lf 954870335869190202) (lf 401441) (lf 401441)) (node (lf 101167217803412) (lf 8486511182484352008250) (lf 101167217803412) (lf 101167217803412)) (node (lf 134706081112293) (lf 8781695110963702595632) (lf 134706081112293) (lf 134706081112293)) (lf 141304224751841)) (node (node (lf 8043618172539944263818) (lf 1080990367493259366) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 70922862469153) (lf 6493974566855176880140) (lf 70922862469153) (lf 70922862469153)) (lf 16846266603) (lf 3440955)) (node (node (lf 6509830175) (lf 8855247889082935050268) (lf 6509830175) (lf 6509830175)) (node (lf 129757137707148) (lf 8560027918612425900046) (lf 129757137707148) (lf 129757137707148)) (lf 132507192107185) (lf 3539321))) (node (node (node (lf 1155205) (lf 126456924258344) (lf 1155205) (lf 1155205)) (node (lf 1062946280693858444) (lf 1080973869248479272) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53332690001951) (lf 130852622024736) (lf 53332690001951) (lf 53332690001951)) (lf 1153060609606975724)) (node (node (lf 86321931657363) (lf 1035935129564659776) (lf 86321931657363) (lf 86321931657363)) (node (lf 1368215) (lf 9150611991234194735176) (lf 1368215) (lf 1368215)) (node (lf 131407143297191) (lf 122059079008326) (lf 131407143297191) (lf 131407143297191)) (lf 3514795)) (node (node (lf 88521223397517) (lf 711654505716105244) (lf 88521223397517) (lf 88521223397517)) (node (lf 1153027620231119008) (lf 96766418878476) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 132507057823917) (lf 3162443)) (node (node (lf 123705863938201) (lf 9298059818845317169180) (lf 123705863938201) (lf 123705863938201)) (node (lf 925769) (lf 140747018862606) (lf 925769) (lf 925769)) (lf 2056403) (lf 107212584583192))) (node (node (node (lf 13490135173) (lf 1116987274916986924) (lf 13490135173) (lf 13490135173)) (node (lf 1071953480082833550) (lf 1144046255204073512) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 70925010329693) (lf 8707655926492527198244) (lf 70925010329693) (lf 70925010329693)) (lf 1153061708313116862)) (node (node (lf 10268893331) (lf 1008922874092453972) (lf 10268893331) (lf 10268893331)) (node (lf 12953526425) (lf 9298194964217533874272) (lf 12953526425) (lf 12953526425)) (node (lf 57731273269289) (lf 130857722298476) (lf 57731273269289) (lf 57731273269289)) (lf 3326235)) (node (node (lf 52229017165851) (lf 954848888546983964) (lf 52229017165851) (lf 52229017165851)) (node (lf 127007083520135) (lf 8560181039900245147660) (lf 127007083520135) (lf 127007083520135)) (lf 110621361578709332567638062) (lf 3318163)) (node (node (lf 55528894308389) (lf 8855464061865049227292) (lf 55528894308389) (lf 55528894308389)) (node (lf 134154714497172) (lf 8707655917696434176020) (lf 134154714497172) (lf 134154714497172)) (lf 16712114389) (lf 878288799225069596))) (node (node (node (lf 1171471) (lf 1144021519413788718) (lf 1171471) (lf 1171471)) (node (lf 7583703081) (lf 9150611976940543574062) (lf 7583703081) (lf 7583703081)) (node (lf 15504023779) (lf 8781695104366632828964) (lf 15504023779) (lf 15504023779)) (lf 70926889525345)) (node (node (lf 10805780631) (lf 1026943873429831776) (lf 10805780631) (lf 10805780631)) (node (lf 4228341791) (lf 8707502790911056789516) (lf 4228341791) (lf 4228341791)) (lf 136904835915977) (lf 3440943)) (node (node (lf 105014032031887) (lf 9150359765465805717532) (lf 105014032031887) (lf 105014032031887)) (node (lf 1794253) (lf 5903624714399380570126) (lf 1794253) (lf 1794253)) (lf 70926084202605) (lf 3211631)) (node (node (lf 6912548903) (lf 8264925058224903012382) (lf 6912548903) (lf 6912548903)) (node (lf 104576584825608357357961242) (lf 87971265249306) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 140754200461496) (lf 1035935127148740636)))) (node (node (node (node (lf 1204363) (lf 1144021518340046878) (lf 1204363) (lf 1204363)) (node (lf 7315267629) (lf 1035923578652311592) (lf 7315267629) (lf 7315267629)) (node (lf 123709890928797) (lf 8560027928508030550048) (lf 123709890928797) (lf 123709890928797)) (lf 114852675792889672658419804)) (node (node (lf 10403094675) (lf 1026927929907249210) (lf 10403094675) (lf 10403094675)) (node (lf 134152566636692) (lf 9371954898024021098554) (lf 134152566636692) (lf 134152566636692)) (node (lf 1099005867797004452) (lf 1802332) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 141304224555201)) (node (node (lf 18143888236565) (lf 1144040762276560998) (lf 18143888236565) (lf 18143888236565)) (node (lf 11806492703664705503264) (lf 8191075021639542636556) (lf 11806492703664705503264) (lf 11806492703664705503264)) (lf 68727060930661) (lf 3375425)) (node (node (lf 4362346525) (lf 8855274910680699322396) (lf 4362346525) (lf 4362346525)) (node (lf 909391) (lf 8117360104038119899150) (lf 909391) (lf 909391)) (lf 141303419347177) (lf 3391869))) (node (node (node (lf 11074117765) (lf 136352529055784) (lf 11074117765) (lf 11074117765)) (node (lf 7449485359) (lf 1135023662652096552) (lf 7449485359) (lf 7449485359)) (node (lf 123710025162911) (lf 127554087092256) (lf 123710025162911) (lf 123710025162911)) (lf 1153060609204256988)) (node (node (lf 117108525703317) (lf 1144021520621748288) (lf 117108525703317) (lf 117108525703317)) (node (lf 3825639465) (lf 8412724220483030745172) (lf 3825639465) (lf 3825639465)) (node (lf 1071984270166769830) (lf 8781650087062056714310) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3195149)) (node (node (lf 121506572230797) (lf 7822131141761518780444) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630403) (lf 8191147079233580695564) (lf 1630403) (lf 1630403)) (lf 9298240007368016167116) (lf 3342667)) (node (node (lf 1008894837821505688) (lf 9150539909450900865052) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 6107603027) (lf 6051225691885624573972) (lf 6107603027) (lf 6107603027)) (lf 8389599349) (lf 878304192119652376))) (node (node (node (lf 13423018118) (lf 878300895061114926) (lf 13423018118) (lf 13423018118)) (node (lf 26941189365801) (lf 8486403088396713525292) (lf 26941189365801) (lf 26941189365801)) (node (lf 8657838173) (lf 127554355527716) (lf 8657838173) (lf 8657838173)) (lf 70927023841393)) (node (node (lf 14429642899) (lf 1080980471888609364) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 9298194966416557129828) (lf 1531963) (lf 1531963)) (node (lf 66527500738633) (lf 8781695135152958406748) (lf 66527500738633) (lf 66527500738633)) (lf 3490079)) (node (node (lf 52228882915343) (lf 1080949679992406044) (lf 52228882915343) (lf 52228882915343)) (node (lf 8486466157489704943750) (lf 129751768203276) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 132507192058031) (lf 3514795)) (node (node (lf 99517413499043) (lf 8855473069064303984668) (lf 99517413499043) (lf 99517413499043)) (node (lf 1540278906820018198) (lf 127553281785876) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 16980549813) (lf 878296495806578716))) (node (node (node (lf 927828394254614662) (lf 954870335466537012) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 132504104607919) (lf 9150485882748046737466) (lf 132504104607919) (lf 132504104607919)) (node (lf 8634112179769926238370) (lf 129754184122416) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70926621089857)) (node (node (lf 12416458905) (lf 1117015862219309152) (lf 12416458905) (lf 12416458905)) (node (lf 8523341855) (lf 6493920523659648335884) (lf 8523341855) (lf 8523341855)) (lf 136905372803273) (lf 3424565)) (node (node (lf 7010483411371519295630) (lf 7379481341585722294300) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1794255) (lf 84671925010446) (lf 1794255) (lf 1794255)) (lf 70926084202545) (lf 3457393)) (node (node (lf 11745419399) (lf 8855274911780210950174) (lf 11745419399) (lf 11745419399)) (node (lf 14832853147) (lf 90170288537626) (lf 14832853147) (lf 14832853147)) (lf 8523849851) (lf 1116999920441557020))))) (node (node (node (node (node (lf 286727) (lf 878296495940796446) (lf 286727) (lf 286727)) (node (lf 10920724719606218145828) (lf 9150539910550412492830) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1810525) (lf 120956614574106) (lf 1810525) (lf 1810525)) (lf 16980599019)) (node (node (lf 3288457229) (lf 1080971125033140276) (lf 3288457229) (lf 3288457229)) (node (lf 131954281685164) (lf 9150539925943575281722) (lf 131954281685164) (lf 131954281685164)) (node (lf 7852630117) (lf 127555160834096) (lf 7852630117) (lf 7852630117)) (lf 141304359002337)) (node (node (lf 87421711769747) (lf 1144037463741677664) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819325103) (lf 6051225687487578062860) (lf 12819325103) (lf 12819325103)) (lf 1117024664621449416) (lf 3408183)) (node (node (lf 8191210140077751713934) (lf 8486285986010308657180) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1925339) (lf 8117288046444081840142) (lf 1925339) (lf 1925339)) (lf 8657969261) (lf 3252619))) (node (node (node (lf 1597603) (lf 107215269134376) (lf 1597603) (lf 1597603)) (node (lf 59926403915789) (lf 1035930175722176552) (lf 59926403915789) (lf 59926403915789)) (node (lf 9298167940976811344028) (lf 8560081971703559094304) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 141304224768237)) (node (node (lf 29139004465171) (lf 1135014320964337722) (lf 29139004465171) (lf 29139004465171)) (node (lf 319511) (lf 9298276008120105762874) (lf 319511) (lf 319511)) (node (lf 13208364209916567371814) (lf 2097280) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 9482770506747171700928)) (node (node (lf 51129237069837) (lf 1144046259834699888) (lf 51129237069837) (lf 51129237069837)) (node (lf 141300197744801) (lf 90169349013516) (lf 141300197744801) (lf 141300197744801)) (lf 13429788191944845590572) (lf 3178821)) (node (node (lf 88521357631641) (lf 7822284264148849655836) (lf 88521357631641) (lf 88521357631641)) (node (lf 14966972615) (lf 120955809267726) (lf 14966972615) (lf 14966972615)) (lf 1153054011731837104) (lf 3383707))) (node (node (node (lf 1368199) (lf 878307491996762156) (lf 1368199) (lf 1368199)) (node (lf 105015240155279) (lf 1080989262411497512) (lf 105015240155279) (lf 105015240155279)) (node (lf 8265145767599913156766) (lf 8781641058972081029152) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 14093889002893577273406)) (node (node (lf 7822122132367603810436) (lf 1026930679290298440) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8120705081) (lf 9298185950421209350228) (lf 8120705081) (lf 8120705081)) (node (lf 57731273498697) (lf 130856648556636) (lf 57731273498697) (lf 57731273498697)) (lf 3375385)) (node (node (lf 720662262378037388) (lf 9150296715071022415900) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 178127595175940) (lf 122055186694156) (lf 178127595175940) (lf 178127595175940)) (lf 9298240007367613317292) (lf 3359063)) (node (node (lf 303139) (lf 9371909845535072895004) (lf 303139) (lf 303139)) (node (lf 8043744303020015894674) (lf 8117288049742616723476) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8389566549) (lf 1008913529116033048))) (node (node (node (lf 1155085) (lf 1008901983371526190) (lf 1155085) (lf 1155085)) (node (lf 4362477615) (lf 8486529189186280128556) (lf 4362477615) (lf 4362477615)) (node (lf 123710025212065) (lf 122056797306916) (lf 123710025212065) (lf 123710025212065)) (lf 70927023808577)) (node (node (lf 1261025489527685140) (lf 1008923977362178134) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 16778748058) (lf 5682236762817187397644) (lf 16778748058) (lf 16778748058)) (lf 62129453998121) (lf 3457321)) (node (node (lf 105014166282395) (lf 6862963500321660567580) (lf 105014166282395) (lf 105014166282395)) (node (lf 860233) (lf 8781641047976964751372) (lf 860233) (lf 860233)) (lf 9372026984762366017710) (lf 3457383)) (node (node (lf 810742502000967812) (lf 9298275991627431346204) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 118211594469526) (lf 130851816718356) (lf 118211594469526) (lf 118211594469526)) (lf 1693423836756607080) (lf 878307490923020316)))) (node (node (node (node (lf 1204357) (lf 954870333990141982) (lf 1204357) (lf 1204357)) (node (lf 10920940896786848227366) (lf 9372026940224896368670) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 68725987057749) (lf 120956614574106) (lf 68725987057749) (lf 68725987057749)) (lf 17114816699)) (node (node (lf 3288604685) (lf 878307492936286266) (lf 3288604685) (lf 3288604685)) (node (lf 11363716797751741415444) (lf 8855401027962940342330) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 130307766132963) (lf 8707854091473201627184) (lf 130307766132963) (lf 130307766132963)) (lf 141304358904001)) (node (node (lf 120409073901723) (lf 1135032463510175844) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325167) (lf 84671790792716) (lf 17114325167) (lf 17114325167)) (lf 909419) (lf 3522871)) (node (node (lf 35736342749213) (lf 9371729701549977747484) (lf 35736342749213) (lf 35736342749213)) (node (lf 15906611405) (lf 90169483231246) (lf 15906611405) (lf 15906611405)) (lf 111225898279995991999184944) (lf 3449251))) (node (node (node (lf 2483200005) (lf 123158389325864) (lf 2483200005) (lf 2483200005)) (node (lf 130303739076749) (lf 1144016568389681192) (lf 130303739076749) (lf 130303739076749)) (node (lf 1826911) (lf 122056528871456) (lf 1826911) (lf 1826911)) (lf 141304224719069)) (node (node (lf 46732801187861) (lf 963877535526600768) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515671) (lf 8412724213885960978504) (lf 1515671) (lf 1515671)) (node (lf 131407277777063) (lf 129757942218856) (lf 131407277777063) (lf 131407277777063)) (lf 3162371)) (node (node (lf 51129237020685) (lf 1144052856904466556) (lf 51129237020685) (lf 51129237020685)) (node (lf 141300197630113) (lf 8191093036038052151308) (lf 141300197630113) (lf 141300197630113)) (lf 139104127639725) (lf 3293509)) (node (node (lf 123705863954585) (lf 8412616103305648078876) (lf 123705863954585) (lf 123705863954585)) (node (lf 14966972559) (lf 120955809267726) (lf 14966972559) (lf 14966972559)) (lf 2007267) (lf 3539327))) (node (node (node (lf 13355835527) (lf 1026927928967725100) (lf 13355835527) (lf 13355835527)) (node (lf 131404458745999) (lf 1135033558256893992) (lf 131404458745999) (lf 131404458745999)) (node (lf 9371950412022486253726) (lf 96768029491236) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 1153061709118554334)) (node (node (lf 2080579607) (lf 1135017070347386952) (lf 2080579607) (lf 2080579607)) (node (lf 12953526453) (lf 8855464093750886432854) (lf 12953526453) (lf 12953526453)) (node (lf 62129454243881) (lf 140752387571806) (lf 62129454243881) (lf 62129454243881)) (lf 3490073)) (node (node (lf 990879889489035404) (lf 783712100156768284) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12027664488512367419398) (lf 108861046964236) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 69826572574767) (lf 3490139)) (node (node (lf 1351717) (lf 9298167905236374257692) (lf 1351717) (lf 1351717)) (node (lf 134705007206549) (lf 7305703368091958116372) (lf 134705007206549) (lf 134705007206549)) (lf 7852433461) (lf 1116999920173121560))) (node (node (node (lf 918820095354028164) (lf 1080971124630487086) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 7583703085) (lf 8264979110216524578862) (lf 7583703085) (lf 7583703085)) (node (lf 140752589668512) (lf 140748495257636) (lf 140752589668512) (lf 140752589668512)) (lf 70926889590897)) (node (node (lf 1261038684137005076) (lf 1117010368419266646) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 4362592287) (lf 78074720927756) (lf 4362592287) (lf 4362592287)) (lf 128108608659657) (lf 3244331)) (node (node (lf 122606352326799) (lf 8412490002516081475612) (lf 122606352326799) (lf 122606352326799)) (node (lf 181426532859982) (lf 8781695091172493295628) (lf 181426532859982) (lf 181426532859982)) (lf 9372022478413690945710) (lf 3244397)) (node (node (lf 1026919682631049348) (lf 954849988058611742) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 6376104027) (lf 8781713109969049321492) (lf 6376104027) (lf 6376104027)) (lf 141303956185273) (lf 1008892087766876188)))) (node (node (node (node (lf 1204359) (lf 1080971123556745246) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 1035922479140667432) (lf 1417261) (lf 1417261)) (node (lf 12839492374438441861204) (lf 90170691190816) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 2072701)) (node (node (lf 1204243) (lf 963877535123947578) (lf 1204243) (lf 1204243)) (node (lf 134152768102564) (lf 8855446063959214129210) (lf 134152768102564) (lf 134152768102564)) (node (lf 130307766132901) (lf 8781713125362212110384) (lf 130307766132901) (lf 130307766132901)) (lf 141304224751809)) (node (node (lf 8043618171440365453450) (lf 1117019160754192486) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11806208975238511067168) (lf 87970325725196) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 16040943843) (lf 3506491)) (node (node (lf 53330676293663) (lf 7822257242551085383708) (lf 53330676293663) (lf 53330676293663)) (node (lf 1695823) (lf 8707601871202370748430) (lf 1695823) (lf 1695823)) (lf 141303419363561) (lf 3187075))) (node (node (node (lf 1220741) (lf 131950724382760) (lf 1220741) (lf 1220741)) (node (lf 129754184654988) (lf 1117002666804314152) (lf 129754184654988) (lf 129754184654988)) (node (lf 69825498701855) (lf 8781541979780278698016) (lf 69825498701855) (lf 69825498701855)) (lf 1153060609606975708)) (node (node (lf 99516071190675) (lf 1080971125838446656) (lf 99516071190675) (lf 99516071190675)) (node (lf 104465954029718) (lf 8855473093253559795784) (lf 104465954029718) (lf 104465954029718)) (node (lf 1071984270166999238) (lf 127556637229126) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3547567)) (node (node (lf 121506840682651) (lf 6420178592157042720796) (lf 121506840682651) (lf 121506840682651)) (node (lf 1153027620231053472) (lf 7305703363693911605260) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 139104396091565) (lf 3195211)) (node (node (lf 123708011454621) (lf 8265096193911231774748) (lf 123708011454621) (lf 123708011454621)) (node (lf 925793) (lf 8191345238716696985614) (lf 925793) (lf 925793)) (lf 1859795) (lf 878296495538143256))) (node (node (node (lf 10201645188) (lf 1116999921515298860) (lf 10201645188) (lf 10201645188)) (node (lf 1071961176731410574) (lf 8855220876281263800364) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 53332690051105) (lf 8781442902787499622436) (lf 53332690051105) (lf 53332690051105)) (lf 1148555359906676926)) (node (node (lf 10671562903) (lf 1008922877850550356) (lf 10671562903) (lf 10671562903)) (node (lf 16711688377) (lf 9298276029010826690656) (lf 16711688377) (lf 16711688377)) (node (lf 66528037642341) (lf 8781650099156684619868) (lf 66528037642341) (lf 66528037642341)) (lf 3490077)) (node (node (lf 52229017165847) (lf 1008892084880736284) (lf 52229017165847) (lf 52229017165847)) (node (lf 127008023044231) (lf 120955675049996) (lf 127008023044231) (lf 127008023044231)) (lf 132507192090855) (lf 3375457)) (node (node (lf 55528894341157) (lf 9150611967044938924060) (lf 55528894341157) (lf 55528894341157)) (node (lf 1098999269653364884) (lf 1212436) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16712114357) (lf 85771235426332))) (node (node (node (lf 3154370575) (lf 878304193998700596) (lf 3154370575) (lf 3154370575)) (node (lf 7583834161) (lf 9371972905825460846638) (lf 7583834161) (lf 7583834161)) (node (lf 15772459235) (lf 9445777891021384646692) (lf 15772459235) (lf 15772459235)) (lf 70926889525313)) (node (node (lf 10805780629) (lf 1035951072684589152) (lf 10805780629) (lf 10805780629)) (node (lf 8523341883) (lf 8781289767206029213708) (lf 8523341883) (lf 8523341883)) (lf 136905372803301) (lf 3522863)) (node (node (lf 122606218076303) (lf 9297933718055750565916) (lf 122606218076303) (lf 122606218076303)) (node (lf 1925325) (lf 81373390077966) (lf 1925325) (lf 1925325)) (lf 7584211053) (lf 3285391)) (node (node (lf 6912598055) (lf 7822257243650597011486) (lf 6912598055) (lf 6912598055)) (node (lf 14967087323) (lf 87971265249306) (lf 14967087323) (lf 14967087323)) (lf 136905574121656) (lf 1080949681804935196)))) (node (node (node (node (lf 1335435) (lf 107213926793256) (lf 1335435) (lf 1335435)) (node (lf 3020201997) (lf 1080959575597105192) (lf 3020201997) (lf 3020201997)) (node (lf 139103322218653) (lf 8707601881097975398432) (lf 139103322218653) (lf 139103322218653)) (lf 14020102025499227619436)) (node (node (lf 14161191059) (lf 1035935129162006586) (lf 14161191059) (lf 14161191059)) (node (lf 516153) (lf 9150611983537613340730) (lf 516153) (lf 516153)) (node (lf 1099008066820260004) (lf 1818718) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 141303956250849)) (node (node (lf 18143888236557) (lf 1117024658312331376) (lf 18143888236557) (lf 18143888236557)) (node (lf 96718788228421268019740704) (lf 8560009903114404757516) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 68726792429613) (lf 3408193)) (node (node (lf 6509830173) (lf 9150422815860589019164) (lf 6509830173) (lf 6509830173)) (node (lf 647183) (lf 8191147080333092323342) (lf 647183) (lf 647183)) (lf 132507057856689) (lf 3416479))) (node (node (node (lf 11074183301) (lf 138551552344104) (lf 11074183301) (lf 11074183301)) (node (lf 26941189316623) (lf 1026943867054456872) (lf 26941189316623) (lf 26941189316623)) (node (lf 140202833862815) (lf 129753110380576) (lf 140202833862815) (lf 140202833862815)) (lf 2089087)) (node (node (lf 99516071190661) (lf 954873085252239432) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825639449) (lf 8486511196778003169364) (lf 3825639449) (lf 3825639449)) (node (lf 1071983720075411622) (lf 8707908146763358076998) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3244301)) (node (node (lf 88521223348365) (lf 7895918118056491204636) (lf 88521223348365) (lf 88521223348365)) (node (lf 1728707) (lf 8560081960708442816524) (lf 1728707) (lf 1728707)) (lf 9298240007368016167084) (lf 3178833)) (node (node (lf 1008911880453079196) (lf 9298113862040845713436) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14430150867) (lf 84672327663636) (lf 14430150867) (lf 14430150867)) (lf 8121131109) (lf 878307490654584856))) (node (node (node (lf 13423018116) (lf 878304193596047406) (lf 13423018116) (lf 13423018116)) (node (lf 3288719405) (lf 9150485875051465343020) (lf 3288719405) (lf 3288719405)) (node (lf 6510321697) (lf 129753378816036) (lf 6510321697) (lf 6510321697)) (lf 70927023841377)) (node (node (lf 14429708439) (lf 1117009268907638868) (lf 14429708439) (lf 14429708439)) (node (lf 1414197357364863002) (lf 9371981942711529554020) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 66527500738601) (lf 8707908159957497610334) (lf 66527500738601) (lf 66527500738601)) (lf 3309861)) (node (node (lf 86440483642843358226989070) (lf 1116978477548240924) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1646665) (lf 130851279847436) (lf 1646665) (lf 1646665)) (lf 140203907735727) (lf 3391845)) (node (node (lf 125906229436579) (lf 9150620974244193681436) (lf 125906229436579) (lf 125906229436579)) (node (lf 1540282755446259734) (lf 130851816718356) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 16443547861) (lf 783712106397941788))) (node (node (node (lf 927837190347636870) (lf 963877534721294388) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 132504104607917) (lf 8265096210403906191418) (lf 132504104607917) (lf 132504104607917)) (node (lf 1876069) (lf 108863462883376) (lf 1876069) (lf 1876069)) (lf 70926620958785)) (node (node (lf 828750302635278484) (lf 1117015865977405536) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12953575611) (lf 81373255860236) (lf 12953575611) (lf 12953575611)) (lf 1117024664621465828) (lf 3473717)) (node (node (lf 8191075032088930599054) (lf 7822203199355556839452) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1925327) (lf 6051252710184853962766) (lf 1925327) (lf 1925327)) (lf 7584210993) (lf 3482023)) (node (node (lf 15503581351) (lf 9150422816960100646942) (lf 15503581351) (lf 15503581351)) (node (lf 14967070931) (lf 8117306067439661121562) (lf 14967070931) (lf 14967070931)) (lf 8389615675) (lf 1134992877333479452))))) (node (node (node (node (node (lf 1161947396767268868) (lf 878297595452440606) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 89464347826477860678582308) (lf 9298113863140357341214) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 53332555817045) (lf 127553684439066) (lf 53332555817045) (lf 53332555817045)) (lf 16980599003)) (node (node (lf 122893) (lf 1116999922052169780) (lf 122893) (lf 122893)) (node (lf 1482805) (lf 9298113878533520130106) (lf 1482805) (lf 1482805)) (node (lf 7315693605) (lf 129754184122416) (lf 7315693605) (lf 7315693605)) (lf 141304359002305)) (node (node (lf 102815008792731) (lf 1035953271707844708) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325087) (lf 6493947545257412608012) (lf 12819325087) (lf 12819325087)) (lf 7449976939) (lf 3424567)) (node (node (lf 1318945) (lf 8855220867485170778140) (lf 1318945) (lf 1318945)) (node (lf 1794187) (lf 8191075022739054264334) (lf 1794187) (lf 1794187)) (lf 7584194609) (lf 3375481))) (node (node (node (lf 7158066364012550996100) (lf 109964249595944) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390243469) (lf 1080966172666970152) (lf 97318390243469) (lf 97318390243469)) (node (lf 9298167940976811278492) (lf 108862389141536) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 141304224768221)) (node (node (lf 29139004497941) (lf 1144021520219095098) (lf 29139004497941) (lf 29139004497941)) (node (lf 1396149973103722518) (lf 9372062984415078187066) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 13208337187768711561254) (lf 127558113624156) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 9482770506746634698944)) (node (node (lf 18143888187405) (lf 1135043458626453624) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115288670369) (lf 7305649320498383061004) (lf 106115288670369) (lf 106115288670369)) (lf 132507057873125) (lf 3195205)) (node (node (lf 106113677910173) (lf 8855301932278463594524) (lf 106113677910173) (lf 106113677910173)) (node (lf 16040714439) (lf 127552879132686) (lf 16040714439) (lf 16040714439)) (lf 1007733) (lf 3408255))) (node (node (node (lf 1630343) (lf 954870334929666092) (lf 1630343) (lf 1630343)) (node (lf 131404458762415) (lf 1117018059967332392) (lf 131404458762415) (lf 131404458762415)) (node (lf 9371954918371161194654) (lf 8707863089876363362336) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304358887647)) (node (node (lf 7822230218758660702340) (lf 1035937878545055816) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3825541145) (lf 9298239993616737894484) (lf 3825541145) (lf 3825541145)) (node (lf 57731273498665) (lf 140752253354076) (lf 57731273498665) (lf 57731273498665)) (lf 3408153)) (node (node (lf 990879889489084564) (lf 9297870667660967264284) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 178127595274244) (lf 127552744914956) (lf 178127595274244) (lf 178127595274244)) (lf 1957999) (lf 3424599)) (node (node (lf 11208532131) (lf 8412724189696705167388) (lf 11208532131) (lf 11208532131)) (node (lf 1744981) (lf 90169885884436) (lf 1744981) (lf 1744981)) (lf 8389566517) (lf 1026927927625547800))) (node (node (node (lf 3020136461) (lf 1008913530592428078) (lf 3020136461) (lf 3020136461)) (node (lf 7583703087) (lf 9150611975841031946284) (lf 7583703087) (lf 7583703087)) (node (lf 141302345490593) (lf 127554355527716) (lf 141302345490593) (lf 141302345490593)) (lf 70927023743073)) (node (node (lf 10330428900450345598996) (lf 1026938375871692886) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564735) (lf 5903597691702104670220) (lf 1564735) (lf 1564735)) (lf 66527500509225) (lf 3522857)) (node (node (lf 122606352326811) (lf 7379472334386467536924) (lf 122606352326811) (lf 122606352326811)) (node (lf 15638012103) (lf 9445723834631716569100) (lf 15638012103) (lf 15638012103)) (lf 8855513644349823500462) (lf 3539303)) (node (node (lf 1026919682631049378) (lf 9372062967922403770396) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 122060220711062) (lf 8191345242015231868948) (lf 122060220711062) (lf 122060220711062)) (lf 13872528070710125199416) (lf 900805696709787676)))) (node (node (node (node (lf 1335429) (lf 1008913529518686238) (lf 1335429) (lf 1335429)) (node (lf 10920940896786848227364) (lf 900814488306286632) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 53332555767837) (lf 122056126218266) (lf 53332555767837) (lf 53332555767837)) (lf 16846250171)) (node (node (lf 270349) (lf 900827140340645946) (lf 270349) (lf 270349)) (node (lf 101716973625493) (lf 9371909862027747311674) (lf 101716973625493) (lf 101716973625493)) (node (lf 128108474425509) (lf 8707863098672456384560) (lf 128108474425509) (lf 128108474425509)) (lf 141304358772929)) (node (node (lf 6862900449933387776138) (lf 1144039662764933220) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 17114325151) (lf 8117261023746805940236) (lf 17114325151) (lf 17114325151)) (lf 16040960235) (lf 3359035)) (node (node (lf 35736342749209) (lf 7822230220953321111580) (lf 35736342749209) (lf 35736342749209)) (node (lf 14832738445) (lf 90169483231246) (lf 14832738445) (lf 14832738445)) (lf 132507192107241) (lf 3473785))) (node (node (node (lf 172037) (lf 125357412614184) (lf 172037) (lf 172037)) (node (lf 96768634421388) (lf 1026930672914726952) (lf 96768634421388) (lf 96768634421388)) (node (lf 69825498701915) (lf 127554087092256) (lf 69825498701915) (lf 69825498701915)) (lf 141304224653533)) (node (node (lf 83418980732527781374738436) (lf 1008913531800387648) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1564839) (lf 8486529204579442917448) (lf 1564839) (lf 1564839)) (node (lf 128108608413863) (lf 130857722298476) (lf 128108608413863) (lf 128108608413863)) (lf 3318163)) (node (node (lf 10478164982626875818004) (lf 8264843990133075312664) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 869299194036617376) (lf 8707601870102859120652) (lf 869299194036617376) (lf 869299194036617376)) (lf 139104396091621) (lf 3342661)) (node (node (lf 123708011454623) (lf 8486403079600620503068) (lf 123708011454623) (lf 123708011454623)) (node (lf 16040714383) (lf 122055320911886) (lf 16040714383) (lf 16040714383)) (lf 2007251) (lf 878287699444989976))) (node (node (node (lf 13356032135) (lf 1035935128222482476) (lf 13356032135) (lf 13356032135)) (node (lf 855780697969049742) (lf 1144040757645852712) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1843297) (lf 8117360116132747804708) (lf 1843297) (lf 1843297)) (lf 1153061709118554302)) (node (node (lf 5838675991) (lf 1144024269602144328) (lf 5838675991) (lf 5838675991)) (node (lf 12416622745) (lf 8855464099248444571744) (lf 12416622745) (lf 12416622745)) (node (lf 66527500755017) (lf 129757942218856) (lf 66527500755017) (lf 66527500755017)) (lf 3162395)) (node (node (lf 1302559) (lf 864776894657396764) (lf 1302559) (lf 1302559)) (node (lf 127007486189767) (lf 8117459182130410602508) (lf 127007486189767) (lf 127007486189767)) (lf 69826438291503) (lf 3277149)) (node (node (lf 29140078370853) (lf 9371954881531346681884) (lf 29140078370853) (lf 29140078370853)) (node (lf 134155184283858) (lf 96766955749396) (lf 134155184283858) (lf 134155184283858)) (lf 16980582645) (lf 1135014318682636312))) (node (node (node (lf 918828891447050372) (lf 1116999921649516590) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4362477609) (lf 9150422825756193669166) (lf 4362477609) (lf 4362477609)) (node (lf 140752589652128) (lf 8191345250811324891172) (lf 140752589652128) (lf 140752589652128)) (lf 70926889590881)) (node (node (lf 88520954929301) (lf 1135024766928781398) (lf 88520954929301) (lf 88520954929301)) (node (lf 8523358271) (lf 8117206980551277395980) (lf 8523358271) (lf 8523358271)) (lf 136905372803303) (lf 3309867)) (node (node (lf 122608365609119) (lf 8486276978811053899804) (lf 122608365609119) (lf 122608365609119)) (node (lf 1695949) (lf 8781713105571002810380) (lf 1695949) (lf 1695949)) (lf 1974385) (lf 3309933)) (node (node (lf 1368103) (lf 1080950779504033822) (lf 1368103) (lf 1368103)) (node (lf 6241869851) (lf 9445804903823055896596) (lf 6241869851) (lf 6241869851)) (lf 140754200461544) (lf 1008913529384468508)))) (node (node (node (node (lf 1335431) (lf 1116999920575774750) (lf 1335431) (lf 1335431)) (node (lf 3288703013) (lf 1116987273641295912) (lf 3288703013) (lf 3288703013)) (node (lf 12839366271999406669852) (lf 90170691190816) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 70926889607277)) (node (node (lf 1812111379) (lf 1008908580441292858) (lf 1812111379) (lf 1812111379)) (node (lf 134152768102548) (lf 9150593969139103825978) (lf 134152768102548) (lf 134152768102548)) (node (lf 1099008067021611234) (lf 1622086) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 141304224686305)) (node (node (lf 8043618172539877081226) (lf 1117019164512288870) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11806492703664705568816) (lf 87970325725196) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 16846282987) (lf 3522875)) (node (node (lf 2214830105) (lf 8264979100320919928860) (lf 2214830105) (lf 2214830105)) (node (lf 647239) (lf 96766553096206) (lf 647239) (lf 647239)) (lf 132507192074417) (lf 3219847))) (node (node (node (lf 1351813) (lf 131954482479144) (lf 1351813) (lf 1351813)) (node (lf 129753983254668) (lf 1008922871206674472) (lf 129753983254668) (lf 129753983254668)) (node (lf 69825364418591) (lf 120957017227296) (lf 69825364418591) (lf 69825364418591)) (lf 1153060609606910172)) (node (node (lf 86321931657349) (lf 1116999922857476160) (lf 86321931657349) (lf 86321931657349)) (node (lf 1515577) (lf 9150620998433449492552) (lf 1515577) (lf 1515577)) (node (lf 1071984270166999206) (lf 129755660517446) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3383707)) (node (node (lf 86322065875085) (lf 6862900449926877265948) (lf 86322065875085) (lf 86322065875085)) (node (lf 9445602264933327044768) (lf 96766418878476) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 139104127590573) (lf 3260747)) (node (node (lf 123708011454617) (lf 8412670146501176623132) (lf 123708011454617) (lf 123708011454617)) (node (lf 1513271053890732104) (lf 9445723835731228196878) (lf 1513271053890732104) (lf 1513271053890732104)) (lf 137455329886418) (lf 878297595049787416))) (node (node (node (lf 109961364422788) (lf 1135014320024813612) (lf 109961364422788) (lf 109961364422788)) (node (lf 1071961176664227982) (lf 8264979109117012951084) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8657838175) (lf 1343524) (lf 8657838175) (lf 8657838175)) (lf 2105473)) (node (node (lf 10268893319) (lf 1026937276360065108) (lf 10268893319) (lf 10268893319)) (node (lf 16711622809) (lf 8855473108646722584676) (lf 16711622809) (lf 16711622809)) (node (lf 62129454227529) (lf 9445732885811436437596) (lf 62129454227529) (lf 62129454227529)) (lf 3359007)) (node (node (lf 52229017165839) (lf 1026906483658653724) (lf 52229017165839) (lf 52229017165839)) (node (lf 7896134315035445444742) (lf 122055186694156) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 132507192090799) (lf 3440993)) (node (node (lf 88255274378863047984037892) (lf 9298185919634883772444) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 134155184283796) (lf 120956211920916) (lf 134155184283796) (lf 134155184283796)) (lf 16980549861) (lf 107212853018652))) (node (node (node (lf 113811198828687) (lf 878307492533633076) (lf 113811198828687) (lf 113811198828687)) (node (lf 106114751783085) (lf 9372026949020989390894) (lf 106114751783085) (lf 106114751783085)) (node (lf 15504007331) (lf 9445804912619148918820) (lf 15504007331) (lf 15504007331)) (lf 70926889394241)) (node (node (lf 101715631349909) (lf 1080987065200279648) (lf 101715631349909) (lf 101715631349909)) (node (lf 4228243487) (lf 5903624713299868942348) (lf 4228243487) (lf 4228243487)) (lf 132506789388489) (lf 3375413)) (node (node (lf 122606218043535) (lf 9371720694350722990108) (lf 122606218043535) (lf 122606218043535)) (node (lf 1679499) (lf 8117234003248553295886) (lf 1679499) (lf 1679499)) (lf 62129856946225) (lf 3309935)) (node (node (lf 11745419427) (lf 7896044219945569435678) (lf 11745419427) (lf 11745419427)) (node (lf 14832853203) (lf 90170288537626) (lf 14832853203) (lf 14832853203)) (lf 140754200363192) (lf 1080971123422527516)))) (node (node (node (node (lf 1597579) (lf 107214061027368) (lf 1597579) (lf 1597579)) (node (lf 7315234853) (lf 954865381221548072) (lf 7315234853) (lf 7315234853)) (node (lf 139103053717661) (lf 96767761055776) (lf 139103053717661) (lf 139103053717661)) (lf 14020102025499227619420)) (node (node (lf 14161240211) (lf 1080971125435793466) (lf 14161240211) (lf 14161240211)) (node (lf 466983) (lf 9371972912422530613306) (lf 466983) (lf 466983)) (node (lf 1099008067021611172) (lf 1900648) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 141303956250817)) (node (node (lf 51129505521691) (lf 1117024662070427760) (lf 51129505521691) (lf 51129505521691)) (node (lf 11806492703664302850080) (lf 8707583855704349605900) (lf 11806492703664302850080) (lf 11806492703664302850080)) (lf 13429788193594314408036) (lf 3440961)) (node (node (lf 4362346521) (lf 9297996768450533867548) (lf 4362346521) (lf 4362346521)) (node (lf 7449731143) (lf 8560081961807954444302) (lf 7449731143) (lf 7449731143)) (lf 141303419347121) (lf 3441021))) (node (node (node (lf 4764852231) (lf 139651063988264) (lf 4764852231) (lf 4764852231)) (node (lf 91277957943850287122137102) (lf 1080987063388209192) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122610245099679) (lf 130852622024736) (lf 122610245099679) (lf 122610245099679)) (lf 70927023726687)) (node (node (lf 117110136316053) (lf 963880284506996808) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120639541) (lf 9150593983432754987092) (lf 8120639541) (lf 8120639541)) (node (lf 1908841) (lf 122060555403356) (lf 1908841) (lf 1908841)) (lf 3293453)) (node (node (lf 121506840682645) (lf 8264852999531353325596) (lf 121506840682645) (lf 121506840682645)) (node (lf 1859779) (lf 8707655913298387664908) (lf 1859779) (lf 1859779)) (lf 8855504637150434525356) (lf 3211601)) (node (node (lf 1008911880453079192) (lf 9371900838335818137628) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 14698602707) (lf 8117261028144852451348) (lf 14698602707) (lf 14698602707)) (lf 8121131093) (lf 900827138058944536))) (node (node (node (lf 1155211) (lf 878307492130979886) (lf 1155211) (lf 1155211)) (node (lf 35737416622121) (lf 8265096202707324796972) (lf 35737416622121) (lf 35737416622121)) (node (lf 70925010313249) (lf 130852890460196) (lf 70925010313249) (lf 70925010313249)) (lf 70927023841345)) (node (node (lf 7895918115861830975622) (lf 1135023663659057236) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12752216218) (lf 9150666049822886068324) (lf 12752216218) (lf 12752216218)) (node (lf 57731139051561) (lf 9445804944504986124382) (lf 57731139051561) (lf 57731139051561)) (lf 3375401)) (node (node (lf 86441664369572614550798358) (lf 1134992876326158364) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 598087) (lf 140746884644876) (lf 598087) (lf 598087)) (lf 131407411994799) (lf 3457381)) (node (node (lf 99517413499013) (lf 9150666010240467468316) (lf 99517413499013) (lf 99517413499013)) (node (lf 122609976631495) (lf 108861583835156) (lf 122609976631495) (lf 122609976631495)) (lf 16443547829) (lf 878297595318222876))) (node (node (node (lf 927837191354310794) (lf 1008913530995081268) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 105564995961004) (lf 8412670162993851039802) (lf 105564995961004) (lf 105564995961004)) (node (lf 7315726437) (lf 8191246178216592326704) (lf 7315726437) (lf 7315726437)) (lf 70926084087873)) (node (node (lf 1269787) (lf 1135030260728823904) (lf 1269787) (lf 1269787)) (node (lf 12953575599) (lf 7305577262904345001996) (lf 12953575599) (lf 12953575599)) (lf 1080992019110461640) (lf 3506485)) (node (node (lf 8191210140627843104918) (lf 7895990175650529263644) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1695883) (lf 6493974567954688507918) (lf 1695883) (lf 1695883)) (lf 70926084186217) (lf 3359091)) (node (node (lf 15503515783) (lf 9297996769550045495326) (lf 15503515783) (lf 15503515783)) (node (lf 14967070875) (lf 7305703371390492999706) (lf 14967070875) (lf 14967070875)) (lf 8523833435) (lf 1135014318951071772))))) (node (node (node (node (node (lf 1106053) (lf 878300893987373086) (lf 1106053) (lf 1106053)) (node (lf 10920940892388331929636) (lf 9298167906335885885470) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 68725987057755) (lf 130852219371546) (lf 68725987057755) (lf 68725987057755)) (lf 16980598971)) (node (node (lf 270351) (lf 1135014320561684532) (lf 270351) (lf 270351)) (node (lf 1387172460663054372) (lf 9371900854828492554298) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 7852564517) (lf 130853695766576) (lf 7852564517) (lf 7852564517)) (lf 141304358969537)) (node (node (lf 120407194837147) (lf 1080989267981631588) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114325179) (lf 84671790792716) (lf 17114325179) (lf 17114325179)) (lf 8255283307) (lf 3473719)) (node (node (lf 18144022470681) (lf 9150368772665060474908) (lf 18144022470681) (lf 18144022470681)) (node (lf 1925259) (lf 8560009904213916385294) (lf 1925259) (lf 1925259)) (lf 8657969257) (lf 3408249))) (node (node (node (lf 1409392645) (lf 116561319460904) (lf 1409392645) (lf 1409392645)) (node (lf 130304007577765) (lf 1116994970222805032) (lf 130304007577765) (lf 130304007577765)) (node (lf 9298154428528259072156) (lf 1310752) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 139105067180253)) (node (node (lf 46731190542357) (lf 900827140743299136) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564857) (lf 8855446067257749012544) (lf 1564857) (lf 1564857)) (node (lf 131407277777123) (lf 130856648556636) (lf 131407277777123) (lf 131407277777123)) (lf 9482770504547611443392)) (node (node (lf 51129505521685) (lf 1144050654123114616) (lf 51129505521685) (lf 51129505521685)) (node (lf 141300197695665) (lf 90169349013516) (lf 141300197695665) (lf 141300197695665)) (lf 139104396091627) (lf 3227973)) (node (node (lf 123705863954589) (lf 7822320292945868685340) (lf 123705863954589) (lf 123705863954589)) (node (lf 13893165199) (lf 129751902421006) (lf 13893165199) (lf 13893165199)) (lf 1666398940121808978) (lf 3441023))) (node (node (node (lf 10134610055) (lf 1008900883859898412) (lf 10134610055) (lf 10134610055)) (node (lf 131403519221903) (lf 1080990361923141672) (lf 131403519221903) (lf 131403519221903)) (node (lf 9371954918371161129118) (lf 8781650066171335786528) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304358756543)) (node (node (lf 7822230220957683957892) (lf 1080973874818842696) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8120639529) (lf 9372081013107238862932) (lf 8120639529) (lf 8120639529)) (node (lf 66528037642343) (lf 129757271130206) (lf 66528037642343) (lf 66528037642343)) (lf 3424537)) (node (node (lf 990879889489084556) (lf 9371657643955939688476) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1630279) (lf 129751768203276) (lf 1630279) (lf 1630279)) (lf 69826572574823) (lf 3490135)) (node (node (lf 15235063971) (lf 8855446047466539712540) (lf 15235063971) (lf 15235063971)) (node (lf 6241820693) (lf 90169885884436) (lf 6241820693) (lf 6241820693)) (lf 7852564565) (lf 1035935126880305176))) (node (node (node (lf 1206988891270258692) (lf 1026927929101942830) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 35737416605737) (lf 9371972904725949218860) (lf 35737416605737) (lf 35737416605737)) (node (lf 140752589668572) (lf 129753378816036) (lf 140752589668572) (lf 140752589668572)) (lf 70927023743041)) (node (node (lf 1261038683667218452) (lf 1035945575126450262) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4362592315) (lf 6493893502061884063756) (lf 4362592315) (lf 4362592315)) (lf 132506789404901) (lf 3162411)) (node (node (lf 88521357582479) (lf 7822194192156302082076) (lf 88521357582479) (lf 88521357582479)) (node (lf 15570903238) (lf 8781650055176219508748) (lf 15570903238) (lf 15570903238)) (lf 9372026984762365821102) (lf 3178861)) (node (node (lf 1026915284114751620) (lf 9372080982320913285148) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 999917328870719638) (lf 9445723839029763080212) (lf 999917328870719638) (lf 999917328870719638)) (lf 1693423836756607032) (lf 954848892238331932)))) (node (node (node (node (lf 1597573) (lf 1026927928028200990) (lf 1597573) (lf 1597573)) (node (lf 3959808045) (lf 1008900880973791272) (lf 3959808045) (lf 3959808045)) (node (lf 68725987057693) (lf 129752707727386) (lf 68725987057693) (lf 68725987057693)) (lf 16846119099)) (node (node (lf 401421) (lf 954865384912748602) (lf 401421) (lf 401421)) (node (lf 134702322458773) (lf 8412724206189379584058) (lf 134702322458773) (lf 134702322458773)) (node (lf 130307497681061) (lf 8707908134668730171440) (lf 130307497681061) (lf 130307497681061)) (lf 141304224751857)) (node (node (lf 8043492070650799079562) (lf 1080990363735162982) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1581121) (lf 6051252709085342334988) (lf 1581121) (lf 1581121)) (lf 15906726115) (lf 3391803)) (node (node (lf 4362346527) (lf 8264952078723155656732) (lf 4362346527) (lf 4362346527)) (node (lf 15906480269) (lf 8191093037137563779086) (lf 15906480269) (lf 15906480269)) (lf 141303419363565) (lf 3506553))) (node (node (node (lf 303109) (lf 126453166161960) (lf 303109) (lf 303109)) (node (lf 129754184655012) (lf 1035937872303685672) (lf 129754184655012) (lf 129754184655012)) (node (lf 69825498701911) (lf 129753110380576) (lf 69825498701911) (lf 69825498701911)) (lf 139104664527069)) (node (node (lf 83418980840616371656237060) (lf 1026927930309902400) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1564823) (lf 8855464086054305038408) (lf 1564823) (lf 1564823)) (node (lf 131407143526599) (lf 120959567364166) (lf 131407143526599) (lf 131407143526599)) (lf 3326211)) (node (node (lf 10478164982626875817996) (lf 8855139800492854706200) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1153027620231119024) (lf 8781388846397831544844) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 132507057823949) (lf 3211591)) (node (node (lf 106113677893785) (lf 9150485866255372320796) (lf 106113677893785) (lf 106113677893785)) (node (lf 794697) (lf 127552879132686) (lf 794697) (lf 794697)) (lf 2056419) (lf 878288798956634136))) (node (node (node (lf 13490135175) (lf 1080971124496269356) (lf 13490135175) (lf 13490135175)) (node (lf 1071961176731410598) (lf 1117024657037197352) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6510338141) (lf 8191147092427720228900) (lf 6510338141) (lf 6510338141)) (lf 1153061709118423230)) (node (node (lf 5838725143) (lf 963886881576763476) (lf 5838725143) (lf 5838725143)) (node (lf 16711622837) (lf 9298185957018279116896) (lf 16711622837) (lf 16711622837)) (node (lf 66527500754985) (lf 140753058660456) (lf 66527500754985) (lf 66527500754985)) (lf 3277083)) (node (node (lf 18144022454287) (lf 900805692213231644) (lf 18144022454287) (lf 18144022454287)) (node (lf 127008023060679) (lf 8191246158425383026700) (lf 127008023060679) (lf 127008023060679)) (lf 110620845065368920025317422) (lf 3342685)) (node (node (lf 55528357437477) (lf 8486529180390187106332) (lf 55528357437477) (lf 55528357437477)) (node (lf 120960574963860) (lf 8117360107336654782484) (lf 120960574963860) (lf 120960574963860)) (lf 16712114405) (lf 1144021517937393688))) (node (node (node (lf 7527046286980775231620) (lf 1135014320159031342) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 62126769446953) (lf 8412724199592309817390) (lf 62126769446953) (lf 62126769446953)) (node (lf 6913040483) (lf 8781641061171104284708) (lf 6913040483) (lf 6913040483)) (lf 70926889590849)) (node (node (lf 10268893333) (lf 1144031966183538774) (lf 10268893333) (lf 10268893333)) (node (lf 4228341807) (lf 8559928838321111941132) (lf 4228341807) (lf 4228341807)) (lf 132506789404873) (lf 3326251)) (node (node (lf 87421577519247) (lf 8855211860285916020764) (lf 87421577519247) (lf 87421577519247)) (node (lf 1679555) (lf 5682263785514463297550) (lf 1679555) (lf 1679555)) (lf 62129856946281) (lf 3162479)) (node (node (lf 3154452519) (lf 1116979577059868702) (lf 3154452519) (lf 3154452519)) (node (lf 6376087579) (lf 6493974574551758274586) (lf 6376087579) (lf 6376087579)) (lf 1153058410180968632) (lf 1035913685531148316)))) (node (node (node (node (lf 1597575) (lf 1135014319085289502) (lf 1597575) (lf 1597575)) (node (lf 3288702989) (lf 1026916379263352872) (lf 3288702989) (lf 3288702989)) (node (lf 139103322218709) (lf 8117306070738196004896) (lf 139103322218709) (lf 139103322218709)) (lf 70926889492573)) (node (node (lf 10134659219) (lf 1008913531397734458) (lf 10134659219) (lf 10134659219)) (node (lf 1098979476296204436) (lf 9298167921729048674362) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1062977070778040484) (lf 122059079008326) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 141304224686273)) (node (node (lf 1286173) (lf 1135033563021803622) (lf 1286173) (lf 1286173)) (node (lf 11806492703664705568800) (lf 8117288045344570212364) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 1941613) (lf 3350935)) (node (node (lf 35736342732825) (lf 8412553052910864777244) (lf 35736342732825) (lf 35736342732825)) (node (lf 778319) (lf 96766553096206) (lf 778319) (lf 778319)) (lf 141303419363505) (lf 3375485))) (node (node (node (lf 10000375941) (lf 136348770959400) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 1026937269984591912) (lf 1433647) (lf 1433647)) (node (lf 140202833862871) (lf 122056528871456) (lf 140202833862871) (lf 140202833862871)) (lf 1139548161054703836)) (node (node (lf 99516339658901) (lf 1135014321366990912) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362543157) (lf 9150666034429723279432) (lf 4362543157) (lf 4362543157)) (node (lf 1044962122311188646) (lf 130855172161606) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3178765)) (node (node (lf 121506572230805) (lf 7379409283991684235292) (lf 121506572230805) (lf 121506572230805)) (node (lf 1153027619828400288) (lf 8117360102938608271372) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 130307497500845) (lf 3293515)) (node (node (lf 864779649745649816) (lf 8855392004271011168284) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 5839167571) (lf 8707908115977032499214) (lf 5839167571) (lf 5839167571)) (lf 2007157) (lf 878300893584719896))) (node (node (node (lf 13422870660) (lf 1144021519279570988) (lf 13422870660) (lf 13422870660)) (node (lf 1450033) (lf 8412616112101741101100) (lf 1450033) (lf 1450033)) (node (lf 6510338081) (lf 120957285662756) (lf 6510338081) (lf 6510338081)) (lf 70927023841401)) (node (node (lf 14429659287) (lf 1035944475614822484) (lf 14429659287) (lf 14429659287)) (node (lf 1116998273120764056) (lf 9150621013826612281444) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 62129454227497) (lf 8707908158857985982556) (lf 62129454227497) (lf 62129454227497)) (lf 3440927)) (node (node (lf 52228882915351) (lf 1035913683047612444) (lf 52228882915351) (lf 52228882915351)) (node (lf 8486430125394151096454) (lf 127552744914956) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 140203907735783) (lf 3490145)) (node (node (lf 88255274414894044026257412) (lf 9371972895929856196636) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1540282755446358038) (lf 122055723565076) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 16980549845) (lf 774704907143184412))) (node (node (node (lf 783713206178758790) (lf 900827139937992756) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 132503030849709) (lf 8412616116499787612212) (lf 132503030849709) (lf 132503030849709)) (node (lf 15772442787) (lf 1441840) (lf 15772442787) (lf 15772442787)) (lf 70926621089889)) (node (node (lf 12416393365) (lf 1080987068958376032) (lf 12416393365) (lf 12416393365)) (node (lf 8523341871) (lf 6051198665889813790732) (lf 8523341871) (lf 8523341871)) (lf 136904835899593) (lf 3391797)) (node (node (lf 122608365592719) (lf 6862972507520915324956) (lf 122608365592719) (lf 122608365592719)) (node (lf 1695939) (lf 84671925010446) (lf 1695939) (lf 1695939)) (lf 8657969263) (lf 3342703)) (node (node (lf 15503515811) (lf 8264979101420431556638) (lf 15503515811) (lf 15503515811)) (node (lf 16846135515) (lf 7305649328194964455450) (lf 16846135515) (lf 16846135515)) (lf 2056315) (lf 1116978478823964700)))) (node (node (node (node (lf 1335443) (lf 107214463729704) (lf 1335443) (lf 1335443)) (node (lf 7315234829) (lf 1008908577555300392) (lf 7315234829) (lf 7315234829)) (node (lf 9298167940976811344076) (lf 96767761055776) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 14020102025499227553884)) (node (node (lf 945840594210685075) (lf 1116994971498381370) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 466967) (lf 9150620990736868098106) (lf 466967) (lf 466967)) (node (lf 1892455) (lf 1933420) (lf 1892455) (lf 1892455)) (lf 141303956119745)) (node (node (lf 15944730714125) (lf 1135039060579942512) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691323553) (lf 8781370831999322030092) (lf 106115691323553) (lf 106115691323553)) (lf 13429734148749317144620) (lf 3522881)) (node (node (lf 6509830169) (lf 9371783744745506291740) (lf 6509830169) (lf 6509830169)) (node (lf 5302181903) (lf 108861181181966) (lf 5302181903) (lf 5302181903)) (lf 141303419314353) (lf 3539325))) (node (node (node (lf 1171591) (lf 878297596391964716) (lf 1171591) (lf 1171591)) (node (lf 97318524477583) (lf 1135030259721961512) (lf 97318524477583) (lf 97318524477583)) (node (lf 140202699579551) (lf 8191345248612301635616) (lf 140202699579551) (lf 140202699579551)) (lf 14093889002893577404510)) (node (node (lf 117110136348821) (lf 1008916277022687304) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362543145) (lf 9298167936022699835476) (lf 4362543145) (lf 4362543145)) (node (lf 62129454243941) (lf 127558113624156) (lf 62129454243941) (lf 62129454243941)) (lf 3326221)) (node (node (lf 121506840682637) (lf 8412426952121298173980) (lf 121506840682637) (lf 121506840682637)) (node (lf 6778691657) (lf 1146892) (lf 6778691657) (lf 6778691657)) (lf 9298240007368015970476) (lf 3244369)) (node (node (lf 1008911880453062808) (lf 8265105201110486532124) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 14430134419) (lf 87970862596116) (lf 14430134419) (lf 14430134419)) (lf 8121131061) (lf 954870333587488792))) (node (node (node (lf 1171595) (lf 900827139535339566) (lf 1171595) (lf 1171595)) (node (lf 3288719401) (lf 8412724198492798189612) (lf 3288719401) (lf 3288719401)) (node (lf 8657838113) (lf 8781541981979301953572) (lf 8657838113) (lf 8657838113)) (lf 70927023808625)) (node (node (lf 1253401) (lf 1135023667417153620) (lf 1253401) (lf 1253401)) (node (lf 16778772667) (lf 9150666050922397696102) (lf 16778772667) (lf 16778772667)) (node (lf 66528037642313) (lf 8781713156148537688168) (lf 66528037642313) (lf 66528037642313)) (lf 3408169)) (node (node (lf 86441664369572614550765582) (lf 1144000075715117084) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 7047028807) (lf 8191345237617185357836) (lf 7047028807) (lf 7047028807)) (lf 140203773452463) (lf 3359079)) (node (node (lf 125906229502117) (lf 9298239962830412316700) (lf 125906229502117) (lf 125906229502117)) (node (lf 122060220809414) (lf 120956211920916) (lf 122060220809414) (lf 122060220809414)) (lf 16443416757) (lf 878300893853155356))) (node (node (node (lf 7600842271574514024582) (lf 1026927929504596020) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131953275027628) (lf 8486457139288823463994) (lf 131953275027628) (lf 131953275027628)) (node (lf 59930430971941) (lf 120958090969136) (lf 59930430971941) (lf 59930430971941)) (lf 141304359002361)) (node (node (lf 32437673631771) (lf 1135030264486920288) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953575583) (lf 81373255860236) (lf 12953575583) (lf 12953575583)) (lf 1117020816129425608) (lf 3522869)) (node (node (lf 8191210140627843104910) (lf 8264925057125391384604) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1794243) (lf 87970459942926) (lf 1794243) (lf 1794243)) (lf 7584194665) (lf 3391859)) (node (node (lf 1035923583015338118) (lf 9371783745845017919518) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16846119067) (lf 96767358402586) (lf 16846119067) (lf 16846119067)) (lf 8523833403) (lf 1144021518205829148))))))
set_option maxRecDepth 524288 in
private def p23403 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d723a5c79b0efd1cde3cd87988e6b1e6c3ad470f8f361c3a36ac7a30da91c1e3c987068d571e4c35547338f261dba2d3c7810b4d0fc63a583f086d71cd41b547318e660daa384c73706d51c1e398836a854b1c2415247058e0e0a92381c70505491abe38182a4800b1abc00246ab8d5600126cbc13100d60dc40874d878d3a361a6a6c2f71b2d03661df80d889d313a46a6463980c218e2088c06102210436030810c82270184089411580c204521acc33906b101de02f807680ff017c03f410f80c2043a1e1c33b078501be02e806e80d301740344ce78b92339a1aac33906a911e619e847880f3017c03c406d80ba01b2035c05d00d501ee1d6807a9afb047c04a8d7d00cd37961d283889ba30fdc6e84dc381e6370a6f1c0f900a537860798dc49bbf0db41bc84209bbb08fc69c4775847e0aca3a8c7510ee9376e1928dd49bb300ec0f34dd5808237526ebc31f048a0a026eac0430565368602e838d1b41342e28285508f070d0c3c1851e80b701741c6813f006201aa02cc059000e016a0f5c2a50b4e342c38141e583d600340f2407b80be0124124807a9ba70b2c16880c082df05bc1594dd187ea16d26e7c2d105960312385c2a50e421c2a6d8c6a51b621a9a6e6c5030a0211c425d4dcb9b962c4c583811d1681372e6e5811b0252300a6e5cc2902462fc235cc7950d7136e619d83888ee722b445c866111691d363a687730e511826304864e8dcf36e43734dc9854e093a6e3c47b03d1371601f8dc38066014a6e0c30505c12e7e1ca8b9e9b7f06ec0dc82d1065d1a8e07b80528bd717ac351477f8efe169a01bc037026a02640634dbd802a079a6ddc6a112dd1b663ac86d8828301740a047698ed21e5439e47558f121d52366c6cd1b731e4c3914db781f60aa412747458f161d126dac03f1a4536ce01f803100ad144e28a85130b6901f602f807c99730e641cb8cb89b3f11946cf46498c92111a6d8c5cd0c6d36be30382de9b5b0cf42da4dab85a20cb26d3cd1f0ecd325e0798054973f0e6c5cf8da7072e36a40b58c969b5302446124da787362e7c1c98da49b4701746d14da580be368e01f80789b4304fc03546cf8ee61b3a6cfc645088d36761918329056533ee67d85209b3732f422d8c369b33059c0b482b28edb07c467044498ea21db2222c44906f2111206cc0d907c135161838d449b2f17e432c854b0c81365605b8d93859a0a5239cc73906d53646392873c9b1f0c1416e4d8d86020cba37fc6ff0fed361e27c86f0972b2cc40428b949adf0e141be84471b0e11023d0cd6f0f41362e3ca87689b130b546874d8780c2017c17f80db02f13616180868b0669360e07f82da95cf1e8c3d04863811a2b9a423c863041e211a6c0c1b3066535fe04a81008e4b1e543924d7d820233f435b4d7b87760f8a35fc6bf0e2e1cb237cc78b0df135e605482888e1b1e8c3864d5982fe0a22493c0a50efa0a2247cc91b124e199447c4d55857a3552490c5d51ab1240648086770cc224823a1c5bd07ae17a46b787429aef06440398b848dff1fac33687fa8d671acc37f4d7583de357a6b9c2cb1ae3176414a4d6f8f461e126afc2c71abd35b66ad820a8dc71dec3714d6b8a6618d26b4c71d0f131e2c3c4490191ea197c4804d678d621e3a6b2c55b04a1358e0308d4e9ac318043184d5f841635762f48d5b8dc61dec3c64d598a5a18c26abc2c70b7e07346aac5e9050e05fe37b878682f705ec157817e9aa72eec0918bd48e3f1acc38f4d5188e21252363c78b0d8d353e17d82dc8ec71dec3b14d4d8b9e351c15485ee9a97174c16785ee8efb1b1407246b58d6a1df42d34d499a6e1b0a362c6f70d89351e23884b68def1e6c37b4d458c16193a380c6b50e020a926a1c3130416350638e86e18f161b823afc7a30ebd34fe363878b0e391de63bd87788d930b1410580e90dc61dec3644d3d8c0216d2365c71906251ac635886ca9a77182c2da4d378f461d0a129c6010c99094612882ad04a502b669b80ac9a7307140ff4d378e521b063b986c08c730fe408746358c7216a431a4d358c0e0b8a24ec5d70c6d125e0fb847509690cde24b85ab09390cce19b82a7066534ce2ed84948d1b1a34180864e827704ec698c05d006e01aa193c32706420aca697c05d04560e3c01c806c8f071dac393c7830e4d05061c68037028201aa378c2d30be90f5611e82a50de21e2c382435786720d5a1e7c3cf0b5a0f52696c5a90b620f32695c22500d934a605e83d09a4f0b542fa4d2585aa17ca691c05f00f534860fd8d1d88e212d22c0c5811a39347e3c986e69a3b11f428f4d1b85960cc268cc7730e991bb6242802f06851ab635686ec9a2f14341c441d7805e0d0c0eb8d158e561b6e3a886da9a270c2415946e98f2a1ba2688c50b04720842687c5cd0be1343616883349a171e6c3bf4d09802a003402b4d078aea147a682c5090a3d340e15286f50f461c02680c2fd04a933de186860119ed33fe07882b299fb1e4c3664cfb8eda1d4435e4cf98816170c30e47578eb21d5a1ebc3b707ad33de21d86830c9d02d605880b5004933d61838cf38c160b82678c2d1035e03ea0c9c2eb03260c6a677c55f19db07ec25d4ceb99d62b7c26b8a4899d712fc2628a4e99d312fc237848899cf0adc0e9828699cb035c1f04a6d85ce0ba45364ce3856e0c52670c46f0945) (ReplayFast.packedGroup 6 0x3ba61cc8e111b223a32773c2f10e153b9623784a49bdb00a41a0450788de11f42838ded19c1149e1c583830a4e109a771c0db07c13a5e249853a853f0aec74b40eb819e0f5a071c0eb053e038a770c2bd0bcd3b7e3c885e89dbb192425d4cbb86ba32ea76dc455198d3b666ae82049daf0c047684ed59d160a2a769c4db1abd07ae23781ea9da30b441984bb781ae0f8a5c9c17f05152e4621d830d0ca128ce5198b9108fa2e4a519c481090a2eda517c2c901961c0a271c4e31466131c5174cb586ba32d2767c1c316453b36067874287ab07cc1ea40d181aa03440124ecb805a3b2623e83630685163e2c78e929ccb2c8c0428b8a895f12bc1ac4d4185d209740f78d40945b2ebc0448c828ea72b9c3a944d589aa28b255ac5bf1cc9276626789d895631c343cb44e389c2132c55a44c98992137c2718a48812f00ec04b80c289ab2ac476484e309aa2912764cab1149e137456e4ab189be139426c8a42945b28b45588aaf09b62ada558c4d709c22ac2516ca311466134c51644298a0a0e64383442388460dc42144dc18c0e37026ffc0311cb90c160898305021d33ee67d80668c7304cc31c474f87da37fa368c6d10e9d3b1e35b80669d8b0d043a684149d870ed4760ce6f0e7934a607980331a51058e0b1810e9bf300c46fc8db49a830afc6a04e5d871e397275fc3ad1b693af601f8a529d7707c426282089d73078c0f384f31a95150e2d485f08a7714ec1b985429d6f15640fd84b48d1b180421b868c87fb0ff40884eb5804a07d41594d418416350418d4d1383f6344a759c52f1d6313d424a4eaf85ee1902756c4c119c1092e125816900f93aae1b28045095104fe1c6813f08413aa62df85e89d4f17fc16d4ea583660cc270bc04b1c2d3a8e2fc86409d431a04185855b04a53a7e17683169d3b16a42d6843707c20abc3274e9b8aae194274cc5d91b293a5e05480e49b8304146e04aad955a28cc51784c114592ab674b84db099e2ab274bcab5098a2ac274acd69062d3a4e286853e9d23180432743a987e60ea41c44e8f889e0ed2746c4590aee0ed2704c44f1c11101e1da84070a391d6601c87589d171b8c37d4e87840a3a1c2444305860a36ba744c3830a793a1e39a86de9c530e0c2104413826a34aa1b5c36b1a32104a301c5430a7a180c7144e85844e0a0a741c3ab02d601e2740c7070e7539fe10d8bc483ab070c0ea4e7d811a2d1273dc3fd030139c62ee8e70812f025c1594e798d460aca68acd1503a9160610c85809cef394473ac17500f137de28482191bee147a739c3ab00f139c60ef82929cdf14243984e6d9b460c246da4e6b875605dc6d142118a1208641084e69828a01aa09cc031027201aa733c3c71c221d342294e65857a1792731c47d0f051b9e3738342820302540804e618c160c1c3264e11805a384272fc3ab02e6368a72ec22900d9341e2428d069cb300fc72c8e509cb70acc72cc0f71b89341e2828d068b0314242c04e5787de39561d087069ca700fc7298e2c82e3026401281c5056605c412180769ca301e47288d229c570d9c72745119c56019a1e4c3c90a21394e03c8d2301ee03bc728c3090ee9393e01a8780877f0efc1f1445388a63822726c2371a45392e09b8e498132044a723c3890226183416f409b81360f741e14e4583b60092080c15107de0402721c50b042139061d6807882df05c40b74e3f860e182c16f4e3d81ee375271dc7010dba082a6f2c3391bc912a61d284a89c7300c4035422b871e08ac01c806e9bcb14346f24e378c5a343a710c5d31c4138d601a80569c6703042ef80c29c6305ac1d58da49c5f0eb403d8d991b4938b601f8d7c94a70eb45294e2b8d7e0d0a288c5111c53143c2da4e278182030c2ef82929c4b37442da851107111e6e02f83ad0b1a1434249879a9c4713644ad4e21859e17c200fc01f03cd37666ec82948f371e6c6dc4e1f82c201fa70ec7610e6a12226dcc38b0a72189e31786271ba236e42da4e1b860636ba6bfc11f1afd38661d68da29c2f0e9c691435f86be384a70ac38b0c5a14e2709c481068538461e383408f47089c3d14653860e182c3294e0f86da0dec29e43bb87760f82706c50d0b2214f2705c03100d91b3e367836a8f4700d42c8827f1bae0a0c1208e070f4538261f584149c0f03e467f4e05817e0a52701c039044a01a2700c0050e5937fe04a81210201183e3078dc082c7058c08982df1b5e16c42d483d1084d37f62ed849a9bf7070c1084df986da01aa6fbc7070ecd37d635880e89be337c41084df39baa014a6f8c6ef0e7137be11a82828f37071c3cd4ded8e961d826f5c35b00ad37a60e280249bcf0cac2cb82809bb71c543d54d9f8256009c033476f87fa1dba1a2c3c7068935f601a80529aab03cc0294d2b8132043a694c05319c70c7c6ed4cb989ea0a0a529c2471a451dfe1f7877e8f47376c02940f581da03d4159479b891a129c23c47998472294a3cac3a7009601fa255c4ab03fd1e4e1098282895312a41ab478b874e012c03c4781807e015a3bfc0271af91dee2df8d548edf0ea46cf4649875219223aec5df1a511d6602e8d2a8e430b9c6714717872a32e238ac7210e291bce39086f28dcb1c8437247038f161c0a002c71700091bbe38b86ee8da31c5c36847318f2a1cc21f8c75907e11d1e3ac87468da71d64369475b8ef6)) (q (ReplayFast.packedGroup 6 0x16146e3c509186a084400081c11b8e1e0a61ac6eb0e4e30d27c2c2ff065905be1d68e1900f605bc7bc4dc9855237227c1c09118ed3df62428d0482eb0eac6da8da3008e39ac018803f00be36dc7be81749b6f0eac6da80471cd636da7c0c3ab1b4639ac0ba4f7f807e3d8a6adcd5b0bc93df67bd81f503d10886017848504421e0a7bdc0f7006202dc0598e3906de3ad27bcce6d02fa368a7bbcc3b012232127b9ce1119813d061c68f409ee300bc7094ecb86ce36ca73cc237183131e65988091162530be1098782963b05d40b78e788f032d6c5aa8b0b0a0a3d7a351c0d30565160625483a70d462c740188db50f020d942c08c79074e36d4018878106ca30bc2c0c581046e312c6d3c6ed0e561ab460cc509043a37ea2c0c091046e161460c847d0b01306611b8f751831160628482190b0200043c14b1d963a2cd425486a30122369a764c5130ad5369e58786ed005e12140ea872a9a0b14143c146a389521a8c63b8d05185f02446174d05874e36d411b8db306ca368c736803500be16147648d0502ea0aa40e2804d1be602cc0f4847b0122369c39584490db5369e1a180010b0230e2682cdb306ca34122c0c5811b4e0842764c3a71b4636cc1b2803500be34147648099009a05ba764c3a71cda368c73cce8d02f9115e22b8d9a9a0b0244682872b0892160461c4d0598723b2c5e046a38d462cc259ec39708ae0ed2351cb3d1ee105d601a803f02ea39e20b7c035007e1a8c0b74b3d806a34143958b3d06ca1e0259ecb3d1d9200042c087671a3e3dcc1084d059a0a0d947274d058892160459ec0911635075611084490a12075436dc2191a09075635686db03aa09846fd4b1d963a024459e4413813200e402f836f06e2009420981c502dd05ce1d5803f02e53dd611085091eee3dd26d4c3f9084d12a61ae84a91b5231ea683c2390432341a7bbcda71bf51b3e1f786cf0201114e09383c708a53db61fc8110895312a47b64d079c86369c6834f75890a088428f44a9874e0d6c0258357095a12a479cc78b1e72385a7b9c2371c2d3dc60488b1c9edf02445874f6d86b60d8c6d98b1b01222cea725c7330ecd39161fc8e4a83c307847224f5183ca35cc141401f8016007a146c28d03c939d60a58f51028d011e0238e749ed701247284f6980961e2c0b38e509ecf05840884527871614ec2938540977f30a40958bbe98bb086c62e4f4d848605a403b46cd9c221b343a74cd387320e5c6694cd99c2e090c11f83651e7931be637848119b131261958ca2986716447a646bf9c221afc6cf439587320e546194c47989211546234c439886113c62348d18386234261acbc11c2230d272cc3a71d1a39627b2c03f00663d8e1b38056982f305c6218e438386390a712c38b1c493d161b68f449ec30e5c7afc3ef0e0d39561f5850b1ca93a5e2cd8e969ebb0eac01f8e769eb700fc01980569eb30e645f14f5788f614e27aac3ab02e705cc03c416b875605ac03e4f53801e008c0f14f51813204527a7c5dd05253d36123827e9e97175424c4e8d81de371268ac0d301f523460178d1489c70e64746417f857a05fa232c11711a105b6232816c899313242714e858b363a12752c2cb1d493d262de85e686bf00bc1af4345805a0d122b4c2ff0ad1152625f85489e470af47914eeb806a3baa480c2f3120112be1d284ae9d530af47544ea785e63a9a125c3ad04951dbe0b2876e8edb13143b64f478d2236226bdc0d71af53d161bd853e9bb337640f24f43806a079a7a0c1171c71341e1108d069b2336441da4e67824e399a79fc05700863cf67038058992f00cc64b4f3b81e635f279cc309049d3cde16a85f09b5b0d7437645ed8166009208cc33b1b59040608c81008ac717442f645158aca158c18685150c1f10ec327410b8216183a68acd1506853cd61f58e548ad306a476845638ad20dec2b1417f9e4605fc55a4de981320432026c339009a37a230ec5fb0c39186e2e085fb0a32186a799c06100ba372a075c43101d53cc602e805f1e5f2d040428ba29b27177c05e8d9282b302dc0ac454983e615246704d6f870a0df46b781a9088d3cb62dd84db1e570b1c2f24f298a8a1902782c2f31e093c9e06680e49e1716fc7854f258b8a0a22791c5bf050d3c861658f1f8bb20a4a687c69305a6343a78ec41b08d93c6e0398b7e95e32bc40438b1c9e3302dc07d4f17816e050a770c5bf1dc13c5600d800903cd3c4e2a586670bfe3aba788c5fb05b53c3e18586509e1b17e43214f0b9ad23b82784c7191e0f2b9c3204d3f9a7e038a3f7c4cf0fdd2eb602e8bad167d24062ff864282ab055460648f9920223e2782c5ff0866190a2f9c5d30be53c0e17f83309e030b3c14a45f3859e17ca61bc2cf0ba60a4a5d6c05f11bb02145d048d18fce23f420888d082b3018402e88dc82a305645c08151175905660ac814f186d23760a181b1029202dc1c28375059a0a5474c85df083d1fee0908b0a8fcf1f9c206840f11b91f9e3f3840b0ff5365e19c833b176d191e0b081311b2e01ac009836d00f105b6323816d088d3bfe158824e9dfb349c0294efb8386344277cc3810ad53bde16682909deb011402b4ef3807e37e40d180769d033a041da4ef18ba636526dec0071b793bbe2a787778dde1dda776c471096504e61c681388953012c2544eeb838a078a744c3711d11) (q (ReplayFast.packedGroup 6 0x33ec3b3876b0e0e1c9c20483408d73237475e86b9043e0a9e1ad88dd007e38c466c8de100ae002c65882a718130d7465b42a78a0a00a41ae8caf17ba0a9c6498c0899630d7465846b991ba1ae471688dd1992334e01f8f4d1c0e08fc668c281035201da664c6b911ba00fc7a68e4f09de330c69c8e06998700fc3a8cf4d0e6308fc70346b991ba3af410f88dd1c62336438b86b918d233242c186ed0e4e1cfc65946b991ba38c438b8029190215c42428c63196618f40148c81090a15c428288dd007e1cf43a0873b0d72362c39287310ea2395c033855d06820fa42a881170c260f1411b8db500ee0db40b0842717f532ce22a83b498e7121423e8c72991b121423e8c7087430f7c06e436b87420daa360c6170ab914766de8e34815f1ca436080ae88a300d4399436b8c2e141422883eb1e6a0dac3b3833f0a0a15c428e4c878a12153c2b687829907121423e8c588abb15c42ae4c818ae2341263dc35d1965310e2428c64975f0d8c5d74ba986ba2ea260ecdaf1c7e1a92399c3651de91cbe376872b0d5a153a04bc0f5012d153e73c828086d307e475a435580960d52111c3ef06d100063978c850e5e000460e8c4b090a088c01f8c4306b60d8c1ae8c8318f60e9c7558357190e127c2b983990a0a147c3b387331c9a153a621c223090a00fc0148ccd0dda321c39583ad0d5a310a60ec001043e32343978001183a2f3435f8c7f19a200a40318e31132232046438505199a324c23d8bff054e08cc00f4c1d99863072668c08d183d33362b98d04983b00040468c1c998f14243a64c1d8e5e3072661c0f31c59324e08f8e571d8d32361ad8e4e991700fc68f80351c62366a289c3830786144a4c8c03f1a3e38ba497cccd0902319a0dfc0a1037e24bc6b980a91321310e73c8d2297d704cc7b64bd1827a108a5cfc33d038e00925aec3f902292d562ea849a968f1e8432047538c861d4c23045a78732169a553c2cb05651d362bf8e628e5f023c00046db80960e9c1ab86d19c2e07ec79c4647875a05846d2455f807e01da0b4c55b0abe13ea000c169082a0002001c0030da21d3a2d3c5050a9d10561ad8db2869715cc7be424b889e0846708874d0005011e284878280070fb41e3812108290006023816904961b6c718803100b6191c0008c7f1902000c2b98c8680070c0c39d8bff0422321a000c0310c8e000c71885850b4e3324606839904720fb400040038062191c02d8aa70b0a38c4669803f1986302c28283ef0432341c11c8f611cde37c4630873b0e5e1dc40018e2d1a3e0ed468580f11b3610bc1a58cae954f016c7188cbc8db7092c718805b0db6324c6468c8b18863dcc6f08bd08db7016c7188cc1198e113c1cb86db076a15ec66846db8e7a1cec3928e551ee637845f54639846e369a000c2190a12161473787071be21cf43b3872300020ed431c86da8b4f0e5c2d348d19d820c0a125c031007e01ec12587819c0e014a31cc40b068112b611c83698a16070c6f841bb890208544684169808e06ec1ad836306ba2d5c5a5803f074e0d5c3c584ad02d23cf20ddc1bb16690c0e1cb8e8e84a71a1412942a782c218e20ddc0471c622d1c2c281bb06d20c0c6f082a686d306ec5a38585008e38c401f80351a3e38b40798dc700ae0d947178717054f2bfc5aa8b531a2238420ddc0471bc22d1c2c2803f03760a9c1d68d23046e3dd459342a78b0a2d6c1538b26860716141b4839704422caa0ddcb47008e00fc01a8e2d1b8e015c1b28b9f006a00fc02b8e3101e2347c02f8e2f1bf6369403b8377046606ec7038eb51dd6007c2ee829483770de42c282fd06160c0c0dd844d03620ed47b38780837706ec70e81e509ee13d455386a716ba2d5270ec37906da364c74c841e9bf700fc68f8d990356068c6f182331dd5378e6c982951b93176421147818f021cea553ca3d04da2a9a5aec45516b9371e0238db79c5a03c401f8d1f006a38c47b18d9b80be0ce41d38e170f1605a46cc8eb503f6364606c83589a3f00d46f14d11889e364263cc2fd065d310e72a8722986b1a8419947618ae61414242821d0f05169e22783eb1d850fc61f885a68db7142410c85208b031cac3568dfa8abb14142904555826a3922251c46f1c3a128a254c74b0ec21db2209c33906cd011e254858118f23ddc7c18047183908461f68428808f3e0c2c280470422305461e82a78a0a0882108c0470b0a3e0c75f82371eea30520b7c3cd0189011e2c28f83007e35f40b78395054e011c0188dc9046e161401f805f02ea03ec0a0841306da0ddc71c806d016a084c0e085090421104e01f8f79026a104c71c4175855e3bfa023c237007e017c1d58e6b008e36dc7bd824f1dd6084c2ae8174854f0e542c28031007e017c6fc8db500ee0db41bb83ab01a601b410982a701f6050405a81c10a121554108c2111be21ab437487410ee20ed46218d9b085a15422aac23918610a9e0698031054e03dc0be8139020630d401281c11a2230f20b7c03f006235f42c283ad1d7e386411b80d30aaa05bc7bc80fb02720b3410c8dc68aab3b2c70c803f1afa034c03d85551f0203ea2aacebf075a00fc0188d7d00be03dc16682d5046e155403681e3071a070461a82108aab08dc2c282131f0e0e341f985550abb11ec28486db0f061d9c0008d1f042115560f48023071215742aa84fa9f0f) (ReplayFast.packedGroup 6 0x6f603181b79bfe2cfa0b0ca631422133c53240dd823e300a033cbf90d9a3182031c0630a3e327a031c6b71bc21adc14b806306ce1e2c0b380671916086c62a40678d6e0a5c03183670f16059c6458e17046e05847188ebd00ce3d640db40678f16059c64580671c2d018e35b8e31052e1d440148ebd18120d942cd871700c6084c73f8c5d05063124774857719320e2c29e847b06861c9c39f8cb30436318a031c59b0d6e334c0314075807e3342031cebd0d6e38c414b83650e2e30240df823700c606dc11f803f00a6002c2cd836518123d34718816100f20db41bc837b00ea0d546d785b10b5214fc29c83df053209d427b80dd05ae0aca0dbcbc517762f5c1118bda80c706fc01f805300163af435b8e31052e0d942cd8f4d0ea20e8419284b900f206dc0de837900c604cc1aa807508ce188c32985ea89733024033c23700523af40b0870700ce1af43568c551c8632821d0c23f007e014c0058f4d1c621d44398807906f2018c1aa85b107420aca031c37b06da166c01480630e0e019c35d8727068611ec3a6853904ea06dc25c81bc8e6308fc6cc41bf807e014c00686b7052e166c6048f4d0ea2348c03b828106da0dec0b38161064a06b40d28291056607fc275853917a600a438380670d761c9c1a081bf076624b4054898e8e0f047c60045299d1a396a092c12502522f521f7cd97088101d61bc807502290f86768805284fb08d413f827d0b3e3c0a14bc3e107de0a5a25cc41b02910fbe109803f1e9a0164398803f00ee06a413e429787c20164661829686ab0b7c08a429787c238c41aa870700b200fc02b800d01f2325c7a68e4f0ea23af4691807706da0de40b081ab03460fbc14b81ff1c0d0a5e77684b30b6616ac14b83d10842268435f84b90a5231ba4d0c9a109022f1a4d0caab13562aa42068bde8a5300a435f84b9090231b45f18bfa897329dc4d580ab15510fbe70381ff096616cc2d583d108422f6435f8cbe87c302341f08e4f18210f861f08355011a393c3a88ebd1872305411b8f710e561ab47218c3087c302341f0803f00ee385c1aa87511d7a0fbc02c80d3156e03ec15482d105aa12e413e8531155a30b21f0c51f18b50d5601f805906aa3d3439883551c62016401f81851eb612f43a8851f00ee05840d481ab03460a042cd8be1181e047c4a789a913423b6c6a0897886ab00fc02b800b00b23d6c72787510a3e3af4294823f18b6166c1aa83a71b9a2f04109808d07c12f061418d0f1e890f865f88bc086ab166c01f8057001e01647ad8ebd00be01e406983e101f60d546214bf18d7e166c11f823700520db41bc837b074e01d46e682d5182e019c08b811f021e2fc260bc6bd0d761ab43938c17068638dc7ab4c5b811a30ea294c0591eb6393c031803f00ee2adc069859b01f60b442944be38a16324a3a8c7510d6d14de10f8c5a8a5308d413e43e181a6166c07d82d105aa0a0c28185290a6e0e241de843d07c12ade01f80770502034c16880fa8ea30d8c023835b007e2adc5f180590b3633441ad803f0ea201625f1c35b17c52ade55b8cd919692ade1ad870719752ace66f8cdb1caa335a518c4c9156e2acc2678a3098e739ec0894c5b8436316a638c3c7198130261138c0898d73ad40fc82b29823086c6094c098b36124c7a88e968a7b166c29d853d1c1a0a0c13f850f1a1e33b427d4bed8c0218ce2e6863288bf328c22f845518552f761c184269773021428f8ba68f07086c5c5476b81de37ca3b3c05319c60a0a3a6c59b1c1d1cbe01980571c7a016235cc27f05060bf41938ed08d6f0234613436b811a0daa2c0ce210be2173c0f4455d85660904140854f8602159a28fc08d008e309a1b5c08516fd0906120836a87df39647b2436b848a0aca153c6911c41011e46e8047181223741b5803f00ee0584023835b192e393c75e802900b2087c153855d03520a043b5856d0a0a3cd43b386b70a3e019c6cf848502462ee21b5c8dd06d63024023436b91ba091c023835b1c623d6c66c8cb1043e0a9c3b585051e6a1adc6cf835d17b9011e46e803f0b021ae470b8047006a3d8a023c8dd0b023af4014821f06d60cac023854f0a121cbc3a68c7086d7087c46e803f0d7201dc0b0814d0b023af4718836b005231cc640834319ba304439183ef19fa37846bf8bec8d73160446e8db711ba087c75e8581046e00a42a78c8d06861cac3568cc70d71011e46e8ebd0b0200a42b6821f0a9e011a2c0c36b0b02328c195859f0501160646e803f1e9a08fc63588dd06d6332410f82371d7a145c0318581065637ba2c0c7830a1231d42c086ec98eb15cc63a4cc991ba08fc01f8f4d06d615b42cf821f0f0631ae6be8d1f19fd1e0e01485090f061214635456f8a0a11f42b78782880310041c4454f8a0a0dac0148c810656320c1a187830e5615b42b786ad0a9e3162640cc731999310e16a8dcc8d733064638436b8b060dac32a88dd0a2e302435c821f1d7a168462183671c9e0cdc6468aae9887237475e858306d600a43c581671916011e646804698130d6c1b18be398f61c1e1d3805901f23da235cc36b11ba36dc1b585050052087c640874d188510261638ed886d7102435c88dd0aba0dac383476b91ba1c1e66c8ebd1811157666c8e311961102635c88dd1c623af466c8de10e2e087c35f8be30c2e00a428285710aba)))) (q (q (ReplayFast.packedGroup 6 0x2c9c31f89ed91be20ec4f689248c7f18fc46d8853082201945a9463f8b72178c6af8785106a20f44188ae70a8e18fa593c7d50fd21ff43fc85c31abd2b5655d8d94938706a40d7809995aa0bec04c8d2b05b902661bc837f06e202624dfc2fb05bd24ee49d89c3137e10d44e649c3886610c44e1493b927a24ec217894695ab0b3417d8295157716a416f4ab781062dca024c04900ed12ae0ff84ab09623d8a559c4bd09652ac61a783e2955b25a44b9840b12cd2aae16682950bba3d0a554c1c5056529de0f08f4e8bdb02ec2f64a758bfe2b9c11c8eae94c701641a38366804f0fac227812b004e0d741e38ec494a323745a24a479626021c5744a458b76134c2f24a4180be0eb468b415586e638a20a8c15117e605545bc4a3d883618d23fdc47d185911de2d487fa8803008c0e485b30b5e11dc2004a1b81a6282e21d817c93db16f46af49a1899629124c7ca3d14a2286c4f684331aed24be497898f14861304523498f89b6133c56a492f89c2131c2698a40925b11f42408c1a8ff716bc24d47698a8a33b223ac1f708ea0722310c1d118b1026616e82df01320ffc3b440ad812a00b408f80ad1bd9187e55882da863b07bc12f820a8633187c2d2862085370c7414d83188c2f327c30b8c988f0716fc6ac8ab48f030c546b48ab48a6f327c29b821d16451dde04880870eeb31dc0318ba08d6f06947c245a7842a3bea283c2d30d6d0fee2e585a681370fec04d43bb81b60eea241c4830a0d1da60308e468ecf10c464d476181122e9a245ca7500e6282a13ec48b04f91d4614181af0ecd0eee21c83ba8e9b185c651473b9c4203020dfc02d037d1cc62ad830b0c991c5e15c85ea8dcf119c12746cf990624ba26fc66b09bd1b3663f83c71799137e26f8cce8d8311f42408b2c86af0e3c1ab46bd83ee11d425b44ad842a12b235dc06311b91ade34e84f30bdd0efe06b834f077e12dc027805103ee0092329c2d30b9e1a7c2f84639836a3b4419982fd04fd17ae1438e8b0411169e15d80a9051512a623784a88aef27844ee8661138d035606980d500f115be0448b308a7b2d043fd8afa89c711542278cc4897302143c144699996116465e44679a460c2403c4457871618b42c744158ba217c21f2c30105f61842100c227092607920ddc20103750ea6286838b07510e8607983d08727018c0004357826238e21aac53509350d2e1c58de4848f091c1d6850d0b22159214bc371022909f62488e2484873a2c143422386f2109a0dfc3c7015e0d020dec2cd1bc5068e1d58e7682e3138c3b486c082070b1c10240f980a60aa468a40f78a163bbc72140b188fe058203ac84103a2212a033c0d707c9018e058807500ce38b407b80ef007e018c75e8e5106da1d645a4407580ce02c471680f701de00fc03a875906da394203ac0b100ce38b407b8e531eba0e4c07c806300ce00fc0588f3b039601d40de8b59162a040c0318b42820715cc2828b3d0e763d7c58340f980ce02c472983771c5a03dc0778033007e017c0b840b180ce37840df81031d7a31a407c81bf04461bb439586ad090a00bc0338dc501ee3a346f08033007e3d74728836d06ee01ac03681350162084c0d1807702fa0bfc643422380ce37840df81030b4d06fe1aa80668207315408180671b8a03dc74680f9006600fc728836d00da084c1a5410381f2019c6e280f71d1a00cc01f8f5d1ca20db41bb806b016204d40d1810300ed068e02f82431d69040e0338e8d028206f40be81bf0ada32a461d8b3d0e76395466040f980ce0d540338de11d7a018c07c803f165e06f45b686391a460eac5b386ed0e4e1cfc03b8067163e2cf42bf8b6b1b8a03dc13e40f980c60d5c59340678bd638b40338e030eb20db408181a31b45019e75e846700ea019c1d04075882a0d6c727829680cf019c07c8067044638b40788c8b006a00fc7a68f630f0238b4727803f1bba08fc27780748447119c14b41038972040a033c22308ce194c22b810300ce2f1a081c03f1c061d641c684690eb20db47168da301a639b401f803106de08947018ebd00be05f40818025173e125c7168e4f037a00fc1b38d1506b20b3467281e50b5a1252033c031007e14f41d58f551b4605340168c650ade084c036838d00cd14f628283990a79115e0de8be10446194c0188467037a00fc75e805f0d6e380c3ac8e2d06da0dbc1c68da31cda115c234cf550289115e0698117005a15dc0be8103004a125c1e78f7318e2345423484570e460b5455d8abd146a133c55946b7837a319a329c4b90bd7119c62a453d98c6305473386cf18c204e45fc44b99b6600c401f80531c061d641b68da301a6345467882cd044a32e40f2446788ce12e407cc031007e3d3402980f901e21dd477944b988ce00c401f8deb097218e4284853c897312e42d3c1bd1d7a32b225cc467006200fc6f584b88aef3114620844f078e0fac76244b98972141431c853d890a119c018803f00a600bc6918ab706da15b4617806c897306f464f446786ae3af41d0c06316b50d5e1ab83a1037a018c5ac434b805e0d2a1d0c02f0ec10d5e0de8063007e0d745a583a71c2e08dc1ad835d16962d641ab85731832127c3bb85a686f700bc3738e4286ab0d6c7ad434386c62d5a16bc35d06c62d4214cc36318f50a5e0318b268447018c59f41bf807e090c03b82ff0501) (q (ReplayFast.packedGroup 6 0xf0e213846c87470f0c30885b4870f14b424a409b8d4206d476883010ad20b342ee82950166365404084bd1b2638d4236846b07e60d9c19c83a314ee112c1ba8387069e109c29680108013026404081e1021609ec00d8009097a364c5d68dbd003e168405d828f03ce2e7c01181c50ff620cc41b81b50d4215a404d8e34906f09ec41b8661064e328a41bca5f151e083c537483394e62a741078a668ff70c04553463f8ad20c9c0e28aaa8b430b34085827b01023d0c0e28aa7063e03ea085c1e10036002404082cd04fe07640ef81dd175a135408585a103fa1fec2f6882f19e218fa417c1a91a2918fe004801b0102078413f81df059a042c0ec81dd175a13542d081fd0ff617b431f82948ff720b427089068c7f020414785ad0012006c0f0827f03be18340ec81dd175a135408585a103da072c12b8d93007606d419581bd156218fc16384e104062b045658a09159a1b7469b80ea8c7f290c51b8a3b0cee1034662460d93a213844aa45a1810212f41668aa7063e013c07d84c981662e7c2f68339096d078600d8081059a0bf413c82410216177414a80b303c207fe0fc8aa683c307fc26484c7106620d40f044c9906220bc53b41ff89c2133c488890f14ed006e00d8279048207fc085424185fa07ec55341ff8102006c13c84bd059a177414a80b3048207fc02784c90b42132c41b883903c1168648d891d03c11326489891503c109061208d2083ff28c42648adf09a2293a00dc009010212f404c82cd03fe09fc00d85dd052a02cc2d0889f1142289c0f0804f14f2134431f8a9e8b430b3404c8081001207fc00d85dd052a02cc2d08851142a214c30681e082f307dc0bc46c185fe0c7c6f48dca8c7f11c40848d1d0b221252306c4bd0086013c0228a5b1a8e134453445a181021174701820f130e15f60328b3e856726bc4ad84d113b507fe004808103b2077c113827b175a242426a8add05660b3464f857d19460cac07d414f835e3c6200dca9b14e2083c532401184f20c04190814e801307fc00480810022076413d823f00360ace02785ec847f11ec159823e8037006c01dc2cd01f500460408011001a00ec555401188f6020400f8dbd03fe006c00484bd1b260b340f38b9f0046004407d828f0b421a8476883010ad2026a2d0c1e7038a1ae204dc2790d4211b423583671ba2026c1d18e25089616841df8ec88023020423d81e7038a006c0048099064e15a4768830105fa1ae4008845d816e33c2094c14b16ba050a008c47b1b7a01dc00f8b9f03ce364c701810d002204a46e4845c802312f424b85910021135e222893b1935117625e81291bbe05546e884210716053e2b585a08253372c094836b19462d045838ae916260b7c22e814f041e27c20ffc47b0102135413d851c82c30584703401b81020c7c23d801b04f607fa255c94f09b626ba0ffcaa702c307147a140b1852a16b404f401b810211ec085831f154e07ec13f8227002311f464f400988f602046c982cd0022002400d8375070a056405881e7044e09d413d810b03fe0a546b985a9084e3ccc0da831f06562a9c255816083ff05641c3838506ea0df404084bd1b260b3414780f31e66108421386991da218c415685af0aba12d20b0c64d11f2328a040cbad010102c63fb84db0fa5020616682930b563bdc05b80b301763c8461b8f4f097a02640588aa7064e0bfc18082fd021a02041098161096e12d419c84750bda0d4426a859100d214da0b0c21300d205840ff8ad715b22b6c25cc657194507fe0ff84cf1442083c50b41ff9536083c53841619946058426284c112b6289c4f7806501fe2c1a0b0c16109b6292c32b8a4c82c3276c5248065039e2c8a040cef7016e02cc17f810d063e0bf416682930b5602ec7908c371e9e12f46c98161096e12d419c8795010213541a884750bd9020619c80b7017609ec2c8806908ea17b41a8808114ca28442728a56810312f4360892d010228ca0b0c31f097a042c13d806902c204a40ff8c9f08fe1fec591811b17e907fe2938dca825325c4260896c81630b341568dd51dee02ec05b82cd1e9e30dc6c98f21052616ac0ff8109021609ec03482ad016212e413d8129036a2f441958ca309ae116464c44d7941e136c530412984f612f476886a10b3a108c64f847f0ff6315c5918129155912e629b8d290b3a3b421f7c9db098a256a16fc995133619844cf40b1821609e413d80b1035201dc0b084b9167d02c6085827b1da216740318c9f0a6e02c473241f798e60432084c1f7021107fe011801705be07fc13c810a85bf008c00b8339097a07ec25584b28567136c2698834847f20e448e84d71211026616682fb01322aec149410b925e33ac56e89a115ad04260fe85ec81330bec1668dd5047e358c16682fb05be0acc4e1832d15aa026416e81090b520a5405d804d03da18342d78e3f1b5e042c7688aa91b2617b40ff837706de109c31f856715660fba31fc27b0b3e165c7768dd887df0b341968377052a095c6c9856709660fbc59389ed0c7e16e45968d5f104d2cb62088c988c7f236c494891d10da10442a58ca687df13c4397423f859a0bec16f82b303da16a414a89c3065a18342fb85af1c7e36bc56a80990216095c7688aa91ac6364c0fd827503f209e411f8e031bb217b40c0837706de14fc2138495097a0fbc21586550d3e) (ReplayFast.packedGroup 6 0x108200cc2cd0216177414a8f4f091a076c0308019022e364c0918dd104fe0bf455381f90bda0dbc08c8421084e189431c4123859a042c2ee82951e9e02cc030811701320b3413f82fd154e03cc091410b80c20b3408584fb0ba630dc6ec8e21038a0c9a085c57700c3045c03081b502e2042c07981bc82e3380c0798ef682170264021835b04ea09ec030831f03520cac085811f81e6037629e8d5302560372085c213022e2fac0888de907fa0de41b883830c123bdc03e82990ace089c46e810b1946327c0b88b4882172bb45b18b5f16ca2d842c1863d0915018608b8099059a01841b8810b022602cc07d410b80c20dcc1b7836d04f6006408b804300120b340858dcb023a380c77b8f4f052630dc2d584fb021211d42ae85ed06a212ea085c06106de00641c6838b00860b3402780fb0bda076411a4061822e364c030810b0532372c08f84268533380c0accd311ded047e1bf8061021609ec00c8117008600246c982cd08460fcc02780fb1c7217b405984b103b229dc61b846b023e13ea085c1171b2636a416680fb022e026416680b31a621b040858aa680c3045c04c82cd0bb23c7c6b9822701660184722811307fe18da030c117059a3c7c70181d900c2089c0ef8d730bb200646c98dcb084205541bf86051ba218c423c811f82120c9a030cd730032010c02786990bda15a4768837706fe365c180844b08d5006608b8043001202646c982cd00be00641be805d00c20dd41c2815904f6047c0da80111e6612c421385d91e3e3d1c34c81df044e3b4423584fb0c620c0422585b11561047e0ac838506ea018402e81171b260b342108dcb0656047c78f82270c69047e030805d070a0dd46c981170842372c23280f300c201745ea8c03023e2d020acc38506ea018402e805f022e364c0ac84271b9606d42328f2e82b30b346c98043070a0dd4030805d00123c7c6b98159036a1a642588f1509ea18e20acc117084203cc6e540438086056404c82990fca1f841b583b10fe50dae13d82790fae083c3ed4299808605641c283750132364c14c827b04f20fdc0da832b08420dac423889487ef010c02e805f03c10a660218159070a0dd4030805d0012364c1668299070a0dd4030805d0842372c195836b11ea0ec445f436b994611647984299836a3ccc25884271e3e3d1c14c422983de1022081c1ef02060b1c2de8d5c8087010c166829501e60b340218d950526380c0fec06303c30dac5234043808609ec04c85ad0bba078411480bb016602dc03480f300c61cbc02b801106021b040228bb703fa135a085cde9022606a40858010845309ec11441e18bba010c13d81e10453147477b41e18bba364c2e985d90b5616dc021827904f6002412b8099017602dc1478e450282149c21181b50d423b4415681e10962165427f87330975078629b81e083ef0dcc5ee41e192e225846ba8948808700246c981f70bb2174c2ee80431dee02dc0f08141084606d42818e7d185907860218ef71a52137c0218ef7016e02cc05d81f70bba174c2ec80090132364c0f083210e5d07862b48ed11bd20c04292850303c208a408e83f68a4b0c0403486c10a49137e0218ef703fb06d4397832108d9078603180111bd212c439782fd03c20c840fe89d313a2137c4ea4043808638d2292c5131945010e16681f7051e03ec18f8043154d14060de81b501f507de0fb82cd08af03cc14a42998a0614040ef857683ef0b3414a81f7013239140598d95052600246c980631c06004429284b108ae09d471a8045053207860318979126e1aec0f04457859a0a540fb8d950526364c29284570a3a0b341498295016602ec24a8b9f04fe07e435c4525859a14bc29285010aef090413f452f8be2343c34f84228a4b077c3978503064217c222bc45703ed12c65a28c05023630b222bc2cd0526089c031827f1c6a0bf40fc8ed108ae09520fbc2cd052607dc76882fd096218d404c8d951da20b3414a82931c061b047108301194611b4289c5770a2619c432c89cc8a27278c33b89ca8963089c13f448f8a26159a239c9a71362102c4d4435386a60e8a08ecc2d180a047465243f7994615dc2c18caa83fb0cfc1d889b683ef0b34190872f052907860398aee8247380c0914009897a17cc00441239b96044c0fb810b86f23daa040c4b10a1a0e943fd85668037006c0408957098e2562040c4e113b1006e4ad89dd0996276a008c2ff02f1002604084bd0132364c166810b0012177414a8d951c06004400d81e10ad237a40fe81230a5a03cc6e58ca30dfe087e16685dd052a02cc1b3804f067229da091cd93021600242ee8d950022006c0f081fd0ad2020470182cd052a026413d812283fb108c49085af07ee3acc21041238c6a328c6f48c9f0c2e2cfc6008c99043e048c4b941e18012177408584bd0b3a3544190801b010207840278d39154d026e23984cd09ca255a00dc081001217746ca8e0301320784085827b003612f404d84711c6a07f402284b68137026c26684e51432284c1078a228137026c2be8473929e133c4d6409b941a133c52c4011810200242ee8d95059a0a5405980990216364c04d86a1036a3b4415684bd008a351c00883e30b6216cc1de892108da109c297849480230c0435084bd00221254292852d0746374423640118d4212f42d78473091e18c4008836d06f2))) (q (ReplayFast.packedGroup 6 0x195c6518a750f2e33e430d81f6843331dc10c853b045601bc12a421998ee086464f422b8b3208aa12acc771946096c4c589870cc225fa126cc7708f60b342e9824d0432327c29d869d0be109364b0825f1291088e00f803900fa001c03087fb0012026463b82230ba630dc12a8507049a25844a4826112dd09564cb8981041e25aa111cc771b260b34111898104b625aa111cf4f0446093610c8c9f092608ae10b8b44844725cc4b3897512c625844b889490b86195c53a87851e5507de6dd8968839316f42e189e280fb06bc78b403988ba01f41c68141007105ae2ff816a82470b1c7a4407d800e2a9c17280610ff6364c16681230bb23a6478f822b0c6a18dc32a86990d261a5c2fb807d02d727344bf89b31392271c4a985bd0a962d1c0a8c4e11e5501f60918e99059a3c7c11586350d2e1a645538d9d1ae6007c00382ff00c21fec74c8d3106da050c03e8151076625020acc943029e06445bf4123800e2a9c17f80610ff600240918333035e06d46c98159136626ec4de865b1945056619981af036a056471081c913c6279c4c489cb02aa19840398ccb02d62ec20e4ce210392273425c89c88393102c66281c58cda196c4f24159928e251449e865b081633120aac9cb128a10cc4f3409b81360aca0a7c94300e6261a095c12b09ba388a095c9d309ca2552091c01f1b3a048c0308df90012047201ccef7007201aa091c0b70289046e08d808901222e1a08ecc770122072200fc2cd029e007a08dcc23010e2e7204ecc2101122e12037c1b5186901a62f187a1120100ee25589aa803f026455382ff021a0b346f4809d07fa001c3fd8ce501f60bfc0da84d6801b27244e284db12a5001e55382ff01320b3408b803b036a001c6f480fa800f00ec00481b506661a64350811700c21fec6c982cd0162046c02e806907020dcc08e806f000e003400f411d9b2600ec00481b506661a6408b806903ee0dcc16687fb00c21a8408d811d02b101a61668d9300121fec030803b036a0ccc35086990236048c0348e71193e0e3c29c4123859a364c00487fb00c200ec0da83330d421a6408d812b00d3045c091803900d104ae1668d9300121fec030803b036a0ccc350869902363d04095811d859a39c46c9809900121fec030803b036a0ccc35086990236017434f81d9023a013c05980fa8257145c117411b822e372c0fb812b0ace046c70a8e71071614fa095c36d044500ee08b8aa705fe01843fd80090132364c0958333007637a40e28dcb084605546ef862d0d2e159c08dc233193e31dc10c824d180e30c408d8b48849b15d43cc41ff83fe10342078ac283ff2ae42088ace81670a3c05980bb0bda2e7c1bf83811b2e0e8a0e2c05d01322a9c17f8117007637a405d800902560ccc03087fb1b260b340a08d3100d20db41b783731ce201f40e28f1f0d2e07642b381ff0bd9047626a8503023907fe687804f008a13546e6811c838b07140e48189033628042088a06839331dc0448b7e807704ac01d41bd822e06f477b83fd028602c406e806f03b200941bb837f088d04ae55382ff00c2002404c80f3022e06f477b812b007201ac1b6837100fa04440b0c161038b31dc0e0c089174505860b08171811231da0b0cb7302422dda095c117037a047c086811100260de470f8083167e04ac55b8c7681072d4c5d1808318ed050e1b68371088d018617e8aa680a30934720824e80870b3477b82930bda16ac0e4401f8bda009401a8ef6803306a417f817c80230bf40ff40098086013c0a1801f016201440b0837306e20dbc1ba836d00c2006400480991b260b342f681710526380c0ec81c50ff6070413c8d2300220954223842307161a5c31885b119ca135a12ac3910b360a5a0e0c7fb04fe0bf4120856100c609520b8c16106ea0dbc0a185ed03820b3400f80b114ee010c030835b00120a142e9828f06420e3c0b8821304f611d427d83ff18b10c860a1828f00c2007c05882cd02c201446c985d90846174c1ba836f0bda29dc0048475052e13ec2cd839081630b3405980b08533138c234401183520042028c2990d420c840b0836f06ea0b3402181b501f602cc028836905321a7c350816106de0dd41668043009e06d407d80b314ee17b40e0835b00120a1410981d9064e042427d8c59052e0e3c1ffc6cf03ad0a6616681b501f611b40a081fc852f018c528416180c2050c14c806301e607820a1c01f059a0a542d6809f0bba174c02180611ae63bdc00c800904ae364c028804f01f60c7c0b08e0703b207b45938bad0049018600f81af016e05140a18ef7071a1d6200fc09900c20ffc6ca80b70bba3bdc11287590c7e007c14b43ff8532380c1b885551ded018604c8061016602dc6f481a900c60042030c2cd00c203ea1b5c0630d762bba030c2cd052a17742e985a90b5a35cc00c804306b602640da831f035206bc1958beb07fa193c1b58ce5042609ec49d851319aa2da435f8be880330264166811700c200641ff8ef7052a18fc2ee836a8033018408b817100310da61668aa706d209fa00cc009003212c40da811f01e612c208fc117037a037200cc061022e010c04c801909ea167c2b4817106d6047c1be83ff81e6045c030817103f90fde5798087163d0df6166850086d737a4086801f1ded05c6701812380d202ec77b411f823e372a085c36f06fe) (q (ReplayFast.packedGroup 6 0x27344a982f1058e3cac3c2870d15ce1c0432181571d4d00ee2fd804312862794782803b0f49010e2fd86130392178c3c3803b8e6e33e200fc039001a0b340048007055a0cb40d781a9036a0cbc04c8d93003e00ec4ce89bb13be0724345815480771a1434b89b713ba26644a089c713c216f42198068803f002400382cd055a0cb40d781b5003e0ecc4e54039859a002400382ad065a006e2e98456801b12f42f9801b059a002400382ad065a06bc0d481b51b2602041208049001a007e0798d72801b0034211811b0166252c4ae893112a2102c0398baa80370b340048007055a0cb42ee8456800f022c25e85f3011612f400f803900fa02c40038aa705fe01843fd80091b260b3404e801b06da0dd41b78373007629dc03f80810086159c0378423001a050c08d80b31296257449889510456102c0398bb280870b3425a84970b5617b414a403b859a364c04c87fb000e007c058803900fa022c04e801b06ea0dbc1b88373008601dc027803a80ef0b346c980990ff6001c00f80b1007201f4045809d0012006c1ba836f06e20dcc02180611ce2013c4a7897912ca096463b4043897a0d6c095809b0bba29dc6a3847106a5006e04e808b003e00e403e8007154e0bfc03080091b26006c0378423008604ac006803b009e01dc08d80b31296257449889510cda102c0398191176a36745c140b389b627544c0893f136a102c03980b2823726e44f18987029e256c20580b384be2e62040c08107de274a040c08112aa13044ab4081899e136c4e74043803e00e403e809d1b26006c04584bd0162001c3fd8099059a010c040811b009e0b342ee82951e9e076c6c980b282371fdc3f787d281770ddc77c40818bba351c2388d1d06720d441a7855314ee0e141d14043859a177414a8e710012027404584bd003e00e403e80070136354468e858f0389006e045801f007201f4003806100361774040401b800e007c01c807d0116006c25e82cd09aa2eb405d82930b56013c25b8339008502ee003801f007201f40458bad09aa006c25e8aa705fe01843fd82cd01760a541be85ab096a12dc1d2834f0ace0e0c22580fb036a0c8c14c800c8177027404584bd003e02c403087fb0132364c027828f017602cc5cf80230d7a125c1df834d091d0276045801f007201f40038061001217640fb809d010200345d68061154e001c00f80b1007201f404585d9059a3c7c6b9800903ee027404084d5003602ec25e82ff0ff6013c5cf8077099203cc0118159077e183422284d309b6263a040c4bd0036351c23884b50102354204ec0091ae61a5c0e2408b803e00e403e80070012364c166808b0bb207dc08d809d04321a5c0ec89b30b7a27220ecc1530b7a05ae1d989dc82a70ecc4db411b8d2617c204ec009011607dc6b9801f007201f40038aa705fe01843fd809902a608646ce86970caa02ec1668f1f0bb2364c0ec855f05ca046c399816b044602740a1844507c616c42d983bd0c92108425d8637092613ea0ecc1d90f2a1ccc08d42558a963aba0b5c99502d62732111c191126a01a44a342198012022c0e28d7283ef06d434c833282a7022c6b9800902a619540e2c0f30665054e003801f007201f4030808b0012261c63b8ca30d2e2774130895a8117007c01c807d000e2a9c17f82e500c21fec00480991b260b340fb8e710432088c045825b04aa31dc0a989b91336278c4f289c90816071453a87970c39054e0048d9301321fec55382ff000e007c01c807d059a07dc73882190116096c12a806105ca088c14b89cb139a195c6518d9d02a50a5e6c98007003e00e403e808b01321fec55382ff059a07dc738821904b609541728297126a267c16f824d8866093214bc0091b2602643fd8aa705fe001c00f803900fa0b340fb8e710432022c12d8c7704aa01841728223084605542fd866d052e29d44de840b19310a5e33687850f2e3cac67c895084b7265c49f89d7136a274c4e28433039201a212ac5bb0b8e26e2126c5e300d21e144ce8ae71e1908ae4af84331261054e49e89c912a6054c4e6415593ce05544e5806913c5076621580671275022e10c82cd03ee39c400f803900fa001c55382ff0ff6002404c8d930ba630dc14a81dd03b217c46ce869d0be61ccc11580671276022a115c2ff1ade11140598bb7009e16cc1de8edd09f9022e211822b187e2d7c0458c88845708ac059804f196211ca115c7e70fd5088e4bd893312ee262c4c4898112fe171c2fd84330cb6102c78680690f4a261c39b86190a32261434e8e2084330b340fb8e71003e00e403e8007154e0bfc17280610ff6002404c8d93036a01bc19986550d3e0864111897b1266262c4c38981130a171c4a58f2b0f0a2b9c7868ea3085610d42a2854712fa260c67280670b660d3c28184b484470b346c982e51ce20864111893f13ae26d44e981c902a62552111c2cd1b260b9473882190b82088c4ee894113c225640a9c1ef058e3cac3c28ae70e023c34751815302ae08e45f74223859a364c1728e710432170411189e512be07bc1638f2b04c235b2111c5190a9635343d4877904ca162a10cc99d13ce26244dd89d513be278c2ff85c70a9619043d387891e5625720fbc01f007201f400380610ff6002404c81f7044501a6330806883ef11ec6c98c77049a08644b9896712ea258c4b089710bf6) (ReplayFast.packedGroup 6 0x18c5d0839b016e07940f18eeb006e020413f8d01050502de06f8117050a02dc0df8bd2805b086459f8dff193e00c40318ba10736087464e810d18aa380c1128759022e0db41b8838d08fa3264284805906ce01146be80df006e079414280b7005a2f4a01bcc9d06c6327c23e82170062017410f81e31dd6071c699816d1d020ed41f6873d18021c9401b834517a505b622d844f08b2309c64d8ca302da381a02cc51d1a1201640f185dd1b29043610c8b3f043a327410b8dff193e018c5d0839b039611fc086833706c63dc455787270b2e021c39f8ca3184e0ed422c822380b63262086c35b04322cfc10e8c9d042e00c40318ba107363dc41b38727008a021c39f8c27076a016c2268c990606116464d8ca30c8a0cac2cb86a7021a014a10ec219167e37fc64f80310e66165464a8777184e016c1118c9906b608ac62a8dad0e5611242428509043a369c29182371bce1d32115c0311c0608943a842238b2a375c79f4219810a023c3ba42178b1215fc63b8dff193d07fe0428b3e83f31a1c32641dd8bf6010a0edc86316f903de1ae83990af600bc11c85a70a1603dc256837b0dd61ab437484a1090e1c9c3a0877106820ed42a883b9080a10b42fe83f081a3034407d41d9873215cc203842883930724138826d134907264ac8273129907161758d03029d06f617d8699066105ae3628d7882b30b4c2f741578b7a0edc3a5415586121a8a0a7c5c5050d050e16785d31bb230da095c5d11e6d047e06680e881eb001c1588ef701ea36aa08dc5d31e0104160828d8e822316ec2f4410d9a4e34942e686a482131d6c37d40e7819a0edc05483d91a92039a075c5c903a23b5410440b3882e0f32058c1ad00f102be2628620813b07c42f5409b8dca1e447954099839608ba045c43f061a036c32785b107cd020e17a80cb0e01020627a8d0880c3018c030833480fb01f457a808516e101f6046808715c101de17e8279066901be16384e50bd101a60f8820a80cf019c5948215166d019e10b821b189900b60168345078e02ba030c2ff05fa157a027c7870bd10126611808d167500e66418c50803f2c5c0438aec80372c040478bce801b0dbc1c08540801306d43508334800f0b340048007001a35cc15680f3065900361668009000e0ab4196801b059a002400382ad065a06bc0da8d930846003419786550352061404c801f0072012454b8aa313fa28a4206812318ee1e143c78d370eae03ac230842b0866013a024c00d059a002400382ad065e195419681a9036a061404c841100922a544fd8a2718ee09c4550868b00c22a92024c00d08220b340048007055a0cbc32a832d035206d40c280990092287c4f4806114561a2c1d98a2480c317e421982f90ea5012620882cd0012001c156832f0caa0cb40d481b5030a07b404c804900c2225c44a8c7704d209c412f8a55152629ac738868b048207e40fa8a8f15322a442f684db1e5a0be477b82950f0a07742d6875f15ce06f47728f0d068e10d41f38a8880c3026400482cd000e0ab4197832d030a06d40d484110092195409187850f1e34dc3ab80eb08c210ac2198c7f059a002400382ad065e0cb40d48099009f0ecc04480610d16013c5454061951a013e033878b1755012632a89f702461e3c3ab8461076610ac4fc868b13fe10bc4fa806718fe1e2c0e04039803e0b340048007055a0cb40d781b51b26108c0068b2d0071010e1788d828073007c1668009000e0ab41978655065a06a40da81ed00722b4c51f88ff140e23f42de82c705e2010c0848ad1099e3cac3c2878d0ebe1c0437180cf1592012414981cb041101262d685dd07c62b3c1a38ee480870b1c1668ef7052a072c2ee8acf09b63cb43c686e3041100e6006801f00120b3400382ad065a03cc04c8009059a001c156832d035206bc0da8d9308463bdc01c811f1a5e00040b04039881a0434088800b00260de41b8807900d6020a00fc00d059a002400382ad065e0cb40d481b50132364c00f8abf150a281451c80ff0caa31dc1388ac50d162b1c7828ddb1d4d007e1668009000e0ab419681af036a364c211800d065e19540d48099003e28d455e8a0114f616e417880ff0bf60b6c63b87110e2a09a43c4879f14ba3cb430e8e7103fd007e00682cd0012001c156832f0caa0cb40d781a90132364c207801f14062a0c17880ff0bf60b6c60187151bd21e7c14a85b70c39007e006840f059a002400382ad065e195419681a90132364c2dc801f058e00e426d84cf008618743ce87890bcd010e6c982cd1122223c53e8a7f0bba042414a40398b72103c32a81a91e561e143c38ae70e6e18744f980390d162a1c01dc43305f23c3201cc655081e16e479587870e6e18741d98a80803f27ac50e82f101fe17ec30f861c801b0b340048007055a0cbc32a832d035e06a40da80991b26003401c801f0076264c49c89b3137225442dc8f2b0f0a2b9c78289bd0d1601244db403b859a002400382ad065a06bc0da8d93003e184c2118039001a0cbc32a81a903da02640e4803b0d16013c021816b0816178c3c883b300c20b1c4ac406188560ecc4cc89411dce10c40ab89c101b20434605404f938e254c024c27118ed010e30981c90caa0614205816b0bc61d54230403b8c26072432a803b126a267c4ca899b05f2093201dc613039217ec01d893d1392))))) (q (q (q (ReplayFast.packedGroup 6 0x209c46b82b701391686337888501560f3c46d4241848221e405287be8b3f236405588828aeb0f3c2ba459d88f222e445b865b1159165e2a988b90cca22ca2c7c37f06de0cec21385d107a116262c4891f0cfa23fa2c4c6730cea23da2c1c4db104515662ac87728afb0dfc0108113088a043a234c4690cde198c495436986d2109a2bbc5d706760f322bac8e1015622222b8c20f1c7e22822afc33d0b9e13cc24a45538aa619f433389028abb328c20d85d91ac215621bec55d06fa23da2aec67d0cf624722acc5591206198c47d45598cf619a44944555905619a441e4553924619a447b4551801e005c2a7c53b00ad150619e841b0a022d5429ec8f10cf62422280c50111e219a419a890c8a770ce4297c4f906cd149e00780171bd510fe19d8339087d149619d833910fa22244408877069210fc43d45238d660a1a290c5dd0935147600b837700f2348c2ad8b908a27037c26e45078ebe15c43b645038ba20f32280c33d0b9e126a27ec18f1e351396651837f06de003c19d80210ffa109c33787f9025638842e884e381820f4226fc1b509bb003c00b805289af24744918657123d1356330891c8993175c19d83d08973328c00780210182031c0da812b074512de011800f05a616021bac023001e17541ba44b587020ddc17e854e8963003c00b8054826f0dec2354135826a04dc1988f0305f639d2255c36f001e01aa252c36f001e01b4250c27b066512760358232888b10ec6a2436d867a0ce4222423f847e0db224bc497093a240c32b88fe893b1984336892a892f2494494865b11f502c600b83770161014617e8050891f197c484448d9106221432f8888853b003c00b83391ec508361348842840f0cf419c855919d9073e106829d040d01d603a81cd039e21fa245c8b719460cec19c8383116613a43388659116222b445c8349087e22aa23fc8a708fe13dc1c1448788fe0e0c27b88c688ff13d427983be88f311e4495866911fd11e633a865d1205112e22589250cf623fa23ac82b0cfa19a441a8ea1107911ce05988d888e301c40af40b38bae02ca234c9290cba2492232c38106de0cf400e83770c0e189c31944619946112c337865d172224a222ecca3116e22d432b866d11722e44456445b90ba09cc4354457906a197c22acd0f1071112e337867511f511263e5866f0f7511162ab84b2887f10dc1ef43ff922a134c482437986f20ffc48e443d897e131441a44318c0204620a7c2b7029d10b645d84c311a910a646488cb0cae2332093c12710b90f961f2883a88470cf4011800f1d72173c24c4407841e21b2202c9150cbe24621ffc4cf10690ff6435886d0cd621ba1fac38106de14fc13a838287e30dbc19e833b1ea6126430143ef86ce231a1edc3db122d0f96411866f10710f6e48a866f11610efe45388c90cde232a1dcc38106fe0b4c1f2833087070e0c48f891d0cde22ca1d2c01706ee09d469143a3874623ec47f866b11ed0e8e1d1891f0cee24921d1c6710cda24721cec87d0cd222221cdc857109e197c4294385870a199c33c89288723197c438438d871a199c339892a871b248c32e891e870b22e432f88b487070e0c45b866b11690e0e33c867312490df633c88fa86f70dfc1bb8d9708950de626384cb10710dd62ec81e886e7003c72e833286e3106405c83ce86db241c41684e112110da62ef83d086a710ac1f343518b7a178a1a7c00f002e3bf200fcb17003e02440318b36869b2f9c22a8be482b31a4c0ac4345858234fc18d43378a661a3c31a43358c02173433f8630849b02a4126432784f231e2191c6070c6d049e437866f10d904961918125024e2d02191cbbf16250c866ad820c854713ac77640d781ae034c225428b857617240e884dd051603ac37e82a301c31ac4070430981960bac3804303858a16ec26d85e885f30b141048e8b07f50b7e2dc866d0bcd0426143810919d10b6e07d82af06610a7e066829e8567066414d42b1883a1272150c5bb0bc90a5e13182e906350a560d78daa851f0b2c196428585fa09d41964283853a0a8418d8d691e5909f6161831b1ad2291200ac2bf08de07c40e885c9050e1bd437d875f0eb61b8c3b684a50912081400a8505073a099c6858e4b0a4109860f884d1041104b6788812d0da61c4a12dc2a50e8e0f6a12ccbbd0e0e2c32097c12d0e0e04ba016c0ff005902760e8809c849b0aec79242418156029c3db42398b9207442f5408383e6020a11bc5bf124d03967548d6701c908ae165832e81db03b4003422589ea0d9a111c56103f6159a093c12715f5087e35e84b7067a009210ec2e903de0afc71d401981a6006210bc1bf148107960478c7683b3011c64f41c783623c720dfc3f5070a0de413e416d801e005c02b415d86de003c036410d857a1e0a05bc5d70799020631186290231016621e8ee2808307cc2a68ce0806f16ec769402d85e20b6c0ae86d90e2500560f7825d040900460318ba104322cfc6ff8031193e00b4650801118aa00dc3998c9506ba005201bc01118aa00b46508219167e37fc64f8063174232741b180158a0a1214376872b0e461c9c04384490e7e309c0ec82228023086459f80311c06089402c803700a6005402280411b7a078c1b384f504fe0044141403784322cfc3ac838d193200c4701822500b20d6c1b8836d1bfe327c0168ca10a0a) (q (ReplayFast.packedGroup 6 0x328c187838306720892057c07f1256328c19e833b067202bc2e784e9030220ec69d89170b12247c15f826f03e2228c265843f1e6e0b9c47687cd019a38ea057c07f1946242c0578589123e03f446f85c7067e232c1a784bd09e220ec7108917057e09bc0f8888708de07441028e870a0e1b7207ec00f0676008409585d1082a03f416784e2815f01fc495818d122e242c05784f91076232c19f814f11bd02be03f892b031a245c6a588871216008c007883b03d202ba0c6c4ed06d9062e27c8562829f04ac3e682c1029e3884443414f898a03860f88238817b17440a7407f99460cf419c8675017a01fc0c580e10fda11e42c48cef0e62060447985a911e220ac0c682bf03e2131427c88c10b4208e443e814f859e3812070c18b017a01fc0e28197029e14ec103823b087e0c2c2ad8731172219442d485f70c1610ac79b81eb01c20bac12d882711ae1efc10e88ce84b70cfc41689050f8a239410ec2bf03e203341a4825a83d7209445d88c30f7a22f444688c5057e07c42e180cd076e0b9c0f5414f832e328c339833d06720e3446c8907087e33bc2e188e912220edc21e846f106a388444181d1029e1bd437d86b50eb618542444197994619cc187833d06760ce42e784e91e6e06041c688d9106a1f24488843f1a76170c15f81f111d222741db80cd05ce1c0415286f50e8e35e41ec88830692121c6a5418b817a01fc651818b032e071410e838d0a76060411d421d994619cc1c08377067210fc5c882410b5217dc79b825d043a13a40c0856484bb0ddc1a7853b09e2145210ec545043a231c41288bb118622f42ab85c3076e12a4462421d8aea155c133833f10ce20b448287c511ca0974268821c84cf218441388d70f7e10b4467825d043b033410e423b919a243419f88e0832f328c33a833908f2219404588e31946162423c882b031a0afc0f7825d097a13b427984f911e623c446083491dca1d94372820a831702f403f8ca30cea062c23c858910ca2034415823b031b063447881818302065a11dc25d1946162425e84f91182168409587c3019608720c6c47b1056008c0078d4b06da07a443e80af11e5062e05e818b0319071619d85d101fa13941e6419789e6108a0c6c07f194619cc1c6886b102610fc17488e9019e065c48385cf106a3cdc15f81ef04ba1f240c683090d95065e6518673106a388415f81ef110607440e2418b817a154403f41818a62157a07ec33b0832140a070c80f067e202a03fcca30cde1fe40708ca3061e19bc07e844900fe0afc1f2407f994606041878815070601fc0c5885304ee005c1bb807904a1062e651846908963c3c21b88eb019e0c3c19c833d19de0f6c17583e503e2099c381871d031e0c4a03fc44b03622054187801706ee01fa0c0c44b03622054234830f0706005c1bb855b00ff049c03f84fc81fb0c3c651866f08d2038440a82eb07060b0406580fd0e0605ee0af85570ab60f6c0f9812682bf07b4651833d067212ec1ed81f107c903f6651866f01c22054065818d05820bac234830f07061b5c38e831304ae03f42ad8f0f04a210ac23840fd861e098c09340e1994611a4225830f070619bc19c830d034e1184222843b01163a6c2ad88a111d60f6c0938a6d03e603843e582c1019a1c0c3888f1101fa048628e817a81c3328c1878383089611a421d830d01a614740c040bd994619bc187800f0042045c09080a106d20e0c22584690afa02f43e58e33018633d40cb88a105ce057c40a830d08763a6c070415f867603fc0968403079902f608b8ca306d2112c234857d061e0e0c050866f0672163c40a818b07760bac05e8d7b110a16ac47582b71e4a228406786f50dee182c6a287010daa1c6c398842b02be0c4c11d81268777062c05088db19ea104445082e701fe04b21b4c117001e00841b4812b1c42031a1b4c117001e008439d40e187b60da408b8ca3089611a42be830f07060284337833d0676100c1e58d3b11420b9c2d580bd0f960b040cb812d01fe205423083bb0ab623ac09380cd03e6038415245ab8142045c0078021110a030415b8f250dea1c340ee88150b1f0c340d58a1a86d3328c234844b061e0e0c337833b079a34b42ef8e9d0e6222144758127056e3c9417481f30dea1c04067881504830c3430741218242163c2d58ca30cde0f3c12083691109090608b8ca3089611a42be830f070619bc19d833904820adc79286fd0d62328c337844b08d20cec0cb83d11d3a3c9c47545ab822e328c337837f06de109c46d841117a9163e0908117194619cc011800f0b1e0f3c710834f02da13dc27c890703d22364441883503a210445e445a19946162446984f3067e23c22bac907067e2362090c1211c42045c651836f089611a42be83691c720372292c5df07a50da608b837f06de0cec1b44121822e328c337830f06fe0dbc19d833902421094213858f070611a4442857d014a09062248d7b11d60f442d485db0e62242409383e505d20adc0e881ef04ba053c37a86f70e021c6c06480cf062620540c2830d1415048608b8ca30cea19cc011800f067215d42d083cf0b3e090416a85ab0afa10fc29d8f371a4e14942e7858109da104409088cf11aa21e445d882711ae07441a48bf68b5721f405588d28a4b090419c853b1e6e349c2db85cf097a13b42d580ab0a4a32ba2d5c8d510f2) (ReplayFast.packedGroup 6 0xf52074c02d00fe22e46518383030a182c73084450e62155c404812707b6032c17a81f30199020e65180a50cda01fc456802d117206140d581b10afa33d408b4051994602943368185005a01fc0288383117222b404183070c16351473084450e6210dc2ab8809024e22ac1ed82f5019e07cc06687bb036215f417040cd859203a2041cca3014a19b403f8051115a00b445c8383030a0ce4445808308ba022c0d5855b0aae22ac3dd812707b6033416482ef03e603a66fa82a4810701fc028888b1946029433688ad030a202408b81b10f76032c16480830d8603a2041c0cb05e200b403f88b919460e0c380815f0ab6155c093808307b5045e010837f022a01fc404888b0bf61f8c02180ff0e221c4c37c86d3025e100c20888a9022e1eec0608875079e0af40508f24822f0bc4016807f1172328c1c1817b145d014665180a50cda005c1bb805109be125c1d187ed034a01e46b2886518ee097c415405199460294336837f0042045c02881d902b6125c43e812d021e01020adc1ad02b5076617d822a82b7045c010837f021e353a028cca3014a19b402884df112d0146010811706fe044c02840bb88060f4a028c0a5030a00b465180170176125c0d681b510321f3c17880ff03ba0b2406587130e1e1abc36c81ed02b601cc02888708177328c052866d002e0ddc180822b09be0e8c43e812d00f202ec6b28864825b0af40c283390352022c3e188e3019a08da05dc36f001e045c035880d037203cc07f807315c61c1c5b740a5805a01fc45a892906020294165832f00fe22d405282cb005a24a4180800f017606bc6f940bb80fe22d4016892919461fe425580bb074606b4058857d102a33d445080ff16ee2c1c03981d907ea0ff205dc27b04f2214c2b8886c814b01fc45a8885014a003c00b805311f601fc45a802d125206141bf836f001e00840d481af102a043c3fc842500d6103c02088a105e203fc12c80a1025901061808cf2805b01fc651863b0176125c0f584d70082195c45a802d110a080c052c185035a06d40d988150f961fe406582bb014a1df479242039946195c44283330b8a095c13d827910a621b441c81ef0572073414386fb0dc6080a088c853041e228206bc27b04f2101c429402d817601fc65180410cae22d431d81eb09ae125c165802d00ee035c6518657114221b4199827b041e214a06bc2cb05f60cc2016cca30cae0dfc0108185035a06d40d98815021e1f2c3fc80cb005a353c450402d8bf20cec19c802d085610d41ef88ea8083328c05d863b092e01fc1bf836f001e008445b80410222035c10e81ad036601ac08784270ffa08e606180dc843b328c05d863b03d6135c24b807f116e0104165807710de08747528d8105f609ec451820f10a9087665180bb0c76125c088837f06de0f0a06bc37f06ee06d400380d708d5044602084dd01830cec3ae4041853a20ec05d8925110e16fc15e807f116e328c31d81eb09ae12f4060890b03a20444277891708de3aec36e86df0ebe1cd4020876d091221bc2a2851704f2168a088c83b121612f449282bd085213fc08882070f1a21bc371831c8183087446f80bb00fe22dc651863b03d6135c24b8381001e0cec1bb80210672139c27a85db122e10a41e883cd0832030416881b51af601dc476886f0ad608e210ec0bb124a328c31d81eb09ae003c00b8339043a08ec1128056847720ec4438023001e242c0f4833f09b6074446584ef18b1087648b8887194602ec31d81eb09ae0ce441d821d044a10a405d89250b7e01bc3c386f703e2133c15e8ca30c76125c6af8257051201fc45b80ab01521ff43e681b10665087648b883b124a133c44385bf057a242c0e88d5d1d7507ae32f8659124902ee6518023001e07ac05d821d01fa096c710825d110e172c3788653097a242c19f823b1195097665180bb043a03f412d85c30cb207ac011800f0de2194c25e8575118e08ee27881e90475096e46f865911b108ee31d837707021584651823b1216247c443883b122e07442a38c68847719642fc8883120e20d448882b903a211bc0f8823b1b2e23a41db86b50dea0a1a11dc88305f21f2210ec21d0cb2196c47b421d923e199447f40bb83d6361c0c080bb121607ac16988cb067e105446f40bb830207ac169863b19460e041bb83390cb602ec478853b118608740da8d2700ee365c27688670ad6239448282398a9a0d2465b421d8a7612c205dc1eb1b0e328c32d81eb05a6087411c80bb082a234a05dc1eb05a618ec011800f067203f47108879096206d469380771b2e160427680bb10c2209c46788d70a9a07441a48c5e8473230407e88ba843b07ac169833f0de212f427688c5104a388443b81d105720cfc2e085230eca0104193885e83d718ec03f8ca3116e167432c80fd1166053e45481810a7622bc057c33f114d01fe651830f00fe18ec32e859d08d20e3429d80fd0302232c46f833f121501fe1878ca300fe24ac0578383124a053c48581eb097a13041b683da83d701fc4958ca3015e0c3c49282c3029e242c2dd81eb038a1d7c3c285e883d701fc4958ca3015e112c18789250586053c485843f11da16ec5c8881705d6033c0cb870b1dbd065e651819707c907161c185450ab6155c09383db03e63382088c4d90221053e0a7816c832f0e0c0f881ef07b6081c093414f815e))) (q (ReplayFast.packedGroup 6 0x16ec485407f80fe002445b402d801200b449541278e3e0c52090c2c30f01046608c8d5f0196205208ccd5f11f61f2c40a81910d91045e1d988fa822b357c49441098396145c24d40e985ce0c52073c83501af0ecc41540bd897a073a052c44d0b2d00ee32d803a813b0b44417406f8b7a01ba045c699147901de0088c7680c317340ac4059877a0162021c30104a5002630980088083378458e400d8a0a120a004cca3001e005c19c80410086022c0048497074613741688d85001a16547b1400d8086328c0458009092e01041d184dd05a201dc0068e6100c219b4041c89701062122030cca30116002402183a30082125c26e82d11b0a035c450400d8086328c04580090746010425040098086010404e84dd05a211ac006827b1b0a002417f837a801b0274021804109ba0b440b68339094a0184112802d001a3b5c48688570a360292057c1d112190276651808b008600b404e83010082003c00b83e0814b2374578409d925219ac491408b801e005c2a7804305a60104016833d06720ee419882ad060212d408c8e21097616dc2e7808a80eb01d4416881f03a6206a045c923107a246448688890a320ae40e881088107083c432404f83de07c44344043805a01fc65188b9008621d40278083115a19c44598181031a033445788b10f760aec04584c301c2208a045c07f009e328c04188ad0ce222cc06687bb00860dfc1b788a70316107c0cf80a48107013c03f804310ea171465180511166020c453834f09ee12f42788823115e22c415c81d103e214642378e870af2128a041c07f00a200b445c843f115603f4454833f115e173c24588231e6e0ae407387ba80a303f40a7404f994601fc02088b50cda22b4235807f194622d433688ad008621d415e802d117201042158437087622ac40480cf00a2222c027808307ae22a420c846c810701fc45a82bd0e92065c7734051819e01fc45a8ca3070600b445c833d0676182c69d8e610e6215142ab812707b60bd40f98705054a1d8c3a38ead07ae22bc2ed88a8809f0b6403f8809116a022c3f14043805a01fc45c8ca3067a0cec71088b50b7219b4456804f0fc6014408c8d3b0bee222c04188ab013a10ac21d8809022e010c06781870e221eec3a280c107ae22a204ec07f005a22e40208e21116a16e4651866d115a013c2be8383013a0484404409d86760cf4016807f1172014469d8e21116a16e4651866d115a013c3f1814d0117062408b408386760cf4016807f1172014469d8e21116a16e4651866d115a013c3f18339086e022c6728809022e061c3dd405180fe010471088b50b72328c33688ad009e0dfc1b785df0785013e03f8ca3005a22e419c80511152149c1df843f1156013c2d485dd048222bc40480cf06ce01fc45a8ca3005a22e425e83e5058e17a43a1878508561d7c0e2864a809f22d41df843f11560e0c08c85f7082612f423f84ef115e0f941ed846f058e055c0274051867602fc20c8524808301fc651837f06de06140208051010622b433888b3019a02742128e210149027603f80510082328c04188ad0ce222cc0c088af013a352c05e84f9015e22a204ec07f008201446518083115a19c445980cd030a21d404e80a4819b060445782d5025622a419f88a709f217d2052c875194619c4459800f00421eec05288a9018a102c0548bde814b0604457833b0ba2062c1e988a701420a2c411409d80fe01440208ca3010622b433888b3030222bc2e0802d11720634458837f06de107c095818b0f76229c15d882309a20272041c02d00fe014445c8041087e22ac04180fd115206c43dd85c3030a388443a82bb02d60a7a041c05100fe010407e88a906fe0dbc007801706ee00843f184270822020c71081ab10ea031c03c806b0156237458040838fc622a400780210f76030c0538bde80a3137c016837f06760ddc19c8051055e0c0417f89031032111c1f3876711dd0146028804105a60cba028c00f002e014425581af00a50146651802d0106033418f804105a601442a181f880a3020c020838106de0ddc19c805104ea159427485390082014425b823480a3029402840cd924619c448140a5808238847a9405187020dbc041853f00820b4c016837f004230dc0528e3f00a206bc0d28115082a0dfc1b7800f004203a2028c02d07020dbc041853f008230dc0528e3f06fe109425c805081070104169802d06fe0dbc011800f0042060413d800d03ce05740a18083019a06940528e3f022a1054074c0c5083e0522066c37f06de003c01084251c4e014471f80a58a6e215a028c37f0042044c028408380820604011827b0286057400781e7001a06a40d7804106fe0dbc0078021021e06e4212812b018e014629b80dd0fb101060168ca306fe0084052866d00a2020c18f851300820e8c3e1827b04f206a40d7884910ca043c16e820f112d0106651866b06fe00840d681b3036a043c3e487cf04f609e402087b30f6a083c3dc408380a2328c052866d005a01fc19e8017070622e445680830f760b24074888b019a11740d3830d087609042a2855b0aae16542c88a530afa060c2d4812707b6125406482ef03e622bc38287631d59033603f80a5194619b445680830f7603a444582c9005a22e40288257030a202406582f1025a057c17880cb019904b61c185450ab6155c09383db00e6) (q (ReplayFast.packedGroup 6 0xc0401c8655001e005c02981b51da100ee01c800908ae003c00b83391ec600e432a800900ae20ac01d88390c760f140078021097a01fc0c281b5035a06cc3d880c310021f5416480a7019635cc072881e80ff00240078017004201a402982d1038e06f409b82ff01a605e2034c01706ee348c13c83328077060429d803b1059015e32a86610cca20e441a818100c220b427c803b867e209201cc00919461a5c34c80e6805b074c2198800801b02041174009801e005c02b8009067214bc004800f002e015c19c8225001a24240088c77001a20e401684c500d217040f88039110a074438b40398022097c136886d116a0bf4086828e805b0034004800f002e015c016807f007600440118831122a1a740d384f9116224142f9826d01da07a401c407f867213bc1b3404f858e07c4267809b0415003603b804f00d20024007801700ae00b401d805306fe0dbc011833b001a20ac20984f5105a0e4c056807f03d21d74413841f08160702056c393090a1d8203fc08907262e3201dc3390b320d9a006c26d058e013c03485b9005a1954007801700a6015c0048011001a0a7425e84ef09ea3cac3c686e304d2097c01d88f311e206c475d81d105fa072c07a887c807700b432a80690b720a7425e8f2b0f1a1b8c007801700ae002427a84ef0b32013c029800d058e004412f803b03e208240e5807f02b202b4118884a815b072c01680090d16178403486550022074405d8233108101fe0e5822f107d00ee034802d007621a2006c2c7009e003c00b805300d200b402b8009067222b412f885d05be081c3c688b10dc607c4267820906ce07c46cb88ab115a0d6c2b6837f06de0cec2cc84f5115e074443a875d083e22a420583b719820034110404f80d216e4007801700a6365c016865500ae002419c86a10d1208941b384bd0b32164c277804f00fe0b1c795878d0f0e1b8c13688b9115622bc45885f908de3aec0e888750182055c454407f8022208c131881d07260942027c0690b7200b432a804f104620f416182ed0bca04b43c88199031e1c7c3ea880101d20414410404f80d216e4016865500220b1c795878d0dc6082c0f6804e80d300b432a800f002e015c0048339107601fc34d86a1124a22dc1b38225058e09b425e84ef00d204ba03fc00f002e014c0cb80f3107601fc45b826d01be015c1ad801106fe0dbc5e681df083e10946d08133078a2cd40568bfe83bf0f3c36688de832f23fc03f88b7034220ec1368011183d01fe007801700a60044168807f065a23fc01680090d1624ac0cb883b00220dfc00b837705fa119c17f886f088e205c12f8073173501fe47f802d00121a2c4958197001e005c029837f06ee06a42238c9a805b003c00b8053002201fc168802c83a710ac217815d105106c643286a110b900ee32a800900220dbc007820711622134345869d123224542dc8f2b0f0a2b9c01d88110362240444d8105093906c6215842f02ba239a0cbc42b086610bc40b815d11d902ee117884910a6215c796878515ce00ec05d880281db12042428c8e81770bfc007802105960a4c148832d0d6e177c07680c2801302ec00881b1190a003c00b805300120b340cb41b18a2e004400081b1002202ec004836f001e005c5ca806b1de2014a0d8c01101762e5c0e9807f06de003c00b86a9172a021c0358c1f0362014a0c3c1df030d076645481990fd1074e004810d03a500b66c6802c83a700241658011065a0abc00384dc833f23ec1148864832f0e041b785391ce214fa086c00f002e014c0788006817700241c0836f01ae0b2c05d883504d6206c7388539105a065c64f40bb8012035c165801107020dbc007826904e2097c427886b1ce20bf429c80bb00d602f6047808900022ba205dc0d70022003c00b829500a5002603b820303b2002432a829d097a02f40fc8ab50f0e1cdc37b80d700220cf4086817f0142072c10e821f04e2074c0ac87b1049a209c05d8c9f033e37f441640bb801219541c0836f0676145c29c849101760c6210fc07701ae004414e84bd03b202f40fc821d001e005c41a825f10d60564029421d80121954101817f0396087441a8269045a213a10ec0090caa05fc0e5826b04e208b440d4203903e09c444141f9907209c448e4143853606643fc404f8286013a0f5c4eb00ad01a63c689170dc601a20eec1b51a1900a6014851083b320ec138891e83a709c4132881c838b21b445a84fd102906ae1bc88311222138448a41a78b9e003c00b805700a613dc692419f832e07444418519110d065e41d8519106906361c0800f003a005c1bb80210672088c10f856081af035c41a826d1165035e1388273104502f600780170672015c1b384bd09ee02f4278818d00ee0024138827310461a7c06b418d906a241c441891103a217040f88716817b20ec48f8887121609c415c85c903a2090c05e418b897a13341f74143802e0ddc0a1415985fa05620c3c33d0a41060e0c1891d03062444260890683070ffc25f84c7121105ee0bd88f7075e231a0bdc3b1076623020b5c45b04c6099445940db86fe0cec1bb833907be0f8c06d844682bf0af45c98ee082bb0cec19c80db07cd056e494842f11f505661b7800f052a01aa0a7c14f033a067c456414f8f7606843e141438dce0942097c9250542242a096c2c306361c743c485e50b72) (ReplayFast.packedGroup 6 0x10c2021c36f001e013c035801b0012005c010809700fa02cc47087e90602010c748857d014e294c06380dd08c60782059c00901630cec059409780120cec059808b801209ec13c809b00362244422820f10c101f6651808b0cbe002403e80970c6901f600d8009082e01f204bc00907020dbc19e801d06ee189c1b7800f009e01ac00d800906fe008404b88db0fd23d1c23280c30226037204bc5770011022e00d800900ff0cec239404f8012003c19d8021009e01fc058841b0116025c1b980b91d4a3b4405b80c4816302c4004801b001e005c46980a900a501fe058800900360cec34c807f11a502e61c0837f06de0cf400e837705f60bfc3138e74816313740278009003602a405880b9013b1a5c04e40b991c211341bf83770ad2111c4058191086630aa058c6851dad02a605c85d700d1013e00481b30036013c469841d0012006c2bb88d2809f013c004801b067601fc04ec3b311b101fe2eb841d0799013e0048697194606940d781b30036013c2db85d70baa173446987bf11aa236c33088e11d422184413825f03de136c08c404f80121a5c65181b3003610c4027806911a62384330807d9a1e236a034c33b083a0f4a027c0090d2e06bc007833b004204f46b586350a5a05bc011800f03ce3c8200dc00f002e006c004804f1d32014a027c009003635cc1e2800f0042030c01cc0ef000d006e060804f00720f14004807f0216006c0348697078e008c00780a880d3027400d800f078a008403f80c706de01ac004869700d201f2054cd6b03c602bc62b409d813a01fc06087ed001e0f1401080c702160dbc035837f002e014c0d4810f01b90276004801b0d2e003c1e2807f0182042c1bf833b002e0ddc19c8053035203c41f184430531006e00783c5004201fc06380c102160dbc035804f0072002400b87f50b3e23dc0cd840d01622c0400d8bc3010a0d3419281a316e901fe027803900120dbc00780df00fe195434b86850d2602c44418923123a0ae405481230f921e4416881af013a01b4142886b03de0bdc38580c901f502760048697009e02a43e481af0296189404e804f01521f240d78021137e04a203fc0df004201fc26e82d1035e15a419884a505f604a203fc00f002e014c16881af0ad20cc4180807e81bf00240278039078a003c01080a1018a0b440d780b10ad20cc406f8301094a01fe1bd807e81630cf432a86970d26220c48e85cb02be072c05781d10162241a06fc00f00420f1406281af05a20024027803907020dfc1b7833d003a005c1bb8569066204d419980790602051c313837b00fe09ec05780de80ff0c0417e82ad0182013c19e833910d6204c25a892311ee064425d807f188d037e007802303c62ee459140c1878a00241bf800f00421a6406081b30836022c04b8373028e373c09a40c1878a00240078021018235cc05380c3055e001a060c00f078a005c01080c700a6002434c82d1036a0b6a057c023001e078c19e80750baa126c2968883039a213a027c0091a1e013a04bc0090d3206cc20d808b06e6052a030c0e707f5013e01c8009009e018425e80af012e030444282b904e2037c073c6fb0dc6073a06fc5cb050d0306004804f078a003c00b80a7055e001c02940a79ae61a6400780211d4a346c0da80c2812f002401c804f04e21a6403084bd015e328c2b683c5058e16f432f80c101be17646b98f21059610c40818409014e07b417e8ea5012e346a06fc69911120c047488cf70d1a10ac06f40c18012013c01c8061097a1dec057c699194615b419e81cb1e42030405785d5093610c429a848d039a0e6a060c1cb067a22140e881cd1212214c058c5d506a9018601c8009009e1a64651856d00c2032c05881cb1e4203042ea80af110a074448440af83963c8434c8ca30ada0b1c32f80af06023a4467b868d0856037c0e8880f1d9a239206fc8071d9a21ea057c0af091903060e5856d067a10c424c848d03a2123c48640b1801200e42b68271009e1a6403080cb1946030405840cb867a0cec0d5823f0176175469e40b18ada002434c806119460dbc62c8375086224a40c680bb080a151c648875916d60024218818d0d32005c1bb851f11ba337c23380b1074a346c1f840c184e215b427085bd18b20dd421880bb080a07c4204404f807209c4004803b0182138416385bd0196037c190856d001200e4138803b0182032c07380bb01be16f419e81cb1e423d2c138804f120a074444040e7876600e406085bd001209c401d80cb01be05443c687790dc61e1457382c709c20cf448180e701d203b407a88f303e2151c10281090b1503d62b68339054605ea076c56d07020ddc2b084eb02f503a62b6833d06760ce427d85b50bee181c12a889710ca0bcc7948cec81cf00e406085bd001209c401d80cb01be0b1c27085d50bb223c443e80e583a20c8206fc65f0cee240a065c5bd09c21a140218431194617542ec83750cee23c443e81d118b205a40cf40c18076045a05dc33d0672063425940a7872221aa04dc607137d01fe2a5854d1221015e088886c8077343c00440398072002419e833b007620f4300804300ae026c2ab807f0b6a20c43af85d50b9a17643c2882d1072207c2608ea8813720ac00488350cee115203fc5450c020cf419d8ea10aae16d440e88310baa17340f9882d1d5a20e202bc03b107a)))) (q (q (ReplayFast.packedGroup 6 0x29c651801b017e18dc2fb8431064602940c38e99000e053c03480b70582015c00c889111aa209c181809a816f1ee43d8826d057e0c6c38c8ae71e0a24043d7842b085e05743e040578012003c1b7809700d6010c2ec80a71946006c05f86370bee10c419180a51d32001c0a782c100323d2405b826d01360d1402b88a0816f00241b7800f012e01b441c8337076620d204dc2c106760ce4136831b068a1c7438c80a10d8e2b9c6b8811b023e2404155835311d5006e053800900861764218836f001e025c0358e99000e053c03488ad016e1eec45488231172222c162801b0f4e1e243638f4901c622d402bc0a10235013e00380d68087001c027800900ae22e402186350d02026a021c007009e0024007836f012e01b445685330085015e003804f001e0dbc04b806d001218ec05c853300ae328c06086a68173001c02780b7111621d445680090c6a195400d87a70f1202e4060c007115a0024007836f012e01b419b804281733b8445a401b8bfe0bcc31d8f050c86006c40440b7800e22b4004800f06de025c035801706ee181c6e08e1b00f2202442e819100e62dfc09882e2809f0024007836f012e01b4035804f10fa0adc0538ca3017e02dc19b88fb0b7e179c3c387910dee1c7c04c88971b82386c4068865031e0a5a04cc2b70e420a1c12b8098816f029c65180bf056e002447b8273016e225c1738c9f0afe1e0447d85cd0cfe18dc0608902816f029c65180bf0012001c30380b91b61029e004800f06de025c03686551ad601f2027c009001e0dbc04b806d009e1954334867b0cfa35ac4918bed1239013e0d08009001e0dbc04b806b194602fc02786010cfe1a041588637016e0adc05c80c505ce0c5c38e83b30f12029c48e40c58012328c34080c6817300243408007060e307205bc009016e0bac17388071b8221ca054c0c51105013e26e8ca3017e033400481a1067a0ce42fb8607014a013c06d82b7015202e444e88a506361c6457382550c82216c2a2854719da226a06dc3b3110502a60d082b7062e1c641d98ae71246240406d842f11d1013e0d08009001e0dbc04b806d00d60cdc06f80a9009e2212054c607014a06841618e950151037e004800f06de025c03683370c0e02942fb833b114221cc4528ee10f0a2b9c321842b085e339444940cd83420024007836f012e01ac003801706ee18dc2e680cd110a013c4508dc11c3601e40e281311a69013e15b89291d3e1c6457389011e0a10ac0ad804f102903362db81a10586179c3c8871f019a029418b40cd85860684004836f001e025c03585e70f221c7c14b8dc11c3620140c9826d103903062fb80c08193001c00486131172246400a8888804320ac12b8009019200843478d888043001c45688fb00423c2c39040c991a6172c2ea85cd11e2074447d825709b6355c0cf82771091031e1d9889c812f004404b40c59112030e19e833904aa190442c85450a8e33b444040c18e42327c38c85731e0d026e02188ac80fb001c004805700fa026a05fc0810011025e0048097194631dc047808915d2020400040b9800e00240b582731c36227205bc0090baa17342ec887f110a220c139827c815302a4053cee10bce16f443c40a585da0b9c452409d867a14b424d4069817e01a200cc2ed0f0a1e44573871f0c860c6c136801881370df445688b50cee22ca04bc0090caa001c63b80d7010635ac045c007041a208a041c26304da11d440e4065801e005c066805280af02942a988ac809f05744754043876622ca01dc5450a8e33b4458402d8c0e16d200dc42b02ba006a010c007001210c42ac401b915610bc45c4019805a20f2003c00906de008c007804f00d6006401d82af05fe015c021822d046614d400d81b9000e07a200dc01d067a0e0401d837706de0024007804f00d60bec00c80430466189c010837f0226006c0fb80648087005c00c800f0012010c0fb805280cb15dc007802104721fa2021c03b00ae0bec17f801906de003c027806b0036002419d81b90086175c1d04057809e00ec00b837708ce0dbc007806b03c1010e010837f02261fa44058891108a03fc0328b0504d2209a01dc019001e002400b803b0d320774029403b8032003c00b803b1b56014a01dc0190036002401d88d30086238402b809d065d015e19482d31946198446d4043809e00ec085801b0fd2006400480170d0a3a441978dbf1d06059402b81608077010c01d4057801e00846e94043801e005c6aa403b8992002200cc00900761a6434b832b0d0a0dbc007804f00d6006c00b8019074a09d402980430d760ecc1bf83770672236449187f51af6066c22088e9085e2c62021c3770702159c48188f710ca152c35d83f68033002401d869906561a141b7800f009e01ac00d837f06ee008419c80430fda234c4248065162606540c487c300322032021c00900761a5c195836f001e013c035804307661fd200ccd7b08820c1400c404383362c4c03283b3109d00ee004808b0bae10c401d827b04f2026c021885710e2083c45240438086002465186611a1e002401d827b04f2026c02b4043801200ec13d82790136010c041403b8086328c04b803b014e199432f88fa814f135447b40978086002404585d70862328c48189230cee343c494408b8086328c00d800911a6022c46c86650cee238446d807d8b9a) (q (ReplayFast.packedGroup 6 0x35c41a80610b6a072c057853508ed006e0068ca30032001c00485d90862006c45989230cc60a9c48e401b80121764218800d1946006400382a70709003600480190d2a1a4400683790046006c00e82c30caa008417683150e322b9c38e878900360bb400e82c3001a002400c86950caa17942d285bd0c82151c03f40238012006434a804e8043008400d801d0586006400486830d2a19544918273004600b43c8871f063606640ce87ff1d321f3a016c01d001a006400486830d2a248c263801b058619542f285bd01622382011c0090036006434182e9014a386c4384021803a003400d801900121a0c34a86550042248c44484c704e62ad43c8871f0e42229409082eb1032370415987fe8043002400c8695009e006c17680210046006c176801d0586003400c80090d2a195419c802d113a00ec18d871d0f12062c55a403b8332063c3fa8dc1102500b600e801b05da0b0c0068655098e1e02011c01b003a0b0c006801900121a0c34a8655110621cc2638023015216942f287910e3e0c6c0cc818f0fbe3704403402385861e9c3d587890e3e179418d85bd0332067443c87df06e21eda010c01b05da0074006849f0032002434886950caa17fc01188830042030a011c2c3067a1c843c0871d097a060c37c85d50932072c79140218586049c3d5401d801a006c00c80090d061a4434a8655123a24a4139854705da00744428021114217fc78487208043006c00c80090d22007444282b70d0624a4176800d0d2a24742a382730caa0cf419d86071c3621b40f985b50baa24242a487650e3e1bcc18d80870479007600c80090d061a44494800d0d2a24742a3801b04e6195419e833b0bb2007401688a0803b0bb42ff86410f561c7c18a82c10f963a640a1400d8036006400486830d221a5432a833d0672003448e8929122a09cc17680210bee181c4508839057e007418a402180320024348800d067a0cec01088850bb216d2010c01900121a44006891500361a5448e82730d0624a432a833d0676008445085b51c36003400c80090d221754484801b0d2a247413986831252001c1c083770ace21b42a58375050220e40e88c5280430bb419e83390e4217fc00ec71915ce3c4c320876910d9003600c80090d061a5432a801d122202ec25e8021110616fc55a87870f221bdc38f80230012006434a88830036195419e833b010216d42ea890719ce213c04c889d1c360032011c01b0032002434a8655000e181c44e80d70e41008600480190d2a1a0c05d84bd0036248c17682c30caa001c19e833b067217642da85f70c4a00843c2879115ce1c7c32083150a8a33b40b540218bca16f469688d8803b006c00c80090d061a5432a801d004200ec02180470046222440f82ed00ae21fc796827d0f0a06640c78ae70fbe201c0548dc10bfe21ca02bc00f002e07aa011c04700360b0c0048655067a0cec2df8ab50f221c7c39080230baa02042da849b0c0e072c190882080471954021802300ea05fa011c0470036195455a87910e3e1c842df82c30012003470d882101ca2262006c023001e07a400c80090d2a001c140800c808f09cc00d40438012006434a800701ae006400486830036176419e833b0b6a181c05282c30caa010c3c2879115ce1c7c18d85d9067a0cec2da8607014a17dc19c8199033a063c0238e990f9e095432087690f69011e2fb87ff0f5a1f4412a82cd01a6344c3ee40438012176419e833b0b6a189400d82c30caa003c00b8a450bca16f469681eb11a900ee00e801b0586006400486830caa246413982ed0242220401d831b0e3a1e242f285bd0162235a010c01d00360b0c00c80090d061a5432a80bb123209cc17681211102176401087910e3e0c6c01dc199033a1fc474c87c68043195419e8a450bca24142de849511ae18b42bb401d803200243418695097a138405d88308037006400486910d2a001c45988b500361384411401b800e195400480190d2a22cc34188b90d2222d419e833b004216d4303888b003a1e9c3c4862506a2006a010c655000e00640048691116a1a5445985d910ea175445782bd09a616dc06b80e5104500762ff82f3067a0ce412a86410076217200dc5771151006600d80070032002432a807d003a156445a860108623a8449085d70bb2217445788a910ea008441184db03a2040a010c25f1045007603e8655000e019400cc01b000e00640048043083a00740a783110342063c74c887d101a01f46e08c770042225a00ec04300360064004838106de0cf400e837700fa189c64f805718ee011c28f8b130eb2304c2428540808f327c00c8009083a0dfc011800f027e04f402380690236157c19a855503d20e7428081d1164501a664f8655008e00641bf8009083a04fc0038023001e15742ac8601124214f424281e91645015e00d80830011010e004801906fe0dbc21085d7000e006c32a800f002e10c42ac812b00a5006e00c8009067a0cec651862b0c4a16d200cc00700120dbc007809700d6010c2ec8e9900d210c40a780a71946006c05f8323014a00643e788e1107a0b04136831b068a1c74050878902363d2449440198036010c00485d90862003c1b7809700da01ac0538ca3017e0c8c05281871d32001c0a780190f8620ac44b88f104da026c141803680330024007836f012e01b403580430bb2) (ReplayFast.packedGroup 6 0x154033808500ae2d147678b2315f600ac2408051000a1c8c3938b410d561cfc01680a31946075c1958792800b0144396800500a5019e01e839f003237fc0428057168a3b3c5918afb00560d7c39187290e4e1aac68c873f0126014c5a0802d19461dbc1e38e091935014e1c5813300a5015601e8019008237fc0428069168a3b3c5918b0700560254700835e805312040144041803205c41ae8c77174a06ec5c5402d88b2161c1da40058126070c002402783ca006e2b78ae88033163400c801b044e3024742827f048a00b200dc0190b1a34bc0e5806b097a0d1c00d8027075a01ec3cd803f1a4635f403c846702aa010415a82d505a20b341e781250296072436689b9131a268c4db89510b7e19e4190401b803201ac4c88d2f00dd006600c806b00c637fc46e8ae88033006402a801b06ae047202ac019068e01541d6864702e601ec01f8467008e14a400b8091011a2cdc57c8b3906ba399a023c38b07f2011a02ac06b00dd006600c83471f06005a013c1db0122005a00cc06b00320e3c09d805b004a2e8200cc06b00323784037401980e603740a4806b0b1a01bc718822d00da0f3c033802715fe00645854027811e39fc10d802700a901ce035801500df0794574406d879e25bc4a4896704e21b32035c1711bfe07fa00cc3c702a60062034c08515f50196019876a803b016c00e4025871e011c1d6805f007e3afc6d180311c72092408381451c62059c20080250782027a030caf903762bda02ec3cb0791015e1a382d680ab313c6198b8e80a70fe40b1402180620e3c7344015802a0082027c03100ba39ac1d58141007e36d412782a903ea013c029405186c6384a003c00718d5013e00380d0808f001c5204043800e0ea201dc0071c4900e60038388806f001c05a4025800e0092016c227006a124c100828d007237ca010c0070b1a0e2c52081bf045a3a2200bc01703fa0082011c08f183d008600b81e51625005e0088017023900661ae8210802f018c00b8019000200760038139075a39b401f80311c3201741d4817d01aa014a00cc01707260e3c00c801b800e38641c78a41020e38e200cc3ad1cda01ec71c85290289005e1c98395184a31dc1c78e0b00ba005c00c8c310a1615ec2d386eb0d5a1bbc3938741000e0d74017873906820ed41f483c5089a107c295862d07120eac22f4019802e0e3c7058213187a03dc2d386ef0a161ce41f68c28802f34bc60940158b36091c25380070a1a0eb402f838b042e36e2007c08915d500361ae8b4a80130fac25640078036006400380090a76003c00b8f4700a9001e011816d0032006c006800906720d9c007801700a6071c27784bd0042328c0038015005a176400e85c70076198c01b403b907a246413681f1022900de4948839122a1fe417682bf04da07c40cc8d42805b0ce400d836709de12f41128021001a328c0168663121220e448a8885057e0382016c01b06720d9c27784bd044a15b448680c91079005600d800906720d9c27784bd044a00842b686130c7610c42ec8037007600b44848839122a0054442403b8012006c21885d9003233dc31d833906ce13bc25e8225004215b43098811101e200400a8806806f002400d84310bb23a8431d833906ce13bc25e8225004215b4309885910d2219c00a881c805b0084175818f0586002419c8367086216dc25e826306261c743c485e8800f006400d800d00120ce41b3800f002e014c0e384ef097a0084651800711b6209c46b81d90586198c13681f111c2082c67b86e110161c741758312803b008400d800d1946002419e801d0cc624242968eb0803b006c0048431003a13d4486401d801210c400e890c8043006400d8007001200b42eb88a9001a1754457833f114e014445a85d910ea0af4010800f002e0ce41b384ef00a6208c45881c703e21f8c05580ea805b006400d802d000e003402888b5008613d445785bb09de22c441181f1058e008400485e9006e1e3404586e30a6602b4104402d800e208c0038043114e00ec458801b001a006402888b500120b1c27f809d03960984372879100de00b201dc0070036006400484e7007622ba021c413000e007445780190012229c01dc33f005b02c445440218036001c006801900a2002419e84bd004217541c34021916a160c457401d8036002419e83868037007400d84bd0196002200ec01b097a00341a7401b8036003400c8007001200b401d8875115e007407e8f4711521eec06b802110450076003801b007621d400e800d194600640048385116a180467b82bd00462024454843f1156033c3a1842b1d52193c3c282e506161c0442e81ef104500ee00e800d194619e40048019003600b401d8cf704e610c42e68815121222141bb801700f2001c19e833906ea20e40e88c5909f633bc436828100e62e2201dc273001a328c3338019000e00241c2890d111203f47a388e10f9e008441e402d803a00346518019000e002400780170baa10c41c28f4700a5007600388b3001200640068ca3003a2474331892319ee204c175818f0c02006c44182b70046236421f88e9019e1d0c754842b0f22193c38f830b02d60c4a011c0b30031007600d8883001a0064003800901fa3d1c46c87c9003a241c06b883500430744030401d801200647a387c9001a03f446c85cd0036220c003833d0676))) (q (ReplayFast.packedGroup 5 0x17c01c850f0f16012c368805d06b20fcc1ee8439007618bc20f400782ea0e9c025805f049e0aa40fd835901b2001a004c3ab007e017c1c78e5f1cd636d471c8021049e37140fa8036800b05c40028e31174100160028003001e0d5c697805b193231dc650839900120fb42568c5480132fe40048c0c801f079459f400598ee022405e80050002024402d8b7e800b327c0098c9b000a02242c283eb00020e5c007845117522342007c58507d600041cb800f14590016002801380020702002cc9b00020fac1cb8089171a12140178004801f11f46fb400d80960e9c79c86d11b220132002c50903aa1c22001c0031a5e00440018c77004e023c04889911625000e00783ad0036003c0028013001a003c00e801f011e2ca45818f6f007e0eb47188da51656053422780031b862bda00fc08f0c8e3dba002c005001e003400e808f1649004e0318eab007e0eb402f8da50026348a00ec0631895003600783ad001a006e00e8ebf1cda00941248528802b024400d40138696016400a400d801a003c047801a801b00340078eab00360d0c009401b80c631da00ac38b0a1a12bc1ac86271d6e08b4749400d800a003c0068023002d003600f800f00c6001400d800d011e0eb46d2814d1c62018c63e8bfd0efe37845e5400d800a003c00f8e3100c62d3c5998b09005200546f08b4d15fa0034125402996a20b5c0dd401f801e05cc00f800f008e00a401580911d56191c0318048805700bc02887291a320244031802b011a2cda015c08d06c600fc03183ad1672114c030807b08ce14a2014c01f001e0014011c09100c60234599401f801e191c00b8eab00c600a41b18023003d00a658d808f0091007e0dd8b108037086c10a8b32801f003c6ff801998ee02245d0400f8432002e008801a800b00140078019068e38aa002c347001e0064765800f075a00fc2338079005200141a38017011a024402f801900922c841af872319fa002c0238043160a2ce40be81010556019457c400b800a0d1c00b808d00520244590801900920d7c3918cfd06c2003c01f83ad00f2053400f802b00660184733874f167205cc005402b868e00647bf800e8053018c007c005023a00146ff81e0800b00144c8800f00520792007c02b000a34bc007402b98ee00a63d18004801707945824005800a002c1c7805b02760092005c00b003231dc0478b23011e015c009c1bb1689002e0318005803200140798a62800b001400c80411bfe00a41b58ae917160d841a38b7304361afc5d180530016004c7b140299bfe00641b5836115d200ac0148b8a80571c1c5b94029843600a2002c03d073e00640208dff0b22) (q (ReplayFast.packedGroup 3 0x24005801a80130044005800516fd001e03b808f00ee024403b8257000e001400b800100062c54018800d074e0022006c0111701001e03b8257000a005c003801900be00d400280010006003c009800c803300440008d2f15c9001e03b801904ae001400b83a7008a00040018e1708ce1b6c1ad801d0062013c003401d963606ec587401980ee095c0028011170e2ebc0dd8b7a801700046ff800a801300246da8e6d000d003e01a805f0002000c007800c8023021c042801100022c4c6ff80710239004600081b70009000600880010031006e0488087172d004e01f8e73075605dc69180f9049d003e1f9838b0756) (ReplayFast.packedGroup 0 0x10c8001002a0022000c00900c60014003801706ca000400186da8013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23403 : (runProg 6 (evenMask 217) (s23403,get4 s23403 0) p23403).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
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
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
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
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h30 h44 h68 h84 h85 h94 h98 h104 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6505 u30 30) u44 44) u94 94) u108 108)
  have u89 := (R (R (R (R Z6506 u30 30) u44 44) u94 94) u108 108)
  have u59 := (R (R (R (R Z6507 u30 30) u44 44) u94 94) u108 108)
  have u123 := (R (R (R (R Z6508 u30 30) u44 44) u94 94) u108 108)
  have u34 := (R (R (R (R (R Z7690 u30 30) u44 44) u94 94) u98 98) u108 108)
  have u40 := (R (R (R (R (R Z7705 u30 30) u44 44) u94 94) u104 104) u108 108)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u38 := (R u40 (R u37 (R u34 Z1906 34) 37) 40)
  have good : Claims4 f s23403 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4192 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1002,Z5278,Z1002,Z1002⟩,⟨Z2325,(R (R (R (R Z7346 u30 30) u44 44) u94 94) u108 108),Z2325,Z2325⟩,(R u121 Z3132 121)⟩,⟨⟨(R u8 Z355 8),Z4452,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R (R Z1252 u72 72) u84 84),Z5676,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u34 Z2557 34),(R (R Z7668 u44 44) u108 108),(R u34 Z2557 34),(R u34 Z2557 34)⟩,Z3292⟩,⟨⟨(R Z640 u5 5),Z4670,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1586 91),Z6911,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R Z2698 u84 84),Z3572⟩,⟨⟨Z775,Z5109,Z775,Z775⟩,⟨(R u101 Z1899 101),(R (R Z7075 u44 44) u108 108),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2872,Z3840⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4268 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,(R Z5357 u84 84),Z1108,Z1108⟩,⟨Z2377,Z7429,Z2377,Z2377⟩,(R Z3184 u30 30)⟩,⟨⟨Z459,Z4504,Z459,Z459⟩,⟨(R u27 Z1371 27),Z5702,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2606,(R (R (R (R Z7716 u30 30) u44 44) u94 94) u108 108),Z2606,Z2606⟩,Z3310⟩,⟨⟨Z678,Z4718,Z678,Z678⟩,⟨Z1641,Z6947,Z1641,Z1641⟩,(R Z2777 u38 38),Z3620⟩,⟨⟨(R u8 Z797 8),Z5138,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u37 Z1972 37),(R (R (R (R Z7121 u30 30) u44 44) u94 94) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R Z2906 u104 104),Z3880⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4320,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1181,(R Z5403 u84 84),Z1181,Z1181⟩,⟨Z2429,Z7476,Z2429,Z2429⟩,(R Z3233 u59 59)⟩,⟨⟨Z506,Z4564,Z506,Z506⟩,⟨(R u27 Z1400 27),Z5803,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2649,(R (R Z7820 u44 44) u108 108),Z2649,Z2649⟩,Z3417⟩,⟨⟨Z715,Z5069,Z715,Z715⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u38 38),(R (R Z6986 u30 30) u94 94),(R (R u34 (R Z1734 u33 33) 34) u38 38),(R (R u34 (R Z1734 u33 33) 34) u38 38)⟩,Z2804,Z3694⟩,⟨⟨Z830,Z5168,Z830,Z830⟩,⟨(R u121 Z2109 121),(R (R Z7195 u44 44) u108 108),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 Z2951 57),Z4092⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4388,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1208,Z5491,Z1208,Z1208⟩,⟨(R Z2458 u44 44),(R (R Z7546 u44 44) u108 108),(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3270⟩,⟨⟨(R Z586 u4 4),Z4620,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R (R Z1496 u89 89) u94 94),Z6884,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,Z2665,Z3510⟩,⟨⟨Z752,Z5088,Z752,Z752⟩,⟨(R u40 Z1824 40),Z7024,(R u40 Z1824 40),(R u40 Z1824 40)⟩,Z2853,Z3786⟩,⟨⟨Z929,Z5189,Z929,Z929⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R Z7275 u44 44) u108 108),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,Z3052,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4212,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1013 u4 4),Z5299,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨Z2336,(R (R Z7363 u44 44) u108 108),Z2336,Z2336⟩,(R u121 Z3143 121)⟩,⟨⟨(R u40 (R u8 Z363 8) 40),Z4468,(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨(R (R Z1330 u25 25) u30 30),Z5680,(R (R Z1330 u25 25) u30 30),(R (R Z1330 u25 25) u30 30)⟩,⟨Z2563,Z7673,Z2563,Z2563⟩,Z3298⟩,⟨⟨Z656,Z4684,Z656,Z656⟩,⟨(R u91 Z1596 91),Z6923,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u37 (R u21 Z2710 21) 37),Z3578⟩,⟨⟨(R u8 Z779 8),Z5113,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u101 Z1904 101),Z7083,(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u40 Z2878 40),Z3860⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R Z4284 u84 84),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1137,(R Z5361 u84 84),Z1137,Z1137⟩,⟨Z2381,(R (R Z7438 u30 30) u94 94),Z2381,Z2381⟩,Z3195⟩,⟨⟨Z475,Z4520,Z475,Z475⟩,⟨(R u91 Z1380 91),Z5755,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2626,(R (R Z7724 u30 30) u94 94),Z2626,Z2626⟩,Z3316⟩,⟨⟨Z686,Z4728,Z686,Z686⟩,⟨Z1651,Z6953,Z1651,Z1651⟩,Z2786,Z3637⟩,⟨⟨Z809,Z5150,Z809,Z809⟩,⟨(R u101 Z1998 101),(R (R Z7138 u44 44) u108 108),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2931 121),Z3884⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4344,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1193,(R Z5409 u84 84),Z1193,Z1193⟩,⟨Z2433,Z7488,Z2433,Z2433⟩,Z3257⟩,⟨⟨Z512,Z4580,Z512,Z512⟩,⟨(R u27 Z1404 27),Z5821,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2653,(R (R Z7825 u44 44) u108 108),Z2653,Z2653⟩,Z3436⟩,⟨⟨(R Z722 u94 94),(R Z5073 u84 84),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1773,(R (R Z6990 u30 30) u94 94),Z1773,Z1773⟩,Z2813,Z3724⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z5175,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z2150,Z7209,Z2150,Z2150⟩,(R u57 Z2955 57),Z4108⟩⟩,⟨⟨⟨(R Z294 u72 72),Z4404,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u8 Z1213 8),Z5500,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R Z7550 u44 44) u108 108),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3274⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4636,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u27 Z1558 27),(R (R Z6890 u30 30) u94 94),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2675,Z3519⟩,⟨⟨Z758,Z5095,Z758,Z758⟩,⟨(R u37 Z1880 37),Z7030,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2857,Z3811⟩,⟨⟨(R Z933 u84 84),(R Z5196 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z2276,Z7286,Z2276,Z2276⟩,(R (R Z3076 u44 44) u59 59),Z4156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4236,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z5321 u84 84),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z2348,Z7397,Z2348,Z2348⟩,Z3155⟩,⟨⟨(R u40 (R u8 Z373 8) 40),Z4480,(R u40 (R u8 Z373 8) 40),(R u40 (R u8 Z373 8) 40)⟩,⟨(R (R Z1354 u89 89) u94 94),Z5688,(R (R Z1354 u89 89) u94 94),(R (R Z1354 u89 89) u94 94)⟩,⟨Z2578,Z7683,Z2578,Z2578⟩,Z3302⟩,⟨⟨Z668,Z4696,Z668,Z668⟩,⟨Z1626,Z6934,Z1626,Z1626⟩,(R u101 Z2734 101),Z3593⟩,⟨⟨(R u8 Z786 8),Z5123,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R (R Z1957 u98 98) u104 104),Z7091,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,Z2889,Z3864⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4296 u84 84),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1144 u85 85),(R Z5378 u84 84),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2389,(R (R Z7442 u30 30) u94 94),Z2389,Z2389⟩,(R Z3206 u94 94)⟩,⟨⟨Z486,Z4536,Z486,Z486⟩,⟨(R u91 Z1390 91),Z5776,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2639,(R (R Z7777 u44 44) u108 108),Z2639,Z2639⟩,Z3337⟩,⟨⟨Z699,(R Z5057 u84 84),Z699,Z699⟩,⟨(R Z1655 u94 94),(R (R Z6971 u30 30) u94 94),(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2792,Z3661⟩,⟨⟨Z816,Z5155,Z816,Z816⟩,⟨(R u40 (R u8 Z2030 8) 40),(R (R Z7157 u44 44) u108 108),(R u40 (R u8 Z2030 8) 40),(R u40 (R u8 Z2030 8) 40)⟩,(R u121 Z2940 121),(R Z4060 u84 84)⟩⟩,⟨⟨⟨(R u68 Z182 68),Z4358,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨(R Z1197 u85 85),(R Z5414 u84 84),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2438,Z7509,Z2438,Z2438⟩,(R Z3262 u123 123)⟩,⟨⟨(R u91 Z541 91),Z4594,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1426 91),Z5845,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2657,(R (R Z7830 u44 44) u108 108),Z2657,Z2657⟩,Z3449⟩,⟨⟨Z728,(R Z5079 u84 84),Z728,Z728⟩,⟨Z1801,Z7005,Z1801,Z1801⟩,Z2830,Z3756⟩,⟨⟨Z898,Z5179,Z898,Z898⟩,⟨(R (R Z2167 u98 98) u108 108),Z7235,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,(R u121 Z2975 121),Z4124⟩⟩,⟨⟨⟨Z300,Z4420,Z300,Z300⟩,⟨(R u8 Z1220 8),Z5574,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u121 Z2516 121),Z7562,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3278⟩,⟨⟨(R u68 Z596 68),Z4652,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u27 Z1565 27),Z6898,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2681,Z3539⟩,⟨⟨Z764,Z5099,Z764,Z764⟩,⟨(R u101 Z1891 101),Z7038,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2861,Z3820⟩,⟨⟨(R u27 Z945 27),Z5228,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z2299,(R (R Z7296 u30 30) u94 94),Z2299,Z2299⟩,(R (R Z3101 u108 108) u123 123),Z4172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4252,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 Z1099 21),(R Z5335 u84 84),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z2368,Z7407,Z2368,Z2368⟩,Z3179⟩,⟨⟨(R u65 Z437 65),Z4492,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1358 u89 89) u94 94),Z5692,(R (R Z1358 u89 89) u94 94),(R (R Z1358 u89 89) u94 94)⟩,⟨(R Z2591 u98 98),(R (R (R (R Z7712 u30 30) u44 44) u94 94) u108 108),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3306⟩,⟨⟨Z672,Z4708,Z672,Z672⟩,⟨(R Z1630 u30 30),Z6941,(R Z1630 u30 30),(R Z1630 u30 30)⟩,Z2764,Z3614⟩,⟨⟨(R u8 Z791 8),Z5134,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u40 (R u37 Z1961 37) 40),Z7112,(R u40 (R u37 Z1961 37) 40),(R u40 (R u37 Z1961 37) 40)⟩,Z2896,Z3874⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4304 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1152 21),(R Z5388 u84 84),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2415,(R (R Z7470 u44 44) u108 108),Z2415,Z2415⟩,(R Z3210 u94 94)⟩,⟨⟨Z498,Z4552,Z498,Z498⟩,⟨(R u27 Z1396 27),Z5796,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2645 u123 123),Z7789,(R Z2645 u123 123),(R Z2645 u123 123)⟩,Z3373⟩,⟨⟨Z706,Z5064,Z706,Z706⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6977,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2800,Z3670⟩,⟨⟨(R Z825 u72 72),Z5162,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u57 Z2070 57),Z7174,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u57 Z2947 57),Z4076⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u72 72) u84 84),Z4372,(R (R (R u68 Z192 68) u72 72) u84 84),(R (R (R u68 Z192 68) u72 72) u84 84)⟩,⟨Z1202,Z5468,Z1202,Z1202⟩,⟨(R u40 Z2449 40),(R (R Z7518 u30 30) u94 94),(R u40 Z2449 40),(R u40 Z2449 40)⟩,Z3266⟩,⟨⟨(R u91 Z554 91),Z4608,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1447,Z5855,Z1447,Z1447⟩,⟨Z2661,Z7838,Z2661,Z2661⟩,Z3465⟩,⟨⟨Z739,(R Z5084 u84 84),Z739,Z739⟩,⟨Z1817,(R (R Z7019 u44 44) u108 108),Z1817,Z1817⟩,Z2839,Z3763⟩,⟨⟨Z914,Z5183,Z914,Z914⟩,⟨(R (R Z2194 u44 44) u59 59),(R (R Z7244 u30 30) u94 94),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,(R u121 Z2979 121),Z4132⟩⟩,⟨⟨⟨(R Z348 u72 72),Z4436,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1236,Z5669,Z1236,Z1236⟩,⟨Z2537,(R (R Z7640 u30 30) u94 94),Z2537,Z2537⟩,Z3282⟩,⟨⟨(R u68 Z608 68),Z4662,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u27 Z1572 27),Z6905,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2690,Z3566⟩,⟨⟨Z771,Z5105,Z771,Z771⟩,⟨(R u101 Z1895 101),(R (R Z7061 u44 44) u108 108),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2868,Z3829⟩,⟨⟨(R u91 Z979 91),Z5254,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z2311 101),(R (R Z7313 u44 44) u108 108),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u57 Z3106 57),Z4180⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4196,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1010 u4 4),Z5282,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z2329,(R (R Z7347 u30 30) u94 94),Z2329,Z2329⟩,(R u121 Z3136 121)⟩,⟨⟨(R u8 Z356 8),Z4456,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R (R Z1253 u72 72) u84 84),Z5677,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u34 Z2558 34),(R (R Z7669 u44 44) u108 108),(R u34 Z2558 34),(R u34 Z2558 34)⟩,Z3293⟩,⟨⟨Z645,Z4672,Z645,Z645⟩,⟨(R u91 Z1590 91),Z6918,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z2699 u84 84),Z3574⟩,⟨⟨Z776,Z5110,Z776,Z776⟩,⟨(R u101 Z1901 101),Z7076,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u40 Z2873 40),Z3854⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4272 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1114,(R Z5358 u84 84),Z1114,Z1114⟩,⟨Z2378,Z7430,Z2378,Z2378⟩,Z3186⟩,⟨⟨Z465,Z4508,Z465,Z465⟩,⟨(R u27 Z1374 27),Z5705,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2616 u59 59),(R (R (R (R Z7717 u30 30) u44 44) u94 94) u108 108),(R Z2616 u59 59),(R Z2616 u59 59)⟩,Z3312⟩,⟨⟨Z680,Z4720,Z680,Z680⟩,⟨Z1642,(R (R Z6948 u30 30) u94 94),Z1642,Z1642⟩,(R Z2778 u38 38),Z3632⟩,⟨⟨Z804,Z5139,Z804,Z804⟩,⟨(R u101 Z1995 101),(R (R Z7122 u30 30) u94 94),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R Z2909 u104 104),Z3881⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4328,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1182,(R Z5404 u84 84),Z1182,Z1182⟩,⟨Z2430,Z7477,Z2430,Z2430⟩,(R Z3234 u59 59)⟩,⟨⟨Z507,Z4568,Z507,Z507⟩,⟨(R u27 Z1401 27),Z5805,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2650,(R (R Z7821 u44 44) u108 108),Z2650,Z2650⟩,Z3432⟩,⟨⟨(R Z718 u94 94),Z5070,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u38 38),(R (R Z6987 u30 30) u94 94),(R (R u34 (R Z1735 u33 33) 34) u38 38),(R (R u34 (R Z1735 u33 33) 34) u38 38)⟩,Z2805,Z3716⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5171,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z2112,Z7196,Z2112,Z2112⟩,(R u57 Z2952 57),Z4096⟩⟩,⟨⟨⟨Z247,Z4394,Z247,Z247⟩,⟨(R u8 Z1209 8),Z5494,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2465,(R (R Z7547 u44 44) u108 108),Z2465,Z2465⟩,Z3271⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z4624,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R (R (R Z1498 u85 85) u89 89) u94 94),Z6885,(R (R (R Z1498 u85 85) u89 89) u94 94),(R (R (R Z1498 u85 85) u89 89) u94 94)⟩,Z2666,Z3512⟩,⟨⟨Z753,Z5090,Z753,Z753⟩,⟨(R u40 (R u34 Z1830 34) 40),Z7025,(R u40 (R u34 Z1830 34) 40),(R u40 (R u34 Z1830 34) 40)⟩,Z2854,Z3789⟩,⟨⟨(R Z930 u84 84),Z5190,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z7276 u44 44) u108 108),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R (R Z3073 u44 44) u59 59),Z4148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4220,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1014 u4 4),Z5309,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z2341,(R (R Z7377 u44 44) u108 108),Z2341,Z2341⟩,(R u121 Z3144 121)⟩,⟨⟨(R u8 Z367 8),Z4472,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R Z1331 u25 25),Z5683,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨Z2568,Z7675,Z2568,Z2568⟩,Z3299⟩,⟨⟨Z660,Z4688,Z660,Z660⟩,⟨(R u91 Z1597 91),(R (R Z6925 u44 44) u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u37 (R u21 Z2716 21) 37),Z3579⟩,⟨⟨Z780,Z5114,Z780,Z780⟩,⟨(R u101 Z1939 101),(R (R Z7084 u30 30) u94 94),(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2881,Z3861⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4288 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1140,(R Z5362 u84 84),Z1140,Z1140⟩,⟨Z2382,(R (R Z7439 u30 30) u94 94),Z2382,Z2382⟩,Z3196⟩,⟨⟨Z478,Z4524,Z478,Z478⟩,⟨(R u91 Z1381 91),Z5768,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2627,(R (R Z7727 u30 30) u94 94),Z2627,Z2627⟩,Z3317⟩,⟨⟨Z689,Z4732,Z689,Z689⟩,⟨Z1652,Z6954,Z1652,Z1652⟩,Z2788,Z3639⟩,⟨⟨Z810,Z5151,Z810,Z810⟩,⟨(R u101 Z1999 101),(R (R Z7152 u44 44) u108 108),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2932 121),Z3886⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4348,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1194,(R Z5410 u84 84),Z1194,Z1194⟩,⟨Z2434,(R (R Z7505 u44 44) u108 108),Z2434,Z2434⟩,(R Z3258 u123 123)⟩,⟨⟨(R u27 Z518 27),Z4584,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1421 91),Z5824,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2654,(R (R Z7826 u44 44) u108 108),Z2654,Z2654⟩,Z3437⟩,⟨⟨(R Z723 u94 94),(R Z5074 u84 84),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1787 u33 33),(R (R Z7002 u44 44) u108 108),(R Z1787 u33 33),(R Z1787 u33 33)⟩,Z2815,Z3739⟩,⟨⟨Z883,Z5176,Z883,Z883⟩,⟨Z2162,Z7229,Z2162,Z2162⟩,(R u57 Z2956 57),Z4112⟩⟩,⟨⟨⟨(R Z295 u72 72),Z4408,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u8 Z1217 8),Z5525,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z7551 u44 44) u108 108),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3275⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4640,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u27 Z1559 27),(R (R Z6894 u44 44) u108 108),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2676,Z3521⟩,⟨⟨Z759,Z5096,Z759,Z759⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),Z7032,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,Z2858,Z3813⟩,⟨⟨(R Z935 u84 84),(R Z5199 u84 84),(R Z935 u84 84),(R Z935 u84 84)⟩,⟨(R u37 Z2278 37),Z7290,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3096,Z4162⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4240,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,(R Z5322 u84 84),Z1095,Z1095⟩,⟨(R Z2350 u38 38),(R (R Z7400 u30 30) u94 94),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3158⟩,⟨⟨Z406,Z4484,Z406,Z406⟩,⟨(R (R Z1355 u89 89) u94 94),Z5689,(R (R Z1355 u89 89) u94 94),(R (R Z1355 u89 89) u94 94)⟩,⟨Z2580,Z7685,Z2580,Z2580⟩,Z3303⟩,⟨⟨Z669,Z4698,Z669,Z669⟩,⟨(R Z1627 u30 30),(R (R Z6935 u30 30) u94 94),(R Z1627 u30 30),(R Z1627 u30 30)⟩,(R u101 Z2738 101),Z3595⟩,⟨⟨Z787,Z5129,Z787,Z787⟩,⟨Z1958,Z7092,Z1958,Z1958⟩,Z2890,Z3866⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4298 u84 84),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z1145 u85 85) u94 94),(R Z5379 u84 84),(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨Z2392,Z7459,Z2392,Z2392⟩,(R Z3207 u94 94)⟩,⟨⟨Z488,Z4540,Z488,Z488⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5779,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R Z2641 u123 123),(R (R Z7778 u44 44) u108 108),(R Z2641 u123 123),(R Z2641 u123 123)⟩,Z3339⟩,⟨⟨Z701,Z5059,Z701,Z701⟩,⟨(R Z1656 u94 94),Z6973,(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2794,Z3663⟩,⟨⟨Z819,Z5158,Z819,Z819⟩,⟨(R u40 (R u8 Z2031 8) 40),Z7158,(R u40 (R u8 Z2031 8) 40),(R u40 (R u8 Z2031 8) 40)⟩,(R u121 Z2942 121),Z4064⟩⟩,⟨⟨⟨(R (R (R u68 Z188 68) u72 72) u84 84),Z4360,(R (R (R u68 Z188 68) u72 72) u84 84),(R (R (R u68 Z188 68) u72 72) u84 84)⟩,⟨(R Z1198 u85 85),Z5427,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2439,Z7510,Z2439,Z2439⟩,(R Z3263 u123 123)⟩,⟨⟨(R u91 Z544 91),Z4596,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1427 91),Z5850,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2658,Z7835,Z2658,Z2658⟩,Z3456⟩,⟨⟨Z731,(R Z5081 u84 84),Z731,Z731⟩,⟨Z1811,(R (R Z7016 u44 44) u108 108),Z1811,Z1811⟩,Z2833,Z3758⟩,⟨⟨Z901,Z5180,Z901,Z901⟩,⟨(R Z2168 u98 98),(R (R (R (R Z7241 u30 30) u44 44) u94 94) u108 108),(R Z2168 u98 98),(R Z2168 u98 98)⟩,(R u121 Z2976 121),(R Z4126 u84 84)⟩⟩,⟨⟨⟨(R u8 Z308 8),Z4424,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u8 Z1221 8),Z5576,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u121 Z2519 121),Z7563,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3279⟩,⟨⟨(R u68 Z602 68),Z4656,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u27 Z1566 27),Z6899,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2684,Z3543⟩,⟨⟨Z765,Z5100,Z765,Z765⟩,⟨(R u101 Z1892 101),(R (R Z7042 u30 30) u94 94),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u40 Z2862 40),Z3823⟩,⟨⟨(R u27 Z954 27),Z5249,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z2304 101),(R (R Z7300 u44 44) u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R (R Z3102 u108 108) u123 123),Z4174⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4256 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 Z1101 21),(R Z5336 u84 84),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2371,Z7408,Z2371,Z2371⟩,(R Z3180 u30 30)⟩,⟨⟨(R u65 Z441 65),Z4496,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1363 27),Z5695,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2592 u98 98),(R (R (R (R Z7713 u30 30) u44 44) u94 94) u108 108),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3307⟩,⟨⟨Z673,Z4710,Z673,Z673⟩,⟨Z1631,Z6942,Z1631,Z1631⟩,Z2771,Z3615⟩,⟨⟨(R u8 Z792 8),Z5135,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u40 (R u37 Z1962 37) 40),Z7113,(R u40 (R u37 Z1962 37) 40),(R u40 (R u37 Z1962 37) 40)⟩,Z2898,Z3875⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4308 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1154,(R Z5397 u84 84),Z1154,Z1154⟩,⟨Z2418,(R (R Z7471 u44 44) u108 108),Z2418,Z2418⟩,Z3211⟩,⟨⟨Z499,Z4556,Z499,Z499⟩,⟨(R u27 Z1397 27),Z5797,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2646 u123 123),Z7791,(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3375⟩,⟨⟨Z708,Z5065,Z708,Z708⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6978,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2801,Z3689⟩,⟨⟨(R Z827 u72 72),Z5163,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u121 Z2093 121),(R (R Z7177 u30 30) u94 94),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2948 57),Z4080⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u72 72) u84 84),Z4376,(R (R (R u68 Z193 68) u72 72) u84 84),(R (R (R u68 Z193 68) u72 72) u84 84)⟩,⟨(R u8 Z1204 8),Z5470,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u40 Z2450 40),(R (R Z7519 u30 30) u94 94),(R u40 Z2450 40),(R u40 Z2450 40)⟩,Z3267⟩,⟨⟨(R u91 Z557 91),Z4612,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R (R Z1470 u25 25) u30 30),Z5856,(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,⟨Z2662,Z7843,Z2662,Z2662⟩,Z3495⟩,⟨⟨Z745,(R Z5085 u84 84),Z745,Z745⟩,⟨Z1818,(R (R Z7020 u44 44) u108 108),Z1818,Z1818⟩,Z2841,Z3776⟩,⟨⟨Z918,Z5184,Z918,Z918⟩,⟨(R (R Z2195 u44 44) u59 59),(R (R Z7246 u30 30) u94 94),(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,(R u121 Z2980 121),Z4134⟩⟩,⟨⟨⟨(R Z349 u72 72),Z4440,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1242,Z5673,Z1242,Z1242⟩,⟨Z2541,(R (R Z7653 u44 44) u108 108),Z2541,Z2541⟩,Z3283⟩,⟨⟨(R Z614 u108 108),Z4664,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1580 91),(R (R Z6906 u30 30) u94 94),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R Z2695 u84 84),Z3568⟩,⟨⟨Z772,Z5106,Z772,Z772⟩,⟨(R u101 Z1896 101),Z7068,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u40 Z2869 40),Z3830⟩,⟨⟨(R u91 Z980 91),Z5255,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z2313 101),Z7314,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 Z3112 57),Z4182⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4200,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1011,Z5283,Z1011,Z1011⟩,⟨Z2330,(R (R Z7349 u30 30) u94 94),Z2330,Z2330⟩,(R u121 Z3137 121)⟩,⟨⟨(R u40 (R u8 Z357 8) 40),Z4460,(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨Z1307,Z5678,Z1307,Z1307⟩,⟨(R u34 Z2560 34),(R (R Z7670 u44 44) u108 108),(R u34 Z2560 34),(R u34 Z2560 34)⟩,Z3294⟩,⟨⟨Z647,Z4676,Z647,Z647⟩,⟨(R u91 Z1591 91),Z6920,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u37 Z2703 37),Z3575⟩,⟨⟨Z777,Z5111,Z777,Z777⟩,⟨(R u101 Z1902 101),Z7077,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u40 Z2875 40),Z3858⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4276 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1133,(R Z5359 u84 84),Z1133,Z1133⟩,⟨Z2379,(R (R Z7435 u30 30) u94 94),Z2379,Z2379⟩,Z3187⟩,⟨⟨Z471,Z4512,Z471,Z471⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5706,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R Z2618 u59 59),(R (R Z7719 u30 30) u94 94),(R Z2618 u59 59),(R Z2618 u59 59)⟩,Z3314⟩,⟨⟨Z682,Z4724,Z682,Z682⟩,⟨Z1649,Z6950,Z1649,Z1649⟩,Z2780,Z3633⟩,⟨⟨Z806,Z5144,Z806,Z806⟩,⟨(R u101 Z1996 101),(R (R Z7124 u30 30) u94 94),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u57 Z2915 57),Z3882⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4336,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1183,(R Z5405 u84 84),Z1183,Z1183⟩,⟨Z2431,Z7480,Z2431,Z2431⟩,Z3245⟩,⟨⟨Z509,Z4572,Z509,Z509⟩,⟨(R u27 Z1402 27),Z5812,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2651,(R (R Z7822 u44 44) u108 108),Z2651,Z2651⟩,Z3433⟩,⟨⟨(R Z720 u94 94),Z5071,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R Z6988 u30 30) u94 94),(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,Z2806,Z3719⟩,⟨⟨(R u65 Z859 65),Z5172,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z2117,(R (R Z7204 u30 30) u94 94),Z2117,Z2117⟩,(R u57 Z2953 57),Z4100⟩⟩,⟨⟨⟨(R u8 Z261 8),Z4396,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u8 Z1211 8),Z5496,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2471,(R (R Z7548 u44 44) u108 108),Z2471,Z2471⟩,Z3272⟩,⟨⟨(R Z588 u44 44),Z4628,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1553,Z6886,Z1553,Z1553⟩,Z2667,Z3515⟩,⟨⟨Z754,Z5092,Z754,Z754⟩,⟨(R u68 Z1854 68),Z7026,(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2855,Z3792⟩,⟨⟨(R Z931 u84 84),Z5191,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z2221 u108 108) u123 123),Z7278,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,(R Z3074 u59 59),Z4150⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4228,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1015 u4 4),(R Z5317 u84 84),(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z2342,(R (R Z7378 u44 44) u108 108),Z2342,Z2342⟩,(R u121 Z3149 121)⟩,⟨⟨(R u40 (R u8 Z368 8) 40),Z4476,(R u40 (R u8 Z368 8) 40),(R u40 (R u8 Z368 8) 40)⟩,⟨Z1347,Z5686,Z1347,Z1347⟩,⟨Z2571,Z7679,Z2571,Z2571⟩,Z3300⟩,⟨⟨Z665,Z4692,Z665,Z665⟩,⟨(R u91 Z1598 91),Z6926,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u101 Z2729 101),Z3589⟩,⟨⟨Z783,Z5118,Z783,Z783⟩,⟨(R u101 Z1940 101),(R (R Z7088 u44 44) u108 108),(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2886,Z3862⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R Z4292 u84 84),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R (R Z1142 u85 85) u94 94),(R Z5376 u84 84),(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨Z2385,(R (R Z7440 u30 30) u94 94),Z2385,Z2385⟩,Z3198⟩,⟨⟨Z481,Z4528,Z481,Z481⟩,⟨(R u91 Z1387 91),Z5774,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2630,(R (R Z7730 u30 30) u94 94),Z2630,Z2630⟩,Z3326⟩,⟨⟨(R Z694 u30 30),Z4914,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1653 u94 94),Z6956,(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2790,Z3641⟩,⟨⟨Z813,Z5152,Z813,Z813⟩,⟨(R u101 Z2000 101),(R (R Z7153 u44 44) u108 108),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2933 121),Z4052⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4352,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1195 u85 85),(R Z5411 u84 84),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2435,Z7506,Z2435,Z2435⟩,(R Z3259 u123 123)⟩,⟨⟨(R u27 Z522 27),Z4588,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1423 91),Z5839,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2655,(R (R Z7827 u44 44) u108 108),Z2655,Z2655⟩,Z3441⟩,⟨⟨Z724,(R Z5077 u84 84),Z724,Z724⟩,⟨Z1797,Z7003,Z1797,Z1797⟩,Z2824,Z3746⟩,⟨⟨Z894,Z5177,Z894,Z894⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z7231 u44 44) u108 108),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u121 Z2973 121),Z4116⟩⟩,⟨⟨⟨(R Z296 u72 72),Z4412,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u8 Z1218 8),Z5529,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R (R Z2487 u104 104) u108 108),Z7552,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3276⟩,⟨⟨Z592,Z4644,Z592,Z592⟩,⟨(R u27 Z1560 27),Z6895,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2678,Z3524⟩,⟨⟨Z760,Z5097,Z760,Z760⟩,⟨(R u101 Z1889 101),Z7034,(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2859,Z3816⟩,⟨⟨Z936,(R Z5204 u84 84),Z936,Z936⟩,⟨(R u37 Z2285 37),Z7292,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R (R Z3099 u108 108) u123 123),Z4164⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4244,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1096 21),(R Z5324 u84 84),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R Z2351 u38 38),(R (R Z7404 u44 44) u108 108),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3160⟩,⟨⟨(R u1 Z411 1),Z4486,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1356 u89 89) u94 94),Z5690,(R (R Z1356 u89 89) u94 94),(R (R Z1356 u89 89) u94 94)⟩,⟨(R Z2588 u98 98),(R (R (R (R Z7698 u30 30) u44 44) u94 94) u108 108),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3304⟩,⟨⟨Z670,Z4700,Z670,Z670⟩,⟨(R Z1628 u30 30),(R (R Z6939 u44 44) u108 108),(R Z1628 u30 30),(R Z1628 u30 30)⟩,(R u101 Z2740 101),Z3596⟩,⟨⟨(R u8 Z788 8),Z5131,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u40 (R u37 Z1959 37) 40),(R (R Z7107 u30 30) u94 94),(R u40 (R u37 Z1959 37) 40),(R u40 (R u37 Z1959 37) 40)⟩,Z2892,Z3868⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4300 u84 84),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z1146 u85 85) u94 94),(R Z5383 u84 84),(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨Z2401,(R (R Z7468 u44 44) u108 108),Z2401,Z2401⟩,(R Z3208 u94 94)⟩,⟨⟨Z496,Z4544,Z496,Z496⟩,⟨Z1394,Z5780,Z1394,Z1394⟩,⟨(R Z2642 u123 123),(R (R Z7779 u44 44) u108 108),(R Z2642 u123 123),(R Z2642 u123 123)⟩,Z3341⟩,⟨⟨Z702,Z5061,Z702,Z702⟩,⟨Z1657,(R (R Z6975 u44 44) u108 108),Z1657,Z1657⟩,Z2797,Z3666⟩,⟨⟨Z822,Z5159,Z822,Z822⟩,⟨(R u40 (R Z2032 u38 38) 40),Z7162,(R u40 (R Z2032 u38 38) 40),(R u40 (R Z2032 u38 38) 40)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4068⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z4364,(R (R u68 Z189 68) u72 72),(R (R u68 Z189 68) u72 72)⟩,⟨(R Z1200 u85 85),Z5447,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u40 Z2443 40),(R (R (R (R Z7515 u30 30) u44 44) u94 94) u108 108),(R u40 Z2443 40),(R u40 Z2443 40)⟩,Z3264⟩,⟨⟨(R u91 Z546 91),Z4600,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1430 91),Z5853,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2659,Z7836,Z2659,Z2659⟩,Z3460⟩,⟨⟨Z733,(R Z5082 u84 84),Z733,Z733⟩,⟨Z1813,(R (R Z7017 u44 44) u108 108),Z1813,Z1813⟩,Z2836,Z3760⟩,⟨⟨Z906,Z5181,Z906,Z906⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z7242 u30 30) u94 94),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,(R u121 Z2977 121),(R Z4128 u84 84)⟩⟩,⟨⟨⟨Z346,Z4428,Z346,Z346⟩,⟨Z1229,Z5583,Z1229,Z1229⟩,⟨(R u121 Z2529 121),Z7566,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3280⟩,⟨⟨Z603,Z4658,Z603,Z603⟩,⟨(R u27 Z1570 27),Z6902,(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2685,Z3563⟩,⟨⟨Z768,Z5101,Z768,Z768⟩,⟨(R u101 Z1893 101),Z7047,(R u101 Z1893 101),(R u101 Z1893 101)⟩,Z2863,Z3824⟩,⟨⟨(R u91 Z973 91),Z5250,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z2307 101),(R (R Z7309 u30 30) u94 94),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R (R Z3103 u108 108) u123 123),Z4176⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4260 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 Z1102 21),(R Z5354 u84 84),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2374,(R (R Z7423 u30 30) u94 94),Z2374,Z2374⟩,(R Z3181 u30 30)⟩,⟨⟨(R u65 Z450 65),Z4500,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1364 27),Z5697,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2593 u98 98),(R (R (R (R Z7714 u30 30) u44 44) u94 94) u108 108),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3308⟩,⟨⟨Z675,Z4712,Z675,Z675⟩,⟨(R Z1632 u30 30),Z6943,(R Z1632 u30 30),(R Z1632 u30 30)⟩,(R Z2774 u38 38),Z3616⟩,⟨⟨(R u8 Z794 8),Z5136,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u37 Z1970 37),Z7114,(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2900,Z3876⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4312 u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1173,(R Z5399 u84 84),Z1173,Z1173⟩,⟨Z2421,(R (R Z7472 u44 44) u108 108),Z2421,Z2421⟩,Z3219⟩,⟨⟨Z501,Z4560,Z501,Z501⟩,⟨(R u27 Z1398 27),Z5799,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2647,(R (R Z7818 u44 44) u108 108),Z2647,Z2647⟩,Z3378⟩,⟨⟨Z710,Z5066,Z710,Z710⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6979,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2802,Z3690⟩,⟨⟨(R Z828 u72 72),Z5164,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u121 Z2102 121),Z7182,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z2949 57),Z4084⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4380,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1206,Z5474,Z1206,Z1206⟩,⟨Z2451,(R (R Z7520 u30 30) u94 94),Z2451,Z2451⟩,Z3268⟩,⟨⟨Z560,Z4614,Z560,Z560⟩,⟨(R (R (R Z1494 u85 85) u89 89) u94 94),Z5857,(R (R (R Z1494 u85 85) u89 89) u94 94),(R (R (R Z1494 u85 85) u89 89) u94 94)⟩,⟨Z2663,Z7848,Z2663,Z2663⟩,Z3508⟩,⟨⟨Z747,(R Z5086 u84 84),Z747,Z747⟩,⟨(R u40 (R u34 Z1819 34) 40),(R (R Z7021 u44 44) u108 108),(R u40 (R u34 Z1819 34) 40),(R u40 (R u34 Z1819 34) 40)⟩,Z2845,Z3780⟩,⟨⟨Z926,Z5187,Z926,Z926⟩,⟨Z2207,(R (R Z7258 u44 44) u108 108),Z2207,Z2207⟩,(R u121 Z2981 121),Z4136⟩⟩,⟨⟨⟨(R Z350 u72 72),Z4444,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5674,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u34 Z2553 34),Z7655,(R u34 Z2553 34),(R u34 Z2553 34)⟩,Z3284⟩,⟨⟨Z618,Z4666,Z618,Z618⟩,⟨(R u91 Z1584 91),Z6908,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2696 u84 84),Z3569⟩,⟨⟨Z773,Z5107,Z773,Z773⟩,⟨(R u101 Z1897 101),Z7070,(R u101 Z1897 101),(R u101 Z1897 101)⟩,Z2870,Z3833⟩,⟨⟨(R u91 Z982 91),Z5256,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z2317 101),Z7334,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u57 Z3117 57),Z4184⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4204,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1012 u4 4),Z5296,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨Z2332,(R (R Z7351 u30 30) u94 94),Z2332,Z2332⟩,(R u121 Z3138 121)⟩,⟨⟨(R u40 (R u8 Z362 8) 40),Z4464,(R u40 (R u8 Z362 8) 40),(R u40 (R u8 Z362 8) 40)⟩,⟨(R (R Z1329 u25 25) u30 30),Z5679,(R (R Z1329 u25 25) u30 30),(R (R Z1329 u25 25) u30 30)⟩,⟨(R u34 Z2561 34),(R (R Z7671 u44 44) u108 108),(R u34 Z2561 34),(R u34 Z2561 34)⟩,Z3297⟩,⟨⟨Z648,Z4680,Z648,Z648⟩,⟨(R u91 Z1592 91),(R (R Z6921 u30 30) u94 94),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u37 Z2708 37),Z3577⟩,⟨⟨Z778,Z5112,Z778,Z778⟩,⟨(R u101 Z1903 101),Z7078,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u40 Z2876 40),Z3859⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4280 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1134,(R Z5360 u84 84),Z1134,Z1134⟩,⟨Z2380,(R (R (R (R Z7437 u30 30) u44 44) u94 94) u108 108),Z2380,Z2380⟩,Z3192⟩,⟨⟨Z472,Z4516,Z472,Z472⟩,⟨(R u91 Z1379 91),Z5734,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2621,(R (R Z7721 u30 30) u94 94),Z2621,Z2621⟩,Z3315⟩,⟨⟨Z684,Z4726,Z684,Z684⟩,⟨Z1650,(R (R Z6952 u44 44) u108 108),Z1650,Z1650⟩,Z2781,Z3635⟩,⟨⟨Z807,Z5148,Z807,Z807⟩,⟨(R u101 Z1997 101),(R (R Z7125 u30 30) u94 94),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),Z3883⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4342,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1184,(R Z5408 u84 84),Z1184,Z1184⟩,⟨Z2432,Z7481,Z2432,Z2432⟩,Z3247⟩,⟨⟨Z510,Z4576,Z510,Z510⟩,⟨(R u27 Z1403 27),Z5816,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2652,(R (R Z7824 u44 44) u108 108),Z2652,Z2652⟩,Z3434⟩,⟨⟨(R Z721 u94 94),Z5072,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1765,(R (R Z6989 u30 30) u94 94),Z1765,Z1765⟩,Z2811,Z3722⟩,⟨⟨(R u65 Z866 65),Z5174,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u34 Z2135 34),(R (R Z7208 u44 44) u108 108),(R u34 Z2135 34),(R u34 Z2135 34)⟩,(R u57 Z2954 57),Z4104⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z4400,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1212,Z5498,Z1212,Z1212⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z7549 u44 44) u108 108),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3273⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4632,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u27 Z1554 27),Z6889,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2674,Z3517⟩,⟨⟨Z755,Z5093,Z755,Z755⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z7029,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,Z2856,Z3810⟩,⟨⟨(R Z932 u84 84),Z5192,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z2222 u123 123),Z7282,(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R (R Z3075 u44 44) u59 59),Z4154⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4232,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 Z1044 21),(R Z5320 u84 84),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2345,(R (R Z7380 u44 44) u108 108),Z2345,Z2345⟩,(R u121 Z3150 121)⟩,⟨⟨(R u40 (R u8 Z369 8) 40),Z4478,(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨Z1353,Z5687,Z1353,Z1353⟩,⟨Z2574,Z7682,Z2574,Z2574⟩,Z3301⟩,⟨⟨Z666,Z4694,Z666,Z666⟩,⟨Z1606,Z6932,Z1606,Z1606⟩,(R u101 Z2732 101),Z3591⟩,⟨⟨(R u8 Z785 8),Z5120,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u101 Z1941 101),Z7090,(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2887,Z3863⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R Z4294 u84 84),(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R (R Z1143 u85 85) u94 94),(R Z5377 u84 84),(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨Z2388,(R (R Z7441 u30 30) u94 94),Z2388,Z2388⟩,Z3201⟩,⟨⟨Z485,Z4532,Z485,Z485⟩,⟨(R u91 Z1388 91),Z5775,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2632,(R (R Z7776 u44 44) u108 108),Z2632,Z2632⟩,Z3327⟩,⟨⟨(R Z695 u30 30),Z4917,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1654 u94 94),Z6957,(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2791,Z3644⟩,⟨⟨Z815,Z5154,Z815,Z815⟩,⟨(R u40 (R u8 Z2029 8) 40),(R (R Z7154 u44 44) u108 108),(R u40 (R u8 Z2029 8) 40),(R u40 (R u8 Z2029 8) 40)⟩,(R u121 Z2939 121),Z4056⟩⟩,⟨⟨⟨(R u68 Z176 68),Z4356,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R Z1196 u85 85),(R Z5412 u84 84),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u40 Z2437 40),Z7507,(R u40 Z2437 40),(R u40 Z2437 40)⟩,(R Z3260 u123 123)⟩,⟨⟨(R u27 Z531 27),Z4592,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1424 91),Z5841,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2656,(R (R Z7829 u44 44) u108 108),Z2656,Z2656⟩,Z3446⟩,⟨⟨Z726,(R Z5078 u84 84),Z726,Z726⟩,⟨Z1799,Z7004,Z1799,Z1799⟩,Z2829,Z3749⟩,⟨⟨Z896,Z5178,Z896,Z896⟩,⟨(R (R Z2165 u98 98) u108 108),Z7232,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,(R u121 Z2974 121),Z4120⟩⟩,⟨⟨⟨Z298,Z4416,Z298,Z298⟩,⟨Z1219,Z5566,Z1219,Z1219⟩,⟨(R u57 Z2490 57),Z7555,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3277⟩,⟨⟨(R u68 Z593 68),Z4648,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u27 Z1564 27),Z6897,(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2679,Z3525⟩,⟨⟨Z761,Z5098,Z761,Z761⟩,⟨(R u101 Z1890 101),Z7037,(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2860,Z3818⟩,⟨⟨(R u27 Z941 27),(R Z5205 u84 84),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z2291 37),Z7295,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R Z3100 u123 123),Z4170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4248,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 Z1098 21),(R Z5334 u84 84),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z2367,Z7405,Z2367,Z2367⟩,Z3172⟩,⟨⟨(R u65 Z434 65),Z4488,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1357 u89 89),Z5691,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R Z2590 u98 98),(R (R Z7700 u30 30) u94 94),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3305⟩,⟨⟨Z671,Z4704,Z671,Z671⟩,⟨(R Z1629 u30 30),Z6940,(R Z1629 u30 30),(R Z1629 u30 30)⟩,Z2753,Z3613⟩,⟨⟨Z789,Z5132,Z789,Z789⟩,⟨(R u40 (R u37 Z1960 37) 40),(R (R Z7111 u44 44) u108 108),(R u40 (R u37 Z1960 37) 40),(R u40 (R u37 Z1960 37) 40)⟩,Z2894,Z3873⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4302 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1148,(R Z5384 u84 84),Z1148,Z1148⟩,⟨Z2414,(R (R Z7469 u44 44) u108 108),Z2414,Z2414⟩,(R Z3209 u94 94)⟩,⟨⟨Z497,Z4548,Z497,Z497⟩,⟨(R u27 Z1395 27),Z5783,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2644 u123 123),(R (R Z7780 u44 44) u108 108),(R Z2644 u123 123),(R Z2644 u123 123)⟩,Z3372⟩,⟨⟨Z704,Z5063,Z704,Z704⟩,⟨(R Z1658 u94 94),Z6976,(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2798,Z3668⟩,⟨⟨(R Z824 u72 72),Z5161,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u57 Z2067 57),Z7167,(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2946,Z4072⟩⟩,⟨⟨⟨(R (R (R u68 Z190 68) u72 72) u84 84),Z4368,(R (R (R u68 Z190 68) u72 72) u84 84),(R (R (R u68 Z190 68) u72 72) u84 84)⟩,⟨Z1201,Z5467,Z1201,Z1201⟩,⟨(R u40 Z2444 40),(R (R Z7516 u30 30) u94 94),(R u40 Z2444 40),(R u40 Z2444 40)⟩,Z3265⟩,⟨⟨(R u91 Z548 91),Z4604,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1446 u84 84),Z5854,(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨Z2660,Z7837,Z2660,Z2660⟩,Z3463⟩,⟨⟨Z737,(R Z5083 u84 84),Z737,Z737⟩,⟨Z1814,(R (R Z7018 u44 44) u108 108),Z1814,Z1814⟩,Z2837,Z3762⟩,⟨⟨Z908,Z5182,Z908,Z908⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z7243 u30 30) u94 94),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R u121 Z2978 121),Z4130⟩⟩,⟨⟨⟨(R Z347 u72 72),Z4432,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1231,Z5611,Z1231,Z1231⟩,⟨(R u121 Z2532 121),(R (R (R (R Z7636 u30 30) u44 44) u94 94) u108 108),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3281⟩,⟨⟨(R u68 Z605 68),Z4660,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u27 Z1571 27),Z6903,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2687,Z3564⟩,⟨⟨Z770,Z5103,Z770,Z770⟩,⟨(R u101 Z1894 101),(R (R Z7057 u30 30) u94 94),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u40 Z2867 40),Z3825⟩,⟨⟨(R u91 Z977 91),Z5251,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z2310 101),Z7311,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3105,Z4178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4264 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1105 21),(R Z5356 u84 84),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2376,(R (R Z7427 u44 44) u108 108),Z2376,Z2376⟩,(R Z3182 u30 30)⟩,⟨⟨(R Z455 u89 89),Z4502,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u27 Z1365 27),Z5699,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2594,(R (R (R (R Z7715 u30 30) u44 44) u94 94) u108 108),Z2594,Z2594⟩,Z3309⟩,⟨⟨Z676,Z4716,Z676,Z676⟩,⟨Z1640,Z6944,Z1640,Z1640⟩,(R Z2776 u38 38),Z3619⟩,⟨⟨(R u8 Z795 8),Z5137,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u37 Z1971 37),(R (R Z7119 u30 30) u94 94),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2903,Z3879⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4316,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1180,(R Z5401 u84 84),Z1180,Z1180⟩,⟨Z2427,Z7474,Z2427,Z2427⟩,(R Z3232 u59 59)⟩,⟨⟨Z504,Z4562,Z504,Z504⟩,⟨(R u27 Z1399 27),Z5800,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2648,(R (R Z7819 u44 44) u108 108),Z2648,Z2648⟩,Z3380⟩,⟨⟨Z712,Z5067,Z712,Z712⟩,⟨(R u34 Z1726 34),(R (R (R (R Z6985 u30 30) u44 44) u94 94) u108 108),(R u34 Z1726 34),(R u34 Z1726 34)⟩,Z2803,Z3691⟩,⟨⟨(R Z829 u72 72),Z5165,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u121 Z2106 121),(R (R Z7191 u30 30) u94 94),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z2950 57),Z4088⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4384,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u8 Z1207 8),Z5488,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u40 Z2455 40),Z7537,(R u40 Z2455 40),(R u40 Z2455 40)⟩,Z3269⟩,⟨⟨Z565,Z4616,Z565,Z565⟩,⟨(R (R (R Z1495 u85 85) u89 89) u94 94),Z5863,(R (R (R Z1495 u85 85) u89 89) u94 94),(R (R (R Z1495 u85 85) u89 89) u94 94)⟩,⟨Z2664,Z7849,Z2664,Z2664⟩,Z3509⟩,⟨⟨Z749,(R Z5087 u84 84),Z749,Z749⟩,⟨(R u34 Z1821 34),Z7022,(R u34 Z1821 34),(R u34 Z1821 34)⟩,Z2850,Z3784⟩,⟨⟨Z927,Z5188,Z927,Z927⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z7272 u44 44) u108 108),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,(R u121 Z2982 121),Z4140⟩⟩,⟨⟨⟨Z352,Z4448,Z352,Z352⟩,⟨(R (R Z1250 u72 72) u84 84),Z5675,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2554,(R (R Z7667 u44 44) u108 108),Z2554,Z2554⟩,Z3291⟩,⟨⟨Z621,Z4668,Z621,Z621⟩,⟨(R u91 Z1585 91),(R (R Z6910 u44 44) u108 108),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2697 u84 84),Z3570⟩,⟨⟨Z774,Z5108,Z774,Z774⟩,⟨(R u101 Z1898 101),(R (R Z7071 u30 30) u94 94),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u40 Z2871 40),Z3835⟩,⟨⟨(R Z985 u84 84),Z5257,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u101 Z2322 101),(R (R Z7336 u44 44) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u57 Z3118 57),Z4188⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23403 ok23403)
